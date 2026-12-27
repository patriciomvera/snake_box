import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s24556 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 810737553727979550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 7896017198347805163550) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319301) (lf 9298167936022699835476) (lf 134704470319301) (lf 134704470319301)) (lf 202317723713644)) (node (node (lf 110512261111941) (lf 918841538447507508) (lf 110512261111941) (lf 110512261111941)) (node (lf 11437512780695877238806) (lf 7822239236948668891180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778333) (lf 792716007318929422) (lf 778333) (lf 778333)) (lf 2072701)) (node (node (lf 117108525670533) (lf 1080976068271767619) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412670172896167502018) (lf 8265105211006091182126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843417) (lf 1062946280089419812) (lf 1843417) (lf 1843417)) (lf 3522861)) (node (node (lf 352291) (lf 810733699129049116) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 109956397858880) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 1044953873154637912) (lf 132506789404873) (lf 132506789404873)) (lf 3342701))) (node (node (node (lf 1089541) (lf 1134996726899245086) (lf 1089541) (lf 1089541)) (node (lf 11142112669538808283150) (lf 8265042151815214858270) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48934106488855) (lf 792716006916276232) (lf 48934106488855) (lf 48934106488855)) (lf 16174948529)) (node (node (lf 3020136461) (lf 1008906378532118582) (lf 3020136461) (lf 3020136461)) (node (lf 12416614568) (lf 8855337969871575646252) (lf 12416614568) (lf 12416614568)) (node (lf 1810525) (lf 1062963870799069198) (lf 1810525) (lf 1810525)) (lf 3187075)) (node (node (lf 100615985488019) (lf 963886874261880899) (lf 100615985488019) (lf 100615985488019)) (node (lf 8486466154191170060422) (lf 7822320306140008218676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 114361021808678) (lf 1925283) (lf 1925283)) (lf 3408193)) (node (node (lf 1368103) (lf 1134992876326354972) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 138546787237952) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1044949476047650886) (lf 1941613) (lf 1941613)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 900814494413422636) (lf 11074117765) (lf 11074117765)) (node (lf 132503030849705) (lf 9298122870339612098590) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804116164807) (lf 1044936277747367944) (lf 135804116164807) (lf 135804116164807)) (lf 68727329169461)) (node (node (lf 3154370575) (lf 117653516083264) (lf 3154370575) (lf 3154370575)) (node (lf 4228309039) (lf 9298113870836938735660) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1098979474081218580) (lf 14832803997) (lf 14832803997)) (lf 3457297)) (node (node (lf 153933104447496) (lf 1135030262339436640) (lf 153933104447496) (lf 153933104447496)) (node (lf 114912455614661) (lf 8265096207105371308084) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 13960151216) (lf 16443613413) (lf 16443613413)) (lf 3457353)) (node (node (lf 1384489) (lf 1134992876326469660) (lf 1384489) (lf 1384489)) (node (lf 100949364644899552838074382) (lf 7896161336625625464904) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104396091597) (lf 116561319460899))) (node (node (node (lf 11208302727) (lf 107214061174830) (lf 11208302727) (lf 11208302727)) (node (lf 1387172460461703204) (lf 9298077839840896450600) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5973401673) (lf 792723703766220812) (lf 5973401673) (lf 5973401673)) (lf 16577880279)) (node (node (lf 82814444134824463330082835) (lf 1008916274136809539) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1663171) (lf 1008901980485582894) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 1098979474215436310) (lf 14967038111) (lf 14967038111)) (lf 3440927)) (node (node (lf 1302559) (lf 8855193845887406506012) (lf 1302559) (lf 1302559)) (node (lf 128107668971721) (lf 7896107283534492270646) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 1044953872617767000) (lf 15638257863) (lf 15638257863)) (lf 3359067)) (node (node (lf 128105521225897) (lf 7527046288075924013086) (lf 128105521225897) (lf 128105521225897)) (node (lf 16309215443) (lf 9298122895628379537484) (lf 16309215443) (lf 16309215443)) (lf 61029808201775) (lf 85767142006812)))) (node (node (node (node (lf 1335429) (lf 900806791725080606) (lf 1335429) (lf 1335429)) (node (lf 11879686285) (lf 7379517371482252951582) (lf 11879686285) (lf 11879686285)) (node (lf 119311307415701) (lf 9298240000213807661152) (lf 119311307415701) (lf 119311307415701)) (lf 16175194349)) (node (node (lf 109962438189190) (lf 954870335466537012) (lf 109962438189190) (lf 109962438189190)) (node (lf 135802102669463) (lf 918828887084367916) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 936839991487938574) (lf 778323) (lf 778323)) (lf 1711436586065690716)) (node (node (lf 954848892909928580) (lf 1135019269370642508) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8412670172895966150788) (lf 7379517383576880857140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 1044936279626416164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391797)) (node (node (lf 29140078370853) (lf 7896017197248293535772) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249124504285601153036) (lf 1080973869248479296) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 128108474212521) (lf 1108013064030961768) (lf 128108474212521) (lf 128108474212521)) (lf 3342703))) (node (node (node (lf 4630585349) (lf 92369916002344) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 7896125284738862252062) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103366625961301253300994070) (lf 936838891573641224) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16577896691)) (node (node (lf 81000834017453136196747268) (lf 109962102112320) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1007679) (lf 7896125292435443646508) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 792716007721582612) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 118208171532423) (lf 1080980471888609364) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729259987013) (lf 9298059832039456702516) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 114361558679590) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 88859811120685952419553314) (lf 7896107269240841109532) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8117504253868195217548) (lf 1135023662652096576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930661) (lf 1062968273274765400) (lf 68727060930661) (lf 68727060930661)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 94568939372588) (lf 13221798021) (lf 13221798021)) (node (lf 131953275027628) (lf 8264916056523206393896) (lf 131953275027628) (lf 131953275027628)) (node (lf 9076798002144061571270) (lf 7969876220142187741192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104664330421)) (node (node (lf 96217938911371) (lf 131952334995520) (lf 96217938911371) (lf 96217938911371)) (node (lf 21475369022) (lf 8855446056262632734764) (lf 21475369022) (lf 21475369022)) (node (lf 9298167940976408625308) (lf 972891878654148628) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3375385)) (node (node (lf 237595) (lf 6346391615862070296604) (lf 237595) (lf 237595)) (node (lf 119311039013063) (lf 8855401024664405458996) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547813) (lf 130854233178222) (lf 16443547813) (lf 16443547813)) (lf 3539277)) (node (node (lf 57727112224777) (lf 9298113862040845713436) (lf 57727112224777) (lf 57727112224777)) (node (lf 132506252353737) (lf 8855401035659521736776) (lf 132506252353737) (lf 132506252353737)) (lf 9298240007368016167116) (lf 774708756574732316))) (node (node (node (lf 13355835527) (lf 1008901984982138926) (lf 13355835527) (lf 13355835527)) (node (lf 16443187381) (lf 9298122875837170237480) (lf 16443187381) (lf 16443187381)) (node (lf 729173) (lf 972874285931233292) (lf 729173) (lf 729173)) (lf 16577781943)) (node (node (lf 115458788458643) (lf 112155421147171) (lf 115458788458643) (lf 115458788458643)) (node (lf 97926681115943860034904130) (lf 8265042160611307880494) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401457348696) (lf 1107999867609726998) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178789)) (node (node (lf 10551960982613777399822) (lf 7527046286976412385308) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262142083443769540) (lf 8265060179407863906358) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 1099008063262589036) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 8560118009301034123428) (lf 8264916051025648255006) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1744981) (lf 963886874261880910) (lf 1744981) (lf 1744981)) (lf 13503516619794991923246) (lf 963859940924637212)))) (node (node (node (node (lf 1335431) (lf 954849988058832926) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 918821190502973470) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 13960151067) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16175194321)) (node (node (lf 9597722763) (lf 1008905279020490804) (lf 9597722763) (lf 9597722763)) (node (lf 135252279746710) (lf 1008900880973955116) (lf 135252279746710) (lf 135252279746710)) (node (lf 104576584825608356753915930) (lf 972874286065451022) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1958111)) (node (node (lf 1237015) (lf 117653516173379) (lf 1237015) (lf 1237015)) (node (lf 47834057990151) (lf 98961281515572) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876163) (lf 1044949473765949476) (lf 1876163) (lf 1876163)) (lf 3359031)) (node (node (lf 99517413531813) (lf 7379517370382741323804) (lf 99517413531813) (lf 99517413531813)) (node (lf 130305886871749) (lf 963882476215304256) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 7969885260326791331908) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 1008898686447255592) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 954849988058923038) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 936839991085285384) (lf 119311441748167) (lf 119311441748167)) (lf 2007157)) (node (node (lf 112711552835717) (lf 112163272884288) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482909) (lf 954857684640317484) (lf 1482909) (lf 1482909)) (node (lf 8389369933) (lf 9002749779680795328532) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 963857191810515078) (lf 1008923970718318659) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 57729259986953) (lf 8265060178308352278580) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 8781541983078813581350) (lf 7315693637) (lf 7315693637)) (lf 3227973)) (node (node (lf 100617059377319) (lf 7822338307344378200092) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854109071898083468) (lf 1135030259721961536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792429613) (lf 1099005866386817128) (lf 68726792429613) (lf 68726792429613)) (lf 3416479))) (node (node (node (lf 4764803079) (lf 954870334929666092) (lf 4764803079) (lf 4764803079)) (node (lf 3557187603) (lf 7379517376979811090472) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061472918) (lf 8560181037701221892104) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1135041812513849524)) (node (node (lf 95667109314694) (lf 138551552344128) (lf 95667109314694) (lf 95667109314694)) (node (lf 2621505) (lf 7379508373079091216430) (lf 2621505) (lf 2621505)) (node (lf 6510338079) (lf 9003074038853966594068) (lf 6510338079) (lf 6510338079)) (lf 3375389)) (node (node (lf 1279038238836817932) (lf 7895918118056491204636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 119310502125705) (lf 900819985864589366) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 114362498285638) (lf 7047274567) (lf 7047274567)) (lf 3539279)) (node (node (lf 97318121824393) (lf 9298239962830412316700) (lf 97318121824393) (lf 97318121824393)) (node (lf 131956429430984) (lf 963882476215320652) (lf 131956429430984) (lf 131956429430984)) (lf 9298240007367613317292) (lf 89620667170844))) (node (node (node (lf 7305658333200028598407) (lf 819754099167117364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098979476296204436) (lf 7895990184446622285868) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622509781) (lf 114361558466572) (lf 123709622509781) (lf 123709622509781)) (lf 7986913369)) (node (node (lf 1946329093) (lf 963882481382768716) (lf 1946329093) (lf 1946329093)) (node (lf 97926681115943859833552900) (lf 8265060175009817395246) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556802136) (lf 936839992964333604) (lf 193520556802136) (lf 193520556802136)) (lf 3211559)) (node (node (lf 15100797085) (lf 8264916049926136627228) (lf 15100797085) (lf 15100797085)) (node (lf 8560262142083443769480) (lf 1080963973643878454) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 972886383511928902) (lf 1908841) (lf 1908841)) (lf 3490145)) (node (node (lf 8560118009301034107016) (lf 7379481342685233922078) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 64327135043605) (lf 1008923970718318670) (lf 64327135043605) (lf 64327135043605)) (lf 132507192058031) (lf 1008913529384468508)))) (node (node (node (node (lf 1597579) (lf 1008913529518686238) (lf 1597579) (lf 1597579)) (node (lf 25841409253391) (lf 1080950779504230430) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002017000365523092) (lf 792714907404632072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16175177937)) (node (node (lf 1155085) (lf 100066497396790) (lf 1155085) (lf 1155085)) (node (lf 101717040857256) (lf 900814488709169196) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827027) (lf 936856484162600974) (lf 1827027) (lf 1827027)) (lf 1974497)) (node (node (lf 5838725143) (lf 131948912164931) (lf 5838725143) (lf 5838725143)) (node (lf 118210990497927) (lf 1080962874132135988) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 1107999868549251108) (lf 1892547) (lf 1892547)) (lf 3359035)) (node (node (lf 8412526040113757855906) (lf 918820090991345692) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130306155323589) (lf 116553870327872) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 1098992671441977412) (lf 16040960235) (lf 16040960235)) (lf 3277175))) (node (node (node (lf 10000343173) (lf 810742501865848876) (lf 10000343173) (lf 10000343173)) (node (lf 1071953480082833550) (lf 8265096195010743402526) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122610110881943) (lf 972874285662797832) (lf 122610110881943) (lf 122610110881943)) (lf 8389566549)) (node (node (lf 918828891447050372) (lf 116559171977280) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 138550546104476) (lf 1135001672419491884) (lf 138550546104476) (lf 138550546104476)) (node (lf 15101305037) (lf 972874286468104212) (lf 15101305037) (lf 15101305037)) (lf 3244301)) (node (node (lf 1543675913) (lf 1135024766928781398) (lf 1543675913) (lf 1543675913)) (node (lf 57730333745161) (lf 963869282075787316) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906709733) (lf 1098992669428711462) (lf 15906709733) (lf 15906709733)) (lf 3211591)) (node (node (lf 8486322024707362447522) (lf 9298077833243826683932) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322848423038629232654) (lf 963880277192065096) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 132507057873069) (lf 3539325))) (node (node (node (lf 4764917767) (lf 1008913530458210348) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 1008898681950699560) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 8560262102494514708488) (lf 5973401685) (lf 5973401685)) (lf 7986896983)) (node (node (lf 149534520999944) (lf 954873077803057219) (lf 149534520999944) (lf 149534520999944)) (node (lf 614467) (lf 918829986595995694) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 101166882144278) (lf 15101321431) (lf 15101321431)) (lf 3490077)) (node (node (lf 10537312397) (lf 7379454319987958022172) (lf 10537312397) (lf 10537312397)) (node (lf 114912455598217) (lf 1008906378532094006) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 129756332163180) (lf 7986798631) (lf 7986798631)) (lf 3539285)) (node (node (lf 128104447402121) (lf 7822176178857304195102) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438002440724053245970) (lf 8855392030659290234956) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 62129856897103) (lf 900805692213452828))) (node (node (node (lf 335881) (lf 900818886352863267) (lf 335881) (lf 335881)) (node (lf 65424633159703) (lf 8264952087519248678956) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008925627905638600) (lf 1044949472155336716) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 206716105818200)) (node (node (lf 5704687637) (lf 1008918477656555596) (lf 5704687637) (lf 5704687637)) (node (lf 125908377215173) (lf 1008901980485697582) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305041) (lf 891809494249029668) (lf 15101305041) (lf 15101305041)) (lf 3457321)) (node (node (lf 1835164) (lf 7822203199355556839452) (lf 1835164) (lf 1835164)) (node (lf 15772262603) (lf 8855446061760190873654) (lf 15772262603) (lf 15772262603)) (node (lf 7584161865) (lf 129756332228716) (lf 7584161865) (lf 7584161865)) (lf 3309923)) (node (node (lf 3154468875) (lf 8855220868584682405918) (lf 3154468875) (lf 3154468875)) (node (lf 102762974708232082422267924) (lf 1135039055815114830) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1080995317913796782) (lf 1134992876326379548))))) (node (node (node (node (node (lf 1106053) (lf 819744752982736926) (lf 1106053) (lf 1106053)) (node (lf 1351139264859291684) (lf 8264952079822667284510) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 117112149942421) (lf 9298239993616737894484) (lf 117112149942421) (lf 117112149942421)) (lf 202317723713640)) (node (node (lf 92368171745412) (lf 98966985883700) (lf 92368171745412) (lf 92368171745412)) (node (lf 11437512784544503480342) (lf 8264961094718503436332) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761939) (lf 792723703900438542) (lf 761939) (lf 761939)) (lf 14020088513050675347548)) (node (node (lf 117110136348821) (lf 1135019264605519907) (lf 117110136348821) (lf 117110136348821)) (node (lf 7822338331541218279556) (lf 8855401021365870575662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843409) (lf 1098975077108449316) (lf 1843409) (lf 1843409)) (lf 3359023)) (node (node (lf 417827) (lf 7379508363183486566428) (lf 417827) (lf 417827)) (node (lf 12249124504285601153092) (lf 954873077803057216) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 128108608430249) (lf 1098997068683182168) (lf 128108608430249) (lf 128108608430249)) (lf 3162479))) (node (node (node (lf 872488965) (lf 1134993975838007326) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852390) (lf 8855337962174994251806) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254295) (lf 936831194992132104) (lf 65426915254295) (lf 65426915254295)) (lf 8892402629997261095088)) (node (node (lf 5167620109) (lf 1080963977066709046) (lf 5167620109) (lf 5167620109)) (node (lf 516147) (lf 9298059827641410191404) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 1071971070053826574) (lf 6510321749) (lf 6510321749)) (lf 3195139)) (node (node (lf 118208171532435) (lf 1008922871206674499) (lf 118208171532435) (lf 118208171532435)) (node (lf 1035945575395639430) (lf 7896107282434980642868) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 972874287676063782) (lf 1990851) (lf 1990851)) (lf 3440961)) (node (node (lf 30239724216359) (lf 7527172387765978988572) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886822541) (lf 963886874261880896) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930667) (lf 1107999870830952518) (lf 68727060930667) (lf 68727060930667)) (lf 3473785))) (node (node (node (lf 13221601413) (lf 918828892922937388) (lf 13221601413) (lf 13221601413)) (node (lf 132503030833321) (lf 9298167906335885885470) (lf 132503030833321) (lf 132503030833321)) (node (lf 118211661586583) (lf 1098979473275912200) (lf 118211661586583) (lf 118211661586583)) (lf 139104664576181)) (node (node (lf 5301854223) (lf 123156241842240) (lf 5301854223) (lf 5301854223)) (node (lf 4228309023) (lf 8265105209906579554348) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 936856484565254164) (lf 16980353229) (lf 16980353229)) (lf 3490065)) (node (node (lf 153937533648916) (lf 1135030259721961539) (lf 153937533648916) (lf 153937533648916)) (node (lf 119310502125765) (lf 8855392017465150701620) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 118759605272664) (lf 15906676933) (lf 15906676933)) (lf 3391821)) (node (node (lf 22542605918217) (lf 7896161312436369653788) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085556937) (lf 8265096218100487585864) (lf 123709085556937) (lf 123709085556937)) (lf 132507057627309) (lf 734173611149213724))) (node (node (node (lf 13355786375) (lf 95668451000366) (lf 13355786375) (lf 13355786375)) (node (lf 1387172460461703188) (lf 1008898681950814248) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 729175) (lf 936838891842076684) (lf 729175) (lf 729175)) (lf 16577880247)) (node (node (lf 10134659219) (lf 1008916280780783688) (lf 10134659219) (lf 10134659219)) (node (lf 1728707) (lf 1135002771931004974) (lf 1728707) (lf 1728707)) (node (lf 1826975) (lf 936857584211116054) (lf 1826975) (lf 1826975)) (lf 3473695)) (node (node (lf 10551816850382935736334) (lf 9297915703657241051164) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 119311039013001) (lf 8265042165009354391606) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 1062968271127281752) (lf 15638257831) (lf 15638257831)) (lf 3391835)) (node (node (lf 128104984289417) (lf 774706002561171486) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430134419) (lf 8855446073854818779212) (lf 14430134419) (lf 14430134419)) (lf 13503521126143666995278) (lf 954852741669879836)))) (node (node (node (node (lf 1597573) (lf 918821190502998046) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 7822239229252087496734) (lf 130304007577741) (lf 130304007577741)) (node (lf 134704738771093) (lf 12349472795) (lf 134704738771093) (lf 134704738771093)) (lf 132507192107185)) (node (node (lf 109962438189188) (lf 963869287243235380) (lf 109962438189188) (lf 109962438189188)) (node (lf 135801968320663) (lf 94563235004460) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 101166882078734) (lf 778315) (lf 778315)) (lf 16980549869)) (node (node (lf 954862087519248530) (lf 116553870327843) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1630279) (lf 8264961099116549947444) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 936856485638996004) (lf 1892581) (lf 1892581)) (lf 3424565)) (node (node (lf 88255274378863047984037892) (lf 8264952078723155656732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124504285601103884) (lf 1135017065582231616) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132506789159081) (lf 1099008063799459948) (lf 132506789159081) (lf 132506789159081)) (lf 3375473))) (node (node (node (lf 1409392645) (lf 107213658521640) (lf 1409392645) (lf 1409392645)) (node (lf 97318524477583) (lf 8265060166213724373022) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151126) (lf 7969732104954111623176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16443662547)) (node (node (lf 112710479093899) (lf 109955995164736) (lf 112710479093899) (lf 112710479093899)) (node (lf 417835) (lf 8265060173910305767468) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 936831195797438484) (lf 6241820749) (lf 6241820749)) (lf 3416479)) (node (node (lf 118209782210711) (lf 1135023662652096547) (lf 118209782210711) (lf 118209782210711)) (node (lf 40136939708425) (lf 918833285265195060) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 1044936279760633894) (lf 7315726437) (lf 7315726437)) (lf 3547567)) (node (node (lf 88859811084653856798556166) (lf 8265042150715703230492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 1008923970718318656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 1071975472529522776) (lf 68727060930637) (lf 68727060930637)) (lf 3219847))) (node (node (node (lf 1105927) (lf 954857684640038947) (lf 1105927) (lf 1105927)) (node (lf 131953275027624) (lf 783718699374067752) (lf 131953275027624) (lf 131953275027624)) (node (lf 8191327264458147414166) (lf 8560172030501967134728) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 134705544077493)) (node (node (lf 96217938911367) (lf 131948912074816) (lf 96217938911367) (lf 96217938911367)) (node (lf 21475369022) (lf 9298167914032467279916) (lf 21475369022) (lf 21475369022)) (node (lf 1826911) (lf 1098992668220751892) (lf 1826911) (lf 1826911)) (lf 3408153)) (node (node (lf 253979) (lf 711654507326717980) (lf 253979) (lf 253979)) (node (lf 128107132035271) (lf 8855446060660679245876) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 134152768061556) (lf 15369543845) (lf 15369543845)) (lf 3359055)) (node (node (lf 1333088032240467976) (lf 8265105201110486532124) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 123159329734856) (lf 9298122893429356281928) (lf 123159329734856) (lf 123159329734856)) (lf 9298240007368016167084) (lf 783715955829489692))) (node (node (node (lf 11208417415) (lf 1008901980485607470) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025301) (lf 9298167911833444024360) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288969) (lf 1062946278478807052) (lf 6510288969) (lf 6510288969)) (lf 16577650871)) (node (node (lf 1220629) (lf 112155421147203) (lf 1220629) (lf 1220629)) (node (lf 97926090784102505085681668) (lf 8855337970971087274030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348696) (lf 9076770944255903072278) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309861)) (node (node (lf 10671546511) (lf 774704903049543708) (lf 10671546511) (lf 10671546511)) (node (lf 7969930299079227113608) (lf 9298077847537477845046) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781959) (lf 1099009162774216814) (lf 16577781959) (lf 16577781959)) (lf 3408225)) (node (node (lf 8560081976655523119240) (lf 8855211861385427648542) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 64327403610181) (lf 1008922871206674510) (lf 64327403610181) (lf 64327403610181)) (lf 16175194347) (lf 963856087936163868)))) (node (node (node (node (lf 1597575) (lf 963857187447791646) (lf 1597575) (lf 1597575)) (node (lf 15906218125) (lf 86866653610014) (lf 15906218125) (lf 15906218125)) (node (lf 8117540287063797563540) (lf 936825697433911304) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16175194289)) (node (node (lf 13624254603) (lf 1008913530995081268) (lf 13624254603) (lf 13624254603)) (node (lf 1107986675685179542) (lf 1080958476085624876) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827037) (lf 1044931880103510030) (lf 1827037) (lf 1827037)) (lf 16510730462)) (node (node (lf 3691175955) (lf 123156241842254) (lf 3691175955) (lf 3691175955)) (node (lf 98531217785703672605851654) (lf 954862082686713908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 1062963872275464228) (lf 1876131) (lf 1876131)) (lf 3408183)) (node (node (lf 95119098552453) (lf 7896026204447548293148) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713566560397) (lf 1008918473160097856) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110232232) (lf 8560181070686570725444) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3506545))) (node (node (node (lf 4630683653) (lf 1008913530189774888) (lf 4630683653) (lf 4630683653)) (node (lf 96768768655502) (lf 963857187447881758) (lf 96768768655502) (lf 96768768655502)) (node (lf 119311441748119) (lf 7969741112153366380552) (lf 119311441748119) (lf 119311441748119)) (lf 8389566579)) (node (node (lf 112711552966797) (lf 10939383872) (lf 112711552966797) (lf 112711552966797)) (node (lf 2072757) (lf 963864884029276204) (lf 2072757) (lf 2072757)) (node (lf 6241755165) (lf 9002758786880050085908) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 963870386419851410) (lf 1080981569252753494) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 57730333745221) (lf 8855355988668131672116) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 972891879862108198) (lf 7315693605) (lf 7315693605)) (lf 3293509)) (node (node (lf 100616656707719) (lf 7896125283639350624284) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197556295) (lf 1135039055815114816) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 1099008065410072684) (lf 68726792233005) (lf 68726792233005)) (lf 3441021))) (node (node (node (lf 2617368583) (lf 963864889196724268) (lf 2617368583) (lf 2617368583)) (node (lf 7717953587) (lf 819747496393097256) (lf 7717953587) (lf 7717953587)) (node (lf 9076798001593970114710) (lf 972891877848842248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1103514964915290292)) (node (node (lf 95668115988618) (lf 918844288233209928) (lf 95668115988618) (lf 95668115988618)) (node (lf 1597507) (lf 8264952088618760306734) (lf 1597507) (lf 1597507)) (node (lf 6376054863) (lf 9076897043945958047764) (lf 6376054863) (lf 6376054863)) (lf 3391773)) (node (node (lf 10478164980977407000588) (lf 8855148809891132719132) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128106595147913) (lf 918834384642506806) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 972886382975057990) (lf 7047274535) (lf 7047274535)) (lf 3195219)) (node (node (lf 128104984289447) (lf 6420223629252828135454) (lf 128104984289447) (lf 128104984289447)) (node (lf 1728595) (lf 1080976068271784012) (lf 1728595) (lf 1728595)) (lf 1957999) (lf 85766403784732))) (node (node (node (lf 1122313) (lf 98966985769012) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 8264925065921484406828) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 7969876222341210996748) (lf 119311441764553) (lf 119311441764553)) (lf 7986815065)) (node (node (lf 3557007381) (lf 963882476215304259) (lf 3557007381) (lf 3557007381)) (node (lf 117111747322053) (lf 9298077843139431333934) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321425) (lf 7969741127546529169444) (lf 15101321425) (lf 15101321425)) (lf 3260711)) (node (node (lf 1294492) (lf 8855211860285916020764) (lf 1294492) (lf 1294492)) (node (lf 8560262142083443753096) (lf 7896161326730020814902) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7584161895) (lf 1098987173078532166) (lf 7584161895) (lf 7584161895)) (lf 3514795)) (node (node (lf 3154485291) (lf 7822203200455068467230) (lf 3154485291) (lf 3154485291)) (node (lf 102762974726248130400632900) (lf 1080981565829988430) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16175194287) (lf 1080953531236483100)))) (node (node (node (node (lf 1335443) (lf 1080953531370700830) (lf 1335443) (lf 1335443)) (node (lf 61026049810471) (lf 1134993975837982750) (lf 61026049810471) (lf 61026049810471)) (node (lf 9003002018649834291348) (lf 936830095480487944) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16175177905)) (node (node (lf 1946263563) (lf 100060054945846) (lf 1946263563) (lf 1946263563)) (node (lf 12416630964) (lf 7822320301741961707564) (lf 12416630964) (lf 12416630964)) (node (lf 1827019) (lf 936857583674245134) (lf 1827019) (lf 1827019)) (lf 16980517089)) (node (node (lf 5838659591) (lf 138549404860494) (lf 5838659591) (lf 5838659591)) (node (lf 1035945575462789314) (lf 1135006070465888308) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892515) (lf 8560262117887677497380) (lf 1892515) (lf 1892515)) (lf 3391803)) (node (node (lf 8412490009117514285188) (lf 954848888547180572) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724033677) (lf 117653516173376) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 8560262135479863541828) (lf 15906726091) (lf 15906726091)) (lf 3309943))) (node (node (node (lf 11074084997) (lf 819749701120606252) (lf 11074084997) (lf 11074084997)) (node (lf 130853629116558) (lf 8855392005370522796062) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804250415303) (lf 1044931879700856840) (lf 135804250415303) (lf 135804250415303)) (lf 8389566517)) (node (node (lf 918828892453707914) (lf 116553870237760) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362592311) (lf 7896161321232462676012) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 1062946279015677972) (lf 15101304989) (lf 15101304989)) (lf 3375377)) (node (node (lf 5972877333) (lf 1080987066810892384) (lf 5972877333) (lf 5972877333)) (node (lf 12101460469257547055112) (lf 1080962874132250676) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443580645) (lf 8560262118987189125158) (lf 16443580645) (lf 16443580645)) (lf 3293511)) (node (node (lf 8486285992611741450374) (lf 954848888547295260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920480632667160590) (lf 1008916274136858696) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 130307900154029) (lf 3383707))) (node (node (node (lf 4765048839) (lf 1135001675037114412) (lf 4765048839) (lf 4765048839)) (node (lf 29140480991253) (lf 1134999473396121640) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288983) (lf 936826797213990924) (lf 6510288983) (lf 6510288983)) (lf 7986798679)) (node (node (lf 18253725708) (lf 954873085252239432) (lf 18253725708) (lf 18253725708)) (node (lf 680003) (lf 95662746632238) (lf 680003) (lf 680003)) (node (lf 1843423) (lf 114361021677590) (lf 1843423) (lf 1843423)) (lf 3522845)) (node (node (lf 1286293) (lf 7527028272577902870556) (lf 1286293) (lf 1286293)) (node (lf 128107668906181) (lf 1080963973643763766) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 130855843790958) (lf 6912794663) (lf 6912794663)) (lf 3359063)) (node (node (lf 101716705222821) (lf 8855193846986918133790) (lf 101716705222821) (lf 101716705222821)) (node (lf 14430150867) (lf 9298113888429124780108) (lf 14430150867) (lf 14430150867)) (lf 62129856897071) (lf 918823944650850332))) (node (node (node (lf 598025) (lf 900818892459933748) (lf 598025) (lf 598025)) (node (lf 11437260579116744491030) (lf 819749694476828716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123159866687700) (lf 1062963870664851468) (lf 123159866687700) (lf 123159866687700)) (lf 206716105719896)) (node (node (lf 46732801187861) (lf 1008918473160097859) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111478853765) (lf 1080959575597367342) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843421) (lf 114361021792292) (lf 1843421) (lf 1843421)) (lf 3391789)) (node (node (lf 1335331) (lf 7895990175650529263644) (lf 1335331) (lf 1335331)) (node (lf 13758980235) (lf 9298167919530025418806) (lf 13758980235) (lf 13758980235)) (node (lf 7584161833) (lf 130855843856494) (lf 7584161833) (lf 7584161833)) (lf 3342691)) (node (node (lf 7181033515) (lf 810734798640676894) (lf 7181033515) (lf 7181033515)) (node (lf 102762974726248130400518164) (lf 8265105231896812109908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1974385) (lf 756694358199435294))))) (node (node (node (node (node (lf 1138821) (lf 89620801388574) (lf 1138821) (lf 1138821)) (node (lf 1351139264859291660) (lf 8855247890182446678046) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 121510599237781) (lf 9298167937122211463254) (lf 121510599237781) (lf 121510599237781)) (lf 202317723697256)) (node (node (lf 109960357789828) (lf 954862087988478004) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107859607) (lf 9297978762848117375020) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 936838891976294414) (lf 761931) (lf 761931)) (lf 1711436586065756268)) (node (node (lf 117110136283269) (lf 1135019267223158860) (lf 117110136283269) (lf 117110136283269)) (node (lf 8412634141899923931268) (lf 9298122879135705120814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 1107982276363206692) (lf 843877) (lf 843877)) (lf 3506479)) (node (node (lf 1351843) (lf 7527082315773431414812) (lf 1351843) (lf 1351843)) (node (lf 12249052438445024641036) (lf 963880277192015936) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132506789388489) (lf 1108004267937939544) (lf 132506789388489) (lf 132506789388489)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 1135014319085289502) (lf 1409359877) (lf 1409359877)) (node (lf 11142328842320922066958) (lf 9298059819944828796958) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 65426780905495) (lf 792723703497785352) (lf 65426780905495) (lf 65426780905495)) (lf 1990771)) (node (node (lf 5167751181) (lf 1135007172595253302) (lf 5167751181) (lf 5167751181)) (node (lf 516139) (lf 918828887218683948) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 1098992667818098702) (lf 6510321741) (lf 6510321741)) (lf 3219847)) (node (node (lf 118209782145171) (lf 1008922877850550356) (lf 118209782145171) (lf 118209782145171)) (node (lf 1646665) (lf 8265042163909842763828) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 1044931881714122790) (lf 1990819) (lf 1990819)) (lf 3473729)) (node (node (lf 30239724199943) (lf 900805692616146972) (lf 30239724199943) (lf 30239724199943)) (node (lf 130306960629901) (lf 1008922871206674496) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722712109) (lf 8560262136579375169606) (lf 62129722712109) (lf 62129722712109)) (lf 3506553))) (node (node (node (lf 11074183301) (lf 918828887084392492) (lf 11074183301) (lf 11074183301)) (node (lf 97318457409704) (lf 9298239963929923944478) (lf 97318457409704) (lf 97318457409704)) (node (lf 135804653068487) (lf 7305793433487435923464) (lf 135804653068487) (lf 135804653068487)) (lf 134706483601589)) (node (node (lf 5301985295) (lf 123151745310784) (lf 5301985295) (lf 5301985295)) (node (lf 4228243487) (lf 8855401020266358947884) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 9002893894868871446548) (lf 14832738461) (lf 14832738461)) (lf 3522833)) (node (node (lf 153937533648904) (lf 1135030264486920288) (lf 153937533648904) (lf 153937533648904)) (node (lf 128106595147973) (lf 9298113875234985246772) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 127555698294888) (lf 15906676901) (lf 15906676901)) (lf 3457357)) (node (node (lf 57727112241189) (lf 8265096193911231774748) (lf 57727112241189) (lf 57727112241189)) (node (lf 132505178579145) (lf 9298113886230101524552) (lf 132505178579145) (lf 132505178579145)) (lf 130307497500845) (lf 711654507528044572))) (node (node (node (lf 10134610055) (lf 95662746656814) (lf 10134610055) (lf 10134610055)) (node (lf 1387172460461588500) (lf 1134999473396236328) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287332425) (lf 101166882062348) (lf 53332287332425) (lf 53332287332425)) (lf 135805995245751)) (node (node (lf 14161191059) (lf 1135017068199903304) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 900815588220796974) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 972891878788366358) (lf 1843297) (lf 1843297)) (lf 3490079)) (node (node (lf 10551960965571011592206) (lf 774704902110019612) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035209) (lf 8855337975369133785142) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 1098997068146311256) (lf 16577847527) (lf 16577847527)) (lf 3539291)) (node (node (lf 128105521160329) (lf 7822194193255813709854) (lf 128105521160329) (lf 128105521160329)) (node (lf 16309182611) (lf 9298167931624653324364) (lf 16309182611) (lf 16309182611)) (lf 13503521126143666995246) (lf 954848888547205148)))) (node (node (node (node (lf 1138823) (lf 89620801503262) (lf 1138823) (lf 1138823)) (node (lf 11611185293) (lf 8855256897381701435422) (lf 11611185293) (lf 11611185293)) (node (lf 134705007206597) (lf 12349472891) (lf 134705007206597) (lf 134705007206597)) (lf 16175194345)) (node (node (lf 1138699) (lf 963869282075697204) (lf 1138699) (lf 1138699)) (node (lf 101167352037526) (lf 954857684640202796) (lf 101167352037526) (lf 101167352037526)) (node (lf 1007711) (lf 891809492772634638) (lf 1007711) (lf 1007711)) (lf 16980549853)) (node (node (lf 954862087049461892) (lf 116553870327875) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 47834058006599) (lf 900818886352961588) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 936857585150640164) (lf 1925349) (lf 1925349)) (lf 3506485)) (node (node (lf 88255274414891845003001860) (lf 8855247889082935050268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082885) (lf 112155421147200) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110461640) (lf 1108019661100728436) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408241))) (node (node (node (lf 2483134469) (lf 918841537642201128) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221927) (lf 8855355976573503766558) (lf 131403519221927) (lf 131403519221927)) (node (lf 103367511405016791359471638) (lf 792724803009429512) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577880275)) (node (node (lf 112711552835723) (lf 112161125400640) (lf 112711552835723) (lf 112711552835723)) (node (lf 11585104751532353863706) (lf 8855355984270085161004) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 8389369941) (lf 792723704303091732) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 118209782145159) (lf 1135023665269669972) (lf 118209782145159) (lf 118209782145159)) (node (lf 57730333745223) (lf 7822338320538517733428) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852597349) (lf 936857585284857894) (lf 7852597349) (lf 7852597349)) (lf 3178821)) (node (node (lf 88859811120682653817520134) (lf 8855337961075482624028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132620) (lf 1080981565829988416) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 1098997070293794904) (lf 68727060930605) (lf 68727060930605)) (lf 3375485))) (node (node (node (lf 1543577607) (lf 954857689941966892) (lf 1543577607) (lf 1543577607)) (node (lf 131953275011240) (lf 7896017203845363302440) (lf 131953275011240) (lf 131953275011240)) (node (lf 9076798002144061571222) (lf 936857583271591944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1135041812513980628)) (node (node (lf 783713206178758790) (lf 138549404860480) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 21475369022) (lf 9298239971626505338924) (lf 21475369022) (lf 21475369022)) (node (lf 6510338135) (lf 8707836061681529323540) (lf 6510338135) (lf 6510338135)) (lf 3424537)) (node (node (lf 221203) (lf 7379409283991684235292) (lf 221203) (lf 221203)) (node (lf 114912455614601) (lf 9298167918430513791028) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 135252279689334) (lf 7449944167) (lf 7449944167)) (lf 3408207)) (node (node (lf 1333122667058069512) (lf 8855401011470265925660) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 131955422757064) (lf 9298167929425630068808) (lf 131955422757064) (lf 131955422757064)) (lf 9298240007368015970476) (lf 810737553593761820))) (node (node (node (lf 13355901063) (lf 1135002774548742190) (lf 13355901063) (lf 13355901063)) (node (lf 16443154581) (lf 783720897457799212) (lf 16443154581) (lf 16443154581)) (node (lf 794713) (lf 1098975075497836556) (lf 794713) (lf 794713)) (lf 1112522164304265398)) (node (node (lf 1946329107) (lf 112163272900684) (lf 1946329107) (lf 1946329107)) (node (lf 97926681079912863791333380) (lf 9298059828740921819182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556818524) (lf 792724804888477732) (lf 193520556818524) (lf 193520556818524)) (lf 3326245)) (node (node (lf 14966579343) (lf 7822194192156302082076) (lf 14966579343) (lf 14966579343)) (node (lf 8560226109437932765320) (lf 963870381587415094) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 114362364133444) (lf 16577781927) (lf 16577781927)) (lf 3440993)) (node (node (lf 8560118005452542083208) (lf 9297933719155262193694) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933972254741) (lf 1080980466318344270) (lf 48933972254741) (lf 48933972254741)) (lf 132507192090799) (lf 1008895937198424092)))) (node (node (node (node (lf 1204363) (lf 1008895937332641822) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 954849988058808350) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406036) (lf 792711608869699592) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16175177961)) (node (node (lf 13624270987) (lf 1080962877555081268) (lf 13624270987) (lf 13624270987)) (node (lf 135252212498582) (lf 1135001672419377196) (lf 135252212498582) (lf 135252212498582)) (node (lf 1810643) (lf 114361558482958) (lf 1810643) (lf 1810643)) (lf 2072817)) (node (node (lf 5838659603) (lf 123151745400899) (lf 5838659603) (lf 5838659603)) (node (lf 98531217821732469624815622) (lf 963869282075672628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1071971071530221604) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 125905692598437) (lf 8855256896282189807644) (lf 125905692598437) (lf 125905692598437)) (node (lf 130305886871693) (lf 1080976068271767616) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992018976014504) (lf 972891881875374148) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539313))) (node (node (node (lf 4630814725) (lf 1134999476013858856) (lf 4630814725) (lf 4630814725)) (node (lf 130853696299174) (lf 1008893184392675358) (lf 130853696299174) (lf 130853696299174)) (node (lf 122610110881991) (lf 101166882029576) (lf 122610110881991) (lf 122610110881991)) (lf 7852679221)) (node (node (lf 774704907278172292) (lf 5235040320) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1417373) (lf 1008900880974069804) (lf 1417373) (lf 1417373)) (node (lf 8389369885) (lf 101166882127892) (lf 8389369885) (lf 8389369885)) (lf 3383707)) (node (node (lf 963870385950048390) (lf 1135024764781297750) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 48933166948361) (lf 9298077846437966217268) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 1044949473900167206) (lf 7852564549) (lf 7852564549)) (lf 3342661)) (node (node (lf 100617059360903) (lf 8265060165114212745244) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197523471) (lf 9298077857433082495048) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016824868412175078228012) (lf 1108019662711341172) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3473789))) (node (node (node (lf 4764852231) (lf 1008900880973791267) (lf 4764852231) (lf 4764852231)) (node (lf 3691405331) (lf 8264961092519480180776) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 1044949471886901256) (lf 1777753) (lf 1777753)) (lf 1135041811574325428)) (node (node (lf 95668115988614) (lf 109956397858883) (lf 95668115988614) (lf 95668115988614)) (node (lf 565315) (lf 8264961095818015064110) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 792723704437309462) (lf 6376054815) (lf 6376054815)) (lf 3440925)) (node (node (lf 1279072873654468628) (lf 9297870667660967264284) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 119311039013061) (lf 954863182198341686) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927751) (lf 118761215885400) (lf 7449927751) (lf 7449927751)) (lf 3391829)) (node (node (lf 101716168335497) (lf 756691603112132638) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839167571) (lf 1135019264605536332) (lf 5839167571) (lf 5839167571)) (lf 62129856929871) (lf 107212853215260))) (node (node (node (lf 73735) (lf 98960543318068) (lf 73735) (lf 73735)) (node (lf 30239992635415) (lf 810742495222071340) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509769) (lf 936857583540027404) (lf 123709622509769) (lf 123709622509769)) (lf 7852597337)) (node (node (lf 5704491029) (lf 963882483530252364) (lf 5704491029) (lf 5704491029)) (node (lf 125907840344261) (lf 954858784151945262) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 101166882258980) (lf 1843423) (lf 1843423)) (lf 3309863)) (node (node (lf 15033680028) (lf 9297933718055750565916) (lf 15033680028) (lf 15033680028)) (node (lf 1663051) (lf 9298113876334496874550) (lf 1663051) (lf 1663051)) (node (lf 7047274569) (lf 118761215950936) (lf 7047274569) (lf 7047274569)) (lf 3539297)) (node (node (lf 3020251147) (lf 7895990176750040891422) (lf 3020251147) (lf 3020251147)) (node (lf 102762089264516544363790356) (lf 1135024762163740750) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16040943791) (lf 1080949679992627228)))) (node (node (node (node (lf 1597587) (lf 1080950779504255006) (lf 1597587) (lf 1597587)) (node (lf 61027123585063) (lf 900806792127774750) (lf 61027123585063) (lf 61027123585063)) (node (lf 1761367) (lf 7969660047360073564168) (lf 1761367) (lf 1761367)) (lf 16175145169)) (node (node (lf 3020005387) (lf 100066497511478) (lf 3020005387) (lf 3020005387)) (node (lf 101717040857256) (lf 7896107278036934131756) (lf 101717040857256) (lf 101717040857256)) (node (lf 1728715) (lf 972891878251495438) (lf 1728715) (lf 1728715)) (lf 16913400032)) (node (node (lf 5838921751) (lf 138546787237955) (lf 5838921751) (lf 5838921751)) (node (lf 963880284776317062) (lf 7527172400960118521908) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990891) (lf 9002983975657512042532) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 8412526037914533249156) (lf 963856087936139292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306960662733) (lf 123151745400896) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 9002983993249698086980) (lf 16040943819) (lf 16040943819)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 94568939257900) (lf 13221568645) (lf 13221568645)) (node (lf 97318524526761) (lf 9298113863140357341214) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441649815) (lf 114361558433800) (lf 119311441649815) (lf 119311441649815)) (lf 7852564533)) (node (node (lf 918828892453707908) (lf 116561319460928) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362592303) (lf 8265096202707324796972) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 1098975076034707476) (lf 14832804045) (lf 14832804045)) (lf 3408145)) (node (node (lf 5972877321) (lf 1080987068958376032) (lf 5972877321) (lf 5972877321)) (node (lf 12101532535098123534344) (lf 1135006070466002996) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638241477) (lf 107764488994884) (lf 15638241477) (lf 15638241477)) (lf 3342663)) (node (node (lf 8486322021408760414342) (lf 963856087936253980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920488879339945998) (lf 1080973869248528456) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 132507057823949) (lf 89620667195420))) (node (node (node (lf 9597689991) (lf 810743601377476654) (lf 9597689991) (lf 9597689991)) (node (lf 64324987412517) (lf 9298059825442386935848) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288983) (lf 792714907673067532) (lf 6510288983) (lf 6510288983)) (lf 7986667575)) (node (node (lf 18253725704) (lf 963880277192015939) (lf 18253725704) (lf 18253725704)) (node (lf 1614019) (lf 954858784151830574) (lf 1614019) (lf 1614019)) (node (lf 15101321375) (lf 972874286602321942) (lf 15101321375) (lf 15101321375)) (lf 3359007)) (node (node (lf 1286285) (lf 7822176177757792567324) (lf 1286285) (lf 1286285)) (node (lf 119310502109321) (lf 1135007169977516086) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 134154378674292) (lf 16040927463) (lf 16040927463)) (lf 3424599)) (node (node (lf 128104447385737) (lf 774706001621647390) (lf 128104447385737) (lf 128104447385737)) (node (lf 16309199059) (lf 8265105227498765598796) (lf 16309199059) (lf 16309199059)) (lf 62129856700463) (lf 918820090991370268))) (node (node (node (lf 4899282953) (lf 918833290969448500) (lf 4899282953) (lf 4899282953)) (node (lf 11437512784544503578662) (lf 7379517379178834346028) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123159866687688) (lf 9002983962463372509196) (lf 123159866687688) (lf 123159866687688)) (lf 206715971502168)) (node (node (lf 117108525670547) (lf 1008918479804039244) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377247941) (lf 7896161322331974303790) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101272273) (lf 972874287541846052) (lf 15101272273) (lf 15101272273)) (lf 3457325)) (node (node (lf 303139) (lf 8264925057125391384604) (lf 303139) (lf 303139)) (node (lf 1053954476615417994) (lf 9298239977124063477814) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047028777) (lf 134154378739828) (lf 7047028777) (lf 7047028777)) (lf 3178857)) (node (node (lf 1417261) (lf 7379508364282998194206) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 8855401042256591503444) (lf 119311307530437) (lf 119311307530437)) (lf 62129856946281) (lf 774708756708950046))))) (node (node (node (node (node (lf 1204357) (lf 86865915412510) (lf 1204357) (lf 1204357)) (node (lf 1351139264859242508) (lf 9297969747952281223198) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 134704738771141) (lf 9298239994716249522262) (lf 134704738771141) (lf 134704738771141)) (lf 132507192107241)) (node (node (lf 900812293645844612) (lf 954862082686738484) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135802102669479) (lf 900814488306450476) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 792724803412082702) (lf 761883) (lf 761883)) (lf 1711436586065756252)) (node (node (lf 810733704834072708) (lf 1135019264605519939) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8412670170696942895236) (lf 9298167915131978907694) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876645) (lf 114361558663204) (lf 876645) (lf 876645)) (lf 3522863)) (node (node (lf 1368227) (lf 7822230220953321111580) (lf 1368227) (lf 1368227)) (node (lf 12249124496039062568972) (lf 1008916274136809536) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789388457) (lf 1099005864776204392) (lf 132506789388457) (lf 132506789388457)) (lf 3309935))) (node (node (node (lf 2483101701) (lf 774711505823563816) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 7822338308443889827870) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151174) (lf 828752500516749320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986913395)) (node (node (lf 42334217805837) (lf 1135007169977540662) (lf 42334217805837) (lf 42334217805837)) (node (lf 516123) (lf 7822338316140471222316) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 1107999867072856078) (lf 8389402717) (lf 8389402717)) (lf 3293443)) (node (node (lf 100615985488007) (lf 1080980469741125716) (lf 100615985488007) (lf 100615985488007)) (node (lf 48933166964805) (lf 8855337974269622157364) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 1098975077242667046) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506497)) (node (node (lf 56628540203047) (lf 7822320292945868685340) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132676) (lf 1080980466318344256) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478765) (lf 1044953874765250648) (lf 68726792478765) (lf 68726792478765)) (lf 3539321))) (node (node (node (lf 13221666949) (lf 918841537910636588) (lf 13221666949) (lf 13221666949)) (node (lf 1080961229026328744) (lf 7527046293573482151976) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804116066455) (lf 936856483759947784) (lf 135804116066455) (lf 135804116066455)) (lf 139104664461493)) (node (node (lf 43433863667727) (lf 123158389325888) (lf 43433863667727) (lf 43433863667727)) (node (lf 21475369022) (lf 9298122878036193493036) (lf 21475369022) (lf 21475369022)) (node (lf 16980353181) (lf 936857584076898324) (lf 16980353181) (lf 16980353181)) (lf 3391763)) (node (node (lf 153937533632520) (lf 1135039058432458864) (lf 153937533632520) (lf 153937533632520)) (node (lf 110514274869385) (lf 8265105214304626065460) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 129754721550444) (lf 16443547845) (lf 16443547845)) (lf 3490125)) (node (node (lf 57727112241161) (lf 8855392004271011168284) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353741) (lf 8265105225299742343240) (lf 132506252353741) (lf 132506252353741)) (lf 139104127393965) (lf 756694358065217564))) (node (node (node (lf 11208351879) (lf 1008901980485435427) (lf 11208351879) (lf 11208351879)) (node (lf 12416622741) (lf 9298113868637915480104) (lf 12416622741) (lf 12416622741)) (node (lf 6510288981) (lf 114361021595660) (lf 6510288981) (lf 6510288981)) (lf 16577781975)) (node (node (lf 14161207443) (lf 1135017065582231619) (lf 14161207443) (lf 14161207443)) (node (lf 46734412161093) (lf 7896107279136445759534) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 1062963871335940118) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522847)) (node (node (lf 10551960982613777399830) (lf 7379472334386467536924) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668906121) (lf 9298059833138968330294) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 1108004267401068632) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 6789194545579406164104) (lf 7895981169550786134046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8929188018558074372242) (lf 9298239989218691383372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 110620845065368920025317422) (lf 963856087935901724)))) (node (node (node (node (lf 1204359) (lf 107212987547678) (lf 1204359) (lf 1204359)) (node (lf 15906218149) (lf 900806791725056030) (lf 15906218149) (lf 15906218149)) (node (lf 134704470204565) (lf 134152230699035) (lf 134704470204565) (lf 134704470204565)) (lf 132507192074417)) (node (node (lf 1006739467) (lf 1008905283517022260) (lf 1006739467) (lf 1006739467)) (node (lf 135252279746726) (lf 963864884029161516) (lf 135252279746726) (lf 135252279746726)) (node (lf 680011) (lf 114361021612046) (lf 680011) (lf 680011)) (lf 2023663)) (node (node (lf 954862087519248516) (lf 116561319460942) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 56630687948871) (lf 918833285130879028) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990885) (lf 972891879727890468) (lf 1990885) (lf 1990885)) (lf 3522869)) (node (node (lf 88255274414894044026257412) (lf 9297969746852769595420) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130306155323595) (lf 954875276826345536) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080992019110461608) (lf 936857587298123844) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457393))) (node (node (node (lf 4630618117) (lf 92369916117032) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221903) (lf 9298077834343338311710) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215052822) (lf 828753600028393480) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 135256306770130)) (node (node (lf 112710479093893) (lf 112155286855744) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482925) (lf 9298077842039919706156) (lf 1482925) (lf 1482925)) (node (lf 6241820701) (lf 936838892378947604) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 819742003734659206) (lf 1135023662652096579) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 48933166964745) (lf 7896125296833490157620) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258181) (lf 7969885243834116915238) (lf 7047258181) (lf 7047258181)) (lf 3195205)) (node (node (lf 88859811120685952352403462) (lf 9298059818845317169180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 1135024762163740736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 1108004269548552280) (lf 62129722466349) (lf 62129722466349)) (lf 3391869))) (node (node (node (lf 2617319431) (lf 954857684640227372) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 8264952085320225423400) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 7969885227341442498568) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1135041812513980596)) (node (node (lf 86871016292486) (lf 138546787147840) (lf 86871016292486) (lf 86871016292486)) (node (lf 21475369022) (lf 810743594733699118) (lf 21475369022) (lf 21475369022)) (node (lf 6510338127) (lf 9002983966861419020308) (lf 6510338127) (lf 6510338127)) (lf 3490073)) (node (node (lf 1286173) (lf 7822131141761518780444) (lf 1286173) (lf 1286173)) (node (lf 128107668906183) (lf 9298239976024551850036) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 114362364067908) (lf 7986815079) (lf 7986815079)) (lf 3457359)) (node (node (lf 101716705222823) (lf 9298122869240100470812) (lf 101716705222823) (lf 101716705222823)) (node (lf 131956429430988) (lf 9298239987019668127816) (lf 131956429430988) (lf 131956429430988)) (lf 9298226494919463764140) (lf 819744752848519196))) (node (node (node (lf 13356032135) (lf 1135002771931029550) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 7379481350381815316524) (lf 134702322458773) (lf 134702322458773)) (node (lf 729161) (lf 1107982274752593932) (lf 729161) (lf 729161)) (lf 7986913385)) (node (node (lf 3556941843) (lf 954875284275494988) (lf 3556941843) (lf 3556941843)) (node (lf 97926681115941660810297348) (lf 7896125293534955274286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818520) (lf 828753601907441700) (lf 193520556818520) (lf 193520556818520)) (lf 3162407)) (node (node (lf 122056462221454) (lf 7895981168451274506268) (lf 122056462221454) (lf 122056462221454)) (node (lf 8560262138234951729288) (lf 1008906378532208694) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 114362498351174) (lf 15503777959) (lf 15503777959)) (lf 3473761)) (node (node (lf 8560118009301034123400) (lf 783713200876404766) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 64327403610133) (lf 1135023662652096590) (lf 64327403610133) (lf 64327403610133)) (lf 16175194343) (lf 1008892084880957468)))) (node (node (node (node (lf 1335435) (lf 1008893184392585246) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 963857187447767070) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 936826796945555464) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507057856689)) (node (node (lf 111060205011083) (lf 1135006073083625524) (lf 111060205011083) (lf 111060205011083)) (node (lf 101717107974313) (lf 7527172396562072010796) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810635) (lf 1098979473678565390) (lf 1810635) (lf 1810635)) (lf 2072801)) (node (node (lf 3691241495) (lf 123158389325902) (lf 3691241495) (lf 3691241495)) (node (lf 127008023060679) (lf 1008905279020466228) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 1098992669294493732) (lf 1990887) (lf 1990887)) (lf 3522871)) (node (node (lf 6641602578041397330052) (lf 900805692213428252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301381) (lf 1135019264605519936) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 1044949475913433156) (lf 7449976939) (lf 7449976939)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 783720904101576748) (lf 9463472261) (lf 9463472261)) (node (lf 130853696299150) (lf 1080950779504345118) (lf 130853696299150) (lf 130853696299150)) (node (lf 135804653084887) (lf 114361021562888) (lf 135804653084887) (lf 135804653084887)) (lf 8389566565)) (node (node (lf 918820095354028164) (lf 13086867520) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2072733) (lf 1080958476085739564) (lf 2072733) (lf 2072733)) (node (lf 15101305045) (lf 114361021661204) (lf 15101305045) (lf 15101305045)) (lf 3178765)) (node (node (lf 963870386419851398) (lf 1135024762163740739) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 57729259970569) (lf 954862082686828596) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 1062963872409681958) (lf 6778560549) (lf 6778560549)) (lf 3162439)) (node (node (lf 6715398561535624495238) (lf 8855355975473992138780) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12322920488879339946054) (lf 954873077803106376) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507057873101) (lf 9003074076237361938520) (lf 132507057873101) (lf 132507057873101)) (lf 3506557))) (node (node (node (lf 2617434119) (lf 1008900885470511148) (lf 2617434119) (lf 2617434119)) (node (lf 7717969971) (lf 963862685005905960) (lf 7717969971) (lf 7717969971)) (node (lf 5973401685) (lf 1062963870396416008) (lf 5973401685) (lf 5973401685)) (lf 2023543)) (node (node (lf 1006739465) (lf 109964249645128) (lf 1006739465) (lf 1006739465)) (node (lf 581699) (lf 900815587818078254) (lf 581699) (lf 581699)) (node (lf 6375989279) (lf 936838892513165334) (lf 6375989279) (lf 6375989279)) (lf 3473693)) (node (node (lf 1279072873654468620) (lf 756690503600504860) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 128107132035269) (lf 963870381587300406) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798663) (lf 127557308907624) (lf 7986798663) (lf 7986798663)) (lf 3424597)) (node (node (lf 128105521160359) (lf 756691604051656734) (lf 128105521160359) (lf 128105521160359)) (node (lf 5839151123) (lf 8265096220299510841420) (lf 5839151123) (lf 5839151123)) (lf 62129856929839) (lf 900809546141335580))) (node (node (node (lf 73733) (lf 107214463828020) (lf 73733) (lf 73733)) (node (lf 34638307581975) (lf 7527082324569524437036) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 972891878117277708) (lf 123709622493385) (lf 123709622493385)) (lf 206716105818216)) (node (node (lf 3556941829) (lf 1008918473160097827) (lf 3556941829) (lf 3556941829)) (node (lf 112713432342661) (lf 963865983540903982) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305049) (lf 882802294994272292) (lf 15101305049) (lf 15101305049)) (lf 3326247)) (node (node (lf 1835166) (lf 7379481341585722294300) (lf 1835166) (lf 1835166)) (node (lf 5302231115) (lf 8855401025763917086774) (lf 5302231115) (lf 5302231115)) (node (lf 7584161893) (lf 127557308973160) (lf 7584161893) (lf 7584161893)) (lf 3162467)) (node (node (lf 7181017131) (lf 8264925058224903012382) (lf 7181017131) (lf 7181017131)) (node (lf 102762974726248130400632852) (lf 1135030259721961550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16040911023) (lf 1134996726765027356)))) (node (node (node (node (lf 7158066364012550996100) (lf 1134993975837745182) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 7896107270340352737310) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254343) (lf 9002677715489687502856) (lf 65426915254343) (lf 65426915254343)) (lf 16175145137)) (node (node (lf 1946263557) (lf 100060793167926) (lf 1946263557) (lf 1946263557)) (node (lf 12416630952) (lf 8265042159511796252716) (lf 12416630952) (lf 12416630952)) (node (lf 122060556353738) (lf 1044949472289554446) (lf 122060556353738) (lf 122060556353738)) (lf 3162371)) (node (node (lf 47832446984211) (lf 138551552344142) (lf 47832446984211) (lf 47832446984211)) (node (lf 1035937878814244998) (lf 900818886755680308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925315) (lf 101166882275366) (lf 1925315) (lf 1925315)) (lf 3375425)) (node (node (lf 8412526040113556504708) (lf 1080949679992602652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306960629957) (lf 131948912164928) (lf 130306960629957) (lf 130306960629957)) (node (lf 130857723322570) (lf 972891882009591878) (lf 130857723322570) (lf 130857723322570)) (lf 3424633))) (node (node (node (lf 10000375941) (lf 107213926957100) (lf 10000375941) (lf 10000375941)) (node (lf 132503030849709) (lf 8855401012569777553438) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415255) (lf 972878683709308936) (lf 135804250415255) (lf 135804250415255)) (lf 7852433461)) (node (node (lf 1171471) (lf 117658683621440) (lf 1171471) (lf 1171471)) (node (lf 4362592287) (lf 8855392013067104190508) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 114361558532116) (lf 16980353237) (lf 16980353237)) (lf 3440913)) (node (node (lf 5972860937) (lf 1135030259721961507) (lf 5972860937) (lf 5972860937)) (node (lf 12101532535098123517960) (lf 7896161325630509187124) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638241445) (lf 108864000622662) (lf 15638241445) (lf 15638241445)) (lf 3424585)) (node (node (lf 8486322024707295297670) (lf 1080949679992717340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339913230) (lf 1135017065582280776) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 132507057823917) (lf 112163272884259))) (node (node (node (lf 10134560903) (lf 95668450885678) (lf 10134560903) (lf 10134560903)) (node (lf 1387137825643986964) (lf 8265060171711282511912) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973401673) (lf 7969660049559096819724) (lf 5973401673) (lf 5973401673)) (lf 13798700558169410289718)) (node (node (lf 18253709320) (lf 963880284506996808) (lf 18253709320) (lf 18253709320)) (node (lf 1630403) (lf 963865983540789294) (lf 1630403) (lf 1630403)) (node (lf 1827031) (lf 114361558548502) (lf 1827031) (lf 1827031)) (lf 3408159)) (node (node (lf 14832345229) (lf 7895963154052764991516) (lf 14832345229) (lf 14832345229)) (node (lf 128106595131529) (lf 900819986267308086) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 135253890302070) (lf 16577798375) (lf 16577798375)) (lf 3539287)) (node (node (lf 101716705222793) (lf 7379472335485979164702) (lf 101716705222793) (lf 101716705222793)) (node (lf 14295916691) (lf 8855401037858544992332) (lf 14295916691) (lf 14295916691)) (lf 61030076637231) (lf 89620667285532))) (node (node (node (lf 110512261111943) (lf 918833285130903604) (lf 110512261111943) (lf 110512261111943)) (node (lf 11437512784544503578646) (lf 7527091331768779194412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123159866671304) (lf 936830095883141134) (lf 123159866671304) (lf 123159866671304)) (lf 1024123)) (node (node (lf 117110136283283) (lf 1080976071694614604) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111747289221) (lf 8265096203806836424750) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101272273) (lf 1044931881579905060) (lf 15101272273) (lf 15101272273)) (lf 3506477)) (node (node (lf 319523) (lf 9297942725255005323292) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 918844280247222336) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 135253890367606) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211625)) (node (node (lf 59926403964965) (lf 7822230222052832739358) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307530389) (lf 9298122900026426048596) (lf 119311307530389) (lf 119311307530389)) (lf 1657386792662171752) (lf 783715955963707422))))))
set_option maxRecDepth 524288 in
private def p24556 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x343c7698d191cda1ea4396850105de0fa423f4ed3887e3aa6280847c8e6f19cc68c828905363ae4377c13f195d10e66868551011e344c6858c29066e0b540258cd71da633c40bf84390efa1ea437787371d52047418a4ed399ae019c768cc8501ae318c09e81391a1e32bc280815902f13a567058738811f342c0478033005e32bc74a8c629d9f000c007840b04d6043274ac06119e205fc0318d0d065201746428d2d05aa012c001800f001a056405b810906fe0fa417487330e5a1d9c3d486f50e6e0c4c06281ab035e0704139829f1a0d023e68580631a1a0ca402e8c8500c233c402f8cd71a5a344c0258e950382023c7678c62823f1d9c37a408f82fe0b54047838105da1ccc39687670f521bd434f873700020c4c18a811f018a06ba767c57100c6022c1b48ecd8a0205740bc4e9582fe0ca474a843986520b542bf85fd1a2a3b2c37b871d0e7a3ad421c4ecb9d7610e63478d18886710e4219849e9d930a2468c4ec78b963b1628e864c88a30b5429a83eb05dd113e227849908a138660378e189d870f6c2264ec18c52151c2934ebf87da0bba737c547080e39ba75ec03f02b239ea75dc2791d5d3ae633a8d0704d6345a75bc0270046318a75ac557084a0c52759c05f010d3ac62b5806306413abe0bf8ea89d5b10f41904eab800604c2754c55300ae06b2753c2df06353a960f28ea386ce022a750c069063d38260378e089d3f10ec18d413786ae14f42c640b9806e020c00680b8826704dc00781328cab061402081968ca3038c08345d18caa143c32845cd8ba214342e64e9d878612e41d84e9b8cfe12c40528e530b66081474cc7b50dfb1e4437e4e978c7618fc5d447018e561c0274ac77d0f5239d637787370356031473a4e9383e6089a748c54b033d100e201849e9d1f024405a4e8d8c52193a745c6290a8e193a744ce811aed3a1e6bb8d7b0bfa35e2742cdab1d07369c2fe8da89a5b15442a98d2c831705f4016820103153a066ba86751af9356e04880b89aaf35646ad85fd1aad39fe0c381bf8ada06fa73ecd5d1aae19d46aa47158f421c5273dc091016d39e61ee862e9cef02440674d4d9a9a351273ac55b06270b5c1894d8d9b1a19d46c24d818ce23602739c1870ad2149a738c0d50ef938fe0078e3e87e70fcc3d987578f421d5a6e7c67f1b9d39be16e835d007a0c1a736c2d702fe1bbc39b81ad0cba0c52735c55d0b1d39a60be86eb031d1aae355876b09d51e7e33c86ad8d5a1e7a733c4a70d05399616a82ec9cc71ea439b46a98d521cd2730c17d0315397e02f80848d0b19fc3424e5d8c56127a05dc0bb000a02f2727ce4f09d5396e25e82f3075139660a582c3022e059a72bc14b058a031c0b44e55857a0b32729c5b30d1139462768e4f859a0e2e3b887730e4d0e1e1c384850715043e26a814b02320594215875d0dc1042e0858007021d022e045800301111a9602383028d47000435286a29c9b16741be432380da0c8a366c7a10d990c8e16f84470ad60c8a6a6cd430ce63532725c53d060139260c3828503ae06f2206c187039e0a140de44018802103424f4e47830e158c0e981ba9c8b14ec2c74e4382d639060988e3f802a033a71dc4bd075903360b58e3b019938f66ba8d770ce635fa71dc015026138e607181349c6f0f6c24f4e358efa1e0e3d487829c67152c02483049c6305ac0978015019938be314866c9c5b158470f4e2382d6388a376c6a90dd938ae70282ee9c530254067431d85be0c7270fc2df063d386616f8e1e8dbb386436e4e278772389635786e28d0719fc3414e23819e00540974e21837e15a42b686929c3f15bc18f4e1d830e06fa70dc14f02f11d2e3a58e198f761da270bc10101fa007a70ac51d0c9d384e25e84129c230b7c1914e0f85be15bc1914e0d830e15bc0df4c0989720f0c1d447978ba6180235cc7970d712f9e5c9869917292b2656486970d322f9a564cbe30d2a2f922e3c7bb0e9517062e08c090b862b2a2e0c5c10b8e2b22387c4b907511ace359870e9c171eac3974e098ade06f23adc7bb0eb51d3e369876a8d5f1abc3a746fb8f621bea703cdcb0ed51d76356875c8dd71ccc3b386ea8e171c2c3d086d49c0b1cbc3d5877e9c0701e46124e018b32172a6ffc70b0f421eca2cac55f0b19164e2c9850b0b2937f636c87b69bf7041417f841a8f1f1abc3c74df986f6127a6fbc57b0c05375633f8dd49beb00140674df38cfe12d46f8c63b0d0d37be15d8dd69bdb1abc36080da9bd71c84369c7b10da537a63c682c88d871c9c06d86b18d621b0a6f3c7210e131ec43844de585c20b8c24f4de388ae0f541fb4dcd9b9a18126f0c0eb0c6210526efc5ad0409377625a85ad0d11376e06184d71b8d37060a484b502a91ebe33f863b05921a143c6cdcb0e411ad633f85ad0c021e2c3c686b50d561d2c3d78689090237026ecc6b50eb610aa6ebc24f04fd375625a86869ba71ba406ac7a90ddd034e069800d01a91dde16487298d661ca2383c6b30e0d1a8635087770a111c0e3dd87029ba30f6c20a4dcf8c021a246e6c78d1b971ec43d74dc980ba033a6e3c14b057e0b340b48dc58e3e370e3dd86dc8dcb1dcc3724dc1890a0ef26dfc2bd1b7b052416680a10e4e055c36cc6b10db11af636987b10d7936ee26784ec9b73177430144f186f20e9a277c4f1090213ba167c2bb059d) (q (ReplayFast.packedGroup 6 0x61c14581be9dc3008409e8cd7088e3b82771c159020d3b863398d189dab013c76a818719e13b56027804d19e2335c1428e089da3102c21c46ab8d561d52329c66f1a3118a631485470ca53b3e61480210ae204e46578ea906da102421c4ecb8b36127a764c2f308f5383e0378e0e9c8f0084205866f1a2d38ae01083e90812391c685857f05aa00a47154445888a3c0275ac6f70a121c743bd455780da155a1ffc3ff093d3ab625e84149ceb0584688c14f02e5082e306858c8043341c67d8d1100420c941054a51995e04e466b4787864a021238cc1e31dd5185e0b58130848f00f404240718f761c6415640219a2200840388d0700c630a40368cd71dc60d3c1058cfa83af158477040718042012c6888d0d05ae341c038805f00c2017466b8cf1190a156c67d8ea51a1e108418a873b0ece1bd40bf81e5053e09cc0d78217043e294412540719a2200846148d0700e233ec0f081d71a1e04fc65782a11dde09ac7748d1883af34446148e750042341c0eb8cf11a1a01c467d81e100ca321402582a1053e09cc133855b02fe0b5c6578247035e1bc437b87ab0e3a1cbc39e82eb1a2a1574307858f0a5214f4685861705dd091e10b821f1a2a183c157824680e3075c68380711dfe33ec150878701961e6e15881728c2f14f429d8efd1a15075e614806b19ae3b8c0358cd71a0e075c686804b027232bc767829f1a2e09cc1438d190c4e1e6a20dc1c101150bae2aa83b5062502f628e85f88043344405e8c29063e0082044c0390109008605e8c291a22343416b8d0703ca3a9404480831a1e0d7c0038021007200dc6858caf18c60fb475a8e491d5a33c402d855b062a33ec39c87ab0e5e106c17582ef1a2e0dfc1c085291a26185c2c785150d16172275ac0bd1852344468381e5010600e46578ea51a1e04ec66b431f85be15841a9831e88a3061c704441b804200f42288d0a882f105c24a841a9d5b107420f8ec902691e2616e83068bd300e404145e78a1a17e2283c55f0b1d141624e849b08910d7601b8082836b00dc04240bd9a2206d46838561017a14a467d81e11ded06d66868d0719f6078403c8051017a1414283829f054209cc2f38c6301ae06d46428cf11da61bdc38e873d0bd2335c0b5835c8bd304e41338cae8bcf078414f827300a23b94657813919ae3bbc1428d1919e208242f48ed3048a093464286f7042e17ec307871d1a2a1e241da85e69c8f10242058ef51a15390621f8289026529463078d148f0f187c12540bd80f202f2105c1e11dd502f610580bd1a1a3b9c67d87870aae343c09f8d07195e078477247879a3233c466b8279027a343c683834f03c20a54528473782b205ca2abc56105be155a27bc4f7080a11fa105c0bd1a1a1584768820a8aaf0d3c756435b82d6033a0dac0d719f606d4642420b99ae02f4686856105be04f47658d0e836b08ac72340bd836a0d6c0108029004a3adc6858caf19f60e8c0ac820b01790d6e7738d1900a20d6c0da85390ac6074c67d41b580ee344c7738d1900a206d41adccf1023e335c0bf855706b6318c06b8c8502d60d7439d87670dea3b4c0d58273042e38c21aec2d7062a1074720411f85ae09e475a8ed3023e1cea1adcee71a3233ec2ab80510bd2321439b87a90e5a0d6c687835d0e76341c3b381e10dea0a7c1398ed286b734642ab805105ae341c0f0829f04e63b4c37b871d0e7a0c5420e850106b517a60bf85571e0a1cec3b386f51da606ac1398279042e38c466b41b59dce34642ab805119f6391c0da82171daa3bec68a873b0b2e1d9c3c385e89e0b0b5c75a8cd702d639da781c3a10726127a770c53d1dc13c06220849e9dcf3bfc6838ee7053d3bfe67d81e11a0d3bf61f88d169df706d476a8d150aaa0c4a77cc159007e02da77bceed0b1e342c30b85311a253bd629a8d169de701441ae41d383a6185c2c7479b8aae0b5c75a84250e76197c3b3879a9de3061c0de4eef85120a7a776c561068a14f42c84eeb8c3e164a329c40f04d6194a774c6711a2d3b9e1448cd7027232bc772c26705413b8e09e8d0e9dc30d142c64edf85aa00a41774edd8b3217e276dc6070aba17e2762cec50b913b6601484509daf05fc2ac827903593b2e1a7831e86b711ec23e83e906b63b2a76ac1b5045634541da8c849da705fc2ad81ac9c93158c7244ed19c92341a766c43907d21024765c2ef1a1539d60108029004a32bc685840905ba14f41ad83069a5b05ac64244038e76047c0d5435d85ae155c20f8314836b08b4723408f811e012c0da8c2900c6017c030805d1a1a335c6788d2d190a0d741928e7486bb100c0e08d0701160d7468782a11d7204ec65744038806343c1ae8e758116341c0ef8cfa8e6f05fc73a440382fe0b5c21083150e761d9c37a81ab043e1cda0dac08f036a01b40348cd7190a035c63184031cdb04e465747379d963452201c003001e00340ac80b707260e840bc81730212137420141b5811e1cdc0da8caf0272335c0328c8501ae3b3463141b582b606d239bc0730ae2000c0098d0f06e219d468b8547060e103c37741b58006003c2048108811f023c61481b500da01a47688cd68873140423d41b5811e341c61484390382071c67d8cf100ce321406b829f18c606d41048244887334342a88571011e0db46838d0b18520cdc01482d5009610e40358cf10e6e) (ReplayFast.packedGroup 6 0x5ac0328e769ca707042c94e4d8ade06ea725c6530109392627f847c9c0b3994702857e841715741054e47833a0abc0cd4e438a96067270ec36301151e462a5819a863f018c18f41978076065a1d8c50307a10eae1d58497076108c611885691c391016118879087cb0f9407443ff880a0ffa207c4eb0d3e1daa184c40f0611390627281769c67157429c86070b1d38c629c858e9c5f29441504e2b80c6020a711c5671c21388625b84129c1b05640854e0989720e9a6fdc0ff01d137c667e84231a09377601e853d06091e8601e806301090fb61f687a09b033a5418a47bb882612741d447b180c60c723d5c4e302dd025e1bd80968deb1a9c37a47a18f4214bc019877f1c1608b23d4cdc302cd1e86297857e8643159c19047998c1a164a3c8c56903751e162b78320837b00fc0de477b80ca38c2066c06501991de60328e228ee7061c710439b85ba0e6a397c05d0e5d074e29c81d28ee30b7476047678cde36023b2c67f1ca5063e25e8dfa82ab05240aa41638296058a0b4c14b02d105f60be818e831b05f40c641578292055a0a8c14902a1054e0a4815285d30b5417442f185aa0bc20b3c14b02cd05960a58164835f05fc0d7431585ae0c520d5c17f035506a60bf81a88ec719fc6ee472b8cfe37c2343c67f0d0d1a2633f868885df0ccc17747178e561c5a373c72b0dcd1b6e39586da8d8b1cac36247618ee61dc23a3c7730e8d1b3e3b986ce8d4f1d9c35347458f221d123a0c7910e811be63c886f88d831e44360473f8f421cfa34fc7b10d3d0ab63d882ac81c31ec407047438f621d0a363c7bb0d8d1c463dd87108ea71e143cc43d98f560f62000c7a9000114263bd85088e371de428444918eca1242363c76109211a7e3b1849087b31d4c1ec42ad8e360ab2070c6c701c1000634f80008d4f1a9c0004df58d1615047634d2d8a3a172a68cc5671d4d345e02f835c9a2b016c7694d1385be3ac2687c32f1de5343616f8ea09a170614748418b8a66062a683c2e11c9933ee26b8e568d4b0b743524cf185ba392a206c06b081906ee0c381ba86fb0b841be419f830a067a0cec185033906660c28198833706140cd41b7830e06da181c2dd06050c2616e830886430b7c19043e785c60f9a0cbc185032d0c1616e830486030b741804cd780d63922657c06f1c19321616e8e3287370e6c1824c6387b61122614c03d068e021a39dc0631c3d0bbe01982ee837b056408380150169023e2b38e1e804b0d4416f843b1d6100866838021011e33ec39d8d190cde345c01281df03791cee01281df1ddd101e2cc85c8811f335c0478caf1a0e04ec6878cfb004a077c20382a08e3b05840bb408f99f61c740478d0e8e3b00940108eb90e76341a047ccfb004a341c0ef871d0072008404182a114a2186c04741d180c20742529c05f01052946157824c8eab00f4041471d804a0084296852f1a2e39bc68546f78e3a1bda39dc1df05411cce1bd83ac83a30744041472f83be020a377c05d01091aa60418653800a0342312ce710afd102e09a800701050c6e02f8e42860f37d40414025985201e46148021004a0cdc68582dd0672343c1988d0d064a102c2048047060e142c2a38d17063610ec329440b9852008401283391a1e0cc46868325081610e621e8ea88817294461442ed8ad63a7a08fc7b10ea90096176811f004a343c7708c2885df0b542978ebe85db341c08f841d004a343c61480211a1a0b5c2a88051062a1ce43d5872f0cea345c09f8caf004219cc68c86291a1614bc014846905dd0bae6f582c6823f341c0128d0f1852008433986751a32345c08f8cf10aa6013c09e8cd7051238bc347856b1a2a34341758c8500ca38e4377411f8ada0a1c7174025804230a4012811f0876346421e8cd71a0e33ec3378d17087233c475d86f10f561cbc09c8caf0a02102c135847f0ba2042c1a1868b02b2342c6898c631d6e0b54297838105d910e60e781bd84d20a82012c11f19f630a46838025009e3b540e78cf0804b047c0de8cd700da341c67d8c29004210e468c854f0cde345c6968cf102fe3b446578625004a159c68a85011c8611f423d8c8506860fa410f8d0b03560b5429786f70d520bba312c1bd19ae047c0368e10887306f466b8d0705120a6c203c50108070ac40bc422d85aa0bba0dec1bd1a3230a4010866f1a2e04e47688cae837b06f46788c29023e04e4657856b0042154c75483431a160b542978029045a38ac21c422d8042154c0bf8ecd0e661d9c3bc86f503563abc139866d0d1e189468a85d70a1106f66148d07023e33ec0c381cf1c1204e41438caf1a32056c72381b984ce042a0d6c17f0359047e6148d0d00a2341c010855105ae100c20e83150e761d9c37a8cfb023e10fc68c866f1a2e34b4678817f035a09cc134829a823f30a468680511a0e008467d8cd703723464337811f1a2e33c40e782a104d639b20dcccd7185234340288d070042154416b8403083a0c5439d87670dea10dc0dc8cf102fe06b41398139195e099c14d41b999ae343467d8187039e0a1c2b681bd0372019c1168c8502de34541da8a53022e275a201c4031a3200842b8866f1a2e140423e847b080e0db2696c1cf050a0a7a201cd0d1d9e1a3c6838e41051230a402880210aa233ec68a829f039e33c469682eb82fe0bac10f84029d9f3b3c66b41bf80d6))) (q (ReplayFast.packedGroup 6 0x1a4a80dc11102cd406638f82d0a02f06441218214a02b17dc3494f6d9f7e030c6f64f25858e3db4792501385d60e423b9c5f7046a15b47de42318ee608c47de45d783f6175c11350119b863efa807c5d3201b195c7de500b9b86402615f8fbea00f0c642275005892a12741d75003870235b278bc6891bfa3de2249c4931e2d09d60a58dc30e0609d40384fd99fb203726f6cded0dc540061988d769fff0c341dc4ffd858a05a27fdcdcb0d113fde25a8ff702a93f6e0658fda9e2718e42348f129d9b1d947668fae9ff3345c0b74ff79bfa37527fac6fd0dad3fce05f87aa9fe30bcc79b4c6b8b6602946354fef826a05ba7f6c0d10f553fae08882809fd3135c72c4dc59b8a058a790c0a30e8a3c827f3c2bf1ee23dea7f2c2f307553ebe25885b31f5d3f8e15e82bf13ed1dce0df877300ce1eaa2f3c50b0bcd08c6118877300d605ba7f0c11d02853f6e064801e87330dc41cc836e927b215c42c8526927724ec49e85268e8f12f41798f9908211b9667d82c50dc91bfe0f984b10b6602947c886ff0e8e3f6a13ac22104ea058a7efc0bf01b13dae25a8f6b1f2d3f7631c84690cf13f6e1c4837717393ede3348fb69fb31ac43934fcf846a3f3c11b4ec986da3b241b84fd780860dca7eac0791f653f2e15e8fca9fa70aec7e8cde91dd53e8615f8fa09f9f019c7784fcd9bd60b427e5c2bb15a93dce287850b0cd936c652987aa9a7334e47b98db09f93005409a462d8c5a149a7e3c05d0f553f1627181769f870dcc1b480631c2106de03081b69f830c2c1b443a785e60e9a7dfc0c309ae05a27dec4e30d253eee2fb85269f733e743444fb78cc6149a7dac46302893ece06280dc9f63174c3014faf814a3c827c8c5b31f213eb61208f2c9f570aec6f44fa99baa03ac31884169f4f17cc2c582410c453e9636983909f4717d47364fa1818605a27cfc7651d361ee415287769b9b16ac6e68f2e9f3b1ee47cdc72905a13e6624e83a69e5f16ac7974f97896a3cf27cac2f3082d3e4e3b184b51bfa3cf27c8c0a504093e3e11387030e3d3d860528f4a8bdb17b42f885269e8b133c7a24f2789463c9a1ecc4d51ec1053616d83d881c305340704e71806a39c2750c05b1d413c662568f189db30cd476c42ed85be0bb26c6cd8d0cde19cc6c143098a8e0c223c8c0490f2137761af8ddc8f0b01bc3c24d0b8092342a7afc4b31ebd1d3e254846d09d61d3c7a94f8d836601740f54f8b895a3e2607a81549f0f06c41464f85874e0eac24e8099083203ac0a84f83895e3cf21c8c4b307213e066aa813d19b53dfe26684a909d53df606b813f02a13aa60b48ea901b93dee26a811902cd3de625a8156873f019c73f43918146055a141c391073e127a140c28305460a022f2c5970bc93b7626b8e2702c90c2602383089c73017c71c4c15982a324c0e38c869d8b320c64381c318291896237846d08c62f1a305c60b1db9158e2a08ec48a8b000c70f43ed8c4a06aa0cdc33307d90106020819a842319ac14a419b8a8a08440cd41d38ac6074a2b2c5650bf1374e6e98e609eef00dc05b4f75845e034a7b9c1c500413dc66e282ca9c9b01bc7264f6f896a1a227b6c6fd0e493dae36d87b90d113b762b38edc9db7166476d4e158ac6163a137ce150b950116022826e9ed318242e54827808e19423e3c82701421f1a7b3c6ed0a113d961c083371cc93d8e15f82ca9ec304640b24f5f814e055a7aec5b70b7a149a7adc5430a8210427acc2cb1eaf1c543914f558b3a127a7a9c4a91ddd3d460918129003d3d3e227845307b611fa79bc3db08e6104a137c26f1e6d3d3616e82e1074d191e2528f208c87190c32385269e9701e406f4f4986e60dac2b08e109e8f133c2548f3d0e9e13b27a2c0c302d21b742774f4389de036c7a0c6c50ee93cfe18b83688937127424d844c9e73090479c4f3d8142055a79dcd9718aa0cac6d04f39836208e279bc549033d3cd611b81cf04753b1e6a58ec719e93cce253872a9e6307cc74d4f1d9e3a1eca383c2270e0e0ef2797c4b10d111b963728226833315140cc46e58dca1c12796c1b104693cae12782609e53128c23384e69e4f119c1fb4f2583e608123b2c4b10ec93c8e15182629e430ddc1c44f1f89b61a4a78ec75707ed16fe353871a8b73198c33485bf0b72149a78dc7b91dcd3c663208686852710141494f1789360eb278acde90d0d3c4e2568ed38cf23b4c3434f1185921e343444f0f893a0eb2786cecd070537fe6ff86869e17151c1824d2583863492784c6db0eb13c1e39487a69e0b15140ce4f018af6181277fc3db08953bf61bb83bc9df718e431d8b209def372c7334ef588b613ba779c56b1d4d3bbe07981549bff37fc1314eeb895a3ba631c86869dcf18e46ea4ee58b662742770c11d04fd3b5612780709da33b441c247078e0e1d42769c6ad0f653b463a286d69d9f15ac39d4ecd8e8e1eda763c54903313b063d986ad0cf93afe1be849e9d771ed43a283889d731b4c3654eb78a82193c28e85c89d63044432b82909d5f06c41194ea98d821b8a750c55b035508c603382308c2f019430b4e9f856a05e274ac069011d10160338404817b145c05e4e478a9601247234e9180d60a147784d078126341a21ac5fb079d10c621a8431093d1a9620486a48737010c1cd4e2d80da38b2738c5371cc939b61bc859e9caf) (q (ReplayFast.packedGroup 6 0x16fe15f84d11ca1031e06385be8dbb030c36e4de38a6e378a892c3790759448e2aa86a082fb00d40be51218da6370288fc4b7082144760c48cf4892f127424b841097b32afc2d98bd8a11b136477f4e69897a10426f1ce6905e11aae007908c8947128c26686ab1bc5374625b84711ba1446e25a84e71c0e3752853c76b0da6372c7bc8f6f0132429a765cf5b1d96172288cc5ad1e21445e3b0911588da13ba889d0e70e4d44462b08ea6a21f133422d84ea9e3b3c643208f1ca07712cc81d510d802a0422885c2eb02ad442661b81c31a41441e3698f8aa20b0afc7bd46458c8a18ba7fec0c11ff934d60068003016907260e481c31a69440e68d8d2b989234ac62c5101893a125c20a500389de0e2e1c582d09bf70db416e82f50a4d36961ef8dfa9b3701ec0a24d91866e365268dcd1b1b360cac6d24d3b9a363124695c329189d346e19883371b2133ae08e865d19d530e667e8d23038630e20f3c18503cd342628985210b9d33ce1f08661089933be8018d7883cf061c0f34c419b3e369c1988c529867198c1474c2f9f6e1a4a613cc33184e07140e48c2e984f309c0e38cee9867342469581c3188130ae68d8c2b038a07246194c2b9856071c6794d1b9a3631640e18d3aa1ff151c326503f9a3e40fc61a50199b86406287ec4e502f143ee0518964a1f3129c2528b96a1ef370c72c41a3834634a287acc69040233f236ec4d1057e13b436e8168a1e702947a14cb999ba30e409c8cb8a1cf1d84277479d8f3a1d6c21350c788da19ea65acd43186a04fc65a4fd99fb20b427e4c00d1f91058e162814b02c519561758f5e83331e440cc8655075541763698dcb1ef23dbc04c90c684f7118c08c905d1ef508662598eee82c7370c388807102c6086413d502585864092700c5391c0115262a4864ea193439c8648b4ca1cf18ec87350f185120a6a6f7c2bb1bdd0c1e02e8306a1df00dc73d50b1800a42c2067c0050006033a316cde50c5a127a876c18914b143ae0e28c54938b03cc4e250e989c23b0a873c639168143966e18f7aa1c717a401c800f021907d62d690d8813b07d404e8204a1c316b43d74eb582d611320d4c17f1d6a06a286fcf671cc1437632b8678a04b1b8438a9024a1b712c439550d98c761a12812c24f20491c363868262a1af372c342825d8df60ab412e8202a1ab3f3477750d3859e3d5c140427d849e0aec1678f5704f9176e2ed90d18ae6180a867c09506f93d5600a800f01a11e0637b87808acb3d542b250cd8c7e378a865c50d0c9d432631f8c00a18f168410a4ed585823b527f0c4631fc11c2e3858eeea18b00fc08350c3847a3cb2860c015000e02da85fc641095a03e46ff49c581f227126fed09f1bfa3c6285ec2eb1ddd07a60c2818703d142ee1e089148deb0b5c37a50b98bfa19da85bc0c307b142d631a863d0a1142ce2ee83bca163000c0684ea1817e411a37ac05b0dea3a82857ce551b8e1c842408ffaa0b7416c36a50a3a1464282856c1a104f51c36367870c84df15041374f219e421ed20cec53f033908a60e48d44844b08a41528224a15714ec2c785170c9d42a629f8214a14f16841d54fe5878a3f92852d079093a396a851c6db0f7237ca7acc3d1004137be7ac8deea14312d4777509f895e03ec0aa509d8072041a84dc3911bfa3cba84cc50b0c9d390e0248e42a12f02641d55095800e003c0415031896a40c47bc5093802e002405b509185c60b74208508f98e230f406b8c949f7717d47dd479f85a2195c3cf8722a11b000c084508b87ba127a082c2ff020a384a844c46f067d421e25e83af093a1062842c03d075539c61928e70a10711bc2348bc2a103145c2c7507f8156025a0ffc1ff0d0941f628e85150cd941ee23983db20f30bcc7095073a0e62e7283bc5410b9541d62f982368e2f1c5c3d350739d9a2e4a838c06b04713a662d68ddf1d321a12632cd4719ea0804632506f87b611cc836c4bd05e610426f6c0c31bda3fa2835c5150b95361e0938121003d15a66c68d86846708dc11985691de138de25e8e36a0d30d7401b800d01691b0e36182d0a0cf195c33b5065986e323c06b8c66a0c711a45fd4ff382223fca830cfc701093b8632e8ee0a0bf0f8c24f505d8dc2416e366814291f323e447e801e9feb1d9474c82068dcb01b409a45bf83e61b92103c0a50b66081a0d3cff5040906960d381a50b7d4166032812ea0af01e40a3505580ba020a829c0431d1d4146270816ea09f134c2e3875b077a123c215504d8f1a1a12825c78d1ba9412607a8f1aa08f1384095816e8dcb177437250318db640c2822c6c101bd410e2718de4a05f1574817503d818a036a75cc6bd01bd349675c8146987740f467f8d25187540f681e81c7039233b2820c2c31d513e262578f889fbf3f7c0b7503f838e351281ecc25038a30b281dc0a302a51a0e2568682a073030c06e503799be30f409c8cbea06b0ca4626503380f611bc0a2479581321e5278bc4b51e2d40c63dc8682a05f157c3494fc780be3f1a78dcdc10db63c6a816c5790c0540ae3db86d91f151e5636c8f788d53017435446c581ba180c36287948817017c205502998d230e406b8c909cff07c40f480611cfd409e2d083ac8ee717cc3b98fce852304ac1485025822e09fa811c07b08de051a810c0bf01b9407e06080dc8463138c118501d8cd6) (ReplayFast.packedGroup 6 0x3e8448b42e38f1a3d8a03ec0eb05c601f225fcf070cf90b8e46f80eb0a22148c16e82e304b203e449284c10832193c7e2868c80fb1fc428f80f3112601f416e82e30c9212fc20c468d898e379229acdeb02a9147e07a892489fb075477844c381660eba019c11102723f7a015c02b0faa130c0af8032898700ac3ea84c1098e131445884fb118e22dc26788d1117a13ec46385110a460b7432684670c723ca46ce876b07023bda019c02b0faa131c26088d1117a13ec46385110a461934233863918f900ae27d88c7005600cc46884bf117a119c26188b1029e002c16e8019016e028c2778c730ed61a343698c7d07e240ea16fc4d908910b4e66e8d52810f1364225407d85a62512015c7bf05ba0b7c043846b0056187403e44c9a1ce1eda03ec2dd05be021c03e846b9a360cbc19c83351b25021e01580870c3a11ac26444f989be127a235c2df05ba11ac1cec327065a312a015c02b073913ce01a8de289930b7c16e8d2a810f0b7416f83250a3214440438d3b0b1a3162043c5110a320c9416f8087064e0ccc2c68c50810f0c9416e8c490056021c1e8446b988a11961998c50810f1194043802a88cb0e74043c2e105c6021a1cecc5305be0b746ca832b1b3d0b4e27d801c810f13e4279849e803b00741ce845508d61b6203ec3250a3214442c6402b905a0b7c16e8832803b021c169807d0056007404c8f790db61ee47d4418b866e40d200ec2d3073a0074009800b05ba00640c582e711f20eac2d084fc83170b4c03e839d0a3e146428882df0a46238c0c586db0f723dbc3b28f2f0b420e0449e893b18ea090c1958329042a304c0ee8c7883170b4c1c888e28057070416e84ef0ed61b4c6e5874f1b823de46ea8f6f0056026429a85a1075644ec39a86ed03160084850888103223e5c423408785a60e7419285190a220b7c16e8d8f0992311c1988d970b1a187c6a7407d873a0c94009800b010e0b4c1ce807d08c920ce62383271899119619285190a220b7c16e8c47189a0ca4232407d85a60e74419807d0ed613bc416c335227901f61ce82dd0da6372c4288f791ede02642d083ab00fa20b2419c39d00fa20ca428c39d064a146428882df05ba1d3c6c7833108cb164479d42d388ca0b4a3dfc3250991119623282dd0f7e234c3b586d31b9637047bc8dd51ede03ac04c86310b42421c7cb8851055e3d4c44448d3873a11ac27747bf873a0c941e544c98026002c0424465873a1efc23284c909dd1f0625a8f0d1edd17fe3c785fe873b00cc27d839d1e991efe6fe88de89fb40ac7b7439d89fa0e7423b88d6873b00cc169d0a311bd00ce88a87bf00660e7427e82dd0ed61dbc3698dcb11b61e3c6e08f791baa3dbc0758099225218c429a85a10e5a421c1d583c51252168c494890f0f820b4c31986a10bb243423dfc39d222a1dac3a7c6d31b963de41c08f6e806744541ce84fd05ba1dac3b686d31b96236c3668dc11ef23dbc47780332252234c396845508e623d46e080ed1ef21efc169809b000201d408d81448b93028c76844c9a20e1daa1cec4fb2236132404c839d09fa1a0428882e10a460b7405185c911da396c32690a7121d172627d911b073a026405184b5099e13b43b587751b961ca47b785a105ba0eac16888b0873b0e7427d911b09933de4369876b22290e7604c84fb22360e7405180a109910e7625a86810a3e14442d086191ede17243db839d0ec213b42658de4899313ec27e868109920f1434e44c989f6446c78d84fd029e1a0416e84c9108e44543b588d308e623d4266874f055e220278dc2e105ba0ebc89f80eb1e36370447786d30db61dac3dc84ef1baa11543189090a27f0b74171913f0f6e1d84277845508ce104c477513f85ba0b8c6ea8eeb0c621064477511ba2361b6625a86810a22148c16e88df080637f4395864f124a1edc20b86d901d6370288dc6810a22148c28088df080618ec327814f003a002c16e80f3020e3312853c6391b313ea625a872b11bd3e9636a875707e93d36824892491c7249447e84bd1e99237e201889289f713d427d8de491a71b4c6e58fa91b8113f646988e3222a13f416e876b0da6372c6e08dd501d618c420b913e91b71b4c6e58dc107e2375246bc2dd05c612dc46b88df0825234e46d88d30972140c7a648df8c6203ac7fb48db89fa0e4436d87b91baa18c446b8eeb11b5235e16e82e3223d13f622a84fd11a6235c1c886d30ed63dfc28088e291af115427e88d311ae12d446f911b11c613ac7d2876a91af235c46f911b214d235e26988d6a23711c482488da89fb13f488d84ff214d446e7a684b9214f238c26788d689fb13f425a82dd1e9a12e447190a709d513f688d84fd11c5446e16e84ef22361dac31886d31b9637047bc8f6f01d602642d09087227f3e2446d4f4d85c20b747a683a90b423c5e04c8f16a27b0b7c16e832f1b1d44ee1f882f09faf00dc7eb4cdd9ace109466e51398b3208da89bc5ad094e1a2289ac5410d163a32894c53122513c2e2098f0b082944ce01a822c8ee315ac3b851319bd23dba715c35f01150fb601d8e2a838f071c02783eca25f01840415129805e44a237ac17f0de906be0bf862704f2142437b81ae9dbf14bc19b8edea25b13fc23f512b9c7e185a7b2c0230a563d92894c3811cc9449e006837c87db154c1f64163857e093c16381630e3d)))) (q (q (ReplayFast.packedGroup 6 0xac4326883b10b63f4c426464d9f9a19321f7c64904b608743c3840311320fbc16887210da61a6c158864d915a3e0c3e78fd30fed0fbe12d87871132192420182d10e421b4c34b85210a2600242928185002e19342e582b1016a283449d83ef115b1f8c7cb892c913311a442647d586d607941b4478784b6100c22a825b0012005c25b88992202105c6e882b105661e1c45480b50faa0bcc6848c6b08c623c23eac5210a36144c0c3800900220614042830503d616341e387d49153118c49a489984b609a40f3478788c6214a324c1e704b6087441e883711861e1c22a846908c611bc45c88bf11520f6c1338dd120f218c432488ad119a0ac405285b320621f423c3c267106e230c41e8009002e1e1c45c879b02e202d43e880a101ea31723c3c8371186004400d82691ba204d42808786906f139420147879132146c292866d19d622fa12dc21d0536079a10ec1e70a26061c29282970f0e20f44398837056e2334327863b043a217c11a825b030a0574506425b8a42144c7b4421d8cfe0adc2908513030e06140f98d271a06303c0ae815b18c6283465e86850b96182412d87ad1ad60874038483790e620f4004801b002e02d43e88107014203cc62e478783ce0a5c3c38cdd106e0b4439186cd185e05e434b82b8985f144c0088525030a005c0b882b702ba193c34e80d10f5604441448fbd0c2218248328073141a30cc2368144941b318c6b4493b995a31741008cba910b28346178884906f1e1c41b82bd058e1c8c36687211b9620e449d86950d32216c79988569277004400b893b05123fb249dc187052a0444095885308c6050c49d86d9856e1b6266ec1e7052e1e1c0c38eaf046a05ac663c68f0529330e23684a7098d24e605088b68f0f05cc2898525056e193c3c382bf058e1c7c49c8173056e144c292864f0f0e0afc163871f1b86057415f8fbf11060afc7df8185123618ec63187ae8f0f0adc0c287fd1002208431d82d10e42372c0ae8c630d0907a613c8c7283cf1e1c0f381e9030e00240088185010a0d9c1af83531a7a34fc67a8d1f1a8614dc2ad805b08d2118c6c091328f0f079c00480110f0d31e621f847c98eb18347de4c7385963c1c33d4c6d8c7621c24a3c63b10010e9e1e283a691ff23fc4a385af120923fe2d985ad11fd318e63682011a05314662588970c7e24b2625c63b0c722212624c63b0fed311667a8c350386347a619c88f0c762502617c0f30fc530563fb85ad0f912de60b0817296e302140f54b5b9bd23c62506c0f501f21f324a2cc1b198e0cac66147a98e3e12043d4493d85e63cdc20b888b08ee223c253910e927720e407987c892730afc6e18fbf109124a62f98692924b06c4147491f81ba3d042764917873a3112449c527112615741b440b7801a000c05b41679ee2059a487c4b705e6302423b849d08251a7e33f84ad0d3d242615f8f711ff923f6269830d077d237e5ad88df16f223e61c5911491bf2d6c0b88a0d057e237a47acf4101b923be1f18123089923b633386610a4d0cee186833a91c713447fe48df9ec61c7c8088b7091b703ac8904827882a209c20848d7896a42f2469c6d31b9637046f0868691a30bac7c440fb8c763b4a03ec4af01f601f2013c0270386013c6e981ac918f078c71948bd9f9a3cf245bc0f31f9a0542458c0690639224e2cc85670a4d222617b80af0751220626c8c6290ef14bc2a685fd07023812005c00b185d21860058d8690b3002c7dd485180163f6a423c00b1f6d16e600585b88bdb002c2f6483f80163d42419c00b1eb9190e0058642905b002c70b482b801639ca293c00b0a4d007e005801e904b0b5c89148199c3e14541be480f807a0c0a3f8c0e31dc51efe29c87be8fab0eb43dfc6150b951d3e01e8e5e8db305c434e468d87b611c4208415381ea054a27dc0071d55119e0058c331f7500766d48c7707023652005c4fb08da400c272801d0faa002c0bb401d89ca386a005c01d0016119a2dfc0eb02a9148e88b87b68a23144467a451fa212008228cc4ad07aa03e478e45119a3e07146a244fb89f60072273d0450edd131e26784e88987139434e446789c61a3434e445b895216fa0ddc331188d057e7c480f51a49002e34a90fd001606ec26284c32086137c0af84a7104a247c49c82bf08b63d120ddc51102bf057c87e81bb2086130448f890f08ce132477541bb801616fc407415f899e002c1c584ec80573c8c16540198ba60ef2009c4c90e55002e720851f09ca1464009800b0032410c29188b7105600ac87e84c5098e034443081bb0f5603140af8a5320ca30541b083ca898f410c87e84c711a2130445e802b08aa22dc26784a109c617cc34984e70cae1db43568fdc8a47410c0158455116e133c28f882b09421394274876b0ede1d0c3608179116e131426388b111a23ebc41f823f1faa218228fc8b7099e1394236817902ee410c250815f098a131c26084e91162234445e876b0c72372c7668e670e5620fc2d0901710ed144625384a51211132e0628efc898713146f242e1897a106216ec4af219900762658695003901f684f8f0907ed007646f8511118e2514265807d05c20b7400e87f10a3e128425888fd0b86130a28fc63b0e5637fc3dc82a30eed14464638859128a05e40bb8f9f11fa131482144cb918e406470d87f10d3a1a3426584e31032) (q (ReplayFast.packedGroup 6 0x1a2e30c868b0ac51246258837709211fa625380fa8fc718ec76081f48fbf0e5c1c683fd093d04d6003800302691ea615f82c70f5244621d3c4bd074d1f6e262888882a712bc0a9439d865e0e72303c6071c011f5e01c8a528f9f11c444047cd89c223ba346c4b70d191f2601f87f082fb14dc0be47c791be26523e1c5bb1cd91ef6133815b021506960bf81a484eb0b0413a4787897a3e123bbc2bd1e491d462698ffe8dfb129c47c8a5a8c9b445c3934649857a120424283bd0eee1d42254c10702f1116e26b816684e3146c289858e84db093c131426190d20314489425b84b6031406187fe84b7218c060880c8423057405a42038d2e1dd20fbc83d1e8e22ca0f4c26b053506367e6839082f7041c4a0402d90e6041c447802d095205ec43882bb08da07a20bdc18d005a041c447889702f6061423682a10422222c15c8f7f0ed6096c11e905c831b00b4083888f02f6061c146812b08da222c1c58f7e82f7041c447802d112e05ec22d894682f712a445687b70f721d84394910f059e222c43882110f0e2002083c501031a00b4101810702f609c40c38261030a07dc41d826d0d32228a0fbc2bb059e07dc44c4271820e063401685130012006c292827082f7041c0c6802d0a26002400d8525055e09c2083c02d031a080c0838187055e216c0bd88a504c319ac14741078a26002400d85250c9e041c44b8dd101e63144660417b831a192410184d9005a146c00882cf0caa23443918905125a1b3425c83db093e05ec70f88e51dfe112423781110cae31cc0a283311ae1080e0c6802d0a26002400d85250406193c0838dd104c21932101c20302e5193632488d11259080e016818d0d32084413382af04d2080c42d8dd10c991b566e8884c8c930afc15d8821042222921f7c6310c9109c632781071ba20982101c2af04ce09a46e8820304da41244264203a092249a0c6c02d0406144c004801b0a4a428c34c818d055e193c083889504c2222c23184b72146426c168887d0e4a1c9c3a08761127a220c43d8579061a01ec19e418d805a080c0c68699096a146c008801b0a4a061415c82d10e421b4c6e58dc11ef21a1c075863104e20fbc1268249052e19b409a85339f7a08bc3d543ef8a36144c0c38009002206140f3858f010630ec3e3418d8d32063425a83ef0f721a1c4a382bf1fce42f444543ef8e521b6c7b18dc101e6200216ec72105a10636157818d057e206c3fe826d9f3a1d8a0c6c4b505961c846e5818d1fce206c88c87fc84c3312c4428ff68407098410188970a2614943278935005a002400d8107115203cc13682dd08ee3e5216ec89718a224b41ea807c84db22a447280090022021403d8501183909861018897005a24142598eef005a24d41018897120a002400d86d50d9a1d5c08388a901e60b7449690930146408c62f847711c9080e157802d10b624d47f3882111520284016885b05a21c843698f89125a1c8c36687250d82080c0a880eb09b6002400b80b5121e23940198d9a840b0a5c4924203920a3d7c05386550dae0a9437e82050d3223fa0fbc6310e42236c138418d90a61d8c4994031896a22f2016c02d0fd200c410887cf05761fb426d85210a36004400b83ef08e212dc1ed849f06fa1a643f9817b0fae387c23785790892195c639417b8012006c1799079092e09b40834031805a1fa43f684db0f860afc1f7847107b62d6c7b1871f1b860afc0b38e5902221f3c335844c805b1fb434c80310fda1fdc3de85210a26061c3f9817b055e1f242e58c1505921c7c39087250e22372c3c786850c6618dc3ef802d0c023c0415581f303ee176477081a90a0634da0bdc0310fda1fdc28985250c9e1f346248de90fe63bac79786850b52168c3ed87e308c61ef40bd82cb043a1c8c32c865b0d5a1a8433e872d0af20ba43eb850305e63662018c4630fda1fdc3de817b054a0a8c34c87f305a21c8439187091b961ab43ef802d0f9a312413081f5043a098c342867d006214cc32c865b0b4615ec86f402d8fee0b44392878f0e42372c37d87bd02f6096415787c9182a377c34286050c02080c780802d0c6618dc2b985d51ece06323f6c7f70fda129c42087e90716443a420c7ed030e21043e782110cd61f0c14a82bf022223c2420c7f70fda11b425382cf0e4e1d844204b5b89ae1f7a506cfab0d0d24ee256863908ae3b4a478c4d102cd0b8e171872a917f381c88748b996b60a8c85f48ad894e1a1a44cd04b0595210e231865d0cf11dd615b817884b71dac3ba86d30e520b2c15e825b10b908460c3812b0421210627584cf0fbd200e6e58f328f970afc15d88028f0f134423684a709d51a6e44b80f9125919260758dd087df1f8c7e887f684b73d4c3e541e99c9e133c44141e783ce096c13381e8867702840a841e983d20acc12d421d8cf23c1c16841e987de192412d821d0a36002429280170d3607a442d88a5067605e405a87f7014231a4238866d126a1974637433b8562096a0f4c64904b608740f4883b05a21c843698f9705621f3a0f4c649043a096c34d825b0562192416787230d9a1c943a087211b961b4c15d83ef030e00240088185002e05e405a833b0eca3e5c3ed890f010a1f5c0f5807b1b3615c40f48c2c8677002400b80b50f9244c48098dd50b42210c318890f210e3744420884905ca214c03d833a8d37) (ReplayFast.packedGroup 6 0x41243e0d0a3117a221c157884e82931a7c0a488130f8a1f0434f864310161a643f647c587061a7c40982d50f8a1a6440e846305a21c846e58f2f0fa6202a0a4c38305aa05c40a487eb0f8a1a6423187f505a21c846e58f2f0fba1f4e1798d94829305243e986430b9223ca3e9d049124105261c187d3096a052433f82db05b2118c3dd82d10e3e1b1c269890c8fa70e0c25a81490cfe0b6c16c86430b920b4438f86c709a623aa321c2f30c8618c43a384970b423c5c72d47c58d3e1f140b888130f831f0440847c58fd61f943e0c4570f751ea63f2817110211d361ed869f0f8a202c3d4907887eb11a43dd438387061fec3e983f50d2e233c25a87fd11761a6446587c1115e1d3417986db0c861ee43ffc6310d1216843a347fd88d20fca1fac7fb0fa60b5416d845508ee22ec25780f507ea1d6436d8f8b0d2e233a3fdc69f02e2201a1f9c4b505aa0b6c773863907e51fb63e0881c8e9b12d47bc8155013203ac07a874c8f830b5416c87c087070f241e1869f0d2e0b5416c88cf115e232c40384b10b560e0c3a486db072205c43e9469f8d2e1a7a2e4c2d505b20e4425985c88fa30b5c16c84d71c4e05a234fc69f119e0afc168871f1b863efc48e47a985e61a3431881590d0a168474e4167857e059a3a6c8bb121e22ba34fc69f0902135c26a88b502c205cc15f86991fa2243448c89110e9a1ea478a474d859a3c4478a87210b5618c46e588f31ba21cac081887e8d3f136c280814b05b60b5c16c87ed0ff622d41dc8edd0e9a044408b81190d3e226c46087d111751fee06188b48fdb136c28082bf1b8e030c7f38fd102ce044408b890d1222227c3e8c66b1d851f2e3ee906d0fc91f062d587c08f770b5416d8639095a0fcc77547a98c6241ba3cac2db05ae046421443fb89c23bfa1fcc3f909060fea3b8c771018a030451b477195f6030c4fc4727857205ba37ec17108051b761c582388dab13bc7a08f4a8d37130400f84188c9b0a14143849a85d703cc17581508c8712f47fb8dd501d61edc3ca87ba8c5b08f475745ff8f1e1be4360857b00f23d2c7808201039917b609a8eb28b97100c59245b98bfe1ed2016c5ab0059149e29380f301f2269a293c98301ea2c82292c5410b36006a004c00911d91486004889288cf0024233451b80121dc2005c0090015144e0048dfa8953002431643a7801221821c5c00910b10ae60048850851f0024423428d801216e2138c0090bd90986004883e830f002441941858012190a00fc0091059006e0048526802f002400f401180ae3b5a004c0090022006c0e0808304c206140c3801718761a64138426184c2006c0e084030541098600480110036070400b80830fd907de1d3849d20f1079e09d813f1841006e0f3801b02f1079e00b81f7056a079a00dc2030035096e26c8e108037005c0fb81e7055e006a0fbc82903ee080c1c58831106a0b443938761198620ba0fbc7fb10520afc166871f1b863efc417402d89623c4200bc02d0d3205e40c38017005a004430f823f048200240c282b101060a8461386fc805b00b4083c2030d3900b600b851b0a2607dc11e858f055e080c15a8107119a005c11e88290a06144c0c38525030a193c016863b1a7107de28082030a26149412d81710562193c0ad81f7119a20847f389351ba21a6c628892d08d2333a0fbc20304b6144c292815b0562193c0b8824d0a42172c281826103ee232440d88951fce22e44998dd1124d098641e87fd10723f9c45c86d510a507de28985250406193c00b85ad03ee0a6c130828d10e618ec6d9428d8b5a061c7dc87a9090204446e38295017e1a3c79a4261900a2004168878d03e907de2d685130a4a193c13081f7128e362a130c8730c76362a0fbc5ad030e0afc3d48f632232044438f872109020a346e18dcb03ee1a1212dc1070fa220f44648f931199084616781171b8907de4a38e5918d9006e00d817b856a05ca00dc38b02e2233443990a30fa1005e00b801b056a1f4415788730406428c466401b802e0ad410184a8802f005c101801b02f62014466885f11c6370c3b48cc3116505ee1018017003605ec436825b104105ee00b801b094e0a3c26886dd1212218a00dc249002e1a6440a88c2802f006c00b82490d32230a00bc01b10be05ec00d87d102ba0924310861b107a00440c2801701a21934459417b83ee006e108820302f60e2c4348e550e3e1c0c42b81f3057a100c1248011002e034413087ab044e0ae42e9801b21e23ef21c5c171020d05ee0bd81711281084612486210c36080c0088185002e0344108838b10da216c48d864d818a316c650820100410e2e1c588630c9a39521c5c38b19850846004801704210a3e101880510421ffc72a87270ec209244068cc30d32205200dc2031082006a12dc4d11211006e00881870036096c147828d0cd604c212dc7cb04b5205643488151226212626b89089083080c28980110a4a005c0b882b101a2193c42082611866325a420c4a71082330c267876b1ca2372c15e88ad0c762172420c863110620ee15e82758c763c5212dc2cd0e3e096c41d891b10c6227440688490cfe07cc13a483b859a1c9c3b0871f1b863efc4108cc30d3220523fbc0c31b8d1bf61018829049a0b4439387610d3220c441786fd1b751fce366872305a11fc61ed847108991fb60c381851889))) (q (q (ReplayFast.packedGroup 6 0x135c7b685dd0dc63aa404c86af0f1e01ec1de8601170a0dd42d083c30759202656f8f3110091ffe0b881f684eb177406286b483ef05dc3ff8c051756100c5a381f704ea1d344e542759756301434e8403168e0ad45618f9f17ba0b4439186ad11722fec27189290cae1d7431d821d0cee11543128571078a0bcc1b441f78ffe30145d581770d3a2c045f880c5057a100c5a382c70e4222e45fd827515863e7c0f987fd17ba09742e985a11f7a195c31d821d08aa18940fb81bd1fc920062e180b31fc909d615e8403168e0b1c45c8bfb018a1c94360903d1fb2026403d8bc704ea12c45ee85c31fc909766e5867f0d121a14243825c8fff23e43ff880102f1201e1608dd6900320045cd4805856a2a3a400c4a719861dac6e5872b05622c523ffc8f9175d1ff615e81f30ff73e3c16347f9851e3ef23fbd0a316291fbe3f789bc8feb428c5a447f185e611f488047ef97e63e4c55947ed8ffe1a1a3f5c71f1b863efc5fa47e58e5626223f0c72b14991f7632b8f128fa7409472c47c19dd6381c794479581fa41e23aec56b0f290f66004875c8027004c0a783d88f2b3844191834180d21eaa16dc6630d250b661f0862e85af3ef41ed84e305b1059e335892882930af480940138292004c16d87c105b6052400987e105b6052426f87ef09820f6c24f801308aa0d0440b82d70cd6126c48a811109ae059c46242d78682052416d8817118a228408b82c305ad10a632b8dee86830b6c0a4801308de238426f87ef09820f6c24f8455118a1f4c45083410f2a0dec0ad82db02921fbc15382b70c62250c2148a0c8683004c22a82db02921f4c3f784df08de238426083db093e0fec3d587dd0632025414d801f1e6e0d041a390368fc3118c49847c188d2248a3dbce250781125e270826102dd09b66f3826c815702ac05780168753125c1d44795898204a4130801f0f811ca63d583fb00d2025415c80d088b716b47dc42db88da004a154c63b14190a9e26083db0e51004e1ec82a90292004c15382b712850b5e22d8914854f0b6c1ec82a70552004c15b82d68ebb137c1ed82611f7a0b660b790e908a611cc74a42d78902233c48e84df02920b5c16c875d114e19ac80e869d1252174c43782bd05961c7c6e185c719f60f0475088228ebb0aec88982ca854f0aa41ec80130eba233c15384cf12391d7615b83d88e5311cc20a42db8552400c460401385b6052449880130562223216dc72905b6129c3ae872b0f6e1d8466188b48ebb0ac443a42918cd60a4216dc72905b6133c88984df0d020b3c72a875d0cd6227a3aec1490d3a24a44324013894e004a394c681029223143948481122a1d7440b8403112218ec168814905ae0b6438f87230b8e1ab433c86571f7a1a742e985f307820314435475d82921ca448a84810fee23123a5c9290d391ca626f8149118a1a04201889101f61cac32b87b90d261ca434e85f30f2910a60a484a7096223ea1ecc14902f10b6e25382a685530f6421481110552400c16d440f894e22fc39542db899a0b5c16c87ab017e13bc3a588b4855305240bb42a785b60b6472782a70552103a214c3d905ae0b6c26684290eba1db488a43d982920f6440b88c505a21c7c2e3875b0fc2134c48a47e182920b6c16b82d90852109c08886570f563ef405f85d321751e5672a886a8ebf17cc86143d9829213543ca875f0dce0f6406189148e971d2c1dc47dd8292100a3e8c0f90fa10e0e0798944829314040a442d5822e33920a4c383029222ac03d846f05a91f661bc801a8fa318fc1fc47a9a05e16322e4c7f31b350e0e3e8814905a21c7c3ad85c70e421ea40b987d90b920b6c16b82d911aa0e0c46e846309a6109c80783b6870705241c183ef9b961b4c6e083ef1ba91ea60a487d10f5117260a487d10b921ea60b887a88b931f440a485c90fa2052423488d88fa30524237807b0a020b5628182d48f9713643f842d585aa0b5c3e545c98b9223623d4c8090f5223523e5cc531b3e1e846ca47bb9d4e0c74285800306091ea615f80c30fa11ace32b84268d3f18ec2588f148b931eec3ec43838d2e239a0a4c69f02920f241c183c3120217240b887f487071a5c1c143f5823a37ba1c1c38302920f0c1fa89070d661f747c988450e9a0abc43f474d9f3a37ca359c1710d3d0fd634f85c907ea1ea234fc14907920f0c34f880b103a1a5c41183f589620fd20a4c69f02921d3435947a982e21fe23a6c1490d3e1ea43a647c185f63cda3d4c69707061f043d481490b92241c3e5846308d224dc49787d3825619ac87447cb85aa229c15d88d1125e0bcc6b68d4f053e1f160f081df06e51f061c187a902920b543e0869705a21c8436983910fa6241a3d4c14908aa11dc3e087a880fb18fc03e47c18f761a5c49747bb85aa0b6c25780f51f4a3e223d4c1490d3e1ace359874d8d2e208a359c1710d2e1fe21f9c7290d6600aa0a4c14908aa11dc1f987bb0d3e1ea21f9c47708aa0e0c25a83f30f810fd616a82d90b563c34797414982921f143a681710f960fd43f247cb87061d340b884d905aa0b5c16c83e9096e0f6c34c87f505a21c7c39085c71b963cbc3ee87cb05e63fc431887e10d0e12041db8d6d0ba640740f4474d87061a7c34c881d05a21c846e58eeb1e5e1d3440847c587061f1432184b50b92428c45e887f055e21123e2c383096a) (ReplayFast.packedGroup 6 0x390c1d74149829207dc1da8149175e17240a481f709e606bc5d785bf017e05c44e787ab02220b4439087250e461b4c3c786cd0d5a3e248198bff179611dc17983c30cee3ef42e985f70c0615c47e1467785e6195c40985710c0a19dc2d086310f0d16fe1688fd90e421c94039807b00f21b4c3608bcb0a0629a406d8171139e3e240508bff158e11dc179823d1f023d240328c8e89e71ac42df814909e516fe0a481f7076a052458281f7035e1ac45fa80c50bba192415e81710d8a273c16888d122162f2c281872117fe026423b86d30b7e4292358c149175d06be0a48baf035e172652082bf0fd60b2a279ca41160a03046e384d717e9084615f8210876b1a6460341af82922ebc5f087ff031a273a0a4c1490d6207dc0d783b505a21c7c3908dc30da617247cb8951057e13ca2e4c2d10e3e370c34c878b147e0afc2e4478b876a0b4438f8dc30e42372c158878b03ea4024500478b83ea2ce235bc3c308ee1d1a1dac9e7057e0b3438f8dc31f7e2aca0d7c1f7035e052435884dd0d320ed40b882d10e421c943698dcb0f1e3e5c4e685ad0d12181430084ad0ae2174c4e186930af2140c4d482f308ee204a1dac699158a0b4439087250da6372c3a08eeb157605c44b78f6f1ef237046ea87930b4202640758631153a202c84341af82921ac40fb86990d6e1a6440a817110423e4c84d8aa8829307dc3588149035e0ed40bd44f392a23efc4de43b58d3205c43c582bb076a0abc279823d218618b42e980bf0fc212d486a87f520921b1459f879316451f8605f89cd13121b1445c89a91fb2270c1e1847702d63e02279c2af0d3205c41bf81fd05a21c8439287230da6372c37c87410f1e1ab43f284b521aa1fd44048f890fc21e4c03c857b039a2c8c27990888fcb27343f7895f0ba6203478043b596ee2db44c982d120921c945b986c10e821e3c3c98b6100f615e423787f7067a0ed4301478b82e21a64166871f0e4a1c8c2e3878f0d5a1e2c40282af0fca121424084b5137a26243d7880d0ba61fbc1de80bf0c59203615789890c7627347de90c30cae42e43f747e5859a1c943a087211b961b4c7888f150fca168431890bd02ae37043fa8809013203ac3c990871646202e172807b0af24222402c2af0536140c6a0478b859a1c8c35687250f1e05c434c823d055e1e2c25a89cd12be1fbc4c4857b0ba618ec402478b859a1c943c787211b961b4c3f287e1217a1fd43c5900f1bed20168338fbc8fdf27346fb895e8f171fd4404857b0f2631cc2378b22835f1ac40d781f70d321ade35b82bf147e05a451446b7859a1c7c3908dc31b9617247978bd11f7e28a22e4cbf31f7e28fa0d7c1f70d3207dc3588171035e12d486a82d10e421b4c1c8881a835f26cc4e681699f3a3cba0a4c1f70d3206bc0a486b103ee1adc40e85c9160629c44fa8f6322321c7c2408dc30f1605a22e4c24901a6207440283c30b92031464746b7835e07dc35b8b0314e23e4c40846b7835e1ac40a481f71caa1c8439286d30d8205c43f780c50fee1adc25a8dbf101a1e4c54e46b792de09d44e641af83ee1a640a486b103ee06bc35b8af71bb627d235bc1af1a221ada402ce550e4a1b044058849147e1774402480b977228cc03d901e8d6f0ad440b45c9878639543908dcb14663f444848be9090211dc3f641af82e206bc4bd85c915ce1e4c8248afc8b9301ec2378fd91fe617220d7c1fd02e206bc72a87210da61adc3c982af10111ade0fe8171035e395439086d31b8203ac25a815701323e2415e8f150c623c442d084b90a060eb435b87e78a02440235bc80b17fa2f0406285dd0d8906be15e837f137a1f9c4e680c50bba39543248dcf0e3e1c9478a85a30b521c0c360878f044a089c06e80db0c0607e403b855301521adc31986a0829307dc34c81488027004c0d741a9802606a2411c0132169069600981a48003004c000471b80261c6a284c0130a111a8600986a08d4f004c35346a380261a8a410c9b31f3e25ba40bc951109226f20a4c6b103ee052440a882115de2aa42d688231f26205c5144823818242ba40bc817104312c42d58f9f1e220af4538481597be3e7c56241498292205441082b51399208640e82cd0e42372c79782b51365207615f82bd13e905260a484b52136435440dc2af165d205640a81711399205640a82cd0e42372c797881782e226ca40ac2bd102305c44bd414997be0524581480d9f2e3e2c55d480ba0922fa2404c4b51dde3e2c59f480593ea28fc50f8a33018a1b123fbc07b01b90e262d583888d6307dc34c86b08fbb07cc7c846b18d6226745d68f93151e0abc3fb479387861e4a362c07b0af21b123c9c4770c851e2e06080c315ed1ac6358869903ed1ac65d686b10b5a2012358c1f70ffe285c5d68b9b0a06136c061880b0d6211dc5d182b5151e1ad42e987dd0d251ac60fb87ff142e20245cd8bad0a06202c26d80c309ae203417982b5151e1ad42e986931022204c2b886050f161e4c6e186b102ca04f481c481386d215ac7e148119aaa09343e28d74901b2e8c23486391b5236b42e882af1be9202e5d684db170a15e423785011b4e36a429c87a8901307dc3ff8809175a285c5c885ab17363b345478f2f0186135c3d687b51b86171c3c78fe91dfa3c045ab85d32186295a404cbad15be285c16280c1097620245c88b9b19f6)) (q (ReplayFast.packedGroup 6 0x118c7f0865d09a60acc22e86c88bab002c14785d490470eac1d682ff0bb30dec00b45d59cf20e2a246c71f091a43da22bc18914a90f5643d8592855b0ab468f42d98bb21754411418380120b6203ec3d508ae01f20c0c181030601c2377c0cf0ddd1b566cb8da7066a315233bd10308d6245a296c57b097d13a61b9856106d50ace1598eee88bb120c6ec440f849e0aec16786770e3d071e87e82b1038d09de31f80f908b9071e87e82b7038e09dc3c388f9161e103c5cb44a5894a261407c89b0894b03cc07a8b2c861f0c3c18883ae856703cc82d41f78c62211a0e3c8f904ee11b441790fd1c821e1c15b84ef0ed6372c27286d50d3a13bc3b686ad0d9a1dbc360876b1b961da438884e30bf6217c0fb89290cae1294159811d108605146cd90c7050214b40e344a58be60ac4277876f0d8212942748a951ec23eb452d485f894a1dec54a82b109d1201e08e865d100d03f6075810101fa050c088872690072f6460146778e223b820fbc67715c607dc53642058cae08123f4c11d0f251b565d087651515139e856823a84ef23e413b416782ce1a7221fc079037509de87e882f09ce09dc5ca846d09de2a243b58dcb226e0adc5cb42778d2a139c13b90fd1c8213842368b971252195c3f4843e814f16bc05344e7a1fa0adc27384c28c8f16bc5d944e79c8209dc47c84e11252195c0b388030be61a542fd821709ca02940fb8b5d08da13bc36a876b0eda296c3a186ad048219e4863852d0ae22e8432385a10c460f2c19284ef0ed21c447a184e7017e071c7f587aa9007138449486570d2a20bc54a846d09de1fa43b58a750da60e4415889648cab093c35840a78caa0a9405347d1801224a23d0cec10e55192e82f8016834f16bc77240a79ebe029c0d344c9899244da317c64b082d07de25281f6892316ac2d789ec837f06fc2244185830a18ba1c4c4b10711015e33f84908027015c009459d887a167228cc4690fa1116622c85188f170d1c3d0452180ba0d72251c5990a41004e2ac801288bb117425144ed805e21da156c21b05590ace5ae876514f509de13b8e4083ef07dc3b285b309163aea13bc8f90d7609dc5c6846d174213bc3b58dcb0eca20bc54542778d7643e426782b3172e13b43b58dcb04ee3ba45c742b38d760aca274c4cf09da07dc3b5880314e909de4328276856743e4267846d09d21da42e382b304ed1dee052903c8567138480e90470ba60aca35dc2b721f90ece07a8b12856702fc43a4277856620bc47c80d3046202fc13b869521f20ecc6dd876b0ede372c36080db0d7602940518a9512ca3ccc1588a748d772a245cb8f471e66266421fc2b1161d09de8588d5b017e139412483cf18ce34843bd8cdb087e19dc13b86bb0ed2037409e84ee8cef29b40528ad884ef171c38182770cee02945494277972a2a245a985dd03e609dc113443f971a029454543b39742221456d42b3856620bc34a88f907661e2c57143b3856620bc34a88f921f213941d986110c42221c2678dbb018a1dbc48f86c100e605dc81e87ab1f7a026421f885e910f22145d043b385661a5441788f907662e8454a8b9715c6031423690f287670acc34a90f9105e13943c58885099e0314647891f02ee184c30f882900e608c43d58ca3087e111c64d83710766221a3c5cadb14da1e2c56c4887910a133c6dd80c50ed2327c644891f0b8e0ee41de833104362a1c74d8b7e910b2e347988a8a8f17133c0fb42b389ca1a741e7882f04920acc3c5488388e63b0a432c12b10c922062b0844890c3218401c808290ff0bdc1b6487d9d163cda43dc86d0b1d21d62678efc838b320c64981c5190d21ce31f8a3c90e303144eb486f8a7242a2436c3170abe113a435c4df203921a61b8836b0a7a39aa432c66b05ad2076095881c90c70f6c01c88610109104e26f8860807300f401c841290c3017c0318efe90bf11b4814485b87c2216a0dfc1bf0895217626f844a90b71994317485999fa348c0e28d60800f00540038f55092d070e0108c3d038634a242bc0211aee0714694485380ce01740f740b7816e06d2428c05d1c95213e0628a30909b3324629813919c9211e12780f304c5211619c8333188d20ce42288331425211606180c513dd21061b4803d06e120fe24a8f98907b15ac2af8370906b1a3c41a46538c96194a41cc3db089201b476148358f8600220b3c4df02cd20ce0608ada90630bfc05883aa903b19ac40e459d88761672417c2b521f920b62c582430d1e188a414c6131f79208606080c315e92076227859d9f7a3a543d5412d8b3a433a092c12d024a005a40dce97163618e458948199dfa403c33c46098c123ef240bcf371d160a9a2ddc5c50b76006a0d7cf05035d06ee47a84ee83173cec0c581bb1b1d205615e8fd089cf139c27748119032127a329c2fd1cd1003e00786530219203600a83e31d7d202e0348016801f003c001810c901311b483148059f9a3e223ffc3c305e611dc1b547f58c7e19f21c3c3870f891fbe1508d408f0f1e1c34b8148870f0b941c3479587be1e523f5c7ab20fe0e9a3f2c63f01f23c9a3f0c5dd1d251e4e03c81448f170a6c6a047878eea0522362c6570ce63ec47de46b18c7e03e41314677899e03142e4c5dd1df916fe2878d2c89e702dc73b43b5896a16ac7908f2e875f1a9c38d41f7894e13b47038764835f) (ReplayFast.packedGroup 6 0x5e40b680c905720e9c14a8e8d0086042c07283ff223d084e31690c30362331c002800306b50836203821480870f941c54027856a07f431690c3055e084c106823d036243bc0f584ef004e026405f86c2804f15c42e980271342267c4cc8981096216ac2dc872a804f1a7473d803f008643bc09681b1056609cc26d85f507160a3c01384b72115009e1d9881b0ba213946598cd1183e32c466985310ab2009a159ce7b007e010c87785d30362162474a84f3079a0e0c3478295025605241da80f3128a0aca1dacb1116320ed458742b3961a2e041598b7e89df430c106862d012208f40d88f770c1a07aa1c1cb1b07062e2a203c4070a7207aa275c6e71fd11396085881b0ba2331221fc66b087d1346333901482cb1edc0b244cf9a8a34f41948d3e88af115c50d44cd899a27fc31c8a06899b18ec43944c98ad218c43b38d8d1b11131e07e8a9117622e4c37f8ae0898703f454890731761129e43b85171b221b52247c0fd152243b458b447989be2112236c0fd1fc6280c521869f14550aa625882a888af28445098ecd13b90b2615d82c888a703f44f48a2b1d9a28d2164c2c91e2a121c0ff441981fa2da47988a82859703f448482cb15f2402c38f41c781fa071a162c5ad0b562a2213bc4d30bba03143f085c90c0208946fb86030bae0efc2ed852b0b6a016c3c081ac838f115c541409d8b4a02720ddc0c920fd03f641b88f903760b1472084c909c611b434a8b1b094e071c58884cf09d61db4366876b1b9624a413b8787105e199c3308747030e1f0434389811f462c4c318800907b603f420c427783760b1472084c909c611b434a8b1b094e2c4426784eb1252195c20e882f0e8e1f044c08277162510fe092844c85c32cd41c8898e858b1aec26142c186f200220ddc4e502f20adc23c81ba84ef133423681c7098a13943b4876d0eb61b3435680fd0cf218c4382849f07a60f7c2158111113a1c9c23e83c50fb506ee47c846d21fa071c272827709be0b1450d81bb0a26059c32b8b5d09de1dac3b687090d9a1ab432a8679175218c41ed8e3701fa0dec44582e0837743f42368277058a286c57181bb175203e412c881b09be071c2628ba1099e223c3b5876d023e1b3435685190fca050c0a387f50cf20cdc1e981110cae2e2c27c87ab08a60dec18c80d08377071c432882f17420b0406285d30bba3d0c0dd8fbd1766026403d86670cc22e2c0c38fe4858b137c27284d1058a2b8c0b388af0cae1d2a162c2c51e8a2e8213bc46d038e43f426284e5175e133413b8ba91c82138c5d0843f15c63bd428987690eda195c3ad86cd0d5a03f433c86310e0a127c1e983df07ba1c1c215842716ba044418686690e4e2e2c05788c10d3910fe0e384e3175e133423684c509ca2e840628ef50ed21dbc2e3875b0d821e3c2478b8b05e6131c5d983c5113e10fc4598a5b01ba162c039836d00d21d42247c0c5091d148e7ab82ce89f713ec5294467a18606c423344c78bba40f4263860101320dd42d09005093d11e62918f328813102423c48c1830e0f141d648bfa1f62a22427c84f13e522ee0628c94916b329c64e841f193504c602f8130916703146488c8f078a11f2457c7d316b90b065d08b5d05822a521d9c3b3115b03cc07c899a8f0b354c3c28d22908b1a3c22644c7899e131a383c4630e0d1d860e08760904712f4411451788aa21120c1c50f0305061628b8184915711b484148a989922b4a453c0ad012d205e2608816914b43d46b146478b66191a451c1891e5509b613682ce8e8f20dc3a348a1834209f244fc61b212e036a44ec4bd082a105c1ef82ff0e4d226e54485ab152922666748daf0842368a3a3ca751e8e2c4233bc6310e8d119626f89291f4e1192307c06520e1144e271874a88d7183c11d443b8a2610ec1b944658d1e3f3a1ced1030cee11ac1ce8464892b125478748978a42421244acce5084a367a2c1c5830b12006a322c38b07ba1a3c322838a8b3b13842ce8d0d0ad63ad2445c3db097a13e41bc888a81ff11cc83d810501fe005a449c06d0ea104161ed8104837f32bc0df488f9e522ea2264c4c911f220dc567488d8a2e426242bc6210c3e215a264c82f21fa20dc47c888d14ea2c6423684c911f220dc15b8b1a911b071c34a8b1b08da129c4478787099a443c3e0876b0ede2c4c6e586c10d12168458880c5111a1fdc04c8fe51619223e34a8b1b094e11b40e38b11099e36ec44787c10ed601ec5898dcb161a0f1423987ec8fe318e44c347618a22065c81f47518eba388c7de448f861a23f43a885d3091e1ace3598fbc883312f417e84188e0b12743824707823a19742154705897a1fc420c44c7818a0ef2160c2c103e6133c0628e930e0e1c142428761098d0f661bc83d89123009c699488f818a23d4263488d818a3d0a445c2ff05fa0f62202c1211b490a46823886b052219ac0958295052e1012444c0371d1d198e3348663030e21ea0ffc24f0e4207fc3848f2a83ff19fc38f872100e2372c0ff48878cfe435a442c2bf096a446243dc3ab1c760bf43ec425d84ba1c8243bcc53108b211436a487598aa31041968c4c808f011c182485f9886330409c8ce083cf32e40f38ca9027a3062404c46310110ace2598eef0da2171c23184d305663fcc77e452d8a5a0b4222ec11d08b91fd623487f48d930f6c27c445d81e6))))) (q (q (q (ReplayFast.packedGroup 6 0x6a43be857f064a0c3423e878489f33e6c1c144ed9186236c12788430e2e3b820e6c1cd0259071e0e388c0881f322c0b58cd885671dd4159439b89de03141c142b38e3a041c44e87e50566100c3b4840f1036100c44e829b0fca100c3b4824f059e1c8439287090d821ac441b83db073604443d582d702f202fc26084f9012a13b4065801f102e1fdc14744ed8f5602fc00390b10e521fdc239828e8737093c3f287210e121ac441b87230d9a1c7c38882bb1bae40cc32b828f105231d42398d4c870b18c43858846855b303460582ac84370ddc1c241ef8c7e27220e6c63b0c7e300a0e5c7b70eca1e020ccd0a313f9036e34e80db02c709042f98f2c81b71a7420187e51d3e1d7c3b485db031201e415082d10e4a1be40e681cb0ae206843b08621035e23240cc88568093184402488cb02c6227431080db0cae197449484df0f0d058e8618f390ebe02fc7ec86c300f6029414783c51191036e2018769113a0a6c167827d0e4a068436081ef047201cc81040498c2218842018769042e395438f8049113a058c15982310536347c6068c0b04363522024c4030ed2395439286c10e3e171c15e8611038217ec468804910d61e1c7f3846305663ef432b90f1050e087463987ab0c7a18d405f80dd00f60a3c1e288c90ad21d741bb84d31dfa154c1dc85df0afe20943be40499caa1c9436082170c22186431081c11a8a351c6a481770ad203143fb8c8b01b60374147886b1f7a13b403987871a7a23dc2318355009106be7cf85db05a21c943608f60809301242a588f9190a0e6c1c68397078e350c20188bf035d23e61e48d430806390c45fc2431a1522b647888bf014226621d9c3b3115a2602303c12d01e6181a47bc1eb03e20a1c1cf45538a9a15442a98d3084bb09743c048f5841a18ec147447f88fe22ac6c148f381ea1dba478c0a3014a0eda10dc21b1da914d629a8e5491df35546d38c5303c6092a12ec2bd03e6097472a44e98b1e13a42c947d999be30f409e8d748b8b1714477460b8bce02f430585670fb20eb2477c2f51d39072601081c921d630c2476c0091de521d643a8c4106720cbc6d048d9855e0a82453c41709d239141b946778fea1f040ca884904250d6e46c88a7136e0d6c0b88a2d0cee3d8a453c8d5096a22f455690a30ff70abc09646778e3e370c8048bd28c0f04b407c89c6821b0f6c1f1810c8baf1db422c886e8a670aac3fd44979a1a387c75388a70006125a246ca99177e07d458f442782e20ede5bc894912ca12344b982d10e4a1c8c3c786ad076e259c2bc902d08de174c806867a876f175c246897312ca0b443908dcb0d2e25d4775896d1e5e25a439186ad0e3e171c5bc894908ee0f0c3f684850902109c32b8fbd0ba614cc4b787cf12d60c2c1db4533883a118c29985710c0e19dc33e453385e60dcc1b48fc71c45109e246897312ca0b443908dcb0bae1a5c4ba8eeb12da3cbc4b483c308ee1fb4241848105e61c8c356871f0eb614cc476896f08c619ec21385711f8123b6347848d12e6259416887211b96175c34b89751e5e25a4775896d05e62de44a484dd078612dc4328e370cc23cdc333868d06f2006c29281e911d714ec7434533891a25cc4b282d10e42372c2eb869712ea3bac4b68f2f12d20f0c23b87ed090612041798b79129212dc38f875b0a6625bc4328f370d1a07a46bf453388c610ac6b381110a660922246c6990bad058e08b82d1091a058a473c2971f0d139e15584e68d7b037c35e815091cb142c83548e392d216b44dc4491892227842d68a2e834f25cc0d389b691c30adc34e400fa08e001c0074789849e03cc12f476b86be00f43c442dd838207f412c818905423b1a096c76b025a1a5c5a7412d8ed604b450288e1163241245a1876b0a06140416e876b096e12d43698dcb11a6055c1c88f6f093a02648138b3291c305c44c640fd81fa3f8a46fc0fd1389237607e90c88b9703f42e548db81fa3f2a2e0c0fd0b81236607e8be691ab03f4564485581fa2152468c0fd127d233e07e8a72919b03f44fb48cb81fa2c1a433c0fd10cd232607e8be4918b03f447b48c381fa2b52460c0fd161522ce07e8b68915f03f45b1489f81fa2d6244ec0fd16f5223e07e8bc290ef03f45eb487381fa28e2437c0fd1749211607e8afe906f03f4600482f81fa2f1a40dc0fd18091fd607e8a208fcb03f45d847e181fa2e4a3e0c0fd170d1ede07e8a788f0303f4598476f81fa2d023b6c0fd162d1dae07e8b4a8ed303f45a6476781fa2a0a3afc0fd15951d2e07e8ab48e8f03f455546ff81fa2a4236ac0fd15791aee07e8a4e8d3f03f4524465581fa2952306c0fd14b1176e07e8a6a8baf03f44b845c981fa26aa2dcc0fd136916d607e898a8b4b03f452f456981fa2fda28bc0fd17d513ce07e8b6e89df03f45ce44e581fa298a203c0fd15e10ffe07e897c87cb03f458043b581fa2be21c1c0fd15c10d6e07e8be2856703f4521428f81fa2f32109c0fd1775083607e8b24832b03f4574419381fa2a7a096cb191ec61c7c6e19009167503964d080a3172d010e23b8416804f430c013823d0ebe06c402180e50c5a05ec06483a7198d03960c980810419010e01390c3047a1d7c021855d10de1632021c23d042618b40d88043041e3e345b84043847a009c10a8c85032a430c10982b5055e18b409681b102e6) (q (ReplayFast.packedGroup 6 0x2a82053ca2310922ef200cc0cd0d32029c0b0801903fa060c3408195031e3e5c3688dc3201206fa0cac0a7057e00640c180cd058e1c846e58ddb0d021a640fe8bbd056212320c1c0a7019a1a5c6ed8bbe814f00640668699014e288c0478a251f26063c16887211b9607d40c140a7819a0e0c04780cd0d3200640538031179d029e04780cd0032136c0538f9301422ed41688805116e1c7c3908725117a1b0c5e28b290eb61b4c36085ff0902120c05f815101be29743d580331efa064c3c3870708560814077419389b611c471b8123025204142ec408f8d2e033200cc019011e07fc4ef408f811e0ad40c7408f819a1a5c00c808f055e289425a90d513f9023e0478fe70f0d055e5e788d7164d023e0668f630e3e1c840478dc307de4024165408f819a1c7c3908dc31b9640241658eeb176d006606684dd0326063c0ab86990d2e006404782af032a2ca484d82d1100a2c743908b210da6372c7bc8dc11ede375404c80eb0b4218c48438fa305fa1752047c18f003203bc10982cf0e42372c369871f0eb6033434b828f0f0e063c15786d3019a2ca41f7808e851f0abc32e8b29163e21e47bc8dc11ede3754269811d01da118c04f809b0b4616a4319830f085d084e06686990ff500661098787019a1a5c07982d121aa22dc38f8723090a120425a85c70d9a2efc22e80ef08c6415c0a38a5d01ae08f400c8f2c8427033434b84dd09a21d3486a880509662f145da847107b6219424b844b089203bc088842882af03340ab86971545055e06686991542064c0c7909b152e0b4439081570da63e2c54d4157896a033439086d31b96055c0aa8f6f1baa0264075820d8b4218c428187e71c7506563fd8aa0832705c4066c1790b960334077824f0576100c167871f0e421c8c38887090d5a1ac444781770326065432b82b70a2506561278ee1105e137c2688dd702221eac68683fb08aa083433c41938b960334077824f0576100c0bc82cf0e3e1c44770882f02ee084c39087090d62223c26084df07b6127c3818195000e03140c986571bae04443d590b10e52115410e820d856e23d20c9cfbd0ba63a4c15a8192819b08340838695019a059c4328676819b100c083869511ea1e1c3128fe7043a1fd432b80cc841b100c2e5888f076a0b4439186cd0d5a22ac106863f02863ac433c420d82ee100c3ba829b041a0a3c47a88b9111e2194312879f019b189423e87870d3a3ef42898829042634640ca80c505a6033464843b5841a03e4447438382e2063a171c8df11e616d2165c697177d073e6ed8ae4837f28745df8bbd110a2a620c7c18f135e1a5c2e4418f932e063c2e481bf05760afc077894d0a0220720dfc5c9031e1a644d6802d059a3f444d18721134e372c0df82cb129906fe0c785c908e213640df80ef07b612e434c89ad093e0dec445868d1c2618c4075868504da16b41da8982837f20740b9418f8b921a644d4818f0a0217220c7c9ad05a21c846e58eeb134e3cbc4d187230d5a1b3438f875b08c617240df894d05c6063c296821d0d0a256432d85a10b5a16a44b38503106235546ba906103b6073c62988910041063e4d685c9037e2534168871f0eb61c8c36686ad0e42372c79789a31dd6269c17180ef0e4a1e3c23184db0c6218ec4c18405031e0e0c4d283d712ee0abc39383b7022216b422d8605090619bc21543d784ea0ed615789668707134c4d242e38b9212e47f0884301d618c420a83d3134a134c38342cb8e3e370c39083ef201226920ffc2bf059a1c7c6e19009153106fe26a8dc7018626920cccdcb0b5a1a2424382bd03e6221c0c1c2b113f904be0cc82b5129903be5a888af03062d9c34c8b6501de26447c983d681df22bc09782bf01dd04be0978a09037e3d8a097c12f1322060c5b384b511ae22f41da41bf8e3e370c7df8b5e83071a5c457412f82e222ba077c1711411023e0a785271b822ca2035c0ef050a01ac26f812f09a213f4047412f89be01ac11881bf01ce04ba047c0ef0266137c66b84d1081a07fc0b5808f06e20dcc22386930bea0abc0c1882b05ea419420181710175061617c8644811f335c07782cb026601ac26f84d103fe06140b5840d011e1a3c11b408f84b2172c0b884df0d2617d404782af08920f84832882b017620fc2a38e7c85970c9470c8874830709a40c1418581de07fc0b5813309be13442068cd7227206142a08e7c830b137c268800900360abc30481830c5606142df41ff8f3604ce142829a81df383c1718cd703fe0dc4077828502220b2c0998697034205c40a4838316a22d9c4c884b5117a0f5e3a683b594fa0abc58443838cba0a043898dcb0a46265c5c587631be62a1c1578b0c859720bc14288af0222068416542e399ae07fc1b880ef050a068408882e317922d9432e82810e2a1c8c5b282cf17110b8e66b81ff06e203bc14281a102221a6441788af0597197486987c083ff0a140ea840a81df335c142832510ea07542f640838106022c031836881c3045412880ef07ae038207ec38303fe233407e82e309020b2a0ffc3b50706236c46190a307fe18ec1678a0d090e07fc15a88ce876b0ed41c18865117221121dad0a307fe18ec34083e508c61a7427c87b90f4e1a1433c867d0cae196c32c8829076a0ad429586810d3a17ec31d838307ca13b4139846310ce233c16e85a70d42) (ReplayFast.packedGroup 6 0x14047c082890ef10dde05f8371147628c42e986b502f627921b6c36d06e31a64439436d86e20db41b9c2b513c90dc61b689e5142a21cc4a78697147a12d486a82af13fd0db650a89d914760b442ff8724867f3e4c4a7433d851e369a19cc4b71e150cde14e828f13b50cd62108df11a2633e2192c3250afd0ba619282e8845b0c941164333864a399218ac32506290c4e192831280330cf400c4331867e0062197c33500310cb619b801886570ccc00c432988de0062193c45f00310c761988018862f0cbc00c430d865a0062173c32b00310b8e194801885a70c9c00c42cd86720062165c57500310a762be8018851f15e400c427789be10fa13ac59d1161096e29e876a8467137c26842238d2e100a109c4b511a508461df848b07750306060887113a5030606080c3149501ee03d8018841b106444e412590b6199472e849b06f60492102c56f00de096a0ddc86d1e7d06562748148827721340ca813b027e308a0caccc9195604f460d4149894e0dcc00c40e7861a0062065c49907be3fba042c179010a00641e284e312523dcc159868108063a3414d8195029206ec065800305ee1f6c09a849d0d360832065c08500320f1427189291ee60acc34084031d1a0a6c0ca85f301961eac0738fc70c1e187c76440e7810a00641598681032a138c201829b12523dcc74681bb01961eac26285f3002e039c071849f0e0a11ec83a823b03a20812065c1bb0292032c0b582b9041a0bcc1ef869a841b11ec46e8d731b061084670420585661a041e28f4905e623746be412989c6021400c83c502520e8c102820d12521854409420d840a04a41d18395074a16f42db808500320f1410684a91251083628085810be2186c4948195093e15b40c18239006e0ae41ef847a840b04a42de85b709c21f42094c129032a04a40428019062e0c6427083c512523e9c7d1866108ca11041ae861f1e0610ea0cac4e30eba24a2094c129040a021400c83c5041a1a6430f81951d91083634c8205025208340428019078a0acc2018681053a06f427185f312523e8c0bc86231ee63a342628d4b0b0212a438288dc841b08fc3b94129840a08440428019041a0f1409482f7015e00fc1b5907b08ea0acc2018681053a174446e82e3198104a600c858104261de40948ef108d608ca109c019041a138439383e3089611d423982b308061a0414e8e0d0ba2237442f4211810a006410684e1078a06fc0c1887f07260e84219905f0e4d0836270803714a614840b74205810a00641e28fa682db3f2409a80b4810b1a640b6808483ff3bbc0798d2482db100c14d4085810a08346a04085810a08340ff4085864a0814065816d0c3a08344948ecf010a00f4267420d84220c941028d0d041a1384268421184820a7c192808b042108363108241064a022c10280cb063a0a7c10642118c42083630f8c3d200235ba102d075040a1e1c192824101160a7c192846100f630fc23e83c71879081619290750482022c14f9051024604a41028179078e01ec61e4205864a090404580ab0c42423a0ffc07b1869073e30a83aa837f0dc443a801883333fd43f04195806e14846d8418f8f02118c31d879f0a25062e23182d283070db40c5801882af0e7400c412f85ce0062087c42f091210b2077c0951015014e0f9863b08c6201c33e86790a9e195c32c85091f7a1bdc2e982231d26014c0d6408f861e1a9c1e085e10e35006600c80ef1716023c0c787c10d322e248518b0d1f260abc54340ef80321a5c3e040cda1824312047c01917021f0404784c509b61a5c5c5812f0d261a6432b8b890a060ad4543827515ae03345c284d110d619840778f13170605c423883db1c6e283c1bc8ded001202647ad887a819b00643e086971716136c097869917120ad454385ad0d26195c0668b8108c605c450790b7021e1b7c2418ffa825f033400c87c10d2e2e2c5c085d30d322e2435a82b5150d033600c8b810f82030c066408f825e006404786991711023e047812f80321f02066c171141d023e00c85fb16fe1a5c5c58171141e052c258867f011e12ec1e68b810186135c1bb84db019a04bc714849f07a61b1c3d68f2e825f136c03480650a0204bc0a4846302323392097c4d70296113c225866b07a603bc2758056819b00646508501193a11a42318b830292029e1ed8eca811f1a5c00c8b7f0b562e2a00cc0a700320af404782cd0e3e1c9438185c70e221e3c0ab80cd0f0e2efc15e85dd04ee03142998ee0819b023c0ab80a7025e063c4028bc500320af416687210da60e445da87250f1e1c7c2e380cd09b611c471b8bbf06ea17740628db9077619247ec86010ae20c2c2818535027e1684742868f0f9d055e0538019057a04bc16687211b96063c3b18dd51fa21b4c7bc80991b8203ac7b780cd02ae083477d82af1535055e00c82bd014e04bc16687211b96063c3698df30ec60e4454b82af163904be0668171011e00641688721030628940ab82af025d060e168871f1b860064882878703060ad40ff418381821ff410885d310d603ba0abc0a7144a06644ef4019803203340ab89f107060064053808f15da0b443908dcb0da61d8c8508a6f055e2b420abc019039d029e00c80cd0306033434c80cd02ae05c4053415782ae033400c81838d322baa0abc0cd0d320af4047818f02ae2f3c25a8dbd055e))) (q (q (ReplayFast.packedGroup 6 0x35146a48d4705a204dc0bb8721042e083415e82311b960ab412781ca804707ac1e283c90046100c34a84c301b6059c16887870e423f9c6e584530396436c0c74023879207ac2c583c500460a5c30881c10d2a21ac26187871fce0124168846d0e3e1c8439187030e22372c35681cb21b643644628747080e16c42d382bd00a5008e1e486210c3218440f5858b03820f142fd8c0d1a8a302c6a48d470a9a165c29583250efe1df43c1869510d604dc2f184c30f0e031415e8c8b21623d5442980d305a21b0c7ec8017081e1c7c0118075011a04540c086a284b70f240bc41eb87923a7a0eac6111f79066e34f85db0b4a3b3427240fd81fa22a209bc54d0a56179471a83248267100487f412f8a060522077c4b710fa374206ac0e7189d016644c88950846107c6714051933604bc4cc404f811630f2026c4dd1ff100a625b83db1dfe03bc24f4025986e0cbc6a74011802233f40128c2500520b3418b832f19fe008467c8cf70ac2187409b4029804a30940088cfd027e04f46568cd519ea013c67c80291a0a19cc3388d0f19fe340c39e8cd704d61bdc67681e9054209cc0e08d148053013c0128c25002233f467a813f195a00a467f836f0cea0162014c025184a004467e8cf5027a335409f8cad0052340c13590f0805301340278cf90052004467e8025184a04f466a8cf519ae33b42ad83150e72382c76c8cf706ae0082027c01119fa0094612813d19aa04fc65680e319ea013c682844705121b92027c01119fa19cc67f834b004101360128c25002233f4026804f00a233546768cf919ea335c67f86730646341202cc6291a050096012802080ab018c1ae402599ea140c01283a103820754676843502660d3467c805b06ca33fc1ac8cf70a5e15440088cfd064a066c3be8cad01aa398c68a831504e6047420e8e3919a90096099836519fe0d6467b834d19f200940e081d519da00a40088cfd00b6154418a87390e7a382c37b82ef1a2a19d4656827303d2340a012c37f02660d9467f834d19f215440f5872d1cc60154012831500b2016c66a828519d900960088cfd083e10840128d0480ab04cc1a68cf9002233f402a841d0842102c66a405582660d9467f834d19f2154418a805900aa33543bc8c8283d704cc1b28cff06b233dc297801119fa0ba417783e907d632b4681826b21c504ce0088cfd03d633e41868cff004218747ac801119fa07ac67c830d19fe0b4c67b8ddd04b600841c6824702661e1a123c4d91c6d04ce0088cfd03d633e41698cf7007a04cc1da41eb8e76018c0088cfd0ac233fc195824719ed04ce20e8011066a33f2014c01108c633f2012c28919a90046008802106c60d840128d050a02100c1ce81eb03e20a1c14d40258a0200440108363184a0d5467b802906c233fc297834919f201442a88403004a0dfc199872d1cc60c542128cd5073a04cc67a40258a0200440108363184a100c012835519ee0d2467c836119fe0bc464180d718c20c74656813919ea33541968edf01f21aec099c13303d50cb629785511c161dfc21a8324863b056406642f1802200841b18c2506c233fc1aa8cf7069233e4028855105e233542128377062a318439c8e0b1dbe3d941f48d010cde1a2c68142f18a0205ac0bb4025802200841b18e0280230d8467f8011184a0c7467c83a500220d8467f8c2500420cb467b831d19f200941c68397086204e465684ff081100961b08cff002230941968cf70d4a0dca008ccf50042004467681d51c3900461b08cff0772004466a843d19f20b8c1dd4011804244b40088cf71cde340c01083b908e2009468284370fbe0f2a012c3610cde33fa008c3b906c233fc01082e319f200940318d05036a318489683e908e200bc297829d020e004430c86f11a02382c1c082f087771d3c67b43b99c9200821dace5f19a90e9621c8cd486c333d41b08ea518490d86010836100f50e86201839d854233d21bbcebd06e704e465642ab8556069415a85b90e9a100c3c042ab820e1a5446441a58e8e0b443908dcb06e627841bb8aaf1dd62a9c1ce8a7f05561e1c32e846303490aae0b883ef076d06961ce8a7f05760ddc3a382d10e42372c5578eeb154e0dcc4f087230d5a1b34369871f0eb61c4438186790c6e18cc0b883b71b823de47b783ef01e203b404d87871dc204743f482ab1f6a0a0408780d70dea089c2cb81a4873b0ddc3a382d10e42372c5578eeb154e0dcc4f087230d5a21943c384630d320d6c2e68501073a15c42bd8a47074219e431d8a77052e3614281868f1d090e863378dd5084d0e763a382d10e42372c39186ad06e627841bb8aaf1dd62a9c432878708c61a641ad87250f1e136c33d86571f621a4a1cac5730cb619ea1bbc6970e8d0dce6ed8aa48107020c0a4437188c61e4a19fc33f14290db61478604867f0dc451d82d10e42372c439833f144e3cbc34b8a3c867f0dc451d82d10e42372c38f85c706da21cc34b8a3d06ee0cfc4ff837303ea1cac50589e50c5a28c4427838313e50dce15d8a3d06e228ec4ff90a321c20dca19fc8730d2e28f41b88a3b055e0ac419f89e486e70dcc4a74383890a12048594377817e21cc34b8a3d09b60dc451d82d10e4a1e3c360871f0b8e0db451880d301ba01cc03d83c306ee1a4c1c1823d13ca16b422d8605090a12042b883b90a020c2c0df43839a82) (ReplayFast.packedGroup 6 0x7f407e82bd058e1c8c35687250d821c846e5871f0e221c0c0f585b100a6072a06cc0bf01d2013c4328663055a3d5404c80ab01b23f1c03d858b1d91023e08680e902f2041c158869501fa02fc07d82bd058e1c8c35687211b961c2438f85c70e0621943c3811d01c204a4156810910aa1d7c3a5872b0c76134c2318485043a19f432b86590a563ef42e982270a660f040fd81f904c60c4407b808e821303a44328787009e090c40080b308fa198c084412982f2041c1588695056a060208ec17905620ad43db410d81d205e408382b10d2a03f405f80fb057a0b1c3908dcb10ca1e1c027810d023a1a2486c84b10f6e066c2318243100211f46aa411d81d205e408382b10d2a03f415e82c70e3e171c4328787009e1d7c12184630ad2134c08e819b0996174c6ac828d1f7904762fd85c1100211f46b1410d81d217ec15887fd0eee174c04c80a51f7a198c12e88d481fb03f4465410982d6062a07dc02300f63f62074c00f020d00ae36586cd0e121c8c01540b987e20cc2007c177080602e40bc869511ba17440748167208e0bbc335886b001e02fc41485d301f60424437876d01f2332a084c109117220544544109908a1ff415a86d481f71da441b80f9197903a620181790d2a174446e804f08f620246c180e90ed220dc07c8ccf02b2359463e82430c36076c3af8db704023472074c78709c6100c07480fb0ede3f4449d82bd0cae24a445440fb8f0e116420186950ba2237423d88090a2e03ec6d640e98806175c3c340b985661a04201829b11ba174423f80231af901c63cc80130415013e0b88403009e05c415a8109049a1a5412280e9017201c40948167009e04a405781710c3e1fac15685211d91042603887ee81d301c43f7804f098a01c405c82b502b603a430d824c81d31ccc249849507560bdc3f78245021205ac07482b8821305bc1d38a530532423a06dc4e3093d02e603d808b017201c6038807b0116036c1508c3481b718840b883d100e3008c36c404f8dfa013c0389047025621ac33582a1052502e61508c3c80e305c43c3807100f20a8406d80b901160c9c23e8c3e81b70a840b8807100f21e1c02787e1033607f408480db1869042603881710f02066c0c481fd0f0e1f84150804f032e33d406dc245056e063c06d40b982e201c415088e1004601e405c8c3d1f8e0d746a0861b064902e661e8fc70ea901c60b8810702e201c434a85da80e305c42d286bb0c1a12c4168878d0e55013e0b882b3009e183435d85a505521952027c1710db20a6403c825b009e01c414c807904b604341598c3d036e068c07e407182e201c43f082990db201e408e810d0f020b443908709049e0acc15a87470312228c12f86310c8203ac153887680e305c414c86d900f2047408682b304b601e433f8d41182230f411f810901720aec1678c710e3e1c9405287110d821edc06e824f017e01c482881110c26139a086c25b056622cc6a08c3d0332043411f87490ece071c3808206833313cc46186a9117504760b880790db20a643c3825b033206ac46d82c70e4a1b0408e84f31f66230a08ec25b00f2047461e840b19bd06ae44f839b023a32540b58cde8333096c1598199041a08fc084419985a21c8439187430d9a043408e8370821b0acc0d7804882131bfc24781988097078c0ec8234802b005400283db021a0ac4084402589721cca009c3630a7a16240098e1903b20094173401386c6009429c8d7906c6009429e8589062e161c00985e7042e1a3c1b180250a76162428581c12222387c716841d009634a40d586f30ea635f466f8d7f0ab2189c13c865e835706ac2ac8d7e80270d8c012853d0a761624285852906aa1cec6868e2d1ada35f46948c3d1af6325466f832f0b2e087c0098d7505da35fa1aac0250a7a162418bcd4103c60b9e6b68d6f05ce30f216bcd3d1a7e0b4c6a1417582ea365462383171b1d05d60ba832f05ce367a0bacc4d05a6314a012c1e103ca14f42c483631a9e00946aa8c3706aa155c66d8139196e13dc1b0853d03c207942c48363004a35546a7853b186e0d542ab8cdb027232dc29c850b07560bb40ac91111c3e1aac34682d702e90d8e2c4858707610d8629e850d0a1600946aa8c3705ce35448888e1f224e10c21aacc3705ce35421a6c63b0f410d2e0d28a8886470ccc5ea85af157100362858323001a387a1a4c4ad08b50d060a483ab0e1e166c3df43359a323bcc34941ef83de263a199c5ad0b562a92196c35b17f216cc55b432599de31c2191c50d05fa0df20d3c1a7076e16bc471431d939203cc178cb4501ea263a177c61110d50b7619382cd80f60512164c63b05910ab644983410ea10aae331860881f718ec26981d50046195c073832701f619e4241879c850f18ec25f82d0812f0f0c23b82f30f2a0da40a48063010202ac00b8e5b012a025a139c3790f7d09ae25e83a884b7008c1e541eb919607ac3af41af847e35020cdc2ab0fc1008e12d82b507920f14011825b04d6188420185fb05a21c846e58695033606bc3a387b721b61d7a0d7c1af11aa1e0431d82dc84d7100c31082a1041b183403c8c35056a1db430686ff032e44720f5c8c90ef615a20c0c7470f6e1d7c46784b1107504de34a84c6809313cc4598faf0ecd008e31086190c2207ac2c581c107920f142fd802305661a0426184030536)) (q (ReplayFast.packedGroup 6 0x70a12dc0b304b30ab40b94229838201541278049020e08a2127c0db009202c405681c100c60d0c1a28393048e01047078c2b08c61e1a123c1570632192a033c0db003616ec8924041838201240208066848703f40db4041820e036c2b083450a7e006c1bc84f10082063a033c1c107da022402481070382391c0a440498112012412181c10116019a024c1c10ac2164429f8069048e187c0244247863e386428f424383823bb403481c11c8e07040318e19039100ee0e0803a80c7018c614422981120522008c011045230d2120c1e5054108c619482cc82eb0dac0ba422d98ae304c05081a6844f079c0358cb4844301a46aa421f80d2350210bc0a31d7240ea10ac3e7036d01262b0804880db01b40df42138a3a432a107c50f21010836191832c83df07bc31d87f084170abc2e64185830a18bc322420782860a8c3864205840a23c405089b8840b23c455741d5826e0752001c149000606fa100c3db03db06d40f641fb8c7e18ec5f740c183d603042348858839704bc7074187987a04fc6ba417d830e072a029c53700a605f20fcc1290425057e4df815f17d907ce5cf8ba10b5a2a2a0f8c2f104b203e418e41ed826e019a0f5c821109d076611d824a81c72acc5458fe713c5011e17a816680730a5414f400d81b6384c01c80e3002d001630b813a800707643dd83db02ae04a424f800d060a011c001800483b333c4180880f0606142c2a281be83ab055c0948862833f0c9c0738d9e81ab067c06a408f81fa023a0e5c01b04e2167a0e3c68f0935007610a801c812702d405d80930311067e0cf8d9705a636820cfc0d5061a0cac6c740058252067c0028810836f036c6fc40a782ae029a0dac157009202ac44041b387b6066a0d7c15719e5029e09480a681ab36546cf82e31b4d003e06a800e810f021c00741ab8d6e003a012c025001d068e1a0800e809b013400741a1a11a003a04bc097001d067e19c800e833738840074199848e003a077c0ef001d064e0c9800e832f0814007418f8e1e003a0c4ce09001d06062e2800e8087010c007417f87de003a0bcc7cb001d05de487800e82e31f3c00741679d3a003a0b1cc09001d055e26c800e826f11c4007413588ee003a097c475001d04a625b800e823b1a64007410d89ba003a084c171001d041e1e1800e81fb13d400740fb8976003a06dc4b9001d032e78f800e8193003c25c855d1db613c42fc409185be003a044c501001d02161b7815680d3140c0074067825e003a029c6eb0459013e3ff800e8053003c26c8471005101262c980130b1900ee0a487911875008e15681be801f05dc083805308060a6c06d800f02f2013c011862508fa01ec61f90611f8e02240da803d026a0ad420b803b0f55008e0bc8107001e014c201829b01b6008c024806710523502033c04f00a641f47b98067056a01a2033c04f00ce162c0118243105a083c73f4067846205ac09a8fc9009e162c26084e3033e07b473f807f0c360574065849f1fca0df2024c1070046003c0bc805305661a04201829b01b61e1c3d580bf00ce0324048809501fa396c0d582b503020b443fe87210ba61bec3a18fbd0fba012432b83f50f01019e083840300a60a6c0bc804f00ce138c042892901a102160bc82b50806041c02980db0536013c03380d100d3014c7b9907d00460acc3408fa7010a173a033c58b00463f1c034806710a607b445f818281b7100c029829b020e0acc340800f01b605e40118d41105203de0ad881681b705e40ae817902b603dc083800f07b613842018053053605e4260849f009e01ec15a80fb0ef209d47a7866101b60e7c61a861f0c4207b4685818281b7041c159868108060a6c00782411a82187406d838d071e07c42a4908681f7100c029829b020e423c3108c3481ef05e40278107001e130427083db0806014c14d90611f8e218c002803d056a1a6c01d87ab18f220a40ea8d408077418401d810700a60acc34084030536214412085f30a2608d432b91350342319437f87b704fa1d9a074cff31fb1038603d80de81b7096c1e740d98d260b0422240d5812a0244604401d914a00741a540ab8b26004c2ca4087875a12541d5849b06f2146c043408f8f52004c2c94053820e014c0bc8163009d014e0748179020e014c3d581270242023c05580d50556208a06ac7ab01d22194011862103aa11f431282891a85023e02987ab022203a40bc82b1020e1a5407e88650f0e013c156825b01aa0a241458463011e0af416387230d9a0b740a2858b00e6060c6a088bf03d9035607488650f0e118c7de810718ea20a4074817904b6219415680530f560444260808f05a21c8c366814500e641946aa81831a0e0ff406d408f856a04da029c0e902f20ac4083869510ca1e1c05f80530eda1f94231863b011e1f84258872b0f5a1ecc27785c70d5a134c40c408f81d2041c432878700a6118c15684ef011e008c23e807b10a20352047c0e902f242c47aa8865055a041c260804f09c6023c63a86091f7a17bc2f580d91cf2397404a80d1074e06cc14a40d990f6006c05582fd1f8e060a047c10700a605e434a87e501d20ac43b6863b10ca1e1c23186570cf21e8c36080d880a703a40bc810705621a5407e82bd058e1c94360871f0e0602fc02781c110ca1e1c07d810d011e1ff40f985d30b2e08847de817f01b2) (ReplayFast.packedGroup 6 0xde0838036801b017c006408781b6021a0c4c0890311060e0838182841f041c321420d8252209a053c137014d07ce08e81f280a700d40294207823a08320f5c11d066d06ee09781ba83cf047485541e5826a429206ac36901a9023e08e808e83b304a43644105826e04120e9c1350f29074609a9078839f047428341cb82523d6a0e4c11d146d071608e858e838704744b041c1823a2fb20d9c11d156d067608e8bf8832f04dc0d94195823a29420c7c1290821062e06d860a831304744534183826a1fb20bec089044105ee0348c7a82df09ec2318119040d057603c821682af1ec462940e781ce00620a0c1730262040c14d80690fb104c6034813a81d303a40a0412b80d2369a086c41100860f7c84e40ff83be38ba060ce29093d02f6179801f1c3e223475640b9818a3f6205ac12907b62182059c08918a5000e1e68002815f020403f8016815302ec69a8157007e06f41ed81b701fd0046083801081230f6c09b807b06520a3c0ea81b518b1022e16887250e461d0436686ad08d201ec1478147017219f2037c11d173d01ae4d88ff717b5019e35c80a8807f00fc88680b4807b00f48304063811600ec0f2871905ad01561ef819a807701a404480d48023070401c820f0a1e00ec0088e470306072c0ca401180aa00ec0e08039041e0044150829f04d2216c7078089037d011e05e804680ab070402a403b838200ec02ac17b0499011e07e82da8077022401d80390382083c46c903e807700e428781c1032a083c3c881c88073070401d8047011204740358107009e05d40df853d05ee21a42c78e1500aa018c41e8067055e1e4461c8039046a034c762846903d500e614f810d00720e9c090812b042901ae0348047011200ec0df811d1ca5019e0e082a1033a3112031c1c100aa0a840e08a5080ab011c03c8107187901360448d74808f011c0e0804d0d521eac0e0806f011600ec5298d1705ee059c0c7849d00aa04bc04883690abe02cc7184055838201bc0458047009a294c17b8d17031e0de40b3803b081602241b48edb0a721fe2023c11d03820154045804d00de00ec023808906d20bcc031909502620f9c06d81c10f0e092c0c580670d221592033c0af1aad018e02a81c1212a04c4026877100760224354824b1922320464684210f0d011e0e0808b009a015402381c106ce019c283803b0382092c0314067838213ea023c539008e05740b94055838201bc01d80671c5601ac04580b300aa14e4023883f1a2e217202ac0550a0e345c282818e816716042c281e680d7019c0e08ea280cf0704033812f0115019e0e0808b038201bc026803b108201ac033824b048a294c2e1849510b9019e01d81c100de0da417a884114a6113c41a803b038201bc420912f009a1aa41b482f30f22019a035c03b038201bc1b482f3108201342908173225e0ad43c8824500cf03040e2404d838201bc01d80db00ce022c035812f009a05cc183803703a2294c227885d093a05bc1d680b3010505be30d868f03b100de17b803710821f6c15b82b504e60eaa026c08b00de04bc0ab804d20aa05ac44b88410c3614e402a404d809a05bc52982f710820eac0e788c703a60762035c08900d60704037878708c635d2035c1c100ce01ac041c11d049901ae0e0806f00ce0224045803b047e05ec086817d031205bc026806b01050626037808b0e5e14840b5884103020f520bec06f047e4254045817d0e5e148430b822b10820604283803882fb043411f808b02de01342058285010706041c581d880cf019c01e81c1011644bc82a82f50db9019e0e0806f083600ec033808906d1019e0378e2b00cd01be083808a80cf01841c582370a42063c24e83790036157c045836701221e1c18d818a80c314e41d5852106ba018411c808b00be14e40c48367038e1a3c031c18b0f0d0156283844e8093113c3c3404180d205d2007c00f1b9100ee024806f05ea070401d811d00aa0104083808300ce070403182f306860934008810702fa3a443de813a82fb07040318226810707040378063009200ec08e8055008215bc61385670a2a0bd407e8082815f03f4141406f80de159c2b580ca8107002c14f406f809200ec0b181670382047402a80410b761494037808306a2089a041c10703823f0c1268511053e0a84148879a80df058c0e08e0f08a204bc326886b0d1e132202ac561068a38c40b3403b83820154024806f015e070c0208107038200ec122808902920bd41c9827102fa15bc61382a10562414c11d403b811201bc05781c30092041c0e0814905ea0e8c31182711c9a00ea037c0490082070c057808303820934037812f1c1e30ea037c049020e02bc02081c3010605241c98fd70382093400880db044e065c707806f0ade3934748824720be1c9c73b907f02e5089e0e0824d1875020e0e08107068e0d4401b808283cf036c0f340af80920d142b081c30082041c06d81c1015e079e00d84f10b6e163a057c34f068a0c7c08380af1e92057469a40af820e0d3c29c8585068a062441f8227063e07041268c4506f602bc13b829e815f070401f80af049a31140f3817302560a7a113c37b063e0704707845104ee00fc1268226838701040248107038202c4056824f045215841a785bb107e070c707827708a1070e1a78107107e0c7c12d80ad0162041c0e08277053e)))) (q (q (ReplayFast.packedGroup 6 0x174c088830b02c9005600d8069002a00a4044802d018611a464e4029805a376c12d4015803601a41018161002a00a44358f75056207342e88d5c8053097c3bc811719be0a6c04482670261005600d80690406005412f8779022e337c158829a802b058415a80fb00ba03046e486ef019e00541588263025a07342e88ccb1b6603e4151401b805201a40178203003500be1948089005d006e0ac802d025e006c15a826300ca11a46d48163024901965d48a8d1d9a2e3a00dc0fb056a04bc0ac802d0186058400d85d300ca1ad45468469193a38fc067905905aa29ea032c02d018605845d48469193a3dd46aa401b825e056401680c302c221ac00d8ba916ba11a408b8c9d0526339200dc86b025e056401680c309ae01945468b55018e16b472c90411bda2b743718073013208cc065878f0346198430282f5003615c406c83991f450196435812f005a030c0b084690c7232746d68d551b56034c71f905904e2020c0d78fa30b063a0a017c08f067900a60318091026e076401680c3005e0bec0348029193a019c1848103194a19c464a8ca70cd60a6a014c1611c7e38a4032802880cf04dc64e8c7f027e305c64a80fd191d00be031809107b604dc0ec83e902c2063c0cb87370206056401680c3040601a41398213219e0df462d8ca11932023401783810a620ba45cb87310b5a019a031c13703b205841bd806305e641bc83d8737003e040c0b391350515018e10183db026e018a0accddb005904961628b9681c7022466740b380d202ca05ec28f024902960d3808b84c636a2036c203035500b65bc81fb01161a040b0802d036601bc7b18f9f1fce0afc7e8872103ce1e1c0e08dcb07b604dc1038063836a018c03480bc805b2de40fd808b00da0ccc05282bf005a1ebc1588b2a814b2de403681fb01161a045458b8d1b9a1d940528e9b05560a3c3d687b5054a05646e186c10e8a3dec06f83890f0e01cc245812f203604c2036cb7903f6022c3408161043e038c1ed806d0121038e10f80e301161a040fd81f315161e1c034846305722c443f1863b02de0a3c13780eb0132079215cc2b116f109be3428e990f5a0a94872421f81c6022c0fd8b991dd61ed43c7868103e63c4c32b87970195038e5bc81fb0116058415f8f631fa21c843928dcb0f1e038c55890e105622cda071c20706da16b404880e2840f1a0408382f3026a081c39b810304d609bc0b34207826a0bcc08381d1082e20fc31885a10d0907ee15a8b788117080c73a89c101160ad455c419d847a0882045c2031cea05845d089c1033a3d8c39087250e863f9c3c381fb0bfe29940fe8ba1011604bc10f8069040e0bcc83d80970e6e01fa103c1fd040e098c5ea8d79014a0e1a10fc069043e0ae410382631ab10ae61ed812f20de41ec121810104ee07a2036c2f320de41ec036873704f6059a0fdcba11cea27047f38787011604bc0fe8bef057a0ae40fd8262857b2e8473a89c11fce1e1c0fe820703f7022c0838bef08d204bc15885d1167a07ec6d642b988d201a46d4408b833a022c0488bee856f01ec0a342939c7e41620b1c16305250ace0f38b97151226641628f6a8557098c0b1817a85532a540d585af02f50a4e0f38293047d000e0da8002854f110c121826082931e1c0348148833f12942d581f0827b32846d4816b19ce04f47ec415790ca002a0a4c32700f610740ab819e80930164024406d81f60de4120405f820e017c0a481bf05ee110c121801680bf017c036411d856a020a07fc31900be05d207ec11d01fd02d607e80b4800704740014011823a0042048c11d0121080608e820084170474105422d823a08b2053c11d014d06d608e81b482bf04740af40d981fa0362099c0fd02650a8e08e8802839b04740e642a1823a23ba14cc11d0c0d069e08e81a6831704740c54295823a2392149c11d0c8d011e08e8046851b03f4441428b81fa20e2144c11d0b7d0a1607e880c850703f4761403381fa00ca13ec0fd1e0509be08e826e84f7047483b427981fa40ba13ac11d0ac509ce08e8eb683af04740eb4271823a37d2134c0fd0899098e08e85cc84bf04743e3425d823a2df212dc11d174d093e08e8abe849b0474601424b823a271a124c11d1489091e08e89f8848b047450c412d823a04b2120c0fd093d08fe08e8a92847304745664237823a27aa115c11d133d08a608e89d0844f04744a941ed823a09220f3c11d06b506ae08e8bb2818303f406041638b5e226a054c0691af1021683d8159015101fe0b3827302c50186083807f010601840e24063823a06ac0318085222201020dbc11d03570f6c0ea81ec817b03f417e83db1c6e07540db8379037e0ac447688390179021607e83350109018e3d880628157047405540c9a0c205ca005c0c90015036e285853b1f85002e07e82f3020e1f0c34982db001619a440985bb0a7606aa064c11d05e6041c10180db056a05cc156804f06d20324157810d0482079c29d846683970f6c7de8835039623aa10bc7ab02e502c605880ad002e098480340af81fa041c40982ad205e05d40578fc7038a0d740c0421585ca0cc20cfc069033d049603480891b4d033e097866b019e395c8038e76819f03f409780db040621ac06780d3042a04941c54215820e0bd40c0800f0345083e09a820e82cb135c0b2401d875600720c2c1350309) (q (ReplayFast.packedGroup 6 0x1c9436087210da600cc41a81810132019c0a8401b802a00b40318805067e006416887210da60e44392878f1b9600cc7de85d30c02180c2d085710af6006c22a84630ce619d43c38dd50f9a01a45ed8a67016238f46af8db503be017c043401b802a018c1688805067e1c8c36687210da600cc0a7801b022205140a1806b1ef201b615781f080d7035c0b5802e807f00b4019814f055e067a00dc015005a018c16887250f1e201419f8fbd0ba6180c39086d307221b040a787ab003601a404480bf009236bc6aa86c301ba19bc11780990272062c0354019802a00b40318805065202f400c8071015600fa031c01500c601b450d8033005a053c03e812f174202141ed886503b2024404a80a1051a11e403480a301ca0abc14d80ef1df231c2051c865025e41ec83781e90395028600a809100da05ac50d4091802a053c0368a1b00c601f45d0808510ca1eac0348123012241ec83781930f9242740f4908e812300540368a1b00fa00cc0318ba1010a21945ae83db025e053c5cb82af09662c6c1c2820c810b053c019806d00c601f45d4846901ea04bc042810719920236157810a810b03d4234806300fa04bc0368033029e03945cb815302ba1b5c52d86c1207a0674571407d8f0e01b403e8085175101f6036803300fa0232042c06d17421e1c0318033026a02140058b5d08ba0232042c01500da2e8450d82ad0f0e118c019814f01ca2e5c042808d855e2c6a042c4b3043207fc36b80730e8a086c03482e502e901be6ba87c51aa9018e00a806d1436018c016406d806601b4016909b21460abc587406da09201b410790a316260abc019406d805a01961948045811e02f201fcfbd067d00ce00a802d029e00cc01f804521363e4c15989dd041e018e194805d80ca02f2022c03f006600b40a78a9500ba0114083813505e6018c03981a31a6a02147a44063805a00cc54a805d007e0114050806308c61e1c83d80eb0d79018e0168033152a017401f804501420bcc09a81071aaa1af462980830f8a03ac0f1907b102638f2022c02d00662a54050803f051e0ca403d80e101221afc3c3873f01ce2e8201fc033005a011401f805d84c6053c05d80a11f260aa4159403f805a01140508033029e3e4c5d4846901ea3e2436b86c101c2041c0448c77007e3322022c033151a412454a403385a21c8439286d30d820114050833b00ce0224016880500c6017416887210da60e445ed804512722d1439280a10676053c00a86c101c2041c19f85ff01be31dc01982211aea299c0398ce50f8a0a5c0f0827d02da0f8c02f406380d20b4439086d3029e1c8c35687250d82011405080e1067603ac02980bb00c6019e09f80de80c704d463b4053820e0bcc0e8907b02e6010c41f87870c6209ec23186790b324032022c01500ba0b4439086d30722201456089ed034a019c22a846306521e1c179810710ca41ec8378a8503d201140318d6d00a60082033c019026a0bcc08382211aea1f140414019805a0b4439186ad0d9a1c943a0828f00f608c404880190cf610943c3405d805a0b4439086d307221c943a08dcb096a3e4c6e08f791ede1a1c0d280eb01321684318805d0306421c147832900f6085202ec015005a0b4439086d307223e4c0d284b51b961a1c3198f6f0b4616a42d08f79013602646e080ed01e21c8c366871f0eb6201419f884b156200c40888231020e059c17b8025074e0984540878708c61974187810e80631eac05f8fd9027204fc00d402d805a080c033805d00da0934018824e80db12bc7c486db0f723bac45e823880cf080c016825b209206aa02ec05d040600b40a782af025a174408581cd0532428c02b824d08d201f4667812f0f0d017601686cb0d9a1b4c3918f8905a2096a02dc12f0d5a1d5c1fb83d321ba09a202bc329056d00b6016805d025a428c10189390472016c0a7817300ae04d486a84b302ae079a02ec20300b6053c0b98057026a00b4432878708c60b4439086d30722079c08382f3041e002c11c805d01420cec0ca80eb18d241a40c4400b826a002a02ec297026a08e419d8d4301d607b40c288e7036205ac11d405b805a016c0c681e680b701740a7817300ae04d401682f300b60b3c39186cd0d5a019c3c383db03320414121865307b1019e7f0884301d618c4021405b80ae083c02d405d80ae04d4016812d2146017408382f300b6018e15d82cf05d61c8404c870903ee09aa02ec02d025a428c0f383910da61c84167805b8406097202bc14f065201ec02d81e700d2028c044805680b702240a7817300b6018c02e87b10076019603880ab1f79018e0a7817300b60bfc064805d80d20ab404781be80b70f6c02d82431115016e09b81b680af31dc05b8c52805b0224016832900f6000c0a4806e800704a40ea813707b609040018201071a314a001c13707b6000a016c02d041e01b2016c1e707221b6c3dc820303561d94851823f00530abc09640159cea2de400a878702c2118c014912b005a030c017c08900d23272014c7870232118c00dc08900d2339200ac02d0186135c0a5841d003600541f481d900c60dd40f3802904be0b0c72c81170dc61b846e186e71dba1abc36687150e3e0c2c1de823102e2155432b87d3050209fc096805b04ae09541118315059e1ce40d5814d00ad00a609b802d018619ac435828302e2) (ReplayFast.packedGroup 6 0x2752007c015003200a40108001000a252c007801113aa0bcc083813500dd003e17981d3026a003c18f8037005e20cc83f8279002e0ad4030402980320ca400a80450489008600a8019000a008200cc17300320b44392878f0002019410180290056056c83d402b802a0ac415a84910c02174c07b80ca80531e1c2318069002a0ad400c800100ca04d410180290922022a014c13505e600aa00cc203002a001411382b1002a00640f38249000a089c000812d0c760ad411b82d105921c84391825f1b961b3434285b10b4e081c194807b0462087414381110cae0a740f582cb02f200a43c382470cb2109406581b1035217dc75380891a5d00a600a80b90391006600a8005044e09247cf82b5046d000600a80050406006419f80010052005416887211b963bac15889548053005400c8001000a0ac44a54001802a00a400c833f0406001426680010043252c15a8456800300542348001095600fc1248a0705a203e40108064805300541018019005213341bf833f0062000600a8001049222e40964001802a11a4168852d00ca1c8439186fb0e12047c6e586cd0d5a3bac33e881f140e15cc2bb80f90a321ac4132814704a2094c738803500ea1cb439a80010d421bb404e8e60806300541018019005213342e8833f08d2286c4fd8245095a11641a68787051e041c0978dac8053005400c833f040600140148955007e252a014c2b5002a006419f8203000a0ac41db895512960d241134019821200a41018005076e00c4019803905a21c843928dcb0f1e17fc00c85ad06923e7c22d81f50d0a180430289b112ba12844c385d30ae219d4083817d1f7a02240128e8500de077c14b8289052a150c1cc80d90cd900660448029000a0edc018820300722724234817d05a21c942ff8963006600940ef81e10086041c03781bf05ee006415382ac8087069c13180bb040a05ea01cc005005200c4101899b000a0edc4d08eeb0f6a1e3c2d68601201e001478989a080670194018c203000a08ac125803f045100a61018005021200cc014832900f61fcc02b808f017a0224125822905323f4c0af825f05220522014c033040600140848031049608a445c8028806300c408380330406001408482d10e4a1e3c021846308d21e1c3628039055e07bc2e8829b0cd636d201cc1071afe199c330868f0b7600e43e18e870b062572021c033000a0424168871f0b8e00c40838051011226ec0028025044203f4059807912ba078411e81bf008625e2028c03305a21c846e58eeb0112080c084803100660b4438f85c700a2041c00282211aea03f4059807912c607840114051820e001409789c1004a088407e80b300f2258c0f0823d037e25fc021c30b0bba031410840338062080c00281091336268423486390066010c083812f1b5a0abc2e84043800a01741154033821200144cd820313421e1c22c82af130100c6084808d040600140848033008627242348030808700fc4d88169049500fe7ce8eea806700cc10180050212266c234808d007e0abc1d9403f9336268431c822b133216ac34187b30eae0fe4028812f199e09d46664033821202343c38463021200c61578203000a07bc2e880e307660a640f8819f209a0b42016c9570386256c0b4896280573554037811c804b01a4026402180560fcc39181430eb20444866805b0f0d001610180048037118c0ba80590fb214f40e781e11aa9006609d81b90fb10016016814f0066018c16887210da6006400d8135000a054404c80210f0e0f6c012810705e641ec837824302e6028c432847903d205ac006908e804b0054010878700c600b416887210da600140aa8481090a054404f8dc100360e4439186cd0e121c7c2e3803303fa28bc4818865055e2f545b58b3501d209b43c4863d00f2035c73083bd0dda0b62010c01500c600b416887210da600140aa84830902054404f809b1b82006c00c83910e461ab4366871f0eb6171c3818033029e107423183951fc2050c82b81470236045403980d7004228bc4818b6b14c21a8c01386f10e722bcc0d68383044a0c4c2e986b28043096402740058032006c09a8033029e03ac002810705e641ec0bb81d102e60154021883f015a0f7406d84a3015e032a002c0f300c60b4439086d30066053c00282af05c1001607680f101d6006400d813500c600b416887210da60e4439186ad1b961c7c25a8f790d121a1c0fc817f013618c41ef87870086118c1ca802100e601d409c80d7004a19ec095865703ae0d5c00288b4804b1d6c2fe866f209e043c189873911d21a8a010c06305a21c8400d817f0f0e1c8c366814f1f6a04447ec80bf042d006e00a802d00c6201419f801905a21c8c35686cd0e421b4c01981fd029e006c32b805f0cf615ec2bb803f020e00944958a67006203a40a1815100ea01dc04d8067004239843748001022604545ba866b0f0d019e0c8810b196e076c65f4031829e01b2012c015003200b403182d10e461ab400d865700be19ec01f81070aee15cc10e8805067e1b343908dcb0da61c7c25a8f791b821a242d186330132026c04f80ed006216842fe8167004a044417b814504c201d406b8787209e242c1d7403f80c60b4439086d30722372c402803e80bf018c16887210da60e446e5880500be00fe5ed84b51b8200fc344405f88c61e1c00c806305a2))) (q (q (ReplayFast.packedGroup 4 0x1fa004c00f0006000409a800710ca1e1c23182f30f56049c0088121001a0022008c1071e91003608381350fae427414b8d748013001c00787ab024e0444000800310ca002c17981070f0e118c101813500a61e94367814500e63d22003c0050002003c001800700120bcc0838135001a0a7c15687d4801b003c0008003000e0014004878708c6041c09a8d7480130bcc083813507b60764837907b04860de40f4800d02d60a340d081af038e06ec32b800906321494329853b01a2059c74381bd041208ac096825f114208d2006c3db04861eac0c9800d0f92423a003c001000604d400780070f0e0ab42318069004a0a7c0be81e103be06fa003c2030002000c09a800f0252076400a829b00d2004405a8081002e42743288007050a071c02582131d11005e0cb80ef0f1605c200ac0010406029c00282af034e02a40008003001e080c15780bb000a069c1db80a7026a0a7c034817b115a04f46ac80d703be08b2001c00f000601ec19480b3011e00f47e3803b0642344c7de400380f60ca400180008023003c14d81870fb232fc0b580cd211d003e1018015000a00644a58001004200a409a810705e6003c231878703b20f6c0cb837b0202007c13b80ff08260502007c015000200840148019000a252c0838135048a003c6d3857b012e) (ReplayFast.packedGroup 3 0x3a02006c0090002003c00388650f0e118c1018003026a001400682fb00263f1c1ac8ddd20aa029401380d1008e088404a81df02663a22009c00f0002001c43282ad0f0e000c09a806902d6006c0df400d801e00040038865055a000c09a8041001a003c000800710ca0ab400181351f8e01a4005400d801e00040038865055a00243c384630406000c09a8005001a01cc034816b014a012406a868f0cd215c40e290c30541004609a8129021a427432783dd033500360078001000e21941568003026a0102005c0d502ea004c29d85e9082d0026000800f000e219410180030016002415682f3020e04d402780d51112)) (q (ReplayFast.packedGroup 2 0x14004800b1aaa080c008802d010601e446c8c3e8023003c0008003026a001c432878708c601a46aa81e10099002e03487ab024e04841018135002609e41af8353001600440e2820b03ba02040f182af01260072009c0690f56080c4328135055a029409580d510820be452982af004e011c110864f03be) (ReplayFast.packedGroup 1 0xf0212003c0008005000604d400388650f0e118c004800d00d2002c0118001000604d4006800f000e21943c3846300d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24556 : (runProg 6 (evenMask 217) (s24556,get4 s24556 0) p24556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h40 h60 h64 h72 h76 h80 h94 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u128 (R u94 (R u80 Z1648 80) 94) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s24556 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4202,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,Z5241,Z1114,Z1114⟩,⟨Z2170,Z5845,Z2170,Z2170⟩,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨Z183,Z4436,Z183,Z183⟩,⟨(R Z1384 u28 28),Z5447,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2297 45),(R Z7056 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3158⟩,⟨⟨Z503,Z4607,Z503,Z503⟩,⟨Z1759,Z5572,Z1759,Z1759⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z7507 u24 24),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3534⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5116 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1943,(R (R Z5709 u96 96) u103 103),Z1943,Z1943⟩,⟨Z2660,(R Z7712 u28 28),Z2660,Z2660⟩,Z3817⟩⟩,⟨⟨⟨Z35,Z4246,Z35,Z35⟩,⟨(R Z1169 u24 24),Z5272,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2198,(R Z6767 u24 24),Z2198,Z2198⟩,(R u128 Z2886 128)⟩,⟨⟨(R u8 Z261 8),Z4495,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),Z5469,(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨Z2329,(R Z7147 u40 40),Z2329,Z2329⟩,Z3318⟩,⟨⟨Z550,Z4651,Z550,Z550⟩,⟨Z1815,Z5610,Z1815,Z1815⟩,⟨(R u113 Z2517 113),(R (R Z7570 u24 24) u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3615⟩,⟨⟨Z936,(R Z5146 u96 96),Z936,Z936⟩,⟨Z1968,(R (R Z5730 u96 96) u103 103),Z1968,Z1968⟩,⟨Z2734,(R Z7770 u40 40),Z2734,Z2734⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4330,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1234,Z5301,Z1234,Z1234⟩,⟨Z2229,(R Z6833 u28 28),Z2229,Z2229⟩,Z2965⟩,⟨⟨(R u8 Z308 8),(R Z4531 u96 96),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u29 Z1564 29),Z5492,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),(R Z7245 u28 28),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3395⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4702,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1845,Z5633,Z1845,Z1845⟩,⟨(R u113 Z2553 113),(R (R (R Z7635 u24 24) u28 28) u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3656⟩,⟨⟨Z989,(R Z5170 u103 103),Z989,Z989⟩,⟨Z2003,Z5768,Z2003,Z2003⟩,Z2774,Z3946⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4380 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1329 u28 28) u30 30),Z5388,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u12 Z2251 12),(R Z6947 u24 24),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u127 Z3037 127)⟩,⟨⟨Z429,Z4571,Z429,Z429⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5537 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2421 109),(R Z7350 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3463⟩,⟨⟨Z724,Z5084,Z724,Z724⟩,⟨Z1861,Z5666,Z1861,Z1861⟩,⟨(R u113 Z2604 113),(R Z7667 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩,⟨⟨Z1033,Z5213,Z1033,Z1033⟩,⟨(R u109 Z2121 109),Z5805,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2806,(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4215,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 Z1135 94),Z5248,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2177,Z5864,Z2177,Z2177⟩,(R u128 Z2868 128)⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4444,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1396,(R Z5455 u96 96),Z1396,Z1396⟩,⟨(R u45 Z2302 45),(R Z7099 u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z507 u76 76),Z4616,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1763,Z5588,Z1763,Z1763⟩,⟨(R u49 Z2505 49),(R Z7516 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3564⟩,⟨⟨Z894,Z5121,Z894,Z894⟩,⟨(R Z1948 u40 40),(R Z5713 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2670,(R Z7721 u28 28),Z2670,Z2670⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4270 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1173 u24 24),Z5279,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2211,(R Z6798 u40 40),Z2211,Z2211⟩,(R u113 Z2921 113)⟩,⟨⟨Z272,(R Z4514 u96 96),Z272,Z272⟩,⟨(R u29 Z1476 29),Z5475,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),(R Z7176 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3328⟩,⟨⟨Z556,Z4660,Z556,Z556⟩,⟨Z1821,Z5615,Z1821,Z1821⟩,⟨Z2522,(R (R Z7580 u28 28) u40 40),Z2522,Z2522⟩,Z3619⟩,⟨⟨Z958,Z5151,Z958,Z958⟩,⟨Z1972,(R Z5736 u96 96),Z1972,Z1972⟩,⟨Z2745,(R Z7798 u40 40),Z2745,Z2745⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4338 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5322,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2236,Z6841,Z2236,Z2236⟩,Z2991⟩,⟨⟨Z340,(R Z4538 u96 96),Z340,Z340⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5499,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2381,(R Z7265 u40 40),Z2381,Z2381⟩,Z3432⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5058,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1849,Z5639,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R Z7639 u24 24) u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3679⟩,⟨⟨Z1005,Z5176,Z1005,Z1005⟩,⟨Z2073,Z5775,Z2073,Z2073⟩,Z2781,Z4130⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4402,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1346 94),Z5406,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6975 u24 24),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,(R u127 Z3043 127)⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R Z4589 u103 103),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1733,Z5546,Z1733,Z1733⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7375 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3488⟩,⟨⟨(R Z748 u16 16),Z5093,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1865,Z5675,Z1865,Z1865⟩,⟨(R u113 Z2614 113),(R Z7679 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758⟩,⟨⟨Z1037,Z5217,Z1037,Z1037⟩,⟨Z2136,(R Z5817 u103 103),Z2136,Z2136⟩,(R Z2813 u63 63),Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4227,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,(R Z5259 u96 96),Z1140,Z1140⟩,⟨Z2183,(R (R Z6501 u28 28) u40 40),Z2183,Z2183⟩,(R u128 Z2874 128)⟩,⟨⟨(R u65 Z221 65),Z4451,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1409 u89 89) u95 95),(R Z5459 u96 96),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨(R u45 Z2312 45),(R Z7111 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z512,(R Z4627 u103 103),Z512,Z512⟩,⟨Z1783,(R (R Z5600 u96 96) u103 103),Z1783,Z1783⟩,⟨(R u113 Z2509 113),(R Z7540 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3572⟩,⟨⟨Z920,Z5128,Z920,Z920⟩,⟨Z1956,(R Z5719 u96 96),Z1956,Z1956⟩,⟨(R Z2678 u124 124),Z7734,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4294,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,(R Z5285 u103 103),Z1193,Z1193⟩,⟨Z2217,(R Z6810 u40 40),Z2217,Z2217⟩,Z2946⟩,⟨⟨Z292,(R Z4520 u96 96),Z292,Z292⟩,⟨(R u94 (R u93 Z1532 93) 94),(R Z5481 u103 103),(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,⟨(R u45 Z2337 45),Z7212,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3337⟩,⟨⟨(R Z560 u76 76),Z4675,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1828,Z5620,Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z7601,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3635⟩,⟨⟨Z967,Z5158,Z967,Z967⟩,⟨Z1976,(R Z5745 u96 96),Z1976,Z1976⟩,⟨Z2752,(R Z7805 u40 40),Z2752,Z2752⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4344,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1260 29),Z5353,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2240,Z6850,Z2240,Z2240⟩,(R Z2995 u124 124)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4548 u96 96),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),Z5511,(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u45 Z2386 45),Z7284,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3451⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5067,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1853,(R Z5653 u96 96),Z1853,Z1853⟩,⟨(R u49 Z2578 49),(R (R Z7652 u24 24) u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3688⟩,⟨⟨Z1021,Z5188,Z1021,Z1021⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5790 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2786,(R Z4146 u96 96)⟩⟩,⟨⟨⟨Z139,Z4422,Z139,Z139⟩,⟨(R Z1357 u89 89),Z5425,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2269,(R (R Z6984 u28 28) u40 40),Z2269,Z2269⟩,(R u60 Z3055 60)⟩,⟨⟨(R u12 Z470 12),Z4598,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1737,Z5554,Z1737,Z1737⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z7493 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3500⟩,⟨⟨(R u80 Z807 80),Z5097,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1869,(R Z5683 u103 103),Z1869,Z1869⟩,⟨Z2628,(R Z7698 u28 28),Z2628,Z2628⟩,Z3762⟩,⟨⟨Z1041,Z5225,Z1041,Z1041⟩,⟨Z2156,(R Z5823 u103 103),Z2156,Z2156⟩,Z2820,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4236,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1160,(R Z5264 u96 96),Z1160,Z1160⟩,⟨Z2187,(R Z6752 u24 24),Z2187,Z2187⟩,(R u128 Z2880 128)⟩,⟨⟨Z247,(R Z4470 u96 96),Z247,Z247⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5465 u103 103),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2318 109),(R Z7129 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u12 Z519 12),(R Z4635 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1800,(R Z5604 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2513 113),(R Z7544 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3589⟩,⟨⟨Z931,(R Z5139 u96 96),Z931,Z931⟩,⟨Z1962,(R (R Z5725 u96 96) u103 103),Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z7745 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1199 u95 95),Z5293,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2222,(R Z6822 u24 24),Z2222,Z2222⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z296 u72 72),(R Z4526 u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R u94 Z1552 94) u96 96),(R Z5486 u103 103),(R (R u94 Z1552 94) u96 96),(R (R u94 Z1552 94) u96 96)⟩,⟨(R u109 Z2357 109),(R Z7231 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3375⟩,⟨⟨(R u12 Z567 12),Z4688,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1838,(R Z5626 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2549 113),(R Z7609 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3644⟩,⟨⟨Z984,Z5163,Z984,Z984⟩,⟨(R Z1999 u40 40),(R Z5762 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z2764,Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4352,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,(R Z5368 u96 96),Z1307,Z1307⟩,⟨(R u12 Z2246 12),Z6863,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u60 Z3002 60)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4563,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5533 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),(R (R Z7332 u24 24) u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3456⟩,⟨⟨(R u80 Z708 80),Z5078,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1857,(R Z5658 u96 96),Z1857,Z1857⟩,⟨(R u49 Z2590 49),(R (R Z7662 u24 24) u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3715⟩,⟨⟨Z1025,Z5201,Z1025,Z1025⟩,⟨Z2107,Z5798,Z2107,Z2107⟩,Z2793,Z4151⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4429,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1380,Z5438,Z1380,Z1380⟩,⟨(R Z2290 u76 76),(R Z7010 u40 40),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R u12 Z475 12),Z4602,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1752,(R Z5561 u103 103),Z1752,Z1752⟩,⟨(R u80 Z2476 80),(R Z7503 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3512⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z5108,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u109 Z1905 109),Z5698,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 Z2645 60),(R (R Z7707 u28 28) u40 40),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3773⟩,⟨⟨(R u29 Z1056 29),Z5231,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2160,(R Z5833 u103 103),Z2160,Z2160⟩,(R Z2836 u103 103),Z4183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4206,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1117 u24 24) u30 30),Z5242,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2171,Z5848,Z2171,Z2171⟩,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4438 u103 103),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1385 u28 28),Z5449,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2298 45),(R Z7083 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z504,Z4613,Z504,Z504⟩,⟨Z1760,Z5573,Z1760,Z1760⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7509 u24 24),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5117,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1945 u40 40),(R Z5710 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2664,(R Z7715 u28 28),Z2664,Z2664⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4247,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1170 u24 24),Z5273,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2199,(R Z6771 u40 40),Z2199,Z2199⟩,Z2889⟩,⟨⟨(R u8 Z262 8),Z4498,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u29 Z1473 29),Z5471,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R Z7148 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3319⟩,⟨⟨Z551,Z4655,Z551,Z551⟩,⟨(R Z1817 u103 103),Z5611,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2518 113),(R Z7571 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3616⟩,⟨⟨Z941,Z5148,Z941,Z941⟩,⟨Z1969,(R Z5732 u96 96),Z1969,Z1969⟩,⟨Z2736,(R Z7774 u40 40),Z2736,Z2736⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4334,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1240,Z5305,Z1240,Z1240⟩,⟨Z2230,(R Z6836 u28 28),Z2230,Z2230⟩,Z2979⟩,⟨⟨(R u8 Z309 8),(R Z4534 u96 96),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1565 29),Z5494,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2363 109),(R Z7249 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3397⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4703,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1846,Z5634,Z1846,Z1846⟩,⟨(R u113 Z2554 113),(R (R Z7636 u24 24) u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3672⟩,⟨⟨Z992,Z5172,Z992,Z992⟩,⟨Z2067,Z5769,Z2067,Z2067⟩,Z2776,Z4122⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4390 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5392 u103 103),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6951 u40 40),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R u127 Z3038 127)⟩,⟨⟨(R u65 Z434 65),Z4572,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5540 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7362 u40 40),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3464⟩,⟨⟨(R Z745 u16 16),Z5086,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1862,Z5667,Z1862,Z1862⟩,⟨(R u113 Z2605 113),(R Z7668 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩,⟨⟨Z1034,(R Z5214 u103 103),Z1034,Z1034⟩,⟨(R u109 Z2122 109),Z5807,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2808 u63 63),Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4219,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1137,Z5251,Z1137,Z1137⟩,⟨Z2178,(R (R Z6449 u24 24) u28 28),Z2178,Z2178⟩,Z2870⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4446,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1406,(R (R Z5456 u96 96) u103 103),Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R (R Z7107 u24 24) u28 28),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z508 u76 76),(R Z4621 u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1765,Z5593,Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R Z7523 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3566⟩,⟨⟨Z906,Z5122,Z906,Z906⟩,⟨(R Z1950 u40 40),(R Z5715 u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2673,(R Z7724 u28 28),Z2673,Z2673⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4272 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1180,Z5280,Z1180,Z1180⟩,⟨Z2212,Z6799,Z2212,Z2212⟩,(R u113 Z2927 113)⟩,⟨⟨Z282,(R Z4515 u96 96),Z282,Z282⟩,⟨(R u29 Z1477 29),Z5476,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R Z7180 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3331⟩,⟨⟨Z557,Z4665,Z557,Z557⟩,⟨Z1822,(R Z5617 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2523 49),(R Z7582 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3620⟩,⟨⟨Z959,Z5152,Z959,Z959⟩,⟨Z1973,(R Z5738 u96 96),Z1973,Z1973⟩,⟨Z2748,(R Z7799 u40 40),Z2748,Z2748⟩,Z3868⟩⟩,⟨⟨⟨Z88,Z4341,Z88,Z88⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z5332 u103 103),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨Z2237,Z6842,Z2237,Z2237⟩,Z2992⟩,⟨⟨Z343,(R Z4539 u96 96),Z343,Z343⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5501,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2382,(R Z7269 u40 40),Z2382,Z2382⟩,Z3433⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5062 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1850,Z5643,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R (R Z7640 u24 24) u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z5178,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5777,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2782,Z4134⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4403,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1349,Z5410,Z1349,Z1349⟩,⟨(R u60 Z2259 60),(R Z6977 u24 24),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u127 Z3044 127)⟩,⟨⟨Z459,(R Z4591 u103 103),Z459,Z459⟩,⟨Z1734,Z5547,Z1734,Z1734⟩,⟨(R (R Z2458 u16 16) u64 64),Z7381,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3495⟩,⟨⟨(R u80 Z755 80),(R Z5094 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1866,Z5678,Z1866,Z1866⟩,⟨(R u113 Z2615 113),(R Z7682 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3759⟩,⟨⟨Z1038,Z5218,Z1038,Z1038⟩,⟨Z2150,(R Z5818 u103 103),Z2150,Z2150⟩,(R u127 Z2815 127),Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4231,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 Z1141 94),(R (R Z5260 u96 96) u103 103),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2184,(R Z6723 u40 40),Z2184,Z2184⟩,(R u128 Z2875 128)⟩,⟨⟨(R u65 Z227 65),Z4452,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1410 u89 89),(R Z5460 u96 96),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u109 Z2313 109),(R Z7112 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨(R u12 Z515 12),(R Z4630 u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1788,(R Z5601 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2510 113),(R Z7541 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3574⟩,⟨⟨Z921,Z5132,Z921,Z921⟩,⟨Z1957,(R Z5720 u96 96),Z1957,Z1957⟩,⟨(R Z2679 u124 124),Z7735,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4296,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1195 u85 85) u95 95),(R Z5286 u103 103),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨Z2219,Z6811,Z2219,Z2219⟩,(R u60 Z2947 60)⟩,⟨⟨Z293,(R (R Z4522 u96 96) u103 103),Z293,Z293⟩,⟨(R u94 (R u93 Z1533 93) 94),(R Z5482 u103 103),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,⟨(R u45 Z2338 45),Z7224,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3339⟩,⟨⟨(R Z561 u76 76),Z4678,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1832,Z5621,Z1832,Z1832⟩,⟨(R u49 Z2529 49),(R Z7605 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3639⟩,⟨⟨Z970,Z5159,Z970,Z970⟩,⟨Z1989,(R Z5748 u96 96),Z1989,Z1989⟩,⟨Z2754,(R Z7809 u40 40),Z2754,Z2754⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4346,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1261 29),(R Z5355 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2241,(R Z6856 u40 40),Z2241,Z2241⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4556,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1659,Z5516,Z1659,Z1659⟩,⟨(R u45 Z2393 45),Z7290,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3452⟩,⟨⟨(R Z693 u16 16),Z5069,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1854,(R Z5654 u96 96),Z1854,Z1854⟩,⟨(R u49 Z2579 49),(R Z7653 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3699⟩,⟨⟨Z1022,Z5194,Z1022,Z1022⟩,⟨Z2083,(R Z5792 u103 103),Z2083,Z2083⟩,Z2787,(R Z4147 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4426 u96 96),Z141,Z141⟩,⟨Z1360,Z5426,Z1360,Z1360⟩,⟨Z2270,Z6994,Z2270,Z2270⟩,(R u60 Z3060 60)⟩,⟨⟨(R u12 Z471 12),Z4599,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1749,Z5557,Z1749,Z1749⟩,⟨(R u80 Z2470 80),Z7494,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3503⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z5098,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨Z1870,Z5687,Z1870,Z1870⟩,⟨(R u60 Z2633 60),(R Z7702 u28 28),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3763⟩,⟨⟨(R u29 Z1044 29),Z5228,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2157,(R Z5824 u103 103),Z2157,Z2157⟩,(R u127 Z2822 127),Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4238,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,(R Z5266 u96 96),Z1161,Z1161⟩,⟨Z2188,(R Z6756 u40 40),Z2188,Z2188⟩,(R u128 Z2881 128)⟩,⟨⟨(R u8 Z249 8),(R Z4471 u96 96),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z5466,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2319 109),(R Z7137 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u12 Z521 12),(R Z4642 u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1812 u103 103),(R Z5606 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2514 113),Z7546,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3591⟩,⟨⟨Z932,(R Z5141 u96 96),Z932,Z932⟩,⟨Z1963,(R (R Z5726 u96 96) u103 103),Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z7748,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1200 u85 85) u95 95),Z5294,(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨Z2223,(R Z6823 u24 24),Z2223,Z2223⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z297 u72 72),(R Z4527 u96 96),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1554 29),Z5488,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),(R Z7233 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3392⟩,⟨⟨(R u12 Z569 12),Z4694,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1840 u40 40),(R Z5628 u103 103),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2550 113),Z7612,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3649⟩,⟨⟨Z985,(R Z5165 u103 103),Z985,Z985⟩,⟨(R Z2000 u40 40),(R Z5763 u103 103),(R Z2000 u40 40),(R Z2000 u40 40)⟩,Z2770,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4362,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1315,(R Z5371 u96 96),Z1315,Z1315⟩,⟨(R u60 Z2248 60),(R Z6893 u40 40),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u60 Z3007 60)⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4564,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5534 u96 96) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7335 u24 24) u40 40),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3458⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z5079,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,⟨Z1858,(R Z5659 u96 96),Z1858,Z1858⟩,⟨(R u49 Z2591 49),(R (R Z7663 u24 24) u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3716⟩,⟨⟨Z1026,Z5204,Z1026,Z1026⟩,⟨(R u109 Z2110 109),Z5800,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2794,Z4154⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4430,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1381 u28 28),(R Z5443 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7011 u40 40),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z478,Z4603,Z478,Z478⟩,⟨Z1753,(R Z5562 u103 103),Z1753,Z1753⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z7504 u24 24) u40 40),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3528⟩,⟨⟨Z830,Z5109,Z830,Z830⟩,⟨(R u109 Z1906 109),Z5700,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2646 60),(R (R Z7708 u28 28) u40 40),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3774⟩,⟨⟨(R u29 Z1057 29),(R Z5236 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2162,Z5838,Z2162,Z2162⟩,Z2840,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4210 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5243,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2175,Z5855,Z2175,Z2175⟩,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4442,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1394,Z5452,Z1394,Z1394⟩,⟨(R u45 Z2299 45),(R Z7087 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z505,Z4614,Z505,Z505⟩,⟨Z1761,Z5575,Z1761,Z1761⟩,⟨(R u49 Z2490 49),(R Z7510 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3542⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5118,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1946 u40 40),(R Z5711 u96 96),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2666,(R Z7716 u28 28),Z2666,Z2666⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1171 u24 24),Z5275,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2209,(R Z6794 u24 24),Z2209,Z2209⟩,Z2893⟩,⟨⟨(R u8 Z263 8),Z4506,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u29 Z1474 29),(R Z5473 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),(R Z7149 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3320⟩,⟨⟨Z554,Z4656,Z554,Z554⟩,⟨Z1818,Z5612,Z1818,Z1818⟩,⟨(R u113 Z2519 113),(R Z7572 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3617⟩,⟨⟨Z953,(R Z5149 u103 103),Z953,Z953⟩,⟨Z1970,(R Z5733 u96 96),Z1970,Z1970⟩,⟨Z2738,Z7776,Z2738,Z2738⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4335,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1248 u72 72) u96 96),Z5308,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2232,Z6839,Z2232,Z2232⟩,Z2982⟩,⟨⟨(R u8 Z310 8),(R Z4535 u96 96),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1567 29),Z5495,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),Z7254,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3399⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4704,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1847,Z5636,Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R (R Z7637 u24 24) u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3675⟩,⟨⟨Z993,Z5173,Z993,Z993⟩,⟨Z2068,Z5772,Z2068,Z2068⟩,Z2779,Z4123⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4391 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5395 u103 103),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2253,(R (R Z6971 u24 24) u28 28),Z2253,Z2253⟩,Z3041⟩,⟨⟨(R u65 Z441 65),Z4582,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1712,(R Z5543 u103 103),Z1712,Z1712⟩,⟨Z2435,(R Z7370 u40 40),Z2435,Z2435⟩,Z3465⟩,⟨⟨(R Z746 u16 16),(R Z5091 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1863,Z5668,Z1863,Z1863⟩,⟨(R u113 Z2612 113),(R Z7670 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3741⟩,⟨⟨Z1035,Z5215,Z1035,Z1035⟩,⟨(R u109 Z2128 109),Z5809,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2809 u63 63),Z4163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4222 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 Z1138 94),Z5254,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2179,(R (R Z6451 u24 24) u28 28),Z2179,Z2179⟩,(R u128 Z2871 128)⟩,⟨⟨Z194,Z4447,Z194,Z194⟩,⟨(R (R Z1407 u89 89) u95 95),(R Z5457 u96 96),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R u45 Z2304 45),(R Z7109 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z509 u76 76),(R Z4623 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1770,(R Z5598 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R Z7531 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3569⟩,⟨⟨Z907,Z5123,Z907,Z907⟩,⟨Z1951,(R (R Z5717 u96 96) u103 103),Z1951,Z1951⟩,⟨(R Z2675 u124 124),(R Z7730 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4280,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,Z5281,Z1181,Z1181⟩,⟨Z2213,(R Z6806 u24 24),Z2213,Z2213⟩,(R u113 Z2933 113)⟩,⟨⟨Z283,(R Z4518 u96 96),Z283,Z283⟩,⟨(R (R u29 Z1483 29) u30 30),Z5477,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R u45 Z2335 45),(R Z7203 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3333⟩,⟨⟨Z558,Z4666,Z558,Z558⟩,⟨Z1826,Z5618,Z1826,Z1826⟩,⟨(R u49 Z2524 49),(R Z7597 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3632⟩,⟨⟨Z960,Z5153,Z960,Z960⟩,⟨Z1974,(R Z5739 u96 96),Z1974,Z1974⟩,⟨Z2749,(R Z7800 u40 40),Z2749,Z2749⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4342,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1253 u72 72) u96 96),Z5346,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2238,(R Z6848 u40 40),Z2238,Z2238⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z347 u72 72),(R Z4546 u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z5504,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2383 45),Z7273,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3434⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5063,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1851,Z5645,Z1851,Z1851⟩,⟨(R u49 Z2576 49),(R (R Z7641 u24 24) u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3682⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z5179,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5781,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2784,Z4138⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4414,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z1352 94),(R Z5420 u96 96),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6979 u24 24),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u12 Z460 12),(R Z4592 u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1735,Z5549,Z1735,Z1735⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7489 u24 24),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3496⟩,⟨⟨(R u80 Z759 80),Z5095,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1867,(R Z5681 u103 103),Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R (R Z7689 u28 28) u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3760⟩,⟨⟨Z1039,Z5220,Z1039,Z1039⟩,⟨Z2151,(R Z5819 u103 103),Z2151,Z2151⟩,Z2817,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4234,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u85 85),(R Z5261 u96 96),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2185,(R Z6736 u24 24),Z2185,Z2185⟩,(R u128 Z2877 128)⟩,⟨⟨(R u65 Z233 65),Z4454,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1412 u89 89) u95 95),(R Z5462 u96 96),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R u109 Z2314 109),(R (R Z7120 u28 28) u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u12 Z516 12),(R Z4631 u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1789,(R Z5602 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2511 113),(R Z7542 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩,⟨⟨Z922,Z5134,Z922,Z922⟩,⟨Z1960,(R Z5721 u96 96),Z1960,Z1960⟩,⟨(R Z2680 u124 124),(R Z7741 u40 40),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4306,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1196 u85 85) u95 95),(R Z5287 u103 103),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨Z2220,(R (R Z6818 u24 24) u28 28),Z2220,Z2220⟩,(R u60 Z2950 60)⟩,⟨⟨(R Z294 u72 72),(R (R Z4523 u96 96) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u94 (R u93 Z1534 93) 94),(R Z5483 u103 103),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,⟨(R u45 Z2339 45),(R (R Z7227 u24 24) u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3341⟩,⟨⟨(R Z562 u76 76),Z4686,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1833,Z5623,Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R Z7606 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3641⟩,⟨⟨Z979,Z5160,Z979,Z979⟩,⟨Z1996,Z5759,Z1996,Z1996⟩,⟨Z2759,(R Z7815 u40 40),Z2759,Z2759⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4349,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1266 29),Z5358,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2242,(R Z6857 u40 40),Z2242,Z2242⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4559 u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5527,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2395 45),(R Z7308 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3454⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5071,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1855,(R Z5656 u96 96),Z1855,Z1855⟩,⟨(R u49 Z2587 49),(R (R Z7660 u24 24) u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3708⟩,⟨⟨Z1023,(R Z5197 u96 96),Z1023,Z1023⟩,⟨(R u45 Z2084 45),(R Z5794 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2790,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4427 u96 96),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1374,(R Z5432 u96 96),Z1374,Z1374⟩,⟨Z2273,(R Z7001 u40 40),Z2273,Z2273⟩,(R u60 Z3066 60)⟩,⟨⟨(R u12 Z472 12),Z4600,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1750,(R Z5559 u103 103),Z1750,Z1750⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z7501 u24 24) u28 28),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3505⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z5100,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1871,Z5691,Z1871,Z1871⟩,⟨(R u60 Z2636 60),(R (R Z7705 u28 28) u40 40),(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3764⟩,⟨⟨(R u29 Z1050 29),Z5229,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2158,(R Z5826 u103 103),Z2158,Z2158⟩,(R u127 Z2828 127),Z4175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4239,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1166,(R Z5269 u103 103),Z1166,Z1166⟩,⟨Z2189,Z6757,Z2189,Z2189⟩,(R u128 Z2883 128)⟩,⟨⟨(R u8 Z250 8),(R Z4482 u103 103),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5467,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),(R Z7145 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩,⟨⟨(R u12 Z522 12),(R Z4643 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1813 u103 103),Z5608,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2515 113),Z7549,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩,⟨⟨Z933,(R Z5142 u96 96),Z933,Z933⟩,⟨Z1964,(R (R Z5727 u96 96) u103 103),Z1964,Z1964⟩,⟨(R u113 Z2719 113),Z7751,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4326 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1228,Z5296,Z1228,Z1228⟩,⟨Z2224,(R (R Z6831 u28 28) u40 40),Z2224,Z2224⟩,(R u60 Z2961 60)⟩,⟨⟨(R Z299 u72 72),(R Z4528 u96 96),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1555 29),Z5489,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),(R Z7235 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3393⟩,⟨⟨(R u12 Z574 12),Z4696,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1843 u40 40),(R Z5630 u103 103),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2551 113),(R (R Z7633 u24 24) u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3651⟩,⟨⟨Z986,(R Z5166 u103 103),Z986,Z986⟩,⟨(R Z2001 u40 40),(R Z5764 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2772,Z3903⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4370,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1316,Z5380,Z1316,Z1316⟩,⟨(R u12 Z2249 12),(R Z6905 u24 24),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4567,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5535 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2412 109),(R Z7336 u24 24),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3460⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z5081,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨Z1859,(R Z5661 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R (R Z7664 u24 24) u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3719⟩,⟨⟨Z1031,(R Z5211 u96 96),Z1031,Z1031⟩,⟨(R u109 Z2115 109),Z5802,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2797,Z4155⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4434,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1382 u28 28),Z5444,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2293 u76 76) u124 124),Z7019,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z492,Z4604,Z492,Z492⟩,⟨Z1755,Z5566,Z1755,Z1755⟩,⟨(R u128 Z2478 128),(R Z7505 u24 24),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3531⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5110,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1920 u103 103),Z5703,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2648 60),(R (R Z7709 u28 28) u40 40),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3793⟩,⟨⟨Z1095,Z5237,Z1095,Z1095⟩,⟨Z2164,Z5839,Z2164,Z2164⟩,Z2841,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4211 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1121 u24 24) u30 30),Z5245,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2176,Z5858,Z2176,Z2176⟩,Z2867⟩,⟨⟨(R Z191 u76 76),Z4443,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1395,(R Z5454 u96 96),Z1395,Z1395⟩,⟨(R u45 Z2301 45),(R Z7095 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z506 u76 76),Z4615,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1762,Z5579,Z1762,Z1762⟩,⟨(R u49 Z2491 49),(R (R Z7514 u28 28) u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3543⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5120,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1947 u40 40),(R Z5712 u96 96),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2667,(R Z7720 u28 28),Z2667,Z2667⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4254,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1172 u24 24),Z5278,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2210,(R Z6795 u28 28),Z2210,Z2210⟩,(R u49 Z2895 49)⟩,⟨⟨Z267,Z4507,Z267,Z267⟩,⟨(R u29 Z1475 29),Z5474,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),(R Z7150 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3325⟩,⟨⟨Z555,Z4658,Z555,Z555⟩,⟨Z1820,Z5613,Z1820,Z1820⟩,⟨(R u113 Z2521 113),(R Z7575 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3618⟩,⟨⟨Z954,Z5150,Z954,Z954⟩,⟨Z1971,(R Z5734 u96 96),Z1971,Z1971⟩,⟨Z2743,(R Z7797 u40 40),Z2743,Z2743⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4336,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1249 u96 96),Z5318,(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨Z2235,(R Z6840 u40 40),Z2235,Z2235⟩,Z2990⟩,⟨⟨Z320,(R Z4536 u96 96),Z320,Z320⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30),Z5497,(R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30),(R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30)⟩,⟨(R u109 Z2365 109),(R Z7257 u40 40),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3403⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4714,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1848,Z5638,Z1848,Z1848⟩,⟨(R u113 Z2556 113),(R (R Z7638 u24 24) u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3677⟩,⟨⟨Z999,Z5174,Z999,Z999⟩,⟨Z2070,Z5774,Z2070,Z2070⟩,Z2780,Z4126⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4401,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1345 94),Z5401,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u60 Z2254 60),(R (R Z6974 u24 24) u40 40),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u127 Z3042 127)⟩,⟨⟨(R u65 Z447 65),Z4583,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1723,Z5545,Z1723,Z1723⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7372 u40 40),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3467⟩,⟨⟨(R Z747 u16 16),Z5092,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1864,Z5670,Z1864,Z1864⟩,⟨(R u113 Z2613 113),(R Z7671 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3756⟩,⟨⟨Z1036,Z5216,Z1036,Z1036⟩,⟨Z2133,Z5812,Z2133,Z2133⟩,Z2810,Z4165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4224 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1139 94),(R Z5258 u96 96),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2182,(R Z6481 u24 24),Z2182,Z2182⟩,Z2873⟩,⟨⟨(R u1 Z195 1),Z4450,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1408 u89 89) u95 95),(R Z5458 u96 96),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R u45 Z2306 45),(R (R Z7110 u24 24) u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R Z511 u76 76),(R Z4624 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1782,(R Z5599 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2508 113),(R Z7539 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3570⟩,⟨⟨Z908,Z5125,Z908,Z908⟩,⟨Z1953,(R Z5718 u96 96),Z1953,Z1953⟩,⟨(R Z2676 u124 124),(R Z7733 u40 40),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4282 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1184,Z5283,Z1184,Z1184⟩,⟨Z2214,(R Z6807 u28 28),Z2214,Z2214⟩,(R (R Z2942 u89 89) u125 125)⟩,⟨⟨Z291,(R Z4519 u96 96),Z291,Z291⟩,⟨(R u94 (R u93 Z1531 93) 94),Z5479,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨(R u45 Z2336 45),(R Z7207 u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3335⟩,⟨⟨(R Z559 u76 76),Z4667,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1827,Z5619,Z1827,Z1827⟩,⟨(R u49 Z2525 49),Z7598,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3633⟩,⟨⟨Z962,Z5155,Z962,Z962⟩,⟨Z1975,(R Z5741 u96 96),Z1975,Z1975⟩,⟨Z2750,(R Z7801 u40 40),Z2750,Z2750⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4343,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),Z5347,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2239,Z6849,Z2239,Z2239⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4547 u96 96),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5510 u96 96),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2384 45),Z7275,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3437⟩,⟨⟨Z671,Z5066,Z671,Z671⟩,⟨Z1852,Z5648,Z1852,Z1852⟩,⟨(R u49 Z2577 49),(R (R Z7644 u24 24) u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3684⟩,⟨⟨Z1020,Z5181,Z1020,Z1020⟩,⟨(R (R Z2080 u72 72) u103 103),Z5784,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2785,Z4142⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4415,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,Z5421,Z1353,Z1353⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6980 u24 24),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u12 Z462 12),Z4596,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1736,Z5553,Z1736,Z1736⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7490 u28 28),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3498⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z5096,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1868,(R Z5682 u103 103),Z1868,Z1868⟩,⟨(R u113 Z2617 113),(R (R Z7697 u28 28) u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3761⟩,⟨⟨Z1040,(R Z5224 u96 96),Z1040,Z1040⟩,⟨Z2152,(R Z5821 u103 103),Z2152,Z2152⟩,(R u127 Z2818 127),Z4171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4235,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,(R Z5262 u96 96),Z1148,Z1148⟩,⟨Z2186,(R Z6740 u40 40),Z2186,Z2186⟩,Z2879⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4462,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1441,Z5464,Z1441,Z1441⟩,⟨(R u109 Z2315 109),(R Z7125 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u12 Z518 12),(R Z4632 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1799,(R Z5603 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2512 113),(R Z7543 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3579⟩,⟨⟨Z930,(R Z5138 u96 96),Z930,Z930⟩,⟨Z1961,(R Z5723 u96 96),Z1961,Z1961⟩,⟨(R u49 Z2682 49),(R Z7742 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4314,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1198 u85 85) u95 95),(R Z5288 u103 103),(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨Z2221,(R (R Z6821 u24 24) u40 40),Z2221,Z2221⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z295 u72 72),(R (R Z4524 u96 96) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u94 (R u93 Z1536 93) 94),(R Z5484 u103 103),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,⟨(R u109 Z2356 109),(R (R Z7230 u24 24) u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3372⟩,⟨⟨(R Z563 u76 76),Z4687,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1834,(R Z5625 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2532 49),(R Z7607 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3642⟩,⟨⟨Z983,Z5161,Z983,Z983⟩,⟨(R Z1998 u40 40),(R Z5761 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2763,Z7824,Z2763,Z2763⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4350,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1267 29),(R Z5367 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u60 Z2245 60),(R Z6858 u40 40),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z2999⟩,⟨⟨(R u8 Z354 8),(R Z4560 u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5532 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2397 45),(R Z7312 u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3455⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5077 u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1856,(R Z5657 u96 96),Z1856,Z1856⟩,⟨(R u49 Z2589 49),(R (R Z7661 u24 24) u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3710⟩,⟨⟨Z1024,(R Z5200 u103 103),Z1024,Z1024⟩,⟨(R u45 Z2096 45),Z5797,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2791,Z4150⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4428 u96 96),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1377,Z5434,Z1377,Z1377⟩,⟨Z2279,(R Z7009 u40 40),Z2279,Z2279⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u12 Z473 12),Z4601,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1751,(R Z5560 u103 103),Z1751,Z1751⟩,⟨(R u80 Z2474 80),(R Z7502 u24 24),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3506⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z5105,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u45 Z1873 45),Z5694,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2639 60),(R (R Z7706 u28 28) u40 40),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3765⟩,⟨⟨(R u29 Z1051 29),Z5230,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2159,(R Z5830 u103 103),Z2159,Z2159⟩,(R u127 Z2831 127),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4245,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z5271,Z1167,Z1167⟩,⟨Z2197,Z6761,Z2197,Z2197⟩,(R u128 Z2884 128)⟩,⟨⟨(R u8 Z258 8),(R Z4483 u103 103),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),Z5468,(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7146 u40 40),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3317⟩,⟨⟨Z528,(R Z4644 u103 103),Z528,Z528⟩,⟨(R Z1814 u103 103),(R Z5609 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2516 113),(R (R Z7567 u24 24) u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3614⟩,⟨⟨Z934,(R Z5144 u96 96),Z934,Z934⟩,⟨Z1967,(R (R Z5728 u96 96) u103 103),Z1967,Z1967⟩,⟨(R (R Z2731 u85 85) u125 125),(R Z7769 u40 40),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4328 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1231,Z5299,Z1231,Z1231⟩,⟨Z2225,(R Z6832 u28 28),Z2225,Z2225⟩,(R u60 Z2962 60)⟩,⟨⟨Z300,(R Z4530 u96 96),Z300,Z300⟩,⟨(R u29 Z1556 29),Z5490,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),(R (R Z7240 u28 28) u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3394⟩,⟨⟨(R u12 Z580 12),Z4701,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1844 u40 40),Z5632,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2552 113),(R (R Z7634 u24 24) u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3654⟩,⟨⟨Z988,(R Z5168 u103 103),Z988,Z988⟩,⟨(R Z2002 u40 40),(R Z5766 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2773,Z3938⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4378 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1328 u28 28) u30 30),Z5385,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u60 Z2250 60),Z6910,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3025 u63 63)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4568,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5536 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7345 u28 28) u40 40),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3462⟩,⟨⟨(R u80 Z712 80),Z5082,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1860,(R Z5664 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2603 113),(R (R Z7665 u24 24) u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3724⟩,⟨⟨Z1032,Z5212,Z1032,Z1032⟩,⟨(R u109 Z2116 109),Z5803,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2803,(R Z4158 u103 103)⟩⟩,⟨⟨⟨Z177,Z4435,Z177,Z177⟩,⟨(R Z1383 u28 28),Z5445,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z7045 u40 40),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z495,Z4606,Z495,Z495⟩,⟨Z1756,Z5567,Z1756,Z1756⟩,⟨(R u80 Z2479 80),(R Z7506 u24 24),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3533⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5113,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1924,(R Z5708 u96 96),Z1924,Z1924⟩,⟨Z2651,(R (R Z7710 u28 28) u40 40),Z2651,Z2651⟩,Z3794⟩,⟨⟨Z1102,Z5240,Z1102,Z1102⟩,⟨Z2166,Z5841,Z2166,Z2166⟩,(R (R Z2861 u40 40) u64 64),Z4198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24556 ok24556)
