import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s24099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 1080947480969510936) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581247) (lf 127553281785876) (lf 1581247) (lf 1581247)) (lf 1080992019110461608)) (node (node (lf 79790579942186610048679940) (lf 756694358199435294) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15771984011) (lf 8264961094718503436332) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 135253084520516) (lf 110514274869385) (lf 110514274869385)) (lf 141303419363505)) (node (node (lf 79724190736521) (lf 864790088998453300) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766673) (lf 8855446079352376918102) (lf 106114751766673) (lf 106114751766673)) (lf 64327135043605) (lf 17248952545)) (node (node (lf 118209782145159) (lf 6715389541134645952528) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968320663) (lf 1098987168984891462) (lf 135801968320663) (lf 135801968320663)) (lf 942147) (lf 3375405))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 7895990176750040891422) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115557171377) (lf 91270471270436) (lf 106115557171377) (lf 106115557171377)) (lf 1639371844329750572)) (node (node (lf 7379454317793297612932) (lf 963859941058854942) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125925) (lf 8855247898978539700270) (lf 130303739125925) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 2097368) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16577880275)) (node (node (lf 12013723795) (lf 105564055699520) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 10403102742) (lf 12282405043) (lf 12282405043)) (lf 119311441649815) (lf 3383707)) (node (node (lf 101715094446217) (lf 7896017190651223769104) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288604825) (lf 11812274184) (lf 106115288604825) (lf 106115288604825)) (lf 8929278100447367282850) (lf 3473723))) (node (node (node (lf 11074084997) (lf 783715955024183312) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 8855301933377975222302) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 127554489745446) (lf 1613893) (lf 1613893)) (lf 1941677)) (node (node (lf 9731940491) (lf 1008898686447255592) (lf 9731940491) (lf 9731940491)) (node (lf 11142328850567594852390) (lf 8855446057362144362542) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15973613766) (lf 118759068303396) (lf 15973613766) (lf 15973613766)) (lf 16577781943)) (node (node (lf 99516071190661) (lf 123156241842260) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573461) (lf 15570526312) (lf 134702322573461) (lf 134702322573461)) (lf 1008925627905540248) (lf 3277077)) (node (node (lf 1279072875734794252) (lf 963849490866536464) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1548459) (lf 81373255860236) (lf 1548459) (lf 1548459)) (lf 15906676901) (lf 3162439))) (node (node (node (lf 2617434119) (lf 1080943082922860560) (lf 2617434119) (lf 2617434119)) (node (lf 101716705222793) (lf 8855247895680004816936) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466154191170060422) (lf 13154844740) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1958119)) (node (node (lf 11745239183) (lf 1080958479508570156) (lf 11745239183) (lf 11745239183)) (node (lf 7010555477762724118670) (lf 8265105215404137693238) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027399313) (lf 972891881875308612) (lf 14027399313) (lf 14027399313)) (lf 17181802684)) (node (node (lf 84023517546404981246148614) (lf 6420178585559972954128) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512784544503578662) (lf 118758397141030) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6376054815) (lf 3440927)) (node (node (lf 1351843) (lf 8264916047727113371672) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 11812323342) (lf 12953559221) (lf 12953559221)) (lf 16577847527) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 6420241643651337650206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 11812388886) (lf 12819226783) (lf 12819226783)) (lf 1080992018976014504)) (node (node (lf 79791760605869320014209030) (lf 783713201077731358) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403964965) (lf 8855301941074556616748) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125705) (lf 127556637229126) (lf 119310502125705) (lf 119310502125705)) (lf 132507057660081)) (node (node (lf 97316510998665) (lf 1008905279020490804) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030800529) (lf 738675560167014408) (lf 132503030800529) (lf 132503030800529)) (lf 102762974726246480931749908) (lf 3187075)) (node (node (lf 7896026202252887867526) (lf 8264916043329066860560) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 127557845606504) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1990885) (lf 3408175))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 7084360459103108497438) (lf 127005875364007) (lf 127005875364007)) (node (lf 9445602264933595545776) (lf 108862657576996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 132507057873069)) (node (node (lf 2885787659) (lf 1008893184392585246) (lf 2885787659) (lf 2885787659)) (node (lf 103915728511117) (lf 7379562416274619760686) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027366541) (lf 130857722298476) (lf 14027366541) (lf 14027366541)) (lf 2007157)) (node (node (lf 1220629) (lf 963875879145463872) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 11141079078) (lf 16308953267) (lf 16308953267)) (lf 135804116164759) (lf 3260681)) (node (node (lf 828746454143238280) (lf 819734302656217104) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845361676440) (lf 114358336749576) (lf 864792845361676440) (lf 864792845361676440)) (lf 7047258149) (lf 3375425))) (node (node (node (lf 13221601413) (lf 864780748316999696) (lf 13221601413) (lf 13221601413)) (node (lf 101716705222823) (lf 1008893184392724510) (lf 101716705222823) (lf 101716705222823)) (node (lf 15369576645) (lf 17181229094) (lf 15369576645) (lf 15369576645)) (lf 13503521126143666995246)) (node (node (lf 11610988677) (lf 783720904101576748) (lf 11610988677) (lf 11610988677)) (node (lf 97318524510375) (lf 7896071253637961613364) (lf 97318524510375) (lf 97318524510375)) (node (lf 15973531790) (lf 1107982276363206692) (lf 15973531790) (lf 15973531790)) (lf 206716105818216)) (node (node (lf 810731505810817156) (lf 1008923970718318659) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 15972917358) (lf 134702591025301) (lf 134702591025301)) (lf 1007709) (lf 3293463)) (node (node (lf 1288081174635470870) (lf 8855401004873196158992) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1564827) (lf 12349177868) (lf 1564827) (lf 1564827)) (lf 7449944167) (lf 3342663))) (node (node (node (lf 10134560903) (lf 783715955561054232) (lf 10134560903) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 8855337967672552390696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 15570763880) (lf 40136939708425) (lf 40136939708425)) (lf 62129856946281)) (node (node (lf 11745222791) (lf 864786796906020910) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959783715618958) (lf 8265042170506912530496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399313) (lf 1044953874094161990) (lf 14027399313) (lf 14027399313)) (lf 17248936127)) (node (node (lf 87421443301511) (lf 7379409277394614468624) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957927) (lf 14497022107) (lf 101717107957927) (lf 101717107957927)) (lf 1585320401457348688) (lf 3195173)) (node (node (lf 1351717) (lf 7084360455804573614104) (lf 1351717) (lf 1351717)) (node (lf 1548469) (lf 130851414065166) (lf 1548469) (lf 1548469)) (lf 16577781927) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 30239724199943) (lf 774706002963824670) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223028284) (lf 14496743446) (lf 175926223028284) (lf 175926223028284)) (lf 16040960235)) (node (node (lf 92919001325701) (lf 819741998096760862) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068316684945203691532) (lf 8265105209906579554348) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906181) (lf 17181491270) (lf 128107668906181) (lf 128107668906181)) (lf 9445818464107210014896)) (node (node (lf 936828446616682632) (lf 100061195821110) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8855234388183685070992) (lf 118757658787848) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12618104422856248672326) (lf 3260675)) (node (node (lf 13745439023113) (lf 7379481334988652527632) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974313) (lf 134154915111028) (lf 101717107974313) (lf 101717107974313)) (lf 1990887) (lf 3424565))) (node (node (node (lf 1409392645) (lf 94568939282476) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 8264952079822667284510) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620096901296) (lf 130852890460196) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16175177957)) (node (node (lf 11476787339) (lf 1080971123556745246) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 8855301942174068244526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13960249484) (lf 135255903092846) (lf 13960249484) (lf 13960249484)) (lf 16443547829)) (node (node (lf 5704458261) (lf 1080969474624847936) (lf 5704458261) (lf 5704458261)) (node (lf 64324987412517) (lf 1507451) (lf 64324987412517) (lf 64324987412517)) (lf 1108004270019068054) (lf 3244301)) (node (node (lf 972878684850651272) (lf 7379562399781945344016) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1007677) (lf 135249057988616) (lf 1007677) (lf 1007677)) (lf 7852564517) (lf 3506497))) (node (node (node (lf 1105927) (lf 89619862028304) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 8855446048566051340318) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027664485213765386246) (lf 13960085584) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16175194343)) (node (node (lf 25840603750411) (lf 864785697394393132) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524477583) (lf 8265042163909842763828) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843385361) (lf 127555698294888) (lf 62127843385361) (lf 62127843385361)) (lf 25233883240)) (node (node (lf 30238650343447) (lf 5829855753602429288464) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 2097307) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12765696389844770111562) (lf 3375389)) (node (node (lf 87421510402190) (lf 6641539518842936737816) (lf 87421510402190) (lf 87421510402190)) (node (lf 855787295240175770) (lf 127552744914956) (lf 855787295240175770) (lf 855787295240175770)) (lf 7449927719) (lf 3211601))) (node (node (node (lf 11208351879) (lf 864780748853870616) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 783720898799976492) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 16510287990) (lf 57729796874309) (lf 57729796874309)) (lf 1657386792662171752)) (node (node (lf 9346855575561) (lf 1008901984982138926) (lf 9346855575561) (lf 9346855575561)) (node (lf 132503030849709) (lf 1080969471202066496) (lf 132503030849709) (lf 132503030849709)) (lf 123709085524113) (lf 17181819070)) (node (node (lf 118207768879239) (lf 8855148803294062952464) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015777091735) (lf 1044942873944719428) (lf 105015777091735) (lf 105015777091735)) (lf 140752589619408) (lf 3326245)) (node (node (lf 88255274378863047984037892) (lf 8264961083723387158552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 90169885884436) (lf 4362592303) (lf 4362592303)) (lf 7047274537) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 6641611579735509680158) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 21475369022) (lf 17181098006) (lf 21475369022) (lf 21475369022)) (lf 1941613)) (node (node (lf 110512261243017) (lf 878307491057238046) (lf 110512261243017) (lf 110512261243017)) (node (lf 11068532865973856010252) (lf 7084360467899201519662) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311039013001) (lf 15571026024) (lf 119311039013001) (lf 119311039013001)) (lf 7852679219)) (node (node (lf 1543675923) (lf 900825489529700416) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 882790748511567884) (lf 1466419) (lf 1466419)) (lf 119311441748167) (lf 3449251)) (node (node (lf 101715094462613) (lf 6715425569931664982032) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107875993) (lf 76974940848136) (lf 101717107875993) (lf 101717107875993)) (lf 1925315) (lf 3424567))) (node (node (node (lf 4630683653) (lf 734173610343907344) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 7379562407478526738462) (lf 57727112241189) (lf 57727112241189)) (node (lf 680003) (lf 11812519974) (lf 680003) (lf 680003)) (lf 16175177901)) (node (node (lf 3020005387) (lf 810740302842593320) (lf 3020005387) (lf 3020005387)) (node (lf 25841409253391) (lf 1008901980485746734) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730823) (lf 17181884534) (lf 16040730823) (lf 16040730823)) (lf 13798700558169410289718)) (node (node (lf 5704687637) (lf 109964249694280) (lf 5704687637) (lf 5704687637)) (node (lf 101716973740197) (lf 13288562758) (lf 101716973740197) (lf 101716973740197)) (lf 119311441666201) (lf 3375377)) (node (node (lf 156134677839884) (lf 8855301925681393827856) (lf 156134677839884) (lf 156134677839884)) (node (lf 417835) (lf 972891877848776712) (lf 417835) (lf 417835)) (lf 15638241477) (lf 3195205))) (node (node (node (lf 4764803079) (lf 963849490866397200) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289445) (lf 7084333443002902364200) (lf 128104984289445) (lf 128104984289445)) (node (lf 14430052551) (lf 15973351534) (lf 14430052551) (lf 14430052551)) (lf 16175194287)) (node (node (lf 9731956875) (lf 963864884029186092) (lf 9731956875) (lf 9731956875)) (node (lf 131403519221903) (lf 864791189650931766) (lf 131403519221903) (lf 131403519221903)) (node (lf 1843409) (lf 140753059053672) (lf 1843409) (lf 1843409)) (lf 16443613373)) (node (node (lf 47832446984211) (lf 7895891089861657165840) (lf 47832446984211) (lf 47832446984211)) (node (lf 30239992635415) (lf 118758262923300) (lf 30239992635415) (lf 30239992635415)) (lf 794717) (lf 3490077)) (node (node (lf 1335331) (lf 8855148807692109463576) (lf 1335331) (lf 1335331)) (node (lf 532541) (lf 17181016076) (lf 532541) (lf 532541)) (lf 16040927463) (lf 3424597))) (node (node (node (lf 13356032135) (lf 963853888912908312) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 810742496564248620) (lf 11611234443) (lf 11611234443)) (node (lf 12101532530700077023300) (lf 14497120324) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 132507192107241)) (node (node (lf 1224988445433233416) (lf 1080959575597277230) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 132503030849681) (lf 1008916274136907848) (lf 132503030849681) (lf 132503030849681)) (lf 5839167571) (lf 2105537)) (node (node (lf 118209782145171) (lf 7895963147455695224848) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 936857582399258694) (lf 135802102669463) (lf 135802102669463)) (lf 876645) (lf 3309863)) (node (node (lf 95119098552453) (lf 8855301930079440338968) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 107762072190996) (lf 4228243487) (lf 4228243487)) (lf 108807456308923179341512744) (lf 3178857))))) (node (node (node (node (node (lf 548871) (lf 3244397) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 8265105198911463276568) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 129752305074196) (lf 12819292335) (lf 12819292335)) (lf 8855486620552901755048)) (node (node (lf 79791760533807327459983364) (lf 774708756708950046) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 864785692092792876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013063) (lf 17181474884) (lf 119311039013063) (lf 119311039013063)) (lf 141303419347177)) (node (node (lf 97316511015053) (lf 900818886352986164) (lf 97316511015053) (lf 97316511015053)) (node (lf 132504104607917) (lf 1269883) (lf 132504104607917) (lf 132504104607917)) (lf 12544308438262509879364) (lf 17248952513)) (node (node (lf 6715326495144419672198) (lf 7084324422609508073488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 1107994368239648838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 106994141370981130044981282) (lf 3391789))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 100616656707719) (lf 8264925058224903012382) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197728433) (lf 11812503588) (lf 141300197728433) (lf 141300197728433)) (lf 1639370194860933164)) (node (node (lf 7379454317793767399558) (lf 963857187447791646) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915728511141) (lf 7084369475098456277038) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560226109437932765320) (lf 130857453863016) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577880243)) (node (node (lf 14161207443) (lf 105558753960000) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 101165137092630) (lf 12148170899) (lf 12148170899)) (lf 135804250415255) (lf 3178761)) (node (node (lf 119307280490633) (lf 8264952072126085890064) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992488) (lf 12349145096) (lf 864792845495992488) (lf 864792845495992488)) (lf 7315726437) (lf 3506491))) (node (node (node (lf 13221568645) (lf 878297594512916496) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 900806792530427934) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940559313576148996) (lf 130853024677926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1957999)) (node (node (lf 11610988683) (lf 1008898681950724136) (lf 11610988683) (lf 11610988683)) (node (lf 11142328842320922066958) (lf 8264961099116549947444) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13960265870) (lf 1062946280089419812) (lf 13960265870) (lf 13960265870)) (lf 16577650871)) (node (node (lf 810731505810817156) (lf 123151745450051) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 15570264168) (lf 103916265447589) (lf 103916265447589)) (lf 123159866572952) (lf 3162391)) (node (node (lf 1302559) (lf 1008885487811330064) (lf 1302559) (lf 1302559)) (node (lf 1548443) (lf 90169349013516) (lf 1548443) (lf 1548443)) (lf 16443547845) (lf 3211591))) (node (node (node (lf 4764917767) (lf 734173610880778264) (lf 4764917767) (lf 4764917767)) (node (lf 128105521225897) (lf 864783493069537320) (lf 128105521225897) (lf 128105521225897)) (node (lf 1646665) (lf 13289062470) (lf 1646665) (lf 1646665)) (lf 16040911023)) (node (node (lf 10671480971) (lf 1080958476085649452) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715651750) (lf 8855401025763917086774) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16175079633) (lf 1044953873959944260) (lf 16175079633) (lf 16175079633)) (lf 16376496316)) (node (node (lf 87421443301523) (lf 6641539514444890226704) (lf 87421443301523) (lf 87421443301523)) (node (lf 11437512784544503578646) (lf 1044926383417786406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1843297) (lf 3473695)) (node (node (lf 1368227) (lf 8855211858086892765208) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 12349194254) (lf 12953559213) (lf 12953559213)) (lf 16040911047) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 6641602572536254922782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564847) (lf 12349259798) (lf 1564847) (lf 1564847)) (lf 1925227)) (node (node (lf 79791760605869320014209028) (lf 810737553727979550) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 33538124849165) (lf 8855337969871575646252) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147913) (lf 130855172161606) (lf 128106595147913) (lf 128106595147913)) (lf 141303419314385)) (node (node (lf 114908697043081) (lf 1008913530995081268) (lf 114908697043081) (lf 114908697043081)) (node (lf 132504104607889) (lf 747682759421771784) (lf 132504104607889) (lf 132504104607889)) (lf 12544308438262509764628) (lf 3195139)) (node (node (lf 7896026205551489900678) (lf 6641611572038928285712) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 127557845344360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1876163) (lf 3440943))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 7379508364282998194206) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1153027620231151800) (lf 114360215797796) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1941739)) (node (node (lf 9814001136676590682123) (lf 1008913529518686238) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 130304007577741) (lf 864786791604420654) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906513037) (lf 135255768875116) (lf 15906513037) (lf 15906513037)) (lf 7852433461)) (node (node (lf 3556941843) (lf 1008911880586788928) (lf 3556941843) (lf 3556941843)) (node (lf 8929043885775664726162) (lf 1441947) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 135804116066455) (lf 3293449)) (node (node (lf 972861642219094152) (lf 7896026197850478526480) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516157) (lf 127552476479496) (lf 516157) (lf 516157)) (lf 7315693637) (lf 3408193))) (node (node (node (lf 11074183301) (lf 878307490117713936) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824393) (lf 1080950779504394270) (lf 97318121824393) (lf 97318121824393)) (node (lf 15369543813) (lf 1507504) (lf 15369543813) (lf 15369543813)) (lf 1648378493627318318)) (node (node (lf 774698310208405636) (lf 810742501865848876) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510351) (lf 8265006135112823734324) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 140749300858916) (lf 1712209) (lf 1712209)) (lf 206716105818216)) (node (node (lf 98966046916740) (lf 1008923977362178134) (lf 98966046916740) (lf 98966046916740)) (node (lf 6936804533563976614036) (lf 16375832692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778323) (lf 3375385)) (node (node (lf 1288081174635470862) (lf 8855446040869469945872) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1466539) (lf 107761535320076) (lf 1466539) (lf 1466539)) (lf 7047274567) (lf 3424585))) (node (node (node (lf 11208302727) (lf 810737553325326360) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034123428) (lf 1008898681950863400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874311) (lf 15839199340) (lf 57729796874311) (lf 57729796874311)) (lf 62129856946257)) (node (node (lf 11745353871) (lf 878307492130979886) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959233624260750) (lf 8855337980866691924032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079633) (lf 140751985492038) (lf 16175079633) (lf 16175079633)) (lf 16577847487)) (node (node (lf 100615985504407) (lf 711647911599128592) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957911) (lf 127555698122856) (lf 101717107957911) (lf 101717107957911)) (lf 193520556818512) (lf 3227941)) (node (node (lf 29140078370853) (lf 7379508360984463310872) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548461) (lf 135249460641806) (lf 1548461) (lf 1548461)) (lf 15503777959) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 7895981169550786134046) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028284) (lf 130851950936086) (lf 175926223028284) (lf 175926223028284)) (lf 15906726059)) (node (node (lf 92919001391241) (lf 878301993499017246) (lf 92919001391241) (lf 92919001391241)) (node (lf 11068532865973856059428) (lf 8855401020266358947884) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502109321) (lf 130855843250256) (lf 119310502109321) (lf 119310502109321)) (lf 8892402629997261095088)) (node (node (lf 7674638247921714299016) (lf 1008906383028650038) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8855301943827497320592) (lf 1044920334828765192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 153933305790484) (lf 783705505637187600) (lf 153933305790484) (lf 153933305790484)) (node (lf 101717107974297) (lf 135254426738806) (lf 101717107974297) (lf 101717107974297)) (lf 1892547) (lf 3522869))) (node (node (node (lf 2483134469) (lf 98966985793588) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 8855247890182446678046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 134151425392676) (lf 565315) (lf 565315)) (lf 132507057823917)) (node (node (lf 765696608578928779) (lf 774711505823563816) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 8707709974640019669132) (lf 900815588623450158) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129756332327052) (lf 17181818990) (lf 129756332327052) (lf 129756332327052)) (lf 134706416615604)) (node (node (lf 46732801155093) (lf 1080969471201927232) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 13154607172) (lf 64324987297813) (lf 64324987297813)) (lf 1108004270018969750) (lf 3293453)) (node (node (lf 1302683) (lf 864770298930003984) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 17180983304) (lf 516147) (lf 516147)) (lf 6778560549) (lf 3522881))) (node (node (node (lf 1006706695) (lf 79170474893328) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 7084324435803647606824) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736542807803314182) (lf 1769648) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175194343)) (node (node (lf 25840603750407) (lf 878307491996762156) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403519221927) (lf 1008905279020630068) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192721) (lf 129754721550444) (lf 62128917192721) (lf 62128917192721)) (lf 1007731)) (node (node (lf 47830836387863) (lf 6641512492847125954576) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 2097275) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1728667) (lf 3391773)) (node (node (lf 104464276209814) (lf 7084261376612771282968) (lf 104464276209814) (lf 104464276209814)) (node (lf 1548349) (lf 130851279847436) (lf 1548349) (lf 1548349)) (lf 7986798663) (lf 3244369))) (node (node (node (lf 13355835527) (lf 878307490654584856) (lf 13355835527) (lf 13355835527)) (node (lf 3154485291) (lf 8264925065921484406828) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 2097336) (lf 44535120437257) (lf 44535120437257)) (lf 1657386792662171728)) (node (node (lf 44531361898509) (lf 1008901980485607470) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751783081) (lf 8265105220901695832128) (lf 106114751783081) (lf 106114751783081)) (lf 132505178546321) (lf 16510730430)) (node (node (lf 118209782161559) (lf 6641584550441164013584) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505339063) (lf 1098986069473263684) (lf 135802505339063) (lf 135802505339063)) (lf 17181712600) (lf 3162407)) (node (node (lf 88255274414891845003001860) (lf 864774696976515096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 91269397528596) (lf 4362592287) (lf 4362592287)) (lf 7584161865) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3277175) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 6715398556030482104350) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 21475369020) (lf 792723704437309462) (lf 21475369020) (lf 21475369020)) (lf 62129722662957)) (node (node (lf 6198790635083801870468) (lf 900806791725080606) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390292645) (lf 7379508373079091216430) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 15839461484) (lf 128107132035209) (lf 128107132035209)) (lf 16577896691)) (node (node (lf 3422724115) (lf 900825483422752832) (lf 3422724115) (lf 3422724115)) (node (lf 3691421747) (lf 10403037198) (lf 3691421747) (lf 3691421747)) (lf 135804250415315) (lf 3482023)) (node (node (lf 101715094462601) (lf 7084360451406527102992) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703145) (lf 78074452492296) (lf 106115288703145) (lf 106115288703145)) (lf 1990851) (lf 3359035))) (node (node (node (lf 4630814725) (lf 878288798419763216) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 864777995511398430) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 12349390886) (lf 1614019) (lf 1614019)) (lf 1941733)) (node (node (lf 3020038157) (lf 864783498371137576) (lf 3020038157) (lf 3020038157)) (node (lf 61026049810471) (lf 1080959575597416494) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027382927) (lf 792724804888477732) (lf 14027382927) (lf 14027382927)) (lf 16577880279)) (node (node (lf 46732801122309) (lf 1008916280780783688) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702591025331) (lf 13959913552) (lf 134702591025331) (lf 134702591025331)) (lf 123159866687688) (lf 3408145)) (node (node (lf 156136825323532) (lf 900799095949033488) (lf 156136825323532) (lf 156136825323532)) (node (lf 11585104751533025017898) (lf 1044953869933412360) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 15638241445) (lf 3227973))) (node (node (node (lf 1543626759) (lf 1008895936393117712) (lf 1543626759) (lf 1543626759)) (node (lf 101716168319113) (lf 8264925063722461151272) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503794375) (lf 16376004724) (lf 15503794375) (lf 15503794375)) (lf 1958123)) (node (node (lf 9731956871) (lf 1008900885470511148) (lf 9731956871) (lf 9731956871)) (node (lf 96218744414351) (lf 7896071254737473241142) (lf 96218744414351) (lf 96218744414351)) (node (lf 1974481) (lf 134154915610740) (lf 1974481) (lf 1974481)) (lf 17181868268)) (node (node (lf 47832447049751) (lf 8264825971336519286800) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258023) (lf 1044925283906158628) (lf 65424633258023) (lf 65424633258023)) (lf 761941) (lf 3522845)) (node (node (lf 303139) (lf 7084306412609045069848) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 82472901722126) (lf 4094074925) (lf 4094074925)) (lf 16577798375) (lf 3539285))) (node (node (node (lf 1122313) (lf 1008895936929988632) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 8264952087519248678956) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 127556503011396) (lf 114912455614661) (lf 114912455614661)) (lf 132507192107185)) (node (node (lf 1225023080250851340) (lf 1080971124630487086) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 106114751766697) (lf 1080973869248577608) (lf 106114751766697) (lf 106114751766697)) (lf 16309215443) (lf 17248952545)) (node (node (lf 100615985488007) (lf 8264898028930557345808) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418983) (lf 118760544362566) (lf 135801968418983) (lf 135801968418983)) (lf 827459) (lf 3326247)) (node (node (lf 125905692598437) (lf 900803493995544600) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 108861583835156) (lf 12953575607) (lf 12953575607)) (lf 132506789388457) (lf 3211625))))) (node (node (node (node (node (lf 548883) (lf 3309933) (lf 548883) (lf 548883)) (node (lf 8412526040113757855906) (lf 8855446045267516456984) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292319) (lf 135249863294996) (lf 12819292319) (lf 12819292319)) (lf 1049465172316979368)) (node (node (lf 79791760605864921497911300) (lf 878296495940796446) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 7896071249239915102252) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 114362497499206) (lf 114912455614601) (lf 114912455614601)) (lf 132507057856689)) (node (node (lf 97316511015049) (lf 98966985932852) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030833297) (lf 10402988040) (lf 132503030833297) (lf 132503030833297)) (lf 12544200348022960848916) (lf 17248821441)) (node (node (lf 7895918115861830975622) (lf 774698306382430224) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 140750776918086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892581) (lf 3457325))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 8855220868584682405918) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197695665) (lf 12349374500) (lf 141300197695665) (lf 141300197695665)) (lf 1639371844329701420)) (node (node (lf 7379454317793767399556) (lf 963877533244899358) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 7379517380278345973806) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262138234951729288) (lf 135255500439656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16309182643)) (node (node (lf 14161436819) (lf 107215269298240) (lf 14161436819) (lf 14161436819)) (node (lf 16308936883) (lf 11007123492) (lf 16308936883) (lf 16308936883)) (lf 135804116164807) (lf 3211529)) (node (node (lf 119309428007061) (lf 8855247882485865283600) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845495992472) (lf 107761266884616) (lf 864792845495992472) (lf 864792845495992472)) (lf 7852597349) (lf 3522875))) (node (node (node (lf 10000375941) (lf 810737552788455440) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 8265042151815214858270) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 134151559610406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129856929839)) (node (node (lf 9731940485) (lf 1008913530189774888) (lf 9731940485) (lf 9731940485)) (node (lf 11142328850567594852366) (lf 8855256909476329340980) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15973613710) (lf 1071953479344177188) (lf 15973613710) (lf 15973613710)) (lf 1112522164304265398)) (node (node (lf 83572884127876) (lf 123158389325908) (lf 83572884127876) (lf 83572884127876)) (node (lf 101716973625493) (lf 15838961772) (lf 101716973625493) (lf 101716973625493)) (lf 778333) (lf 3211543)) (node (node (lf 1288063580368977934) (lf 1080943082922999824) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564851) (lf 91268860657676) (lf 1564851) (lf 1564851)) (lf 16443547813) (lf 3227975))) (node (node (node (lf 4765048839) (lf 711652308504789016) (lf 4765048839) (lf 4765048839)) (node (lf 128104984289417) (lf 7896071247040891846696) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120453701) (lf 13960151120) (lf 44535120453701) (lf 44535120453701)) (lf 1958063)) (node (node (lf 11745222795) (lf 810743601377476654) (lf 11745222795) (lf 11745222795)) (node (lf 8781442908838841073806) (lf 8855446061760190873654) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206673) (lf 140751985475652) (lf 15101206673) (lf 15101206673)) (lf 17249001711)) (node (node (lf 100615582834835) (lf 6715326490739862650896) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 14496956571) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1585320401457348688) (lf 3522847)) (node (node (lf 1400995) (lf 7084333434206809341976) (lf 1400995) (lf 1400995)) (node (lf 1581245) (lf 108861181181966) (lf 1581245) (lf 1581245)) (lf 16040911015) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 6715389548831227346974) (lf 1368103) (lf 1368103)) (node (lf 1564831) (lf 108861718052886) (lf 1564831) (lf 1564831)) (lf 7449976939)) (node (node (lf 92919001325703) (lf 810734798842003486) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477723173) (lf 1008900880974118956) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013061) (lf 134153707094086) (lf 119311039013061) (lf 119311039013061)) (lf 141303419314353)) (node (node (lf 114910844559501) (lf 864791194952532022) (lf 114910844559501) (lf 114910844559501)) (node (lf 7084346957107568115856) (lf 101165472743432) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1761367) (lf 3219847)) (node (node (lf 7896026205551422750854) (lf 6715398548333900709904) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 130856380489838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876131) (lf 3457327))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 810734799982854174) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151792) (lf 14496858148) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15906726061)) (node (node (lf 9597722763) (lf 1080953531370700830) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 7896071250339426730030) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906414733) (lf 17181802604) (lf 15906414733) (lf 15906414733)) (lf 13724904574675183108148)) (node (node (lf 5704425491) (lf 1008911876090257472) (lf 5704425491) (lf 5704425491)) (node (lf 1482805) (lf 1441915) (lf 1482805) (lf 1482805)) (lf 1108004270019068102) (lf 3326217)) (node (node (lf 972878684850667668) (lf 8264961079325340647440) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499763) (lf 130851011411976) (lf 499763) (lf 499763)) (lf 7315693605) (lf 3440961))) (node (node (node (lf 13221666949) (lf 900799095143686160) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289447) (lf 8265105202209998159902) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026930679425286276) (lf 13154779204) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175194347)) (node (node (lf 1171471) (lf 819749701120606252) (lf 1171471) (lf 1171471)) (node (lf 131403519221931) (lf 8855301945472603127860) (lf 131403519221931) (lf 131403519221931)) (node (lf 62128917192777) (lf 101166882275366) (lf 62128917192777) (lf 62128917192777)) (lf 25233899636)) (node (node (lf 98966248267908) (lf 1080981565829988419) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857885867424759972) (lf 16510050422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1007711) (lf 3408153)) (node (node (lf 10551960982613777367054) (lf 6346391613663047041048) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1466523) (lf 108861046964236) (lf 1466523) (lf 1466523)) (lf 7047274535) (lf 3457353))) (node (node (node (lf 13355786375) (lf 810731500307120152) (lf 13355786375) (lf 13355786375)) (node (lf 8560081976655523119240) (lf 6641611587432091074604) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453641) (lf 15973417070) (lf 44535120453641) (lf 44535120453641)) (lf 62129856913489)) (node (node (lf 6420178585566483398790) (lf 900815587818102830) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524526761) (lf 963875879145603136) (lf 97318524526761) (lf 97318524526761)) (lf 15101206673) (lf 17181884654)) (node (node (lf 118208171548823) (lf 7895918111459421437968) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669491) (lf 891820486613844036) (lf 135802102669491) (lf 135802102669491)) (lf 193520556802128) (lf 3260709)) (node (node (lf 55528894341157) (lf 8264952076524132401176) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 17181032462) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 8264916051025648255006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926223028284) (lf 134150485868566) (lf 175926223028284) (lf 175926223028284)) (lf 16040943787)) (node (node (lf 110511187435657) (lf 864780749256523806) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532857727317475340) (lf 8855446056262632734764) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 135253889826896) (lf 128106595131529) (lf 128106595131529)) (lf 9445818463007429755056)) (node (node (lf 936845489248256140) (lf 1008906378532118582) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8855301943827497287824) (lf 10403020812) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12618104422856248672278) (lf 3326211)) (node (node (lf 153933305790472) (lf 7895990169053459496976) (lf 153933305790472) (lf 153933305790472)) (node (lf 106115288719529) (lf 17181638779) (lf 106115288719529) (lf 106115288719529)) (lf 1892515) (lf 3359031))) (node (node (node (lf 4630618117) (lf 131952334995523) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 7084369466302363254814) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 135250937036836) (lf 581699) (lf 581699)) (lf 1974509)) (node (node (lf 1155085) (lf 783718705078321192) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 8265042160611307880494) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15839395980) (lf 135256305746036) (lf 15839395980) (lf 15839395980)) (lf 2023543)) (node (node (lf 3556941829) (lf 1080971125838446656) (lf 3556941829) (lf 3556941829)) (node (lf 11363716799950764785700) (lf 13154345028) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 1108003719927611542) (lf 3211535)) (node (node (lf 1269907) (lf 7896071233846752313360) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 972885280778911752) (lf 516139) (lf 516139)) (lf 15906709733) (lf 3547567))) (node (node (node (lf 1543577607) (lf 963849490866135056) (lf 1543577607) (lf 1543577607)) (node (lf 101716705222821) (lf 8264916056523206393896) (lf 101716705222821) (lf 101716705222821)) (node (lf 98531217821732469624815622) (lf 15570698344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1974511)) (node (node (lf 9961376916589078724614) (lf 900814488306475052) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 105015240155279) (lf 8265105214304626065460) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513271052884049936) (lf 130854233178222) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 17248985325)) (node (node (lf 47832447000599) (lf 7084234350616960499728) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 747687708499165220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1720474) (lf 3440925)) (node (node (lf 104464276209806) (lf 711652309645639704) (lf 104464276209806) (lf 104464276209806)) (node (lf 4362575925) (lf 134149814779916) (lf 4362575925) (lf 4362575925)) (lf 7986798631) (lf 3375445))) (node (node (node (lf 11208417415) (lf 900827138058944536) (lf 11208417415) (lf 11208417415)) (node (lf 3020251147) (lf 8855220876281263800364) (lf 3020251147) (lf 3020251147)) (node (lf 57729259970569) (lf 108864805060676) (lf 57729259970569) (lf 57729259970569)) (lf 1657386792662138960)) (node (node (lf 44531361898505) (lf 1008913530592428078) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524493969) (lf 8855401031261475225664) (lf 97318524493969) (lf 97318524493969)) (lf 132506252353681) (lf 2105585)) (node (node (lf 100615985488019) (lf 7084306408210998558736) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 1107993268728021060) (lf 101717107859607) (lf 101717107859607)) (lf 17181712592) (lf 3211559)) (node (node (lf 88255274414894044026257412) (lf 7896071238244798824472) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 11812372500) (lf 4228309039) (lf 4228309039)) (lf 7584161833) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3309943) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 7084333437505344225310) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691389105) (lf 101166882144278) (lf 106115691389105) (lf 106115691389105)) (lf 1639371844329750628)) (node (node (lf 7379382255801213173892) (lf 900827138461597726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 7896017207143898185774) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906121) (lf 15973679214) (lf 128107668906121) (lf 128107668906121)) (lf 16443662547)) (node (node (lf 10134659219) (lf 900827140743299136) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 10403086356) (lf 3557187603) (lf 3557187603)) (lf 119311441748119) (lf 3514795)) (node (node (lf 119307280507017) (lf 7379508356586416799760) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288703129) (lf 90169080578056) (lf 106115288703129) (lf 106115288703129)) (lf 1990819) (lf 3391803))) (node (node (node (lf 9463472261) (lf 756694357259911184) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 7896071241543333707806) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 108862791794726) (lf 1630403) (lf 1630403)) (lf 15906676909)) (node (node (lf 3020005381) (lf 900812289283219496) (lf 3020005381) (lf 3020005381)) (node (lf 61026049777679) (lf 8265105211006091182126) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730767) (lf 882802294994272292) (lf 16040730767) (lf 16040730767)) (lf 16577880247)) (node (node (lf 83418980840614172431630340) (lf 1080973874818842696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 1769627) (lf 99517816152213) (lf 99517816152213)) (lf 123159866687640) (lf 3457297)) (node (node (lf 156136825651220) (lf 8265042144118633463824) (lf 156136825651220) (lf 156136825651220)) (node (lf 1564861) (lf 140751984984072) (lf 1564861) (lf 1564861)) (lf 16443613413) (lf 3293509))) (node (node (node (lf 2617368583) (lf 1008885487811190800) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 7084360464600666636328) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503909063) (lf 16510222454) (lf 15503909063) (lf 15503909063)) (lf 16040943791)) (node (node (lf 96217938927759) (lf 1008900880973979692) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971407) (lf 8265006136212335362102) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712273) (lf 135254427238518) (lf 1712273) (lf 1712273)) (lf 140753864851644)) (node (node (lf 47832446984199) (lf 8855121781696298680336) (lf 47832446984199) (lf 47832446984199)) (node (lf 65424633258007) (lf 96768164323366) (lf 65424633258007) (lf 65424633258007)) (lf 6510338135) (lf 3359007)) (node (node (lf 319523) (lf 8264898033328603856920) (lf 319523) (lf 319523)) (node (lf 499765) (lf 90169483231246) (lf 499765) (lf 499765)) (lf 15638257863) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 1008889885857701912) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452171) (lf 8855247897879028072492) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125765) (lf 130855037943876) (lf 119310502125765) (lf 119310502125765)) (lf 141303419363561)) (node (node (lf 1225023080250851336) (lf 864790088797028387) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 97318390276241) (lf 1008923970718318676) (lf 97318390276241) (lf 97318390276241)) (lf 14430134419) (lf 17248952513)) (node (node (lf 118208171532423) (lf 6420241635954756255760) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968418967) (lf 1044943973456347206) (lf 135801968418967) (lf 135801968418967)) (lf 876647) (lf 3375401)) (node (node (lf 99517145063557) (lf 963853888913047576) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 114359142055956) (lf 12953575599) (lf 12953575599)) (lf 132506789159081) (lf 3309929))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 8264898036627138740254) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564855) (lf 792723704303091732) (lf 1564855) (lf 1564855)) (lf 1080992019110232232)) (node (node (lf 79791760605869319544422404) (lf 783715955963707422) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906183) (lf 14497136710) (lf 128107668906183) (lf 128107668906183)) (lf 141303419347121)) (node (node (lf 114910844559503) (lf 1008905283517022260) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751733905) (lf 9127813128) (lf 106114751733905) (lf 106114751733905)) (lf 12544308438262509879316) (lf 3162371)) (node (node (lf 7896026205551489900690) (lf 7895981161854204739600) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925142) (lf 118761215451216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925349) (lf 3359023))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 6715425577628246376478) (lf 100617059360903) (lf 100617059360903)) (node (lf 869299194305118384) (lf 107763145932836) (lf 869299194305118384) (lf 869299194305118384)) (lf 16175177963)) (node (node (lf 1006739467) (lf 1008895937332641822) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 8264961095818015064110) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906513093) (lf 17181769832) (lf 15906513093) (lf 15906513093)) (lf 1108019665060905138)) (node (node (lf 7748434236364146507923) (lf 963875879145439267) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 11141341222) (lf 12282388627) (lf 12282388627)) (lf 118211661586583) (lf 3227913)) (node (node (lf 119309428007049) (lf 7084369458605781860368) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845495894168) (lf 108860778528776) (lf 864792845495894168) (lf 864792845495894168)) (lf 7047258181) (lf 3350935))) (node (node (node (lf 11074117765) (lf 819744752043212816) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 963857187447930910) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940565910645915652) (lf 135251071254566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1648379043718709350)) (node (node (lf 11611021453) (lf 1080971124227833896) (lf 11611021453) (lf 11611021453)) (node (lf 11142328850567594819598) (lf 864790090139303988) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130855843971214) (lf 1098975077108449316) (lf 130855843971214) (lf 130855843971214)) (lf 7986913385)) (node (node (lf 98966248267922) (lf 1008923970718318627) (lf 98966248267922) (lf 98966248267922)) (node (lf 134702591025317) (lf 15973179502) (lf 134702591025317) (lf 134702591025317)) (lf 761939) (lf 3277079)) (node (node (lf 1288081172555022350) (lf 8265105194513416765456) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1564843) (lf 11812306956) (lf 1564843) (lf 1564843)) (lf 15369543845) (lf 3293511))) (node (node (node (lf 9597689991) (lf 774708756306296856) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 8265006128515753967656) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259987013) (lf 1769656) (lf 57729259987013) (lf 57729259987013)) (lf 1974385)) (node (node (lf 10671480967) (lf 819750800632234030) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959783715651726) (lf 7896107289032050409536) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948497) (lf 972891882009526342) (lf 16174948497) (lf 16174948497)) (lf 17249001663)) (node (node (lf 118207768879251) (lf 7084261372214724771856) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503480342) (lf 135251742384246) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 193520556818524) (lf 3178789)) (node (node (lf 1466531) (lf 8264925054926368129048) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 114358739402766) (lf 12685058221) (lf 12685058221)) (lf 16577781959) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 7084324430306089467934) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 114359276273686) (lf 1581121) (lf 1581121)) (lf 7315742763)) (node (node (lf 110512261111943) (lf 819744752982736926) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403915789) (lf 1080958476085788716) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 135253218738246) (lf 114912455598217) (lf 114912455598217)) (lf 132506789224625)) (node (node (lf 114910844559497) (lf 864791188510081078) (lf 114910844559497) (lf 114910844559497)) (node (lf 8855301943827497320616) (lf 891787501265010696) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 65426780905495) (lf 3227907)) (node (node (lf 1253401) (lf 7084333429808762830864) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 130856380227694) (lf 106115288719541) (lf 106115288719541)) (lf 1925351) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 7896017198347805163550) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231119024) (lf 127554355527716) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906726061)) (node (node (lf 11476770955) (lf 1080950779504255006) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 8265006131814288850990) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15839396036) (lf 134156391448686) (lf 15839396036) (lf 15839396036)) (lf 16443662517)) (node (node (lf 3556974613) (lf 1008913531800387648) (lf 3556974613) (lf 3556974613)) (node (lf 29140480991253) (lf 1507483) (lf 29140480991253) (lf 29140480991253)) (lf 972895731106496662) (lf 3391755)) (node (node (lf 972878684850667656) (lf 8855256889685120040976) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499755) (lf 134149546344456) (lf 499755) (lf 499755)) (lf 7852564549) (lf 3473729))) (node (node (node (lf 13221798021) (lf 79170474631184) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335497) (lf 8855401012569777553438) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 13288996934) (lf 1630279) (lf 1630279)) (lf 16175194347)) (node (node (lf 25840603766799) (lf 864785690750451747) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155303) (lf 900818887158333492) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750363153) (lf 14497022128) (lf 53331750363153) (lf 53331750363153)) (lf 25233899624)) (node (node (lf 1237015) (lf 1080987063388209219) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 16509788278) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1007691) (lf 3424537)) (node (node (lf 855771350710796430) (lf 6420178589958019465240) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1400987) (lf 114358605185036) (lf 1400987) (lf 1400987)) (lf 7449927751) (lf 3178833))) (node (node (node (lf 10134610055) (lf 819738699561877528) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034123400) (lf 7084333445201925619756) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 16376070260) (lf 57729259986953) (lf 57729259986953)) (lf 62129722695761)) (node (node (lf 1187857) (lf 963865983540813870) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 1008911876090396736) (lf 106114751783085) (lf 106114751783085)) (lf 16174948497) (lf 17181884606)) (node (node (lf 100615582834823) (lf 8264852992934283558928) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015777091751) (lf 118760410144836) (lf 105015777091751) (lf 105015777091751)) (lf 141302345441489) (lf 3309861)) (node (node (lf 88255274414894044227608610) (lf 7084369463003828371480) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592311) (lf 792723703900438542) (lf 4362592311) (lf 4362592311)) (lf 7584161895) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 8855211861385427648542) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223028284) (lf 135249997512726) (lf 175926223028284) (lf 175926223028284)) (lf 130857723322538)) (node (node (lf 110512261177481) (lf 864777994370547742) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068532865973856059404) (lf 6715425586424339398702) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668971721) (lf 17181573200) (lf 128107668971721) (lf 128107668971721)) (lf 1990771)) (node (node (lf 936845489248239752) (lf 1008913531129298998) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8855301943827363070096) (lf 738675560435449868) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12618104419007622332438) (lf 3350935)) (node (node (lf 153933305774088) (lf 8264925050528321617936) (lf 153933305774088) (lf 153933305774088)) (node (lf 106115288719513) (lf 140753863925876) (lf 106115288719513) (lf 106115288719513)) (lf 1990891) (lf 3408183))) (node (node (node (lf 2483200005) (lf 734170311808974864) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 8264961087021922041886) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 17181212708) (lf 614467) (lf 614467)) (lf 16175177901)) (node (node (lf 1140957195) (lf 878297596123529256) (lf 1140957195) (lf 1140957195)) (node (lf 1433647) (lf 8855337970971087274030) (lf 1433647) (lf 1433647)) (node (lf 15839297676) (lf 17181868148) (lf 15839297676) (lf 15839297676)) (lf 7986667575)) (node (node (lf 5704425477) (lf 109956800512067) (lf 5704425477) (lf 5704425477)) (node (lf 11363716799950764785684) (lf 13288824902) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 123709622509721) (lf 3244303)) (node (node (lf 1269899) (lf 8265006115321614434320) (lf 1269899) (lf 1269899)) (node (lf 1007679) (lf 972886380290555912) (lf 1007679) (lf 1007679)) (lf 16443580645) (lf 3178821))) (node (node (node (lf 2617319431) (lf 963859940119330832) (lf 2617319431) (lf 2617319431)) (node (lf 97318121808009) (lf 6641611585233067819048) (lf 97318121808009) (lf 97318121808009)) (node (lf 12027736550504384708614) (lf 15839133804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175194287)) (node (node (lf 9961448974183116652550) (lf 963864889196724268) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131404458762415) (lf 8855446060660679245876) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712329) (lf 135252279689334) (lf 1712329) (lf 1712329)) (lf 17248919741)) (node (node (lf 30238650327059) (lf 684626313834856464) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 101166076878884) (lf 1499191) (lf 1499191)) (lf 6510321749) (lf 3473693)) (node (node (lf 855771350710796430) (lf 8264852997332330070040) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 135249326424076) (lf 4362575917) (lf 4362575917)) (lf 6912794663) (lf 3391829))) (node (node (node (lf 13355901063) (lf 89620398899224) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 7084360466799689891884) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 114362363281476) (lf 57729796874249) (lf 57729796874249)) (lf 1657386792527921232)) (node (node (lf 44531361882121) (lf 1080959579020197934) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751783057) (lf 8855446067257749012544) (lf 106114751783057) (lf 106114751783057)) (lf 1728595) (lf 2105569)) (node (node (lf 118208171532435) (lf 7379454313390888255504) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 140750642700356) (lf 135802102669479) (lf 135802102669479)) (lf 843877) (lf 3227943)) (node (node (lf 99517413531813) (lf 8265006119719660945432) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 12349243412) (lf 4228309023) (lf 4228309023)) (lf 7047028777) (lf 3309923)))) (node (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 100617059377319) (lf 783713202218582046) (lf 100617059377319) (lf 100617059377319)) (node (lf 141300197744817) (lf 118759605059606) (lf 141300197744817) (lf 141300197744817)) (lf 13429734148749317144620)) (node (node (lf 7379454313395251101828) (lf 86867056287774) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304007577771) (lf 8264952088618760306734) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769540) (lf 16510550134) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16443662515)) (node (node (lf 14161191059) (lf 105558753935395) (lf 14161191059) (lf 14161191059)) (node (lf 7717937171) (lf 9933119508) (lf 7717937171) (lf 7717937171)) (lf 135804250415303) (lf 3547567)) (node (node (lf 119309428007063) (lf 810727103401459728) (lf 119309428007063) (lf 119309428007063)) (node (lf 101716973658265) (lf 91268592222216) (lf 101716973658265) (lf 101716973658265)) (lf 1597603) (lf 3440955))) (node (node (node (lf 10000343173) (lf 774708755769425936) (lf 10000343173) (lf 10000343173)) (node (lf 1333122667058085924) (lf 8265006123018195828766) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1728707) (lf 114360350015526) (lf 1728707) (lf 1728707)) (lf 15906676909)) (node (node (lf 9887652990688889487364) (lf 92369916166184) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142112669538808283150) (lf 8855401021365870575662) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040648847) (lf 891809494249029668) (lf 16040648847) (lf 16040648847)) (lf 16577781975)) (node (node (lf 99516071190675) (lf 117653516222531) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 1769595) (lf 134702322573477) (lf 134702322573477)) (lf 119311374549144) (lf 3522833)) (node (node (lf 156136825651212) (lf 8855337954478412857360) (lf 156136825651212) (lf 156136825651212)) (node (lf 1548467) (lf 78074720927756) (lf 1548467) (lf 1548467)) (lf 15906676933) (lf 3342661))) (node (node (node (lf 4764852231) (lf 1008913528579162128) (lf 4764852231) (lf 4764852231)) (node (lf 128104447385737) (lf 8264952085320225423400) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430036103) (lf 2097328) (lf 14430036103) (lf 14430036103)) (lf 16040943791)) (node (node (lf 10671497359) (lf 1008913530458210348) (lf 10671497359) (lf 10671497359)) (node (lf 131403384938639) (lf 1008906378532257846) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206729) (lf 972886384317087812) (lf 15101206729) (lf 15101206729)) (lf 17181868220)) (node (node (lf 84023517438318590189256710) (lf 6346391609265000529936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 101166211096614) (lf 65424633159703) (lf 65424633159703)) (lf 6510338079) (lf 3408159)) (node (node (lf 352291) (lf 7084324427007554584600) (lf 352291) (lf 352291)) (node (lf 499757) (lf 91268994875406) (lf 499757) (lf 499757)) (lf 15638257831) (lf 3424599))) (node (node (node (lf 40133852274697) (lf 1008913529116033048) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772016811) (lf 7084369473998944649260) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 134153572876356) (lf 128106595147973) (lf 128106595147973)) (lf 132507192074417)) (node (node (lf 1225023080250834952) (lf 864790095440904244) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 132503030833321) (lf 1080987063388209236) (lf 132503030833321) (lf 132503030833321)) (lf 1089988771729391762) (lf 17248821441)) (node (node (lf 118209782210711) (lf 6641602564839673528336) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 1071965571220619334) (lf 135802505322663) (lf 135802505322663)) (lf 843843) (lf 3457321)) (node (node (lf 99517413499013) (lf 1008889885857841176) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 14496727060) (lf 12953575583) (lf 12953575583)) (lf 1080992019110461640) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p24099 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7746f882bd1bcd380e07880849a83172c22947ff83c61ffa072c0e500491ffe1ba8d4086ef17a41bb472d8e5a1ffc2fc4e018ffe1cb26ffc665181d20ae21e80770a561182400c82b1001202e40c880a8347068c01f80a0889b10ec024844c8f3720bc3cd83ba9bdb17746f64dfd88021bf4216436d853a044210ec1dd06ae0db41c7821d056e0c323dcc7b91be115de2bb845288a310d42284dfb87d20d2a6f2c0651bca30326fcc1e31a8137966f2877a8f8b10ec22647b981ae1cdc3e247438bb61802045c7b910560194045437390521d0a1b6c36d06e60a726fbc6a307a1074e0e98db49beb04640b04d6585a235926efc43506be11546068ddf0f8d37b62dc8dec9be714942aa4df18b9e114a14fc2cb053e02c4141437f849a1a14300437b86f60dfc1e847f590561fd42c14def83c608c2045c7c31b5d02260448001011537b623f85fe86ef0ddc1184d5f886600bc22241998332357a6f5c5d70f8137a63a9875e9b4f369c3dc4c0d83ba175c10d472f8bbe3032055c72f0155379e3e38ddf043137963d387c91b5d378e0d382610145342e2068d6e8553002400c8d0a853b0aa414e83d09bc3350c3e14149801200541a481489bbf1f943bc451d8a3a15526eecd8d0ff1366621e84811b31376e34d85c30b4137662a184590a79375e2e18d9a9bab10ec6854dd386be372222ac5d30a1e1152395c7e50e5537460ce806901410e2e2f3806d08c10e261c483c50715373e2db86049b9307746e4473790321cda6e6c00d0012060a6e5c009030936a66d480869b931734030821a8e8f20343a3435584ce1274051435186aa0efc1a84d4180f23502271c4e30ae9371e32a86ec9a9b102c6a6418b880e1bba0c3c18b002a061a6e2c1e1008e080a6e1c3f30abe35ca08ec11d028537061de86f70de11e1640987849b7f09cc162420b8b8e082a6dec0ad019507561e183bd03a936ee07180249b73190c2604db788060e0a3ffc7a70ffd1c2638487f883e3076c019828f03e136d605680ec9b671a6c35947a587761ed43d24799904a1e626a7c4091a9d368e0f2827900491f0602c8da28e131c243e084529b63005c2d04daf8bae114e21a8452902f203440b4dad86420f426d5c04d028936a63b987229b4f20ac3924da58ee61fe26d1c43508a602146d0c7c110521c8a3ecc8250fb1367e3638c5c9b3b199407684c29b3710ec2498d99808611326cbc5a10d4215526cac5d90c01364e003876710521c1a6c8c3f10825363e1ec841490471b3438cc7191045110e21984429b1b20a43e04d8b9846315411c8c389b13076c0f84d8780f2130a6c2c4330b4e11c42214d838e621daa6c0c69d0aa935fe13b80b101d935f608e814483af05b40eb4d7b881a1bc2686c4051a1935ce6b985669af31b0c3774d7787ee05440e44d758ad235ce20b8d718fde1fc43d84d6f8366074a6b6c4010dfe1bbc2f083e51ad71b84308814c9ad31bfc6b3c4010de1145628a8d578fbe1d82218c65b0de20f1c30b414d8dbe1b8434d85bd0b41051e0a3800d029910be0f080410b8a0d1c12d8208814b10c41de842e8147029400480a2987b01a4051470d8e4a1c2e003870d0e151d3e412874e981f102c3794c0d83c60dd4128823097cb015402b805900a601446078be5181a313c61e82d103c6318c1248375045530fe2d481f0981f03dc02a8053187e303c25d8bda987f03dc02b80511aae314461f85eb1ace31926abc0f700ae016402980511aa2355c2f58d6709762f8a6b3c1e304920dd41184d6583c6177c126822e9ac70ca41e84d6186420e126afc11d0311355e25d8bde8f7b10ec3de48078876078402780248f7b135c22647719052201a3b4c7e50f791c5e4158768859f1c5c3b840b3836e02ca164c2cf05920f423b2c4d909611c7e3b285690e3e1fca3aecd570eb908ce11985e50bd21bca6aec5e90461356e13b82ed05cd356633280eb05cd355e41787e69aab09dc1734d53897a12fc6424d5198a22f8425d8c4e9a9f06cc07581d49a9b19943784d4b83c617ac1194d498c8212da398c8190e61351e1f2842c8e8320343a048039032200a6a2c6350c822a523c9c71f0f25350e41587b89a8317ac11847dd905e1f7269fc7530fd11e0e41687828fbf1c643ef4d3d85e610a269dc7bd0fca1dba69cc791104a1d5269bc7b910561fea69ac2f3084d34ce13b82e28c7f176c2ff460984ee18fc0fd82ac8c0f181c2c28608902307ac612471b8e362042213c3a1084d33de1ce8cf69a630eb41b14d2f83ca079c1e84d2d84ee0ac2695c20d019a0baa694c3eb0c821b8a693c3ef1a1d349638d873d01f5348e3d58753905a1d4a690c7ab0f1f20b43c74d1f887e155268ec4f90a0d346e27c85149a3303240ff82b29a2f0c8468ac27707ce0f42390c7210fba1452689c3e705660ac40fb8314954b0fc41f78aa49a23083c61c4d0f86360d8a686c1b302d6074a685c5c3089934263b3877390521dca683c7a908251ece38f87b28f1b204c3c64787905e1e1a682c11d0049340e0d981d49a030fcc20b8cff839633f63d48cfb905e1d7267cc39b19ef0f842134cf587e21d661ec841701761ec40df871d8e3a1d62679c0bb037e106e07d8753105a1cea20cc41b07561062678c55907b206f22b6c55f07e607222b5c56d0a8a15aa677c3ef083133b630b83cf0aa9) (q (ReplayFast.packedGroup 6 0x1f1273bc6b71a4d1e4e19b87930fb539d62fa86ce9ce71bdc2b941cd87ee15840ad86b7039a0d8c738c7990ec139be1168d4b0cc2131a736c65905c539ae3ad87da904f1ecc4134e698bea19da733c1f71cca1b541564e6583ee0d32731c6ab0d99398610783609cbf13942ba4e5d80e2009272dc6370dc1394e1f28e529ca310247284e599b021aca72bc12f0379395637f842c9ca70bdc1fe842c9ca3037468143a187420c1c0524e4f8bbe08b2726c7530e99392e0a786b5070d39262dd82049a0b01bc6824e478bae0862722ce3907a1390e2d4802d0e4a1c8c38b87730fc207cc5ee83db04e61e72044c08717ca02223cec5cd00ae2f743ce821a9c831e24162479d86360fd4162878d0f391c3e280870e9c7f03bc3e0482580e2209271ec047040d38ee04584429c63012c7184cc38b8e013c6614e398c2a0a0a2cbc5970b0e1aca701c02900a6380a71bc255068e0822396c0290b9203dc336872d010938d62e3804f0f8938ce28c85549bbb17246ee4e3184ba16ec1a282089c5f16dc2ff4e2d8b66110a2e7c5cf005203dc3e04e2b8d1e181a2eec5dd0c0538a61908386985730ac09e4e278b7212443024e2580f208c2711c4970c0d38762ee84870c0938466f382310b0a0824103833905360b241e8836f0455379e1518343040536862f5822e9b0b0a6c1e84d3780a637c4665cda10105332603580a0998b1714104425f84be01040358cc48f7f16ec10342cf8f7e0b3c0f94cc79c4617e2662c5df0b76330e6f7822f0412345c1034cc1878e0ac265fc68f0c0532f62e3820699770a941034c3f8082080a22bc7c908ad30f6036848b013d30ae3a0876c9853010c24a809e984f00ec2d48c1b8bf21fec6a1844297bb173411d82188f2f1e5c1b1482585be20923e8cd371c3d00fe01f8bdc8bb3184c2ec47cf87f610a22bbc0350aed1e862b387a10fd115de26a87d10f9e350c6c68576980f0c841a545d38bd208ba047c27f0b4100fe01f8e1d1856301c612808f00be118c7088c350ba6114c3e18d43049e01ac6178c2d0926069c6138e1f1786066461147379bc237c233cc6150bb302bc141421d87fe340a0a4c5d90b6a19e4300403f98462f7470e803f011f1274616403f811e301c39b8c21185a30bc70e849308c630ac6d787c31a86309c70f803f02122f0a01fce1d08c630ac6d787c31a86017c3e4877b0926309c70f85d7184a306c01f809b02922c945e18c330d8e30d461b84250439306e6158d4317e200e46c24c079c3a30b42448c2897df379c26a482f8cfe365210ec3a7043a0ea23fbc40707a11a06212868106291f8e2128316888b0dac0c44199807a30f2047c82f185e30fc5f78e1d187e023c6648cbb1c3a08d402d8463197e1f8c3fb8cc4811f387461f826b1992306c65d8c2b08c6173404782351c4a0d5c0cc8cbf1982301c6d784930f86363465e8d430ff2169c01c8d69088a19bc2808ccb19861b546634e2588c6379465f4cc989123302662ccc519921b946654ddd88a619b46ee4e238ff238866c68dae9c3f00d46c2470f8b5e111206bc70f01ad387639b853f1859385e32c86069c2b094c035809e8e6f30b40d38c248e1f1cdc3874e09849601ac4144de78f461eea6efc5bf096933ce021806d19e5376e2ec84c69adb10140e745778aee110a69bcd371ad3169c2fc4cf388c216143e24c3f84c23092417c265184520b6340830e90530b4c412c5e5045d206e2068d02903317ac23048139a3e3822118c249046120361ef8cf28fef173c6f3423383c608ca3f8c03d1c2d1fbe0338e1486ff16d41bf47e58876376a3f1c0651bbd115621a84548fc3076c61f47b59ada35a20f7c1db03dd07d60ed81f483e7076c0f944478866111a10ac1dd042908660ee8218842f077410b460985da182222bc43508ad1d6e3da875a8e7f1ed439f47a78fe21fba38ac7a70e291c4e3f287128f8f1f943e347498fca1d22399c7e50e651f3640987cc8eff204c3bf473d90261cf23e5c8250f951e4641287908f4320b43d04711905a1c42055c82d0155154641785508f2b20bc3ca47d3901a206a3d1c8190fa51c1e41487068b071fdc2c145518fc215423d0c7e30aa10eee3d183ba8f3f1e7c1dd479d8f420eea388c79d0775001e38880068e1f1c3c00347078e0e001a389c713000d1c5638a80069be3017c6f84149834a05221aac1a706a930360328c0c8417078410541f18b5a07c26d7c0651b5d075e0d981d6824f06d4093428383ca0a0a117c1e3045d08b60f1822c84130784104420583c20812103c1e1040d08ae0f1822a88c310f4230432b83ce0caa27fc43f09fd080e0f0820283a306cc0e841cf8366073a1c0c075070120ae2f3882a8e5f01d4397429f83ca0a7a6b2c0711ac935e62038d789a9701e46a54e1b87960f1c1c24e1982c6009270bc261187b042404d42b58336098461e42af855e0f0415a4e1584c2041404d4e13820a378a1c5c489087a147c1c54d178806345a708c06b049e0dda3bdc7a70ef537461b483d09b4b36942fc4d5d8086124c6e847098b961c221c0c1e3070235726eecddd0bf108c60f18231045e0da4164437783c60dda707c5031c1b1fa43ebc82d0fad1ffe12487fe9c17348c2084e099b02155409184fe9c0f047c2aa44458866111210dc1dd04350a7e309829e9c0b09241ba83a69bcf) (ReplayFast.packedGroup 6 0x38ee32786530b4138462688e3a8e131194384472d88ee1cb22bbc4650aed090e1218e109df33bdc77c4b2188d62c822d1c5cd0b4538962f58e248f73017c3dc4ddd88d637723e8c4710fa12d5e2d88b569deb016477a4e8f880e3a3a763c5611d8d3b460158ed09caf0f7472b408980520222732c3e71cc938b60198e2c888b04842224ec5807638b224ac24d0929391e0328e469d1717147624de787ca3a2a387c0390e1d337612a8de699b733743638cda997b013c65e4e8787ca3a1a40cc0791031082e027820a9df335ec69d8d0d0bc21b1277bc3ff1d693bc62ac83dd0ace34fc75f4db7843e36da2b8c4eb0ae13bae1eb84109dd3156c7514ee7881203ac0e74ddf9bbe12c276cc55d0ab2159a6b6c17f1ad9397626c85708a2b14540e44db18ac2054c0e44d319a6210426d2cd290c8212dc25a82af0b86013c3de4d8781be340a69dc40d0ddd2f760b5840507052e3632a8d7a97130b8c17380ad1cb92d865b084c496d719043704b698e3e072a5b1c4db09692d866da807309812d7e1f7841086cf010412b8e8886cb0d9c1d9836496b7015c5ee4b59962a03c458d4b57866607ca590c0651bb92c6612a834e9627369410c4b1189ae130a586cb2b168a01141bf49538b66254a167c5b300760b3a4a9c03b12a50b3e3878333059d2c2e01d85b31b1122de0da81b7116a22dc0124b09803236c24a9c4431a7636223f1c1390262254a3a1c4ad16891a261e483cd0aa61a9c36a86ee8d0f169c22146038d8614d20a4c1491655125e2da8b1882932d1430183c9092e052432186f2892f1a142da82350e85052611a8149092e2e32301cb45092e00fc3018eeb1621180e5a28687046a180c744800907920ddc41486f28d0f2d6424b8b89047a2c92301cb69092f08d424b86031d12011c02784b08c07180c01f8b0d092e08d401f86030d0e3ba45858495090e130a343cb211619180e24b803f046a1a243438b090c051a1e11a83c30b820a9c76286df0d0e1f8a301c2350c063ba47788d870c050dfe0db837e8d1308d434480091d12125c01f8b130c0601e403884c2962708d424b8b098b6a2c4a344c497007e08d41e1868916123a2415380471d8a3b9c36f842516ab0c3c070811096131a2424b823516122c4e70e8ed8961308d401f86031052125c77484c48d1300fc2da85c10d11180e584860316252c5e06284b08d132c5c582449796ae138424b8b590d1208d45aa85c1054e388c11a8b4104762c9c59783771d8a2d343638b4a96ab2d6458b8b59046a2d5224bcb59046a0024744849696ab1a3c5aa4b59807e2c125abc03f160a1a2411a8b57054e0c5c597842516a12d5e11a8497962e1a3c24b8b55892a2c865af823716ad2c5e592823d16812c2e5b5823d16ad2c265848b63046e2d6a584c23b047a2d52301cb0b04722c2224ac6850bbe180a1bfc2ab019501a62ef837e807f2cbc01f81a7167900fe5958235162e00fc0da81b3164201a40c2818306f20dd45928b650d0a125258bc0411d111256303855309161274296403f807e00f45958043046a12c408784950145177634285b50bb9125624c8b3c807f053c11a8b5916c22cac3f78ef7014206642588553092a124c58b84810a5e078c5b2803e9def01b459587ef16b2130a5b2cb2704722d025b0c2351d122caa5accb59021e2caa5acc2350146026c24c849b00d62d845ac8e8916c92d665ac823917113a261538e889c6f171471b4ef588d2114a779c04501951a3e34782631c45042e085803d013d3bc641484c49dd30b4403888291dd13bbe11b80849ddb0dd41154da99b522f72775cb2704762d022d1c5a3047617e2774cda109813b9e595868716a13b961ec8ee38ab2370a67eccfd0829368603c8da09dc311dc2d4823d0e593b7e3c287ae8b9f11b42e746038b6a180a59bcb3716653b7669d84429db710f42604b198d06180258bc1b5036e10ec0218024900f06d40db8b17100e2c6276cc14909813b5e3618386963300a40178b189dab177c12886009b07360c05f4b17805a00a458b4ccb8d761bba22acccb08a93b4e23187c49da301540c88080966f2cdc2338b409b4f110c6d380849d9f157c7544df58a1a0d5c02a81911be93b362ef822e9d9710f42644ec987e61052763c153038d330e2f5807919853b161a382049d871054760c7990f593afe2ac8e5682fb05dc0be80249d7b150c29946318c62189c2d04ebb8d5e1ac42d04eb9880a05fc6b745918b2216143594eb7880a05ac0e74eb582da35ba759c5591d453ac62ac8ea31d5f34fc2b34ead8ab23a8c69f85689d5715ac07d873f8e7e1fca754c1cb05331d742b3429585320ebc14a4ea7819a1322752c4db09893a8e1ef80bb037d3a8671984c285d30f5c31942e585d20f1c1724e9f843e0e2274ec6571d393a3e3618e8e9d3b102c3784e9b8dee15d274cc2e704920baa093c4fd024d3a5e18c83d09a6b0ff469a4e9587ca1b82749c3e1073a10aa748c07104553a3e0b9838699b317d466c4e8d8bea1b42745c4010df210aa744c5c1040d33de1fe8cf69d0f1c143704e858e0a397a741c3e108553a062e082049cff083c15f4e7d8d6a1b3a6fec2f3085933de17b8cf68c6709cc14b44e38e02138a113c2271b6d160e38985828c5318cc31485a0903f207c3674303860637f273dc4071cf3195437845bf8b7e))) (q (ReplayFast.packedGroup 6 0x3e160a781c89ecb1ea420c4625878a3d92310c0b5037115e631285790c413d0e6918d909dff0f9c77f834a82c7058c0734efb896e3c3c71a4edf8dc63aec748c27f0c2d39a633580fa9c9f196c30b46a19af6103468184bd192d0ba67758edf05d10b6e67d80cf048b3cdc2a681ca827b04f41c982451f021a8419083930806393c10f8db7070a05bc59786c107b20c841c983e905b6100c69783d104fe39a43a987ab082e0fcc4558f3b1d763d0a734c3d907d23e64166834e9c9f03bc3a0c31718950b6e20181b302d62f741e882db03a11a865978d16848b3e04122813c8c271584680424581de1a84189861316563d341c983211d1e101c1f483d9082e1eac3a98f991f0a0d3c1a58813070609140d44613880e0e4c19083e9036605ac5ee83d103a2083413880b1019a0a0c30987409a8b3bec20b474181de0f643a0841707e22ae4539855b101a132c25a84af0092032a3a0c7a90f561e1c3a98f8d07e20afa350c39306423a3c1f486a11e9a0f6420b87a90f5633ec3a98f8503ee0d2c09481bd0ab62ae45248f4b15f91a8620383e907260c840d9816b17ba34bc1e883870bd209ec7488e65059b347c75d42af9a3e053209ecf81055e0b34077839f027a0c5c20c87ab0ea61a847ca46cb81762f1a350c4190f561d4c1ec8f990f5a1c643d7871b0f06102c1f4839f165634bc35083d104e209fc3328d1f0a4a130426583e90d961b8c1a9861903d239a41498a548d43102c1cf83cb0cca37fc35085e905c51b2e3548ebb0cc6303c35a86cb0bea393a09ec40b08321eac3a987a919f6063c1ec8d4f1e7204f20abc5f51cf904f613b828507d20cb46948641068e0d2419d82b31a2a02d45a28b25163a06fc2d680370a8a156c0fa8adf14921db40e4874102ae04f2166cf81055e35141668d4c9b5307f41a5460f83fa0d4219ec6190daa0a4c0f4834c859b312c20c87ab0ea60f647cc8f970f520fa40778317059a0cf436a834e867b10643d5875307b23e643d4818f059a1b541a88235056e0cf41b3824104b22fdc61d8ba318d2015c01585f31b510b361ec83e908162cbc7c983ef0c1e0f441668f8706963e6609481bd0372156c05d8a8c9f0f09646358c6d0cd231a2307c3e90dc608d41968319067e2cc46358c250f36183c2d682891f0d3e5e3a98f949a8b3e046a282ae9ee71ad46ff4d4598960f64205827705da10643d58753165e34546a283d908321eac3a987ad0e3209dc1f38d290c821aa419f82b3016a06fc2ad8e8d14d535161f382851a8a34a419f8aff1ee60aca615c0b5037d0abe7c082af1f223cac6c787ab0ea63e347958d8f0f561d4c07783131f2a3cac6c787ab0ea60e7c7278c2b1f253e5654a8ee915fd3e4e5408ee915bd3e460778f8f8626312a7c6ca731f073ba455c4e4f94aa3ba453542af9f0203bc7c1839f062a10643d587530f523cac0c783d9055d30ae2fa8d111c9e3152157cb2d07ce0a141968d290c820d1c1a482ad055e315c6118bf504e202d42d680370f3606fc0fa811b0ab630aa7c5c2850c8231ac2d68f8783de1dc43114f8381de3e1c7c181f71ef33cac1ec84170f561d4c3d483e70c823de415980b5037e15142ad8ab914923e260678d009ef309c41e5834b025206f42a4855b15722b7c7bc8a489f0f3e140fb8f869ecb0c8c7b24f8787ce10340d98d2f0c82347c7c383d105660c8c0648f649f0f10341e5834b027e05047b24f8581de3e0e18a8c4a9f031bd41f48f769cb71bd41f38e5a9eff0f1c1594f7d8dea35327bdc14106953de60678f369eef18d43704f758dea31ca7b9c0b50ab606fa7b8c06700de06aa7b7c19f1add3db613e83d09ed707a41a846578cae35ea7b4c14f070d356e3328d5a9ecf09ec1e84f3799f61e1c79b879a9c3305a470c4f6581ce340a786c40d1e193d8e1f383d1069607fc6d14d259a4a1d8a6ddc1d101cf039c6dd4f578f2a1e1c1078f569ec309c41564f5f87720aec1b040e987f2072a072c0e901c93d760da83231a293d6e29e8c669e97033c1fc8f109d232f740b58f4b045d39be7488e6e9eb303340e84f579cc20ee415f4f5580ea08ba7a9c02303093d4629284c09dcf05ac7734f4f87e633f46d84f4d87e20fcc5114f4b80e207427a4c23300e2340a7a3c04502893d16501815b13ad0f061e583c106993d0e2c6858b07960f0413e834f069a012c09f80249e8327c45708153146d3cfe19286a69e7b0d341a7804b040d237e46d88df0b41356e2058f1b04ee03ac7738d5b07020baa79bc2bf06b2071278bc6c11e2d1a861718f3705cd149660785550bce1a8429286c49e77102c36086bd011f34bc04783d09e730fcc1f78a368f7f011c3df4f2b87e23caa79bc0711bdd3cd669184189e672f84798ca67155e2b747488d109e5f09c41594f2d978e31440798be09e570fbc5534d5588163552794c32507a116262c485850d893c9e77f83528ee3200c3b546478ee2191a6c2c3e706723612792c01b0311342668481f29e4701ac1154f2187720b0278fc31318bd3c7605882829e3710343794f198cc6168278bc6bd0b413c5613d86169e2707cc684821a9e2315840e54f0f89ae12d2786c0cd1a053c2e067815103893c2620283d09977011c65d4f0782b63c162b081c89e071ecc20c4f018c860b0277fc3cb05653bf615782b304ee0c5277dc7870f51) (q (ReplayFast.packedGroup 6 0x2f8462883490dbe1b8c62d862b094e31342d78f1d0716308c0f9876f0ed23b14231854318a50e2e595833904ba0f4462a86e71b3d0d260b482511a2603bc5cf8f8106262f1c68a83470692308c5fa8c5f0daa315c14789e102622a3212dc16904a2344c0778b9f1f020c4c5e38d15074e08d41f4832d049e096c1338c391846315401985a903e61dbc3b4848f0dbe1b8c62d86c718ba314c372838b18b2313c5908c51094e31342338ec4891f03bc5cf81691f020c4c6898d1504a22f1c1d3825b18460cb41338c550b5208d401981f30ede1da43588f751e56363c3d587531f2a17cc62f86870daa313462b80430f8a19bc2478c5084a3344c5cf8d1501de05a41d382351f020c4c1f4832d1f822e847e38fb71846094401686e318b612b425585b1189a3b74628425182d2344c0778b9f1f020c4c5d08c23005a34541d38235065a1aa436a8f7518ae3cac6c785ad0f5a07cc38c87671b1a17b41288d4b18aa313c2e5805908de114a2f6c26d0bda1b427dbc0ef07d20d1c0fe86e31b7a12ac7db4fc787d20cb437086df095a12ac1a38c4d18a2308c01785b31dbb11cc76e81f29f8303bc0b48b9f1a2a3e04189803d1b7a032c009809d09ae130c2448c52973f0fa4689816901de0e6c37c84011f8210b25cecbab173e08e45ce4fc19cf20c427dec63516c53ede5f080f518a11bf637e89e69c7302c471c4fa99f5200f400980ca9c9b278403e8a549a2b344c0b480ef027a0e7c1868d1499a71b843158cd2832f29cc4f38a5b157201f40988ee91c9a065a76bc40d02fe3b5a7dac4fd0aa93e3e37a8f8e9f3b33ec3c381c5057e053c10683829f37135c40c4f01841a3c027cccc010ec13e2e75c853c9c7b3de471e834a9ef30d2c2e2834e96c3195426d8b608c9f01dc0c4433f89b61314327833e9e130c847844f3d869a170479e4f638c6a1b8a307c1410c1d3d1e7e18a8c8b07084c10885829e6701bc0c141f5880207d2785c4b51dff12bc0248dbc91bf1bc432d866111bd344e6f38f8101de05a47c74c038dea3dda600c74f03252ff620b8d231f852fe66da80091b792fc632a84db1e3620ac260470d86423e62285c55b0262142a37ec07d14b5194e1fc87871f3a0b12294c6f905e2359a20dc70d010d0d0605d8a14867f136c26286530b4218c42e184ae83eb1bf473c4197832e279a0b4cd290c82106c20c87ab0ea605a41ec833f03ea21ec7e18940867f25147e1887e83eb0f9c0fa81f702d20cfc1a0839108363cac20c87a919f61eac3a983d917e22fe47e18ab915be3c2c52481b30a512fe61f381f503ee05a419f83410722106c7958e5b08321ea467d87ab0ea60f645f88fc101de27c44f389ff0ab606fc05a8d1304e20f3c16d89d70a5335bc17888130aaa14a478d4bf1878e103415980b5037e156c55c89ff15be3c2c524482390461eb21a0c1f502d20d040fb83e70642101c1a58eff1f7a3654010800f02890d061f381f503ee0cfc20d8235065a3de46128b2f18d610347c58d2f1a3e0d0220dc1f503ee3f040b48235050a0cb4799841b0692300c5f88bff0b5a150c0f784630ed6254c4018bf90af212342488bfd0cde300277fc27b1ece0acc0da8f469b2b101c19086b11d763c5c7cd441b9f8207d40fb892b125e08d41968c2518d63e2c1a0c60b0c1a3aec3308c6c82d334a432081f503ee0f9c19f8fc1027a2bbc49781f5073e2abc0b481290682050409f841b036610346818f6288373f045578aef0ab624ac4978a3f019e1ac4178841b168f12d43de84b6883703bc05a8b610376132c20d4169925624bc1cf81f707ce0d2c77f83210646030c0648add004a0fd404681a9029e05a40b88a3f15e62d1635b857d89f214562b08514867f09dc17682ac85e3196c7db41f58c823f1c19f8fc107ce0a141968fc9056e0bc47da83a706ae345c5a286e306921ac41a38b1d164a16b401b81f50ece1dac3b988030c4615f43068b4705a636545938b65042d3cce79989f69f6b3f1c7e4833f1f8204f46948a6705e22bdc2fa827707ce1ac41a3833b056602d42058fa71f693f0e2ad8fc29f933f047e380ef062a0f9c37a86e09f8f19047e34f759eea27da7e3cd29067e315c59583e7050a0cb41a4834717ea0ab4611803703ca09ec2d681f50ed6200c311860d18b2347c7db4f7586922fd4799c13115dd176e2fa85db18a93cc66fc84c89a2b2b745338aaf1e623ccc68880cf045628fc0b481d0867f3dd45978285065a34a43208c6b0816345419f8341184a2fdc2d6803703ea1dac40186230c1a199463645db8c02176c6ff4f7581de3f046258f7506293f162ad83d91f8704c40de4cd5847230ea113c16f044d334e69d8d7b0bc20aba668ccd519a619a46684fc18df20f9c5b542a187ce0ce41504fbf826234727dec011004605127ddc3ff08553ee637886ef0cb63c5a7dbc6611d753ed65e88b4105393ece31486170b413ec633282ea9f5f0c841c142a185420f427d6c07d1609340e6b7806f1a053eae61c8be1057a31627d4c03d01353e9e6ca86010bb61bca6bfcd7f1b6a0ac27d2c45909813e8e0678be29f4317cc33a4f9f89fe15520b1cd6f02c6340a5edc07100ea2f6a7cec6430de13d8e1f383d11ec605046d14f9b844a0e127ccc17f070d3e5e0a78d6e9f27101c3618f869e9310347a44f8d8d861bca7c3c6550de5) (ReplayFast.packedGroup 6 0x3ddc1de8e78808b0ba40228a1514e60fe40578a7b07ba194c37c8a87104338e420b465385d229cc0228a1501de3c7c20083e5015e29ec370863b0ca630043af46539e962a4466588de85d30ba4410804505d2288c47a8b0d155d0ba602288f517f209cc05783df0dea33541fc82e91596341c1fc80cf015e0b6c329840715850ba61fc80cf07be09cc1748d950c861d7c3d581cb0a8a1bc475184070ea20b6c2088adc99ab09cc0578a31147e3d346ca8cc497f303bc1898bf898b7101c7c64bf981de2cb413980af01762f1c5fc8be1019e28c451f8f4d18b633163d58eea88530fec1ca842891eb02ec1ef83e5008a02bc47a8a31153e033c13986f90802194c66287810c6523d666a83e50df2100447a88f10de21bbc3308d6a99ab01141f286f908021bc437786430cc2196c71e82e907f2335271ec0cf19ab229c455814c808b33540228a73150e0fc40578a7b1b1e38e63d58c018ea630026cfc6351e1535f627c8504808b011439dc6f517190ba61398d951c81011666a80af017601145658ad7153e0fc4139881b05d23bac06687a90f5e1e1c39e8e690589011605d8cd501de0c4c39d8a5b155e312c40d8d7d1e560e6402289e69afb0f7c20a88218f561d4c7c1473b8176335407783131afa206c066873b07e20fd45338add073227dc022cbc7025e011239dc27301760f7c6ca873b0f121eac41080fb058a10443218af71e3619b473e4d9581761d4c62d85491d4535f666a8f909a733ba45774d219eb203ea676c12f027227fa66ac3e50df206cc1ff8cd39a5e334a662c6190dc1316e1ef87530f061c440dc8291865e0a42626c7a91dd530062ec8a8c961b0fcc7754b09879636da3b4cc010ea91d0616c831285bb0b7471c404597ea01146de4715825604d438a42c78bb229aa161c2c7076a0b0a307c3f91f39176e7618d268bb30f742ad81390379154e1fb8f068957056c2b083631ce207220cbc4111a420cd20c2cd39066d05a60238cc4827b335463440af815e065c201832107d205a40778f81027a0e3c1c883171656317c0c28c5b0dc618ec25585db18b912ae3638fa718a9061619083e916560e4c1c786b10daa0d1c7ba8c5718460f6420c87ab0ea6183c1478bc7173e3cec6ff413d815e065c201832107d204f42558db7043e0e142ec8185069e0d340fe8d7c830b0c841f486af0d621b5436186c10dca176c0d98553036a06146768b088bb7347c79d45d9965e0fa436f86e10c56312c057819709560c846db813d080634bc1e882cb1b2a206c6bc80191ea512ae07781691f02379c3a0413d81de05a405783e9032e0c8420185d90bb634d46db86fd027a05bc0b2892f125612ac0128b151ed9176e0778169015e0fa40cb8321080617646f381691f0203bc18b813d09562f1a2ecc5d901961da40db8d9e8bb3011c022834a832f02bc6a7819686ff147462943418dea195a0cbc169032e0cb405782b706fe176c2ec834109560fcc6c787ab0ea602ec0b483d90c1f3d1c4f045d997922f1c1d382550492098c130823517862f145e885d9173112ae05d8a86845f28fc4fb815115b9065e30783e9015e05a40778c4d0dc6186431d862b0956065c71e8255045e0f3458683529c7b0fa462686e3095602bc595822f8cca3d420cbc40b173e065c597822f1e5234bc6de82510b4208841754c4d815e1aa462684190f5a1c646d4cdff0d6a1b32626c5db147e36a456e460f86fe176c0b483e901de0e9c60187408bb702bc2d7c6f91a990dfe0b4837f0afa04f454380bb0b5e0e7c5e445af82d22a1c05d80af01de2f1c7be83168afb0e746f3437f87d202bc0b480ef189a04f451f8add0bb60e7c2d7857d0dc6183c2558dbd1c7a0dfc5954e3d8cca149426145db827a2b74077816907d202bc5338da91ec61b8c18b8af70c76176a6d4c0af0afa3532626c3e9015e05a4077839d1a6a36a40db83cd189936a605783fd073a0fa469a80ef02d2367c1918e3d1b5200240a0803d036206a428e818c9c7b03bc0b480af07d20ff41ce8d351b3e0c946978b9f1c7a1b8c31d82509c7b05a40778b9f015e1ac41284da981de05a405783e907fa0e7469a8d9f079636f42854d9f9eda31326acc3d705252c6658c83529a2b10246ac457d87ee24ac49783e90d5e1ac436a8aef04a23b7c6ff86bf0d6a2bcc0ad857c9a273ba427c87210ea134261f48f3d0dc5313e6be825a80970d3c025834c989b3bcc71e4b9f803e00440654769832e032c0db83d08dfb07f47bd45ed84b601041a545d996b616a40168d088b5f3534057450b9e620baa247c6591d490e2e0aa815114990d462f486c4869307940f182e284b70d2c7bc820684a3197c78c417b82f605d4012422f808a011c1a84197879609f406580451b5102be1f481691a2603bc128838f07220c3459583930642101c1e880af178e065c371862b1e3a0a0c5f0800b002603c404d8ba0832f05a468980ef04a20e3c1c8830d015e2f1c1c986a9068e3dd4611819707b20fc420887ab0fae317c36a8c57096e0a3c22089e10a162a32057c1691a2603bc128838f07220c341f483211656101c1e883931f5217640578ba10dc21b8c14180cb1c9a1bf437a83470d623dd42c7800919ea1804117855b1b1629aa128c1691a260cb407783e9173e34547c0831304a22f1c1d3823504b62e8407880f70052)))) (q (q (ReplayFast.packedGroup 6 0xfc4163408d808a0fac04641d7897a12d20cbc5c30d6502360468045015e08bc1ec81d71e9a065c5188a9f019e105c3d487ab19f61d4c0e58545037e02d46d24197845e075c7a6808d008a312c1ec84170f561d4c2ec87a9165a02bc3208d290d52192c56f831b032e1e6c0f48f608c970e640a38c0085b7195478d422f94aa023402282db045e2abc51f80cf01de02bc565864118962f841cc8d7f13ee00540048413825e050c5fa42db815e29543258aca830b0f740c2408d811a29540eb8045015e19041178f4d07b2104c3d487ab19f61d4c3bb8a31153e2b0c06782db039609c42a281bf016a17423bbc04514aa075c046822f07b23d3420987ab0ea61ea467d8d290d5219042ec8adf14922ae40cb82db019e07a413881cb05661514615460983d23cba117c0af1a521aa45658add07ba0c6c5778185830a17620fdc3a5045d02360eb804505fe2954057808d14622a7c5658ad707e2033c1ec8407015e190420b8d010f561ebc2a285610ea61c6c0df8ad5016a1b0c25a8f0f0de6132c3048ad0811b0114694864116d6101c142878507322cbc6978d1f1b021ddc0fd85c30b6e309463084b718d2254c14e80c9018611d41938025011a2e8a3c2c78508321eac3a985d91572075c3c284190f561d4c2ec83dd149233b40678d0117f715140de4b43819e2c6a584c01d002e03b23c2c35714aa02bc4fb812f028e2fdc5ff82490a8637645f984631bca2fea3bbcb430d3f101c405865b0de5075e0228a55015e1ddc3c28ac315960f6454f83f1081a06cc69786411a521aa420b87a90f561eb43c387530e322c2456985910ab606fc05a8cd515aa075c066869f04e209ec16286431e361f9425b469f87a21a7c1594cd58d6e1b32584cacb07b22a7c1f884170f561d4c5844785815e2b2c1ec8a9f07e2242c20681b31a5e105c3d487ab0f0e1d4c5b586411a5233540b583990f0a2b4c5a1855b0b86344e0df80b5096d335656583d9161327b47e18ad28eef011452a87771612335479583dd082e1ea43d587950ea6176456f831b1a16053c0b683630d6e2bf266ac0af074a051c6768bf697f318b431e8f168f0b074406687849613103475c8d6f0366204c6944791825e064a3bbca550c97192c52a80450eee2b741ee831b0eaa1e4469486a9066e04e4577477794aa0114557877707322bbc58485d896871b9478a8f16961305ac0e880cd1a521aa43a887550f0e1f6457781390ab6347457986c30f0b3c6c3c283888eef10344fb8d6f025e053c0c987770e9918263218fa0844318241104a55808a237e1f186f916d522ae3558d1c9017168478b86610de51e16106864305851dde3a9864a845f27dc117812f18162fdc6e6811c8eaf0ca41c2473985da087c2018d32844309dc11082df0b4218bc30b469f83f61a7a329ca310bb22922163c4170f561d4c163464b8bb22bba2e8cefb0565065e18d81968a4b352c26444279a46176213ace0b1cad077e0f081e304d5061609c8184838f051c0988bf681f30ffc2134045815e011407c8a5514f6071c5438e390831071e1f286f90ca506be31a86da81f32fe466a8045015e03bc1ef80f914be299c46f8a0707e6105c3d487ab19f61d4c6ca8ea304e215140e580cd08161bd4332831705cd03e65fc8cd5008a06bc46f86f5038e3ce420c87a90f561ebc67d873d04ea102c6ff86650d6a1d4c77480af15a61d4c75185490a8a02ec1ef81b90f2a0adc18d8d95025e0d842e88271041a294417580cd01f603e426881de84eb02ec1ef8753037204a475185451e72102c0578ac3146e365409786651a02072413889f1019a053c17382eb1d32092c0d441c7881602ec1ef80af147e2b2c56e8af7063637fc33286b5038e3a8c2a285490ba21ce413a80cd099214941e78e99165d09d60578acb0636073407d827515e517461fb8cfb0f2a1e6c0e5836104e234aa0e3c3f7015e2b2c18d80bb07be1d443ab871d19f61e5439e87850aa60d84579820d038e033407d8275899613447d28ae8838f0b94175827107760a5c5988b4904c619a45a141af97f21bd446f80450806087c1ef80af035e071c1cc827514620fcc20b87a90f56199467d87531d4615140e581c9019a053c58482ea84eb01145fc821f11be06bc0e3839908060f7c13a83f3082e1ea43d58cfb0ea6365475182710a8a072c0e480cd029e0bac3728e9e84eb011445388ab0ba1071e20183df015e071c51889ed07e6105c3d48cfb1bfe36c43618ad4838f02ec1ef84190f561d4c75181b90a8a04bc4eb8d0107e603346ca82711f6106be66a88df008a02ec1ef8a3f15ee09d46ff86650d6a1b0c5798d390ac20e64201821f035e033417583cb1b6e053c6898aee835f1d5c3c2873d0ea233ec05d83df039603e40e380fb076a01ec0a784cb09a20a5c0d784c115d2186423e84ae8ba330ec1ab82b71bfe199463685d1042e1ddc405864b0c16183478b863b18d509d60578acb147e27dc09781b90eaa1d3c13a8dfd8d8637fa13ac9f715e6054c0c941df81760f7c1f78eeb0f561d4c0dc802b0f521e5418d8d951a4e04ac1b081df04ea015404387250e461c2c3b9857f043135ae16984c91f361312683c6190ce1335637c8bf8999704bc5fa4c0199da2fd25fccd4d00891a7e34f86b291eb186474a48df9a9e0112329c3fd1bf9011602282e98dea) (q (ReplayFast.packedGroup 6 0x8dc1bb8c449777069c5dd893a8c0b18142fb8c7b19122eae2348baa97770cb42c5859b128a1acc355843d08762ebc5dd8c8c98ef245c19685930b16166c29c894b0d8a251435986b70d5632d25ddc46918fd12ae18d86b7095513ce21d8641018e12da252c945094a04e448544a584ce24ec2c9858b087a10ec279885f073e1292279c267127604a4279885f90be04e44a244f3812a06c2252c4f3012a18042524bb9887a324463b8467194d2ede69f856a90ff2514098887e976b2ecc11b8c4889e710f421d84f31f411efe21f81b30aa9099e5da87bf176e099c1328cce976f32645db8467087631e25dbc43d190d2ed621e8c8708c6164c2c5860517690c0e1f18302976b10ec64c846718f11efe21d843d176e338c23185930b1617fc21d843d176e2ed4671868b0f7d2ede5da8bb717761a2c5dc4bbb887610f43df4bb9887a10ec76f4bb78b16164c231843b087a3bcc2ff8bba976b10f421d8c85176a2edc2328bb8990b10f421d8c8508da11cc66f4c85887a10ec670846919cd1d762af83f70eb931de23185930b1610f463b8c851f4e324263bcc7708d23ea464b8bb30b16164c65f8c5e9f53118c2c9858b0bfe1a2c3468c5098ef118c2c9858b0876320c63b8fa78d1617fa7c8cf911676347a7d0c09509413e6e21e8f9a9f3b1d543ec85049f37037c261485f90be02bc4854f998abe34e444e4f958caa13027c8c56f1f1b2d4468f44478a02111a715c49b1c5537461b78dd08c7f118c2da863e810303c4040405380a603d423b808494d319bc53445ab8b5217e222ac05508a900d62d580349b2704646c9408b88ca022c7624e35892238d27c1c1a701412c4e11d805716251216242810f177d017e02f80f30aed110e02f8d40806b00d42214f7b821e028a7bac8010c39357e2d384751abd1ce621e87389edb00a407b808488a7118c71a400188ca16ac22980010885187e335860d051e187a416c42510592c4e2e68b1298432e7411e823b18413d9609887691f853396097876903712ef61f9855f1ae905a61a381688f7f33ac5de846919c9096612c87be9ddf00b477747bf854a1efa65fc49b04ca32fa7b0cc25187608dc5d14e0b9c1633c2213c42708213d5e1f381f71e4d39561f28e549ea719cc38d87ec9ea318d437a86da9e97198426046178c56185a7a3c3d508293d1637c8d789dab15742b34ebf87ba06f25abc03716ad3a462db8ed49c870f7475f465f8cbe3a423cec23b0f392e2611d8e4286930d245c44e6787ce399a7a0c3d91e7901de29080769ce30f7c0df456d9ce215b279ece0b037d3cee23e853a9e67033c7304f3187e636c26c7c3f31b1d03a606780e888c311f42a0407780ee1182797c0130012032a3aec75d0ad13c962d0827b1f653b7e5da8edf17753c861ef81bc9e33353c1864f0b87d21b8a025c6a900953c262b58f079ae21062156c1e1055901fe03f81949dbb06cc7844ce987b206fa671cedd19c611a467442ad83ca0ab2779cedd176a3b7e2338bb69dbb11bc23a8cde9d870fa475d86e286470c8c1928f9e9c73103471c8d6e9d2f0f141a94be783c22f9a71cc40d1e363ad46868e971c71031606280249d830c8420383829d530fe452c413d827a309274cc00b001203b274bc59d0b2a1b12741c16503512f9e0f1826897c70fc47ab4ba997c631940798bc897372e6c5f38bcf01e22ea25f3c0f301ea2e625dfc06d0082027a3aec75d03912e6e5f38bbf01ee2e6a14cc55f0532072273ec3f319fd1fde19087f69cf329fc75889a69ce333ec7b24e69827e0504072406f80de01c47d7482390461062730c3f91d9d39362af83f31d5139162ae8d729c8315742884e3d80263c9271cc16d02c6166c2c986c4802b0054004814a9bb3037c75b4dcd9a463baa6d9c59b0b161aca669c40d19a535562028d869a73037c40d42af87ca10046aa8d670cb619843778d39029234bc1574d39918a230469c4da5984a39246344d9784e60b0247ac5d915fd052647a81489b2b064c3a5874d0f2a1d4c1b183ad1f8535566aa83070802351a0c2c6ab030935fe0a98f991b6135566b386610cb6011420086ef10be216c69cc3e5029934ce1ff8d869a571aa436f437d86fa3d02693c39507360caa1c5cd271e650df61c58f448037006c1938e4483fb0df40fe45db87de176a022c08d0089349e00d801501d934766d986ee807f00fc1594d1584d609a404c85fe99a706cc66941fd82423452048c39f03fa02441344d158d460caa676c31b04e60fd4162878b0f320d8a255c3f7095501166a68045046a03bc1888c5e9857083c7908e6098030e6c7414b6b87fe35ba52fc1eb1845296e18d818494ab0f5419b4785829e349a3bbc2ab06251ce62f38d96858f09cc1ed8710839b1e0c38883310525011652a81cd14ce011450383f307b202bc1638a5e811b0fac5b54045811a356c02242219e6a395a0e6c08d14aa01143bb873905da0734332840b04ee34cc1068dff015e0f6479c84150f521e541f586b504422b0c5958e9706c1088635a83d91e7210543d587530f0a176456f41cd87d628fc56e8665015e2b2c18d892b125e0bb42058d551a6603340e68af3181e1aec11047398cca1ce23c2c31b07de2d7c76083608eef0114046827705da3452325c3eb07a108be10f839917b9023652a80af011a297c52d8a6707ba) (ReplayFast.packedGroup 6 0x18440a6494b8752312a49dc12f1e6a06e2302c1910c0924e630885e30b4124d664a8beb01ea2ec20b7c5570acd05960b2816f0181249632d84c48bcb17941698dd1045924763fb86c480230044682490b80223c92469c0111d8522c60088e68914b00445fc417b802205ea44ec0111c31202e008880a8d3f004434f4899802236ea128c01104a10bc600882f0867f004419f4893802238ea0b1c01102c5189600886248a530044294488580223ee2072c01101c9039e00880e6811f0044047487380223c5a1a4c011069118a6008862882fb00440be4631802218c2425c0111d75210e0088da28f6b00443da414d802205322d0c0110b4100960088024907711cc76247bf80ae2e2430147b98b9a16aa3b2c3f11a891c2607a87c08e070904661448584ae121229fc5d700ca384438485aa833f067c246851d0a7d174e2e98387045518160168055010d094e03582530345180e02b8eee8adf15bc2a145eb85a23bb2297c1091bc5129616387aa849f093c7c144a184c23dea03bc5eb00ed127e1f983d90ab23cf222ac4d31ae910fe381814907a1031605387b88183004406080c4887712b40cb86e2827700346e540198bb227fa008c43b09421efc22a813b1296006445880110fd21fb43a9871b087e0eac2ac81bf016a127c41d84b70962186426584e90cee17cc252449f88aa04ec3df80190ab2004421f83ab0fd21d4c0df80b508763a8c6a48884802300443df8019114a115476c813a887f00643df84a108aa04ec00888a5087b1574133c55907b235ca00cc4a108aa04ec2ac8e4d019a2da2008c4550276128400c843d0eca00447538e4c80230044133853908aa04ec4a587bf0942227445884cd1e11099e008860308aa04ec4a587bf094210f421f82670a5a14bc35a814f0eca181444e8893093e0fbc265856b0fce1fcc3ca87b31a61181622a813b0c0a12823b2c4550ab204ea302c3f30531164e3d98cee8943181425085928c0b1d9448e8593121631dc68f45938eca212c22a813b127624d4269856b0fd21d4c75988d30022156400c843d10862264320859307563a9c767401180221812270c7a91d91008e2698f08802300442708bbd1e1100460118011028a1d94439892502622c7468f487589a615aa270c4e10c0b115409d44e18ac618143b284a1123a3e6443a855907b2159c3f487531f8624e2250c4e10941311620386f0986703347d54c158fce3b525dccf6f1f7523ee1fd88fa976b2cac1e84b9f88021bca5b4c0191d9524f66238cb1057a2faa48bc3df1f8523ee1c78e2891d72ed461b4445888a0f42463cbd318620a3c65447658df21d92421c019002238e23b2c0191acd0e8637c83a08b331be46b3458b87fa34f2250c0191db5115600c843d1ce63e342b784c08033195400c433b87c2115200fc6f91a8d006600c8bbd099610ec258843d1a3e128426140198032166468f83c30dc100662cc833b0032305468f87bf0876007c257856f027631dc2c545998676190c30c87bf1f1a1bdc09d8c79126a2eec458458b894a2472279c4d91d3512965dd889c8677190c37c84f30eca04ec421861907ca1b7c6d983e50802379c72984a5067616640a4858a90871be474a47659d0a13ce00c84f3182a1be400c83e508021d9421583e5073a36cc36f47658a86135c619458b98f2231a279c43b173e1d9200fc0110876007c25784b709d2032a00cc4f3182a3e4433280190c8604ec46f856b0fe61ecc2c5884b10860f646c8458b827615ac3f487530ab210ec2c583d9037e31e405a859e8b1704ec2b587e90ea61f9c3c3855911d631e430c858b0b260ebc16280cd019e245a2c9c43b1a25162e1fc87bf1131006647d858b0f7e00622c5c4d70b26162c21e843b127a17fc59b8d1e91f731fc09d866511f62da425e84e10276156440d88b10abe1c7c09d88fb0abe0fe40e4814f127a305421e843f17721b946224b698ab210f42618f9b019a2da44584c7f9f22305263ccf530ad531de2c9858b087a10ec2ff8b36988b14d429d449f887a10ec24f4c3388762e7c2584c15967a347a5dec7bf177912860818b2a893f12842c9858b087a10ec24f80990c0116662cc801f085a0f441808282977b132c00c4bbb8ab22eea5dcc43b1772320a5ddc3d917792da62af83f916d1006621e8019003e3674260460588c618125d7c6f51cf5180e21e843f02e6180a4a5c6f5087a006400f8e9d0caa13244858b8d01d9251629e8ca09217139c485493b887a006400f865509921cec7be80ec925f1564406491790362262485c43d1f2922ae2ad88aa918b0fac31b86dc90ff1bd4046485f8bb21f3e73585068c0b150c133459f8c3212da280c6f9008904ee280892f0832140449783d902761eac3a981bd0ab625122cdc6f9055d140637c81f5055d029637c80a4827704ec43f44a5860e0e6c0524455871e1f3a1bbc40d1d690b361f4834e827704ec4a2843b18c214046378db3165e167c2cc8593059904ee25281a70b26162c21e843b0276242c1cf88c506ee181449d43778b2604ec485839f00320e4c6f78917118a12940d380110b3610ec29c894b0d8a251435b8c471762320411b850118ba30d471b8cb4827712940d3819f10be03bc0c7858b087a0064008859b065a2eec2318c77128a1acc1cc86ab02762ebc6468c15118a082422a8c33196a))) (q (ReplayFast.packedGroup 6 0x229c3ac80b5083f220c1f58bce87a703bc58481e503ce157c0678f8916362f845f683d307a2107c189445791ee2f744434213885603bc0a482f303c6003c0ec801d0ab221dc40d83d307d60fa40668313019601fc61c8bc7119a02ec05b88c911c220c446888cb07ea084c10884d31aea382c38a8d510aba115a3bac08d1e3d10ae2798149125610643d58753015e241c2ec894087fb078c0f28bc485e703bc7de86f508410bbe7de800f003a032c17f82ac829307d40a482ef11ae0bcc077800f003a032c1f283fd1a5e16542c681e303c22c9458a8d310c022d92177c3fd05de1ee20a4c4010df20f9469780ef0eea2c24007801708420524216842b16b22c1413088b71686220260dc3d91c15233605d88cc981b15642f04be583ce07846fd493b87b224ea5efc90d07ea23a23bac1b30ee9107e15586e9083e03b25eec4d3177503b61f683bd08161b9c20381e503c2190407682b2861b2ff40678d2481db02d418684cb01d92f56067821481db005c00e80ed03c6229c4748849112a24ac486893d019e15643ae835f17bd229e1ec84170f521eac67d8753037e15142ac88a711e203a442d42ab877a07940f082ab018e0aca5e6cca9192619bc65144c783c607846218c310472328a155c40d05fa107c15584cb09ca043c5e688bb11022eec46042ab85562f54374858d098e04446cc84b08337066c0d3853097ab0ef40818bd183ca07845e7c64105652f362ca81e303c2125c2874bcb8042167473985550982146427f4bc5881639b25e1c1e703c20f9c1a54bc189f2217a5dac3911a091bee7838ed48ae31bec2b846cb801e007406588470d9623325d4c3ef07e22e8406e88e690ef06cc43b4b4582b62d125d1c3d90abe156420a8f410f521ec405a8cfb0f4e072c2b480cd0996044a5d0c3f307de223a06ec1e303ca102406e4905817606e243bc40d1a5d1966482865910ed2416098812f12092e7605d893a904f105441386ce9733335c60e835f1999235e20081e503ce0f945da486b846a0b862ca858d0c01037606e82e090cf11c460d47b983ca079c1f18bb4855b19041f582ac8eeb0ffc5ee4659827221aa287cc21173a310411b8c2e89c3024c5f3442387de0fc447343378d520cda210c00f003a02340654395993e143c60843858626078c7d5884086f31764490427587ba09d2161c559120d026e1eb8d9080ff026c03f82c2861b2c24262409b81de003c00e835700fe026c1c8839901960c32199cc7708310c360f08bc30b1a003c010859d02862f0401b830d06661acc5ea430d83c62f140f08bc3046a2f1c131826117a22e642d485cd00ae3c4a10bc8cb025e219a04dc07f01de078c007801703c2007410b88b3061a032c5e18bc5174208dc5d48b991106196404d421780fe085c161c2c317910d5637d88c0861b003c00e80cb1791085e03f80ef0b2a16340f1800f002e07841618bc3178a085c1aa8239046e2f445cc8c3d185232fc5e68bcb01162f3a10bc07f05862c5410b80ef0b2a16342ce81e7116a100c04783e511762f1c18b8bd90bc21c042ac88c0858703bc007801d0195085e03f80ef001e007415b80cb162a2f1c210830c80ff02ec03f42159cfa106209ec3d71a0101fe09e88b3042a0e441cc83951196219c46883d500fe353c44184e119f63cc46fe88d680ff04f44598215072a2344203839111960f541cc886706ae23241f884110f521eb467d87870e9e085c40d8d6f019a053c1bc807f032a1bcc07b86431aa637941614217919203bc4418b09019e3b1c5f088d71f260c4a10ac0ef042a232410b840511062c247d14217842a078c61d81e1184a2cbc09e88b301de079c1ab8385070634bc10b87670e2e1dcc3fd8c0d18c620ac3ba8c4b0626108c639477588c6199c2fe87b918d1085e0198216842b0784612803303c630ec597813d116616542c6859d03ce0d5c15b84031b6e023c1c282150eea1c5c10bc1f11b1231ac2d886d918dd08566068217042a318c2e68be5105631a42458ba297bb0f9469748db98ae0a3c611413d817608d4077800f002e2e845ee8883027a196404d886700fa2c1421088d11a3e236a210c3fb084234ba46dc2350751196607781e303ca0e4c1cb88cb061a0c5c468840307e60f5420887a919f6196417580cd0396157c6a686fb11b52f7611a80ef03c6003c00b81e703c22ea47b08bdd01352ea620281b3046a03bc69784211e312e860778c4b06ab078c61c81e11846078c6c5823717420d54629413d846a02d407781e3001e005c0f0801d027a3d8461e809f1896126c5d480ed05b2130268fc40f1a3e08d4077800f002e026c69e8bb29a3f078c0f0807b00fa3d841c98d1e9a7b078c0f08ba1173a1a3418b4d31817622ca68fc0bb10cd189e31386f1077a1b82689c6bf0dd9341610f8d6099f302bc4de4b1188b22c4214fc3ff1a062dac10e81b307ca3a1c3828e5508560a7c2224ce799fa0722671c32107260d3a30bc27f0c2d338626e84b499bf054c14c4ccf87fa0bcc67c40fd8e7e03f2661c14d0ddd32362ae816e990b1aac2834c7f8d7e1aec2d04c779ae2159a5fec55f01d1159627c85651c1a141a5fcc4bd1af51f3e3e781bc977b1bbc0a686f096d30f645fe485f8ab604e442f4b1d8cc2196c2d0437586ea3c8a308c02f08e6015c6d345e19e6a3a8a0a6c5e10dc2) (q (ReplayFast.packedGroup 6 0x47ba87c28b07183432387b68adb098463845078ab604e428345218b6e16d436d44f5801a00240c444f18b5a07c43b8861e89d30fdc5a244c787aa3d3a24bc1391155111e01c844688870fac5e8442b8dea189a129c49d04a510861328e2a883f11ac22143d38c5e3c521ddc1dd0b050ebe1fa8f36870b015c5c4437987ea30aa00dc1b500350d6e449890a86470f34191435987aa176a18fc2d11ad50c76203880a85af0fd47af42d5873e1bf215ec1e70c490aee20388848573303c30b8c7e852f1374262428b87ca100437c8cc30b3107666ff86650c2e21ca08dc3f31d51043637b8bbc820f16542c684f5057502060f18c4903c230dc15e8c5f17da0c1418481050206041c5d98bd9192e08dc02b8ee11166329c1478685195900ce37786ed0c860524076821303060de401986e905ae1bac69c8407197202040868ca702362ecc0ec808d061d07661308c728237078461b85d5002e008402b802d023602143e0872319221dcc6e98c19194214840c6411b88de11dc64884b9192d0436170826318e502060f08c370b2a163411a82390c02329a019c033046a0b84263403381da060c65982ab01022eb40848bd3021e04145f480a703c230c4019837900ba0c7414b8b4902920fb41de81d903ce0ae408686d5195e0b541458385082e1e6c3d583bb0d320cc43a9876d0ede205c356855b037a04a408d835310661c4a16ac033063d04360f088c711c222cc1328bcc810332cc0f08c3101da060c1bc8149077a165416a810d01da060c65982ab0426020446883df07090206076818306f207846188cb305560b5411b82b9052e2d241f6808085ab0784618802d03060de411b8cb3063a03b40a48be902062f4c054818317d20b5414b87871692084c1f682c511d2020604083d90f3502a614380a9063f360c6c4408183c230c4016818306f208dc659831d052e1e1c07682ab07da0ef41dc83ad082e1eac3d787530e3602045f482c505aa040c47b88c917a60a3c1dd86710ece1dcc5ad408183c230c465980ed02921654040810d97a60434649802d046e0c741d786110dc632a463e831f19462f3423b80531c02168a18fce2f1bda118c6f58c8a8103033403d8cb303c230c418e80ed016a04442658080863b16b42d8835b19510ae614382b911660bd44644081814e0784618802d046e0174659859503b20eec3b3876d0ede0d6440b872b194619d40408e03106a118c3838fc51c5e0c7418f86ad195d0eee0f881f319520cc41adc6d5195d0d662e6805d0ece1dbc3b9872b0436380c1ad835908c611bc6588c131056322a1c2c183052e1e1c0768cb305562d240f08c3104260fb449888d1070a1b5465785b118da0f4c45d82f504c609844748ca3175a09cc016879b06620eec64984e90be624621e9c595046a125c26343bb83c230c445d81f305ea098c130876f11d2328c5d6872b00a60b121d7c109095a2eb463e82370c210e16076818319660aac10988d1126207846188379118e04340848bcd175a08dc45d826318d90a5e0768cb305560784618837904260fb43a887810f52203c1c283af082e24c44688297051e39c42ad8920852f2d240f08c31029219c414b8673047202d401984cb117631b41308bad0222015c23b80cd171202121d7c21308320f7c4684385901e1ea41d7841712622344139828911d219c417a823911750de60f18c490dd2310a15dc4f10bfd060e206818283bf16cc308418398be077c10982bb11760e1437b889503c630e41f68017004224ac2af840b080e1b9c474890d18ba0d7c6048183073e0de21c2c2131176025c07642bb98be0aec0f18c390816101c37386f7110e239c62e88f106be15b215dc1e31872317c0ef83ed01da101c37386f70dd231746198c5905760eec1c2888087772cb40f18c39002e008404b84190f520e14447835b06be1e6c60483d503060e7c445438588321ea467d8215038a157c1af891283bf07840f1823505c2362a04bc5950b1a077c5f380970bfd0de649081e3001e008447f814b07ba0de418d81390ea21c7458f8bf319f60eec15c81ca85e70fcc0e6ccfd0aa503b60a48213109203b40e6887707d60fa442282f30dee216c2ac8221083220dc3d883770f4e3b5442b42f3903635ec3a08c5e839b05241ec81e503ce078441c83f3082e1eac1798421186e2f645a98b5107a20fac1f4883f108a0a1c1478cad039a1b6465b42f382920f6441c83f3082e1ec43d386f710b6157c0b7885081db0524109884907b2078c1f6840b081a101c4208b09108e105c3d482f30dee03b2179c3ed18922d4c5f682b9057a1e6c659835b0dd632e2109c3e508021be45a88d2e81db1ba407683848293084c6a78149042610ac179855907b20f4c24f81bf115a1d4c26987ab0fd2105c2b48ba10aba37f445043d3829210ac0f281e1016a02ec20f81bb87b20fcc2af8bbb082e03cc67f41498856052417981e503c22254498855f09a63ab446883eb037602d45e741bb829210ac2af82f31262134c75688d107d615642b487eb0e321fb439e87e90ea61f9c67d81e703c206fc0dd80ff07560f7409481c911fe0d4c0c88bc30d5221c41cf8e8d1175084e215814905e6084c1e988e9112a24c422bc5590abe2ff4269871e87a7084c21582f308ae0fc4215821309e6052417980ef08ae0f4c2ac81e503c2) (ReplayFast.packedGroup 6 0x1b5465a40699b5e323a01bc037049a317201bc09900d23254039803718e101ce0398934806f01a45d8872f182e01540158c8108e601d401b8c050072020c3928d430e1e32d4748808917ae05a441d8c34811300ac6408e2d006a30d465586371d1501d60348bb1006e30140c88c710e5e305a034c02b190200dc6028039169a097c0358c351d9a0adc0348bd700e62fac0538075192a03cc62e8e091962022405f828f19561254231848b018a323a044c5b30e661cc440287bb0c3e38b46558463092901d62108c5c80d301ac01e807500d2040470a849d193d01d624d810a80d32fac01e806b1d9a325403a8069191e122c70b84c480d301ac64f849d049e028401b8c050bbe06b4034849d1b9e32d203ac06b00ea067464f407583323172034c02b1902119438787b71b1a31746f880679c1232c201bc089006e00ac6408099192a11cc03d85df169a31c462e8d6517d624d403a822d06de0da40348cab00ce32c465c882d06da1a0204cc0990d1632e204cce23193d02265d88253193d01d607a802b190211cc1698cb100ce01a465540679d8a19ac5f740519762099462e4037986a38c4638402b98e200ac01b81a5193d00de0158b4d1c0e36aa015cc7118ba019c652802b005b172c1448c8e8057327c62e8067194a30145a6802d188e09240448bb1006e00ac61a804f0b8e337438182431976081c647807100ea2f5c14d846f17d6305c2f280f103220a3201bcc9f005a311c62e824901122ec40338ca50b5208f40288bd7013220a46588197006e11f42468c8f192a01646ee419780ce329464f8c5d049202245d8847708d900de62e802d188e092464f8089176202644148cb100ce329411e805117ae12b4655860d0cd216a4602803703b622f42d587fb0e2e1fd45ab81f30d2e32d419681968133019c652823d180a00dc64f807100f201d45f58c8f182e11bc11b8605192a1c94246871705520262044c0430926069c664405198ba00b46238249193e30140288cb51bae2ec404481f10c0a380c60b8beb17b617aa044cc5d00ce3294602808908ee1d1464a871708a5014662e802d188e092464f8067194a30145ab876706e601440448bb100860dc2044c463049211bc64787ff1bf220646fa8c1680a330145ab876f0e56076c0168c4718ba01445d88605011232e460b818f084a3812016c067194a30140ee8209186a08e423580511762015c016804917ae067c65a8b570ece1dbc3958f6d1c0632545f58e210c01067e016804917ae07741048c3500ce329411c846b00a22ec402b8c9f180a2d340f88f6d0c0a32540cf8c1683e31c9438b81f11956086636a8cb8805b07741048c3500ce329411c846b00a22ec402b8c05006e327c5a7802d17ae086465a85c30f8a11f42468c8f192a173c11b83851ed9086602b8067194a08e46028b570ece1dbc3958f6d192a11340e9402d83ba082461a8067194a08e423580511762015c2d48c5d180a00b465a8b570ece1dbc38b87730e561fec10c86030bf20adc0778667197210943bb8cab0cde11b62548c94805b019c6528239180a00dc64f85c30f8a12a423e8c95191e00b411b8bea80a3301401b8c9f18ba010c2498dd704c2384c0d38d5d014214bc45e8cb517d6305c0288bd716ae029c6c9446b841230d464f8c5d00ce32942358bb1008609841b8446b80ce329402b846f08ee323c2268c9488a707c42db444d894e32ac226828f09522f5a226c067194a08e46028037041a1f843b38773043212e425d893c8413114c104437188c6069c0508f7b00da32542358c8e8413171c64f8067194a082411d8d9b1761082662e804f0b8e09541038b4d0412361420e8e89195632ec5eb8e37196a327c0338ca5180a0dc45d884931bc6069c7bd830514d232521b8c5a519720dc4044872b0ffa17e433486e919610dc60c78191074e0dc460b42898b9a17246238cb100f20924414421b992a107c5f5406798ba019c64f844d04360a246ed8e26851b34dc65842898b72387211bc46d0e11019e0338c351c6a327a033cc0500ce311c039cd6518b9019e62e8067176208dc1448c8f08fe12fc25d8cb1192a01cc0818bd709e232ac10d85dc8513317401b8289051a3252226c68f18e10a36638868f193d0a262eb8c5d00ce2ec411b807308da38fa039cc5d005a3294039821b84c631c20e9ce21191d01ce0168ca500e6124464f4073805a329462e8067176208dc03985b912ee03dc2268bd681332d5c65a40738b7211b46478e1d193d019e033810504ca30a2016cc5d01322f5c0248103095a32ac337802d1762019c03984630c2101ce0338c5d0206012411c85cd0b5217e43fc8e210c4a323a016c09917ae317408184ad195619bc11c85cd0b5203345a68b4f00ae00b423b85a3162631c43fd87f90ffa0adc38b87730e561f840f9821b010e0a34144831b07ea1e7c388879d0f321eac5908d0f0822323c0a7815500e6074c64f841d08fa38cc5734099819a2d3c04c8bb100ae11dc07b86279dc21efa04cc2390b52317403381050086189c64780651bba32c416c862f01321fbc63840998472323c03285a91bba32c462e809918e21a0465c462f8086184462e46278086317408280670c4b1204308c56d013d180625d8c8e8bff32c42edc4b9192916de2538caa8b07095c62e40018c1a19b42e485a70b06))))) (q (q (q (ReplayFast.packedGroup 6 0xb8461b8ca70472312201bc037005d00ee1f883f3110d00de015830506120be40f08103007600dc4598041186e2f6433d828f1959010645a8081196500ee01d802b01be0334185830506120be401b88b31102046c77587a919f6072c2af8354807700ac1858309117600de015810503c6078401b403983c607942058fb0805f1954752402b80560bbc076402b805e052441e81e100560fac1f4883f10222112015c03b10ee00e4017802a807703b43808f76807307d4076402f829220f40f281e701da00bc1f2841d087d00be07684e3005d00de287868d11d500d6204864a805f052442480ed0292216c2ac83d908321eac3a981bf005b02d47de402b8292216c41c884907e6052442883d9005621145f281291c1500ae0078021065a04e40a58bf68027046402d87068017016c05380d6800331c401b8ca5005632040008475176211c464a8c9f08c6069c2508c5c800331c401b802b001632045d8802f194a000404187fa8003002c5d8803700a200ac00984a318ba01540168c95190200bc0008ca51ad2199c336866f196232ac65c8425006a1c943918d430e2e1dcc6af807700ca014c1878255186900d601b80510056002c00984a319022ec40178001010a12fc49a401380a2004c2418c9e802700ac640800b176200bc01b8ca5191e01640458d4080173174000802b190200dc65285a7001632ac0098c950cde00d443387d1007200ec5eb8c05186a0a9412b8c3f068a31c201ac037194a17342e48067188d002e1b38c35001632c47048c470132014464f848900d1002e0158c8106ce30d40008037194a17240058c26802700d4028400b806e329402380508003014401b8ca5000232ac0098cb100162ec402080478cda325401ac499193d002e01a8c47046a00dc6528b4d047a3174638800b186901060008cab006a311c0288235006e32940158c8100d6010461a8c5d18e2327c2448499034e323c64a87f117ae38b402f87b717d636341688d4106ea018c60b4041800202fa01ac037194a08ec11c8bb1013e30d2009c037194a31740098c47047608e45d883671869004e62e8235006e32945a68c710016382461a823d1761000662e823500a200ac6408037194a169c0008c47047608e45d88c3518e2327c020842f034e122424c87ef196a323c64a8beb0cde107c02f87c317ae350c1528dc5088e0d14602400180a200ac6408037194a004c61a823d1762327c7048489093232c464780011929004e63882350056320401b8ca50b4e2d340098829196219a43068243008e2f5c0448034802708d40158c81169a004c004807100f22fac6478c7119ba01cc152829b17ae179403a803480e733741018207067216142c382c9045a0a0c6e8400b8b820a9c7448205001600241a1833904620b242c782831ba208aa029c7170056320401b8ca50b4e07cc355807280a300dc652802b190201445d8802f0106014a03bc037194a00ac6408285054e30d411e8b0a80a701445d88037194a00ac64087c3101231740298235047608f42fa85f118e2311c61a80a1169a368471282b705a60a8c1a18cb11d0219243068caa80a7014c64f405580ae015462387ff182d014e392802b190201445d8802f1972014c0c7808700ae015402c8c47182e01dc64740a19dea323a032c037194a0adc1698b5b188d00b601b802d1949014e3fd87250056320401b8ca50b4e01942fc85cb0b92323c0298cb080cb1c9401b8ca50bde02846478053196219b40324053805632040288bb1005e00dc65284bf17d6014c2ed40a18f8600ac64080511dea2ec2028c05118b901962b78c9480a30144623824b1c1231c43798c0f06de3c8a028c051186a0104032823518e20314647806d0142069c64f40c5805632040288c35006e329462e8367195603145eb80350f6e36346388c9f1bc6384c087821a818b31c462e852f193d01960288c3500ca02fe655809f86ce3172032c051186a00dc65285cd005632042d380650bf21fec6a1803517ae027c6478583177e042462e409f8056320401b8ca50b9a169c663806580a230d40208037194a00ac640866f18ba325412b8485021e323c04f80651a8600d45eb82a51e5d019603287c31a81014601b8ca50b9a00ac640823900a2323c05f87fb1ad20314655866f0cd217fa062c037194a08e462e8051191e01b40628219196903160158c81059e327c6028c7104c2068a05fc02b190200ec01b8083194902660158c81007600dc652808b8f86020e6a1868680a331742b6806518ba00ac6408037194a014464a810f1a8200ec11c85cd0f861f243e387170ef61ff43f08e471ad20a1415b86670621014662e802b190200ec01b8ca50472169c29f8977021204145eb8beb1c3e378420f403798e2327c62e8051006e2ec4015849d0d1e14bc3038685096501d639b8cb080a3014401bc02b190231c401b8473193e32543478c5c806f31c401b8c470056320464f8075186a3174131868f192a020c65880991c3a022c6474099805632042d985b5195620ec335860d01131eec401861c8107327c6388037188e01d461a8c5d0d1e3254131802b190219fc303883b090e074c3db407598e2327c2dd825d1c3a323c62e8c711c62301412e85bb006e311c02b802b190209643478bd7192a03dc4178cb11b5e15dc3e1866b1a8632ac65c870f00e7) (q (ReplayFast.packedGroup 6 0x3744a182091af2245437686a914b6019c484420981ba1b0c48a89430412086448483e9013108662ad83dd06361aac09c87930405085e1f586bf013e00dc31e82011e4d082606e8599125a250c36189150d7e082404f80dd19de1eac3a985d91212084e31d80868413037467787ab0ea6176448483e904121aa431586e28413156c21984390f561f5c28142058c9a10aa101c433087204e428441f388b2135c26040ad83c2085204cc6e5013100f605681ab1ee200f400b41f189a6214a0f3c7a710e9079620686c30e19078e21c84370abe1e820f0c0cd1621077e2b587cb0fd5076e2ae81a282cb10e421a816483b3300c45741d380ee342a0d2c55d0aae068e21c84370ace06643f383b10aa1067e2198439086e2ddc3d0419d8d5234a20ccc439086e35cc1db87a0832f003c4914191841e0d920c1c6f71a9905f633a86770c8618646e086e081bb10cc74d86f701ba320a0bdcd3910c105a61f4810082cb056c2a98d570a25058e1f883f31111050e0a18864813b170c36d406d808601b404e414d90361bdc5fc8e9a829317cc23c41458816025a0a1c117113d046e355885e822f10cc21c855b02623e747e2410f86420e4c74740f78ac23cc43b087df01ed043627d80a0821710d422c8c868213116467541078dfe15ca082c4df1d350406203809681ef10e421a81530a2503d61f08dac81e71aa436840ed86420b32073c3f51cfd03966308c6908ce318a06ec4a70dc21b6c1de83e90b86347206bccf915a1032e2698eac818b0314097813913f503164f58131159d003e007828a8183003c15c40bf801e0762054c00f02c9029e00789388143003c58e409f801e31fa04cc00f0299025e007810c8117003c0604011801e0042044c00f06b5021e00788d2810b003c4584083801e1ce2040c00f114901fe007817a80ef003c44e4075801e0c72039c00f0d3d01ae007889880d3003c1284067801e0bc2032c00f067d017e007889280b3003c0b14057801e14a202ac00f0575014e00780e480a3003c0734047801e21ca01fc00f0c5100ee007817c8073003c3184037801e212a012c00f0fc9008600787b4803b003c2d04017804a003e0078235002e00e437a82e0802f005c00781e303c2362a007c01711ae00fc01d801d006e005c62f8b2b055a003c01081e100a2050c5fa821700a6236c7a080470585014e00b86350dae060c6974051802e317c59583e91a5e1bd40c1404787b210543d587531e8206e42ac812f10f500fe00e8871001e00840a2801717ea04c44904037802e003c010805103062cac69783e9028619645fa401d806e00fc00e804701da01463808038808f005c0f181e1012609b40838116803b005c156800f003a032c020c4ed1d3500fe01b803f00820e641cf890d11fe0c6c0c289208083005c2708149109100fe01f803b006e005c2ca858d03c60784020826b09c234546118c5f0cfa1a2c34183fd18b2314462b84f1114d0106020839f008e241c18d81851281011e02380ed0dea00e2023c5591e8202d400b809309ba045a020c399002e223c4898149108e024c5d1403f807e34e4076403f8b2a16741bb8d0d0d8a0b6a01dc037007e005c01d804107de2ea43654041802e235c023890d07ee010444a404788462f7a01dc01711ae01fc01d8849008e0ff447483f91a722252023c01711ae01fc424800f0042025c1cc839110e2104c47f403b802e01fc007802107e6011c01d883907fa025c1cc839110c6050c665888a808f0fc400b800f004221dc686804110d20fa40a18ccb11c9010600b8e5107fa03b201fc017055900de01b8149107900de10988bb006e005c06e88b507e20f6415688b304e63bac59687a90f561e6c3a9803f0ab622fa01fc1e1002e0ab46118c5f1166079c0df81bd11b604a419786d70daa0d4c45c4037802e00dc44083d900721bdc77188c08073005c62f403791ae22ea019c3d505e500ae1e486f0802f005c01b8213011a00ac6a6830e8057005c01b802b09ba00842ce8b51007200cc26185551be613fa01cc0170056137464b8b5303c230dc0f18c4901de0334082810317662f6402b8c7304c6329c23b8626802f084c01584dd002e040c01c86e9098900e601580170206137401f803901de163400780411a5e1b5c25787c5004216745888f9e808316340f1800f03c2130c5938b2516762c1402081df0f8a2cca020c46303c607845938b2516762c1430187250e4e350c3d18ec509aa2ccc3a1847f0cde2d0200bc02b09ba00fc01c8ce10dae005c45d82f511d2010469781110366033444a83f91242156c37b8ecf1255010600b802b09ba0f241f686e90082033406f8bcb112a24ac2ac8ece80831ba414b802a802f005c37483c900561374258858d001e00842ce87c51f4a3e7a00bc02b00820bd467086d50dae1374258803f007234bc1ec81b3160a00ec00b8807005603bc2c681e3001e078420b8b1516962c9c5928b030f5216c4054879b066207cc3b7872b1da6180a020c02b0082137401f803716a901060638442807f00ac0848105021e130c258858d1b3100e6109802b008e042401c803f00a500e601b8041008e00ac082823500a200e2029c02b008e041411a8037007300e4187405180560aac0f281e70c9500fe0f281e1078600fa023c03703c60784435850e808308d401b81e303c2) (ReplayFast.packedGroup 6 0x4244e383d90a9a152c2a28d4f132a10641f882730f521eac60d879b0ea61e0c3eb8129063233a405a816301ee0fa407886e3096e1aa44e084410a0503c61f486190daa03c20b1ccd307d2270409c89a0821300144b68109029a271a0aac3ff07ca1c1414f8bb9020d042608486f9136a0f642ac800512da353c4ca83f11ae5017e31b81b31a523ef426d84af1b02170c064805f01121f1422d84c08213023408441438ea61fa40b74109800a25b469d8d7b001e26d42ac8cd3077e0fa44d08143139208844ac810907e20fbc4ca89ab0cba011c117852112f20c5c66c4109801e26d4002896d19a60fa408489a08287334c1f489a1068226541f88109983604e44e04005800a04242af89c70dee0232084c109136a050c37b89c7028b156408b4143811a001208bc3d907e635ca084c8df0009002e100834c800b00142af84f3138d001600789b507e6261c42a8eeb0f521eac67d87530396072400289950016271c0a283e901ed002e00183f31dd61eac3a98559183639c408c80bd0015001600789b5130e0ba415b8313000a271c37b8c5e800b0fcc77587b10f4e001207bc9a10bb22702078c35303d23562002c16f1381000e0018109000a03dc2ac873b01e2353c69488f911c633d40bd40f1800603c4084800501ee353c69481430aba0592078c11701e2001407b815503e2037c588893682ab03dc001811702aa15ac3f987b319de244208bc0f10006042407b8209034a045c00281b31a9e34a42aa816502c637cc29380dd81ba3c6a0b1cd29000a353c07b855902c607cc26088d511da137467a884c82cb001407b855911de236469c8cf510b1058e00281b30aaa13ec050863b1e161b6c43689030dca05b429c85328007042400281b3001e03dc001855d12521cec49980f112361164491820912020fa426b81f30dc615547a5865b0c7613ec00e4003800a003c07b8559087210dc3d0816300061cec499400381ee156421c84370f420ec42b387e90ea606fc3f387dd001e10d4078891b0006067c5ca847d1709000e00780f1123610cc001857b086a05945bd8b6d0922124c2468b7d161e2de436385f50e5a2e0c3728b7e82cb003c078891b0cce10cc0b28b6f08f637b45c38b8b0cda1b1c5c786e51725059600780f7086610e421a847d090e2dc43638e4116ea147c49441638212003c219843517222e5c5c08b730dea11f449980f11235042607b8559087204242b384370f420ec43f987b3076e105c35480f70ab210e421981090ace1fa43eb8503032d0426002800f01ee157408489290e7624cc078891b12460824480806703e5042608480f70aba05940b1893e82cb0f64354800501ee15645af83ef0f5a1ec47a087190f4e02d4366856b0d6a34ec36a84cb0969058e48881559d720012084c0f70d52156421984390412045c28187db0fae1ecc3f48cef02aa0424436886f00ce316a0aac0f70aba00140aa873b1a72253443a885882ab0ddc002414387b203dc2ac81988217080477e4109801e03dc76c893f1252045c43c40dd897e0742002c005021203744514109800a003c44b80f70ab2076a06ec005001e225c0a180dd0dea22bc078889b0a72042a06ec005113e082444683e9001e225c0a180f7021215ac06e889b099a0762084c005001e225c6bc88910b261fca078c0f7086610d42f984cd03be11e206ec4350a720422002c0f70ab2037400283b103c5037607b8559076e078a002c15501ee157c2ac80dd086610d40f185671d9e0a643f48753037e06f459f8b351672147c23e85190a8614345a78b31086a2ce40028003031e066c58380f102c605841ab835f165237fc6a54163886a2ce42c0857f0e921d1c40e87290d723b441ab835f046a37e4594415581ee157c2ac815502c605940d1892882cb03dc2ac81e30762157c2b387e90ea606f409487d702ca080c0d18922840703dc2ac8433087206941048503121e240435483e919c5058e07b855f0ab2078c37c80f70ab2037421a819f170a3cec5ca415581ee15640f180dd086610d459f8b3508c22ce207bc0dd01ee24b437c84011286156c0b18949086610e41048909015e2174749887d026214143ea87db0fba1d6c0aa8917122a2374180833a81ef03744a1855b02c62524219843907b2080c45483f301ee13a443e8915080e082448483e906420e4c10c87510faa06f428181290d52338a10cc561087210d467d87dd0392392c28842098872046a101c0dd128610e469c885d015e046c48441558d6e10e421a81550a2d07361ec81cc82c70374104821b0dea1be44a7892d04063c6c60786f318b6058c47983c5077a24544a183d91b221ebc3bf87ab0fae1d4c06e84330872156c5b48219037a21f448481290a061aa41a78353073e07a446185f5041e08fa101c0dd04561aa411686b1040508b611580a10d5203743578203928624242ad82030fb61d6c2ec422b81ba08b4454821b0dd21be4496820904620fc4115422d845a037410d86f9125a0f641048ec90f561d4c4a185d9121208dc371863b014108de27d8f3e846337fc479422d81ba086c37c892d07d20fac48488dd045a22a458687ab0ea617644a1422d81ba250c06e821b0df224b41f48909077e1ba4104855b0432088448a887d02e635b476b838d07322092115c0dd12862da475a887c8437082437783bd0dbe))) (q (ReplayFast.packedGroup 6 0x2d1c05a8f4083f314d426484fb00ce198400e8f0a82e334a4358864100ce0f4c043845d0a6613240b88e991b6a2d1a0ebc03d0ac634a435880e50d5e19040b3806700e60f4c0f9808708ba3af41c584c883570fbc1f8898c81cb1b94072406d80da06060c0803c82f3152c0b7406d80da396c01e406d829a05e41ec803d00da364420b8a1f07de079c50d810f139d01b62ac803d0f561d4c6748cf1016a04a469486b10c82019c5a383d300da085c37941818cca03043588d2882f300f40b3cd2900ce1ac478d80e587a6027a024c069018100d613b8034807f136c260403d807a3e4c37a803f074631ca021cbb70bb100f6024803d0a72010a01ec03d011901c61f88f46807b01c4024803d0c8234a40b3810d0b2238bc6ea84b7095e030c26580170ad6117c3f4875302f206040d380e482f326ec2ec899c82971b9426440a38bb2266a038c08d02ce028c02480430a720a143208d290b22165c7178dd5021a12dc257814b016a030c2658243002e117c0bc851b0dca027c2aa84c90b8a2c945998b3700e22d944a941798ad6117c29c8dff02f206a403d824e82f3069c0bc8181830206ac2338baa8357322423a8ba6830331d463d846f174905e63f987b30fce33ec20c8aa917fa28e20b3c0c907d6190469484b71df6112c15980b38d660f3c6c040a386ee0122036c3bd078e0ac415981f90629010e046803d809201b43208d290b22165c0868043014614cc0a586e5004a132401e84b68087116422f80431baa02cc25d84ae821b06d47da4043819212dc021804d035501b6024816702e20fac320806d0146090c42180c30ba1028e69485970b22190406484b708960094359869d0a5901b6293852b0aaa06dc1e482430de6032425c84b480c713046ef80a08093018c6fe8c5b1d721b0c024845907d62c4426b86411a523c3c08684af030210ec34e85348093018c361856318b6150c32080a300da3af4298845f097212fc27e84af096a0124059406d8c823ae462d8dfd0302043403640a3828e028a086cdb503ad01b60bc81810c821b0c62d8661080e02cc03680c9097212dc296844b0219028e12e8bfe80db02cc26180c917363cb4051806d04960ad42598757003902ce05980c3002d018e11e8147074a2fdc12e826308b2318c59784630a1a09ac605806308a21f0c40081f3162234a46c08285097a1984632801d09a60992135cb2f0a3909962bc8c6a84c7158c1d2825f8a86319a12ec7e312ae04bc4cf425987e63d1a12bc29907e60fe44c742558bfa0bfc34a86e50d2508f61d28c66811302d411e403f85fe19546e38d130d7600fc04485fb0d21094e412825186420e32059c0b3002d03f607e856a849f15ac39f80fe8167210c059424d89f61a9a124c3d516bd090e0b88242824f0c9c325406b80d60f14093424382ce005a117c53912d108ae04682038df201420f3cf351f890146279805103ce3df431a8b6116c501966c0806483db18d426d8b63095e01246de802e83cf1cec02840bf87ae35ca028c051017e0012075c78307aa0fc41398291058d02fe57980af15aa10643d587530bb22bf203bc61b03da0a52028c051000a01dc05f8af50ab208bc6ad8a930eb20fbc0758eb715c502fe0028023017d06667838568817f00142698077017e2a14756855f1a9e28f205fc077000a134c13b83eb0ab2356c51e855f0ad21f9c3f48cfb0ea61904694819907560fdc0df8adb016a02fc2e282b283331994205820303962cac066831f05d501de002807709a62bd455f83d90ab205340cc4077800a01dc0f38abf07b215645dd819987e233d45278417152606cc0cc41e780ee008c002412187e2079c20b4077800a04840028051045600140d98163016a030c064807703a208f60668eaa83cf079c3d8416182c208c63a380068407102c1e881cb019a37fc332820305d5014600280510462280c57980af15aa2a441ed8b9c846308c400280511e12134c6068a928247048c3274231800a2bd42698051150a08b65db8eb282432a1405d892f1e1a0482028c22d00a2280c5798a4d07e62da457e4051845a014400282311e1101461168a3d0abe15640028af509a627d402885690fce1fa467d87531aee390c56d8ac91a2e2cac59d8b3d05da150424c8fad14c908ee19b8d28845b353c028401d8c7a18b400e405182120014028822d14062bcc55e80af149a2b540cf8239819e09d42a28214845b0014115822d0463134c117c14d149d08b60028f0904572bd4556845714790486556830d14790146090840d036635bc40d817500a2086e064816284330fac1c883211cca3d9c35886af00e9047608e8bf683131aac0998a54824310340d98d6f1a060624090829d02c5082618d818484070dec351835083e30f740df40f987c60bec07c41e381d237a475941df81f601dc7ac41db8abe1c7c5fe4013889212ba001c00300250766001841a8377000c1dd40078006001a0d2c0030e25068e001870a833f0fcc1f88a2083373ca448e414d8376127a084c53d18a503de20681b307ca166437c8ef905ba37dc69d401f8802007a002c00512da0534002896d001e26d4084854503660f6407b89871ab626541f8841703331eac0cbc75319d205ee05a816282cb15343cd86090669058e69486410aaa1a7425b84b50b861ef400684fe81ef00144b6800f136a) (q (ReplayFast.packedGroup 6 0x316c32186c306ae14340e1840f003205cc170827305820344069818103ba083418c83890f360e642a685490da60c3c12b81bd037e2d9c08c80bd0baa001c35c4019803227b2037c6af013a01a46b08617045200da009c3e906420b540498393080e004c03780d9002e04fc741401b89ba130a009c4dd01260e6408880a9002601ca00ac3d9002a006c0d0806107e60f6408f8eeb07d20fcc3d487ab026a0bfc3a980cd0ab613742628323037e019c05a8353069e12c41cf8cbc83430fcc20887a90f5633ec3a983050bb20bfa09accfb1e222af457082730489006e00a83d900360fcc20880610f5233ec1f483f3026a338c1c98099029e071406684dd00ce131204cc32107d2101c04c825b1f5e00242e941358f561e0c3d48cfb06420fa41f98a0313ce3c4426e81a1019a130c07884c5124a178c043409987d2101c14f8391180e38a41238241013201e4668401b80c2006a04ec0990c2e011a030c0e1052d006e1f983d908221ea43c38cfb0602018456a8a9f0ac23c4426e8273039203340a784c50026006a030c3f307b210443d587530f521e1c67d8357013a033478881cb038a251c55e854d17f609cc07582bf026a04ac05c806102c102761f983d908221eac3a987a919f602740e485610585027618383f307b21044180814f00270f0c1df840709ba130c262892500260e646d0838d00f21b94041809d095d004e1e183bf080e0e0c1c3881900f2004c041430787e60f6420887ab0ea617643d587530f521e1c67d84dd098a2ae416182730ac23e1400dc407003602640c083cd06523e7a180c7ab0fae280c4f6849713fd005600a83d906010c16561855315a90c0609483f305fe156c6e681bc85ff2b7c0e68afc823f280c0e689f080f318ac31d8046802b04a41f983d9002a0f0c2aa811f1dd60f0c2aa83bf09ba101c3d487ab19f61d4c5fd81cb039203340a784c305fe1bbc1c686d700f2022c25a42ff8d7a13fa00ac4dd080e04a41f983d91dd61ea43d5801519f61d4c5fd81cb039203340a78297098a130c03980990722368412841a18dbe1b842de8054802b04a43d487ab19f61d4c5fd81cb002a033414b401589ba101c0e581c9019a053c26280730036051c00a81a101160442039c4dd080e1314261809900360e241c380790652022c26e8ddf00e50a5e332829685fb079c54642fb81321bba118cabd15c22a440c3837d164608c20d8c1a90a4606c217cc4e70989090e53d8a9105922a320c5c6f50112090a01cc2050dea062c360803885eb0fac13b8d2d08163d741a486630cba021a005c32107d61b040238037001509ee13d8e4e85e734e452842758d6e06443ca881e8283101c6b08e2904ea1bca09fc13f0282005a122ccfb04890b3617e82cc85bf043c54682df14f50bc61048aee85df196c03380a1013e08da16ec3d9154e0b7456f42e194462ae454f82df8bb2348c6c742dd9e86176216dc3d900660b4e2138a4885a328540e68a80859f3b2420a83f114450b36100832104f6399a164c4f902350b0e57e85d915a90aee27c8d7d16ae140a083c51d020d07fe0ff8016857303346df409787d2025a148c01f052108c61f8831b094a026a0afc23102bd0ad62fa8cdb07222772156c25d17ed0aae1d48177074d049e13b8403024d0a0e69d82830d890a5614a8e568553151c39042a787de099a0c0c4070de63c041c640398d7a011c01c8180854b0fa476e86f90b320e3c69d86150d82011c01b81810b820f02151c3f70d6e145214ac12f0ed10a0e6bd864d0cae34ec20681b30d361a8c46283d105063c7414a42a194522f0451d429f87223eba14ecf071db10a6e37a828e852b38f40e8425387c2061c09d8321071e094c6274291881a340c685881b03660f942cc8de705ba111213cc6f9051d094e1838428844b054c60542018642101c1c8822480ff07dc1f38edd04f2101c19081b31ece08040ff804700fe3c6c12981d0844b399401b86c1044a358213ec27d02ed03c613980f0851f158c4a241a383461cd2003c7d3000d0a361fc8cde832b13342b5407d80fa065210ec0371a1107f61cd858a82ef100c6d6401f880235bc0bb821d03660f9437c801f1bce166437782dd0d761afc1e881fd1a4e090c188428b87ea083c6cb4289976e3a8a13ac6611ea909b63558506839b0fdc0e642638aba098a07ac3fb01e908ae00e822a84d71204679426588062ed2131c5570ac9095e1f98ce6817f155c05f424f87e2157c13342438dea081410b423d87e2099a10bc3e9006e1b7a0fcc7f303af1ecc04d418187d21ac436e4171806e1b720b3c03b1add039662d86c301c903ce079896a82970a841a386dc81e717644b1401d803a0232072c2df0711007637c801c81131984689403d9af634ec35d80a0803b02340c086f5003a02244c781d706ee259c1fc855f007a26e42ac89b302de095c76787eb029e033438c80e5136217cc0798d2881cb11640a581f88113075c1bb801d007a34a435880e502e2059c04441718a7205c2044c03d1a521ac4320806707a61bcc04383c708ba01b42648089168d059e26984cf15d501b61f38d18803b01b401e82770ab20f9c6ff86bb0d7e007432f809f04020acc05a84190f561d4c674403f8a3e00fa036c08d007a34a435880e50d5e1904036855900ce059c03983d3035600dc22e84c91d32) (ReplayFast.packedGroup 6 0x8ac00e81b30ab23b640cb87e8821b00b403c8c0d131501e60888079081e0434028855d04ce34340d5410d836615542ac816d021e037427d81ab00c501e603c80d9803a036203cc0790219044601681230e7630340118a74805b00b408a83f1081e15641ec873b134a105c3d487b10f0e1e9c76a80510456206c4bf80cd1b7e190c0f9856b099a2672016c11507e204441ec81210059045608c81148247103c00e829d00a1047e2ac83328233103c1f882670aba0ddc028406387b2105c3d587b10ea61e9c674856b016a132c03140dd836637cc06e411587e201e40868111887a08aa086c40f01ef158c0d98313081a35bc1bf810881b7157411e40d9836634a44098d0a81ab07e42b5402d8ab20f6467a8d9114fa1eac3a9802d19d1031e2ac83d908a900360fb83e70696399409486a904c5002600680090319001e045800680570bec015405d80ba068c06a40c1878e0f2c1cc8382812b06b40d480950a75022e063864119c101e637a803907d235ec0c58651050501ce32a82f880ab0fa419e400785d2001a012c4b3004a1bba009c12f0326015414a40078026001c2cd8af680df03dc40d405585521d2a009cd390026001c0374013802601cc02a80070afa28fa009c07300aa004c0038cf7009e012403c8adc802701cc02a857d000e2abc26e801314ce0c3c0458add1cde3442045c00709ba0f7c1f483930642043c5778d0915e61ac427c80a9040e32f458b4013800e004c0458adc8027043c00940a98ab60c84603834d02521aa43e7407380aa001c0398a3f14620f940548a2305ee34d40608a06815328c41d08a070bea07ac0548397146e0c6c10783f5047e1df43c3879505160d8432186b5173d01ce0308072818317d452f8e4918a902a60f585f51b4901ce2cd800715960bc456e8007155e0fe45658aef0bb20b243a88af30f0e316c049864305710156003805500e62a1c50a89e10df21004546813101522a041fb81510dde1ad46ca40a98df2278450a838f1e8a14f4548825302a6307a039c00f00e5022e00b807995e613a4577401984ca0e4403c80191e1501ce0038a3f13ee01540308017155e2bcc1fc8db10ebe1d4c48b8aee80ab001c03980550b3607ea039c00700aa001c2cd89f7147e04bc0398061155d01ce1fc84dd1afe2bcc62d86c30126043406d84bf0116018c67083290d123604126406f8b362a1a02ac59b1595001e0308007152a2b0402a8ae505e609cc1f883d701361ea467d82450aa603340498b0080ab001c02a8a5103662b0454a840f1a1a02a46868a0500de026a02ac007152a2b041f88055140a026c3d48cfb1b622c0400b807280ab001c54a8ac107e2313400380c1021e2c042b0839306420fa42038a95158209cc1f88cfb00aa183a060c007152a2b04039cad701361eac3a988f4800f018469c800700e629cc1ec80d9018229ea06cc2d1002e2a42060c3f1104101ce003807305fa2782039ca7307e20f646868a1505be2a44121856107d20e4c20b87a919f63c4402ac1c9019a053c03940078182015400380d901d7037c04940d9831e103406840c19aaa0152054c3e90fee02860d9832107d2101406f81cf1d72137426284c302ea204c33c84b104d636ac0898b19061d01be3d587531f8a1eb43a7840501be073c0a7879115a50156030800707b20154795806f08221eac3a980a11f8a2922050c0171e5610443d587531f8a0bfa037cf2b031e103c1ec84dd074a10440378b3117921ea4258820b184a0a1c3cd80a114620c6c51b40a19e560f640c784110f5233ec6d880a1081e0e941188ad480ab001c02a801707b20b3c3d587531f8a29241ec8f4f15f90156003818f081e01bc02a830f129501be05a806f014f043404980db011501be1ec893b014d015626e840719c2377c037862b00f2015403a8f1d0dae1a246b140a794623d3c56a406f89ba1314261840719c2044408a8ddf00f2029c130824b0ead013e1c9832100323c2c684807904c900661f4840b0d6201ba003c061009e005c027801906ee02a4795800707b20b4c51840a9809e02a400cc9e707e23bac3d580170ea60062027c00707b2013c06080d91a723cac5118a4d146e09cc35b8b5f0f561eb43a987830e3229242ad8cd5037a209c35481290bea3c2c5038619073e3dac6ac40d987d20f641c98d0d1446293452482730ab613e404d87ab0ea61e0c3eb81bd037e04a405a8ce3180e1aa40f485031ab2034e220859e8183013c00389e713ae103404d87af0e360304068c1b301be073c26e85550246130a060c3e919a6037c26e84c5124a190c372866100ce14f404382b51a0d013e003804f1a723cac5268a3105b628da027c04f0153001c6868a2301361eac3a98dd90ca5013e4f68a03059227fa026c7531ce206e42a480ea800f01840034049809a18ac31d8049013e1abc11b404d9e16197c04386b10cc6030200ac12d02c1001e00a83d9000e028400bc3e909ba024c08680d901b6022c00b84b50962377c026862b009e0bbc04f86ed0de61b5474b40a1813a0fcc20887a919f6072c2a681c305c209cc1d782dd15850276066809389ba1314261810d124a117c04584b51bbe028404f84fb0d121552003c01507b2316c003865b0cc2084c177400787e63bac3d4878718b6190c0e180071b7e0b82003c3f31dd61eac3a987a90f0e)))) (q (q (ReplayFast.packedGroup 6 0x9c44ed8157030100de01880010052004469486a9006e156414640378ab23b543f487f30fae1ecc20c8fbf147500c60088001005200c401f8037061e14342b1853d0722319a01cc55d007100fe28681870ac6157429e8c1102a600e60ad823d13dd00c60088001005215742ac80310ace1fa43f987530f6610645078917147500de28681108063274c4e689d507e202fa000c00f0001005e1398e7e80033e04000401587d210c40b84001805200040188017049e15641fc855f05323b3c02d80cd0ab2159c3f487830ea61f9c3c38aed124e137426184c5124a0c8c2f1864300ce021c10b8d29150a09cc1ef8917002a015414589f5073e2992018c0110052000400b8a3d0ab20f641f88c1b082e04a43d5875319d202d41f483f1082e1ec43d387ab0fae1e0c6b9856b0a96132c67084b10646291c32084411426140c0788d2a802f005c000c011005200c4028801d0626043c01b83f90abe007418980010072099c01f400187f2157c5968b2b003a02642ac81990ad2260c4d387f304e60f7c3ae87a518a60d742aa851b000102662ac81da806f007401b801d013225c462984cd045d02662698a41142e292c2ab8cf4806f00dc03e856b00461fcc0eb8a1680fb08b4507403f937226cc26685571362078476740398abe03a42698cfb0f521f9c01c8b0d02de2a3a01cc16f15e100de4b380d512bd00c6028801d062600dc1fc85590ac600c201bc56300a200741898c53022a314401b8a4b09a625aa01bc03709a627640f38a40806f259c0f389508063314c76781e10a8500a60068029001e2a62014c00d00223b9450c400d805215f4006402b87c21be4200802b01ea0c841ce80a511f63b0436082230482301c1a6813f050200da006c00d002200c401f855f028a2ab401c87e7191a2aaa01cccfb0aa600e4551403f943a28842ae803f0ace1fcc3d9803919de286a01fc557143d00c60c5800c802b0f7c73880b9037a00c400a400d802200fc03e855f01423b94014800d155a3b643f387e90fd633ec3a987830fae1c642a98aa307262aac27c8099011a34a416686a914b217d436486b5028102660148aa315560e4c2ac83e914de0f7c73881bd015202d409481e919c61aa4281844101320ed42cf8292813304a414c814f013100362af800d15620ccc2ab8aba801b00a477280510abe263c269856b0fce33ec2a98aa300a22aac1c98321131e134c7588a6f001a0c5452c85f518a631447118c5480fb287414e8a20807f004401f80290abe01f4050c145156101f600b810f0abe007403e898f12fa06ac05f899280fb00742af80231d6229ba01fca25143a008c00b89608053003c014801114323b9454c4029801e00a2016c4010df20432014c0110052022c0168ee50ab2005c199855d144100b650e8aab005a157c0a1402d93ca29bc48b8aaa805300a437a86551b8e0a3c01f8ca0805300b418a8011005208ac00e8563128a07dc11a82850c8214f464d8c2d0b5a07bc3b588030c46182c3068087040232742f181870dca0e54643402d8052158c00e810880530044014856306261434084402980a20c4c595802918a200b45588a250abe085462980cd1d4100b626984cd131e25844c8855f015900a62b1811518a5004669c8011005a00a403e8a991dee2a742ac8ed50fd61c6405080f914ae34341818a9715421adc73a40b78ab23acc3a987e91da902860168011005201f40378a9880fb003c1f4898f0ab2300c55884d300fa29bc1158d291daa1aa455587eb04c61c64094807f19aa2a8a03ec07d131d00a601680110e7600a40508d331531028669980eb014100a600780d8802334e4008802d005202dc00e80df1336001407c89731a1a342c1818999029e038c4d240df816e00740148011005a08ac39d80df01f2343440d80cd0ab2039c26986f90d41039e5628a610d6e039c60a40df8aba2b3426985590ad21fb439e81b30436058c05a80c303bd02de0148011005a02dc037899a816f00a4008802d0e7601bc53b8acd00fb15642698f0d101901ee352832a80530044016802900f6237c4cd407b80520044016807b11be27a203dc02911be00a4008802d045600740d98ed91036342c3f687eb019a053c39e874f00fa297403d8acd09a605ec07d407b9a16103431c8f8709b609545f84029802200b4014800f13d100a6008840d005a003c53b80df158d00462068d87005201ec008407f87ce0e4c03f407b86ee10340d9821b00b100a6008806f002200b439d8d0d06ee15641898051081a3d2401489a71372206c6858059019a053c04880e3024100a62ae818f1d62159c4678a7f15122a0c3f386b709a61f7468d814f02ba05640e880cd01fa039c755807b0052294c05a80b7073e09bc13481d9173218fc77d412192ea046452940119a720042071c5f504e9004606c8121054a206c071840d1a1600741f081b309ea0af40088de70df21664033814b06a5048614880d88233134c497410d87c20434216411589ae150a07bceb113c5036606c873b01ed04462b1810881cf1e543c3837905ae039a086cc010621037e1ef8f971ec9034630c8c78805b34e401640a187d210340d980df09ba131406880670fee34a4050407f80fe301a03cc40d1ada316c0f286c302fe09441c8882480cb01947b1405d85820b140ee805c805b00b403c810d14da) (q (ReplayFast.packedGroup 6 0x13bc31a86f5040a300c7a883bd0b2200940818c5e805f000c00d800901c200bc021ca0b14120fc402e402f81c21564066801b005e10643d487ab0f5e1ec43c387530f9a1e9c67485d9016a292c26e8559019a12c42208a1f1daa0fc413982c5148e190c0f984c11486113c2668148805f156400d8009146600a41f8827301361ea43d887870f4e3b541628a2f0c8607cc0ca8a2a800700bc2ac80430036000c0048057141e260c53b8a890abe134c2b487e90ea6176454140578086000c02b855f1d6200244cd8063805626ca02bc0430036000c520896709a601f2021c057005e010a02ecc1b02722842021c14d003600246068a171416134c0218a1080b728cc5138029019637f404340579dca000c00d800900ab258c023c02b12d5000e0398061008e006c2ac80090072157c2b387e70fd21fb43c387530f061c6c0018ac7123e2bc45418aab07b607c475f827307f202d405e80b902560a64767805b09ba024c67081a515da131430c87790956190c1498671058207ac6e440038abe159c3f6871b0fd21f5c3c18753001217645668a7711fa00a41ef80551ce209cc1fc8137016a02e414c8ecf000613740498ce109621d9c56484c50c32110432182930ce217d415d40479dca00bc00d804700c23c1c76c856b00ae292c52384cd1622290a02bc1391836024c0cf404780120184014823d0aba024c5174039945200b60158a3a803734e401680470072006c77b881b1506033408c873b15e1006e69c802d008e00e400d80b700de2a0a023cd4f005a34e40d9818f008e05b402b8c0d14e215641f8855501ba13ec0314057903603342868011038615644c2884f13260fc404d82731e82306c3d480bd017204ac3c382c5057e190c78d8c5b0d6a26a41ac821102bd011e69c829d003500e603789b2805b353c008802b8bb21d4c3f481790235006e0378050801b0e6474f4009865a0024000801100363b643f987b30fd21e0c3a987e700561564006801907d200b413983df1ce23c8404d80b5017a02e40948085147604b401c8a35072603b460386a903d202640698292807313e43ee87870aba0fd435b8511089e03bc02e84dd1b7100b6196800900021574008800d003215f411e8a0e8037006c1f4832d001200341fc802b0ab2000428680190ac63b3c76c8299019a1fa40a787531ce23c8405a8129005a020c26e84c3096213141918d9900ce044c58c8073061d00b61ce809480370cb400c802b001200040168393064200341fc85590532053c767857d080e0e1c35a855d04ce3b643f387dd019a157454184f90a22113c00d402d865a0024000800d07f2157428680190afa099c01c402b9f020cb400480010aba0044006802b1db21fcc3d9802d1d62026c054402d865a0024000855d002200344af8a17005a283c1f880c68057015c196800900021434006802b0626158c20383f900320e4c19085591d9e0a6462980cd029e14ec26b8083070e2494023402b80ae0cb4004800d07f200642ac8299029e0e4c052802b0621015e196800900021574008800d015a015c0478eb10153003c4b3405787d20cb400480010a1a00444af80a9142e283c26984010df21bc402b864301a21b72056c5590aba02b401b8ed50fe61ecc04d800f1cf102b61fc8f330532056c4c040a9942628342ae82a6811f15742ac8ed51d621fcc2c98964807329fc01b8a848013023c6a780390ab2002450780490df6284a047c55f0ab2045c01c801900122a0c0248a8509d2013c53f40398072353c04780190152013c2078049010e3ac4030896481530fbc20782670092021a01cc08f1a9e002402480871d6201844b3400980321be467b80390011023e04783df1dc5023e2af808f1d6200640548cf7003201240278aed006e2b62054c9b3199e0022047c55f1d62018400c8009199e0124027800509d2269a042c57d0031002604280090b5e006405481a7011e314a054cc4b011f062c18b4085803200241f4808f1a9e16bc0428050811f0c841c9808e80a7014c285408f807e17b2004c0490012353c00c839d00a20e4c042c55d010a023c2ac85670fce33ec2a98e78811f15740a240858ab2159c3f987b30832283c7588966807f0c8411380a1027d002600c8d4f011e3df46f3831708160fa43328dff0012021417282e70bd20f2c13f821c8013102c0d481b1070200242c4803f04b5023e7be80190642089c1f480a1027e03b43578de70642006411380a1027e3de42018317165605dc04782290d82386a050c1b704f902662ab8c8d09f2383a00cc019065a00c41f382770ac6237c320804900da14f417a8b3d05da0aac633401980320cb47be8030810f1574030805080330cb401880610031020e2c285870425006619680311a9a158c04c832d0062102c3328dff010e0fa402480190c2e14f41918589167a0f4404182cb0991021e19680311bfe19942b1809908160c5c1f084250142021c26b853d098a130459e82cb0bce066a050c56304bd026619680310cca158c0848c5303e6150a043cb1105b207ca02ac3df0ab206f201fc3cb064a01a4171403987c207f201bc55302b633ec3f38ed50a8e0a8a018c0010a1a09e400080310a1a0a6a018c01100520004018803701b615644e989f907f2158c2868ed905321f9c3f5814f007214f43c387190642101c59e864b0432) (ReplayFast.packedGroup 6 0x3de043837712e1004e00985450529021e07f800501ee037437b8d79010d03fe07b80fd8592271207dcb69138903de06e805501ee257437b83e9020227144d784e9000a14dc72e40f781ba03ec07b8151135e1bdc6bc40f781ba03dc01089b881ef03dc4e240fb800a03ec4d784e9138903ee02a816901b903e61dc83ad0eca0b1207bc3d91ec903d6164802a81e7001c18a40ed81da1052078c8131e15023e0c781c680ab0154047857509b2023a000c0011e99035e00080d6808b000402240ed80023ce2075c00113ad039e00089e081c700044d640e18002265a06fc00114e5037600089ca81b700044db40d980022a9a06ac0011585034e0008adc81a3000457c40cb80022922063c00113fd03060008ade817f000455c40bd80022bca05cc001160102de0008a44815f000451840ad800228fa054c00114a1029e000896e814b00044fb40a380022ba2050c00115ed02760008a7a813300044d14095800227b2049c0011595023e0008ad681170004502408580022622040c001150d01f60008a9480f7000454640758002299a039c00114d501be000897a80db00044ad406980022b02032c001155d018e0008afe80c30004572405f800226f202ec0011569015e1ef890480ab000437b8ad680a706cc0aa810716d5011e1de8cc08087051c15640078002001a020cd0b0d6e1e1201fc0010082001a006c403043e003406086e505d500de00085008063000456e84ab147d00be00080ae805b00044e1402b80022bba014c00115a5008e00080af12de13a44d6401d8ac23e2200dc001055d004602e8010803314f45ff4009810206cc02f804303aa0192001c31317e900061748001000600242058f5d0032004413b86411a5201b404182f50d5e01a4176840b00a500461f38393014200fc1908c07044e07fa001c00100c2000c000801b002200744d28d4f011d0076011801b1dca353c4b140118246000e00d800f000628a46a780008007003c00d8acd000201842af801b001e266c269856b0fd61c640658a771a521aa46d440018036000400180630062004400e807308321eac3a98fc51459000e000801b0022000c02b802912c6008c51940298abe000400d802917aa000c000855f0036015c1998557133d000e00d801d00e6000c115855d023e000200ec01b0052093c000c01b00520044007800100c600c451489e907f200741468ecf013a2b2200ec01b001e155c5634001803600a4008800f0002015c5668a2908ae266a000c0010ab2157400d8011001e00740398a4112ce28a40018ed509a6020c3208d290fce1fb451d86a90d5e1f7439e827b09f2026403a8441146a12bc25b86b709ae02d42888a3908d203fa00ec559003600a40078f331336002469486410002006c007899b01061abc01b827b00ea269a000c01b001e0004115800313d1006e00e818f00360cb40078563028e04bc5fb8bff1f160e9200ec01b1a72006c196800f00560074028822b0006051c75c83a518e62fdc37a825d09a601f200eced91e0e0072015cf09003b006c007801d005608ac001807a8057003c2ac832d1daa1fa43a9809509a61cec02a401d801e156400e822b0006277c1448954803b003c2ae832d0ad61fa43a98095010a1fb439e801b1a5214340d98163102602d4690401b803600742ac8220803b003c00d802d0abe3bc200dc01b00c60074015808b07aa157c12c806f0f6203343d3816f00c6024c4fe402b8036018c00e855d028a022a00ec00f0036018c03d401b8036011c015801d005d00ae00d804707aa003c028855d0046028c43f85591c8a0fcc0158a4a8147000c14786f501ed011e1ea8559053a08ac0018dc312a100be0018559029a17844e6401b801e011c00d8f7d003a000c4ef89d312aa00bc4fc401b808e0cb4007801b00a2156476a87e90fd61d4c38c8095010a0fac7be86411a521aa413b83dd005606fc57880b51d1a0ac41768a62810b000c75889de808f003c023801d0006277c4e9895513ca157c0f14047865a003c0288559010a3b543f48753012a3ccc0234095814626ca047c009146629f42af8eb0811700ac4ea4087938a08244d74085865a0a843558a3a8103029c7de407d8056280203dc02b13e501ce018801113a101be2af8d0080c7022c001400b829e0e4c2038e29010209ec005403f872600fa00bc3f5002d01760da8126806b06cc01a405b80522a7a02bc18f003100c6196803080030cb40004039824a01ea017c55f0195000e0078002803715742af8a3c8007006c00180390085006e017800900362b3402ac02b15e1006e0178009003629dc0158a82803715640178003019a006c004811900aa018c01cc0090036000c0178559019a038401c855f1d5e1564730804680ab03344cd8a2901c23984014404780521764555404389b6367a017c0470086157c00180cd07e6072c67d87a9029a00bc0048f4712fd011e021855f0006033409e4043803600240238043005e006c2ac800900aa1062023c01b008e002450584190f561d4c2ec8a1080ab01543d54047856e3df402340558ea63a8c0794047805e156400d8009008e1d6402a4047803600bc1f78057181a011a02bc00900b6258a017c003005e157c06683f3039633ec3d480e100ae3d1c67d87e70abe00240b78a7880af0fcc04d8f47005100be001802f0012))) (q (ReplayFast.packedGroup 6 0x12012c02503ea011437c8025805e0094057809307e6009a012c02f0076342c0a78f650051008e01780048037008c00d84f30145006e01081f50df2006a011c0230dee397c0118025005a199c20786f70ee9009601e8023081e1bdc046802500a2010c1f88047137e2a2c0208cc4808f138c0114043805a2adc7c08a9b05922aca012c0230dee35e40168aa507b200f420887ab0ea600944df804180461bdc0468a8b0ea63ba457d402580461bdc1ec857109d6300c7c086351ea2081429b83bd018a16443108024807b00f474d8022807b1394011402d8306008e011800701ae0f5420887ab0ea61764068402387e20fcc02e8d4f016d007e00f80950272031a00fc12f0111006e022800700bd004621d84ae801702747748028800b001400581f500350016005803d014e036c008800507b20fcc63984151e9e07343d5806d01c61d4c1c9808e8023002c6bc801f0cce35343ba400b807a029c37c80110082026406d83f307b210543d48cfb0046002c02883e90f5a1c643d587530dea0054016855b1e8206f405a81290c8209ec02180470de6019c1778f570215011e09486b5013e39d43588f5700dd010e04b804703ee03ca005c3f31e62154c782806d0016038a011c0db07e60f6420a87a919f6008c0028f310aa601b407183931f1d008e06d83f301c2020c0428273082a1ea437a82ef0626316c59680e3075e03342928c328023010404c86f9007a029c06d83f307b210543d58753005a3f1403680110092013c011800480230044011804900a1010637c803d014e036c1f983d9082a1eac3a98076807b353c02180db01c20fc401e808500820f6420887ab0ea600b41ec855b1f8a17640de806d013204a403f403d808200f40258eb91eb5012e016804102d600f402180db103603346a780e107e209cc04d87a90f561e1c3a982bf0bb2083476080988083010c06d83d91a16053c020804d00d9010601e804301c60ddc00286b71a16053c40d840d01b60fbc0d980530f521eb43ca87191cee0d8c04c831907d20f440588cd50096074a01ec04300aa01041d3806f01c6036c02987a906ee001435b881b019a2f8c01e405381b633bc07140418086036c02083d9073e014a020c04300aa0e941bb80db01c6026467787a90f2a010400240559a1a010c06d83d900a701b4685814f009b3d94016404383ea1be400d403b87ba0f640494035802a007c07786f5011a07b200fc0150dea001c0168015035e1aa400380e314b63e0404c4015803e0054030802f00aa082403140158086015400a80b90592018a00ac043006a015400a8e8f00c60c640c24035807602a401a80a107e602ac045403b806a00ec034804300aa343404580a100e21eb438c874f0f561e3c202801500c60624731813306321ad47b48192802f0f5400b403b9a1a0054026803b1ca2014a026c17f01ca35b201dc03b0115010e017803f00a500ee0c780b9002a00bc02a812f0076010c02681531a1602a2026c0151815010e017811c8077063c05c8015007602a409d82248077342c0a7802f00aa0f747b28062802b00540508035806e007e0038052802b103c0038053003e022c0178055002a02a41f984c700a2316c332823900d1005600a8d0a803f0e4c02a84190f561d4c2ec8062802f02ec0264015800e103c0a78015011605cc1c9816b00a2015405483d50ac2095a00ac36b029e001c029802f00aa0f5400b817f18b602a41f98ec90f5233ec0e286650029005e029840f005e01541ea814f00a2131c054812f0f221d343a787530f5a06e403880bb00d200d403e4015819e01a2007c02f00e900261f7824906363d043d485490f35000e001801500120ddc06480c302ce00ec0a3806a8013000c00a81b307d634a43208f0f096e021c2258e588007007c00a81b3000602ec04e855500f613dc08d4003802a0ddc0d98003013a039c1ee812f0aaa06e4021807a8007002400a83770cce051c03c800f002e000c49d8089826200a203cc1b30aaa13dc00a8377003e0254063855b1dd204e43aa87d91909000e00f80ef1a9e000a004c37700f20024045407987be00540d9800900aa04bc2aa80630372010e27b87550fb209b2013cb690051007e01386f9003d009e00a800706ee3ae41d28042803f2e3400d401586ee01e40038015004e00bc03680e307de034a00ac007002a16bc00f403d9a9e038200acd3900f200bc00a80e31ab603841fa802706ee034c03640158df200f4044801481a72da4016403d8df218f401e40ab96d2018a048c05b0bb202fa047c09900ef176401640758126016606982090055009e0138d3901b5009e01783771d720e94015808f0149005e00b80a51a72036c685814f07be02ec0178ce50125005e06e8d391a1a034c685814f103603342068d03050a199c15b8313046603c432186451e361ad402c802700ee024c0488075002e1e2c3cc819080ef0a1433382b706260fd406d80bb06361e5c18d83f504e60f7c3a98783058e01dc2a785490da62d7405581c1025606ea078cd0d01a60fd41398d3901b60ddc02880bb07be342c0a7881b019a06cc16287890f0618cc30c80f10d6e33b404940dd9a9e019204bc3bd1efd021e2df8dd50dc5014e043897101ba103404b805501fa0374043897101ee014c4dc40f7810e25c40028eb9135e0fbc07b80fb12b9) (q (ReplayFast.packedGroup 5 0x1e5420686b71cee00940a781cf001a09c400480b502c6001a006c4d70c960f4436b8eff1e1d002e016800b033a3352003c0bb000e037a002c40f01de0006002802f0076000401e800d040600c407687ab0f5a1d4c38c801b009500360008005001e00140178001007603b43d487ab0f5a33ec3a98719003a02440098ea319d20044006401d8cca07cc6ff86b5004a005200dc02f002a0074309801b019a37fc33284c50d6a010a00dc05b0066036200ccd0d1a72008c0a3801f1d72006200bc667175e00d2008c0b501de008c32083eb1a52004425b82b30b8602ca009c5450ab603a400d40118c823bea006c0ef004600ec6c887ab0ea600fc04e400781de008c04e803b010236443d58753007d00060038001000a008c00980111bfe37f435a805108321ea43d587ad19f61d4c38c800d004200a2006cd4d1bfa3b9c33283d90bb2006c1f985610392184c0a780cd098a003426b80730a760102008c0050046004c1ec80110d6a1b0c028802b059202fc1f884110f56005c03d8d290d52208a015c3d900b600a41f884110f561eb43a9871900433ba4366819d01390046002802300260f642038f870de6005432184190f561ebc3a9871b01220044014855b1dd206fc04e80b50c8212d478784cb009100460118005002610643d587530c86176400b807b07d6190469486a90042006c0d9881b000636040b184bd002100861f884190f561e3c3a987a907b23e24067854501f206fc05a8164802700040038023012600ac07a85d9030a02f43a883b906320ecc0b986c31bfa1e1c0c08064800300046a78007005a0004009804701d6079c01040479b1e0fcc3d487ad19f61c646fe80511e2203346ff8665091e131435a80150087135c012c0430d9d004e05280ad0126004c6fe80bc8027054c7b9801280032ebc016803b0002342c0a78025014a3d9401540259a7200140228eb9040610643d6874f004a011c04a40259a720014685814f0f220092000c02d007600040528065015a024c097800707f200140678d7f017a316c321804d0ebe1d8c3a9878f0f1a015c1628081077208ea026c12f00ca001c00280e90a8a152c0de87550fb209b40154001805a00ec00084150f561d4c026804f012a1764063404f800e00140128e570a8a3e24048404d8ea6012e05785d9004101260218674808f0b2406340318062024a01fc5d900f5008600d80211475006e023803f12d6032c525810500360124781881480931bdc021817c808f138c06540218042032a020c0471932314c303867f0081006e268801a808f17dc00d40438be6006a020c6f5188900f60228004805b001c0114027800e) (ReplayFast.packedGroup 2 0x18e9b0001000e26c8001804e005c01b80ef0002006400180590006011401786f90125000e0028019005a011407784190f561eb43a987190006080c003800b01a9001e00284190f56001c3a985d900320302003c02d000a00640d9801501de0114207803b0832000c10185550072353c3d687190f52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24099 : (runProg 6 (evenMask 217) (s24099,get4 s24099 0) p24099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h28 h44 h60 h64 h80 h102 h103 h106 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s24099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,(R Z5038 u106 106),Z927,Z927⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7196 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R Z2676 u124 124)⟩,⟨⟨Z162,Z4190,Z162,Z162⟩,⟨(R u93 Z1088 93),Z5449,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,(R (R Z7451 u16 16) u80 80),Z1848,Z1848⟩,Z2875⟩,⟨⟨Z380,Z4427,Z380,Z380⟩,⟨Z1241,Z5853,Z1241,Z1241⟩,Z2156,(R u126 Z3304 126)⟩,⟨⟨Z558,Z4801,Z558,Z558⟩,⟨Z1406,Z6591,Z1406,Z1406⟩,(R u49 Z2502 49),Z3527⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5229,Z969,Z969⟩,⟨Z1643,(R (R Z7398 u16 16) u80 80),Z1643,Z1643⟩,(R (R Z2758 u38 38) u62 62)⟩,⟨⟨Z191,Z4230,Z191,Z191⟩,⟨Z1128,Z5517,Z1128,Z1128⟩,⟨Z1866,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z1866,Z1866⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z446 65),(R Z4526 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2224,Z3341⟩,⟨⟨Z605,Z4832,Z605,Z605⟩,⟨Z1456,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1456,Z1456⟩,(R u113 Z2521 113),Z3594⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3994,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,Z5264,Z1016,Z1016⟩,⟨Z1712,(R (R Z7417 u16 16) u80 80),Z1712,Z1712⟩,(R u126 (R u102 Z2780 102) 126)⟩,⟨⟨(R u102 Z277 102),Z4294,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1170 u24 24),Z5577,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R Z7505 u24 24) u44 44),(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,(R u127 Z3043 127)⟩,⟨⟨Z499,(R Z4654 u106 106),Z499,Z499⟩,⟨Z1343,(R (R Z6326 u16 16) u80 80),Z1343,Z1343⟩,(R Z2293 u124 124),Z3417⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4883 u106 106),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1486 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2555 113),Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4035,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1032,Z5348,Z1032,Z1032⟩,⟨Z1815,(R (R (R Z7434 u16 16) u28 28) u80 80),Z1815,Z1815⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨(R u103 Z336 103),Z4354,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1195,Z5693,Z1195,Z1195⟩,⟨(R u103 Z2063 103),(R Z7741 u44 44),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨Z536,Z4770,Z536,Z536⟩,⟨(R Z1382 u28 28),(R Z6422 u44 44),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u45 Z2395 45),Z3463⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4961,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2612 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,Z5208,Z933,Z933⟩,⟨(R u93 Z1593 93),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2680 u124 124)⟩,⟨⟨Z166,Z4199,Z166,Z166⟩,⟨Z1102,Z5460,Z1102,Z1102⟩,⟨Z1853,(R (R Z7455 u16 16) u80 80),Z1853,Z1853⟩,Z2882⟩,⟨⟨Z391,Z4451,Z391,Z391⟩,⟨Z1246,Z5974,Z1246,Z1246⟩,Z2161,Z3318⟩,⟨⟨Z562,Z4808,Z562,Z562⟩,⟨Z1410,(R Z6630 u44 44),Z1410,Z1410⟩,(R u113 Z2508 113),Z3538⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,Z5236,Z980,Z980⟩,⟨Z1654,(R (R Z7402 u16 16) u80 80),Z1654,Z1654⟩,Z2764⟩,⟨⟨(R u1 Z200 1),Z4235,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1135,Z5532,Z1135,Z1135⟩,⟨(R u102 Z1963 102),(R (R Z7479 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2946⟩,⟨⟨Z459,Z4531,Z459,Z459⟩,⟨(R u93 Z1293 93),(R (R Z6299 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2231,Z3355⟩,⟨⟨(R Z612 u80 80),(R Z4842 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1465 u124 124),(R (R Z6785 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u49 Z2526 49),Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1020,(R Z5293 u106 106),Z1020,Z1020⟩,⟨(R u102 Z1750 102),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u102 Z292 102),Z4314,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1175,Z5602,Z1175,Z1175⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),(R Z7510 u24 24),(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R Z509 u106 106),Z4675,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1349,(R (R Z6335 u16 16) u80 80),Z1349,Z1349⟩,(R u45 Z2300 45),Z3428⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4890,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2576 49),Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4066,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1036,Z5378,Z1036,Z1036⟩,⟨Z1822,(R (R (R Z7438 u16 16) u28 28) u80 80),Z1822,Z1822⟩,Z2841⟩,⟨⟨(R u103 Z345 103),Z4378,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1199,Z5712,Z1199,Z1199⟩,⟨(R u102 Z2069 102),(R Z7776 u44 44),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u127 Z3246 127)⟩,⟨⟨Z543,Z4774,Z543,Z543⟩,⟨Z1388,(R (R Z6506 u28 28) u44 44),Z1388,Z1388⟩,(R (R Z2459 u16 16) u64 64),Z3489⟩,⟨⟨Z883,Z4980,Z883,Z883⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z7078 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2616 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z953,(R Z5215 u106 106),Z953,Z953⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z7300 u16 16) u44 44) u80 80),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,(R u113 Z2708 113)⟩,⟨⟨Z181,Z4207,Z181,Z181⟩,⟨(R Z1116 u24 24),Z5494,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1858,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1858,Z1858⟩,Z2888⟩,⟨⟨(R Z401 u80 80),(R Z4487 u106 106),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1250,(R Z6002 u44 44),Z1250,Z1250⟩,(R Z2210 u44 44),Z3323⟩,⟨⟨Z567,Z4816,Z567,Z567⟩,⟨Z1441,(R Z6643 u44 44),Z1441,Z1441⟩,(R u113 Z2512 113),Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3915,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,Z5242,Z986,Z986⟩,⟨(R Z1658 u80 80),(R (R Z7407 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u126 Z2771 126)⟩,⟨⟨(R u65 Z232 65),Z4240,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1145,Z5538,Z1145,Z1145⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R Z7484 u16 16) u80 80),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,(R u126 Z2990 126)⟩,⟨⟨(R u14 Z472 14),Z4538,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1316,(R (R (R Z6307 u16 16) u28 28) u80 80),Z1316,Z1316⟩,(R Z2238 u111 111),Z3375⟩,⟨⟨(R Z617 u80 80),Z4849,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1472 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2531 49),Z3618⟩⟩,⟨⟨⟨Z88,(R Z4022 u106 106),Z88,Z88⟩,⟨Z1024,Z5303,Z1024,Z1024⟩,⟨(R Z1787 u39 39),(R (R (R Z7426 u16 16) u24 24) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u127 Z2818 127)⟩,⟨⟨Z314,Z4326,Z314,Z314⟩,⟨Z1180,Z5612,Z1180,Z1180⟩,⟨Z2049,(R (R Z7637 u24 24) u28 28),Z2049,Z2049⟩,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩,⟨⟨Z518,Z4734,Z518,Z518⟩,⟨Z1357,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1357,Z1357⟩,(R u45 (R Z2312 u13 13) 45),Z3451⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4924,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6940 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2588 49),Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,(R Z5424 u106 106),Z1042,Z1042⟩,⟨Z1830,(R (R (R Z7442 u16 16) u28 28) u80 80),Z1830,Z1830⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z354,Z4402,Z354,Z354⟩,⟨Z1231,(R Z5734 u106 106),Z1231,Z1231⟩,Z2074,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z547,Z4780,Z547,Z547⟩,⟨Z1392,Z6547,Z1392,Z1392⟩,(R (R Z2482 u110 110) u111 111),Z3496⟩,⟨⟨Z906,Z4997,Z906,Z906⟩,⟨(R u29 Z1555 29),(R (R Z7188 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u60 Z2637 60),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,Z5222,Z959,Z959⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,Z2734⟩,⟨⟨Z187,Z4212,Z187,Z187⟩,⟨(R Z1121 u24 24),Z5510,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1862,(R (R (R Z7468 u16 16) u44 44) u80 80),Z1862,Z1862⟩,(R u49 Z2902 49)⟩,⟨⟨(R u1 Z408 1),Z4514,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,Z6062,Z1254,Z1254⟩,Z2217,Z3333⟩,⟨⟨Z594,Z4826,Z594,Z594⟩,⟨Z1447,(R (R Z6716 u16 16) u80 80),Z1447,Z1447⟩,(R u113 Z2516 113),Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z5258,Z993,Z993⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u102 Z2776 102)⟩,⟨⟨(R u14 Z255 14),Z4262,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1160,(R Z5567 u106 106),Z1160,Z1160⟩,⟨(R u103 Z2009 103),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z3025 u63 63)⟩,⟨⟨(R u14 Z478 14),(R Z4564 u106 106),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1335,(R (R Z6315 u16 16) u80 80),Z1335,Z1335⟩,Z2277,Z3392⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4855,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1477 29),(R Z6856 u44 44),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2551 113),Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1028,Z5329,Z1028,Z1028⟩,⟨(R u103 Z1796 103),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u103 Z2823 103)⟩,⟨⟨(R u103 Z330 103),Z4347,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1184,(R Z5656 u106 106),Z1184,Z1184⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z7677 u24 24) u64 64),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,(R u126 Z3202 126)⟩,⟨⟨Z528,Z4745,Z528,Z528⟩,⟨Z1374,(R Z6374 u44 44),Z1374,Z1374⟩,(R u45 (R u14 Z2333 14) 45),Z3456⟩,⟨⟨Z830,Z4933,Z830,Z830⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2602 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4099,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R Z5436 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1839 u44 44),(R (R (R Z7446 u16 16) u44 44) u80 80),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2867⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4407,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1237,(R Z5769 u106 106),Z1237,Z1237⟩,(R u45 Z2084 45),(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z554,Z4793,Z554,Z554⟩,⟨Z1396,Z6571,Z1396,Z1396⟩,(R u49 Z2491 49),Z3505⟩,⟨⟨Z921,Z5008,Z921,Z921⟩,⟨(R u29 Z1567 29),(R (R Z7192 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2651,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,Z5042,Z930,Z930⟩,⟨(R u93 Z1590 93),(R (R Z7197 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2677⟩,⟨⟨Z163,Z4194,Z163,Z163⟩,⟨Z1091,(R Z5457 u106 106),Z1091,Z1091⟩,⟨Z1849,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1849,Z1849⟩,Z2877⟩,⟨⟨Z382,Z4431,Z382,Z382⟩,⟨Z1242,(R (R Z5895 u16 16) u80 80),Z1242,Z1242⟩,(R Z2157 u44 44),(R u126 Z3305 126)⟩,⟨⟨Z559,Z4802,Z559,Z559⟩,⟨Z1407,Z6595,Z1407,Z1407⟩,(R u49 Z2505 49),Z3528⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z5230,Z970,Z970⟩,⟨Z1647,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1647,Z1647⟩,(R (R Z2759 u38 38) u62 62)⟩,⟨⟨Z192,Z4231,Z192,Z192⟩,⟨Z1132,Z5521,Z1132,Z1132⟩,⟨Z1867,(R (R Z7475 u16 16) u80 80),Z1867,Z1867⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z447 65),(R Z4527 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),(R Z6251 u28 28),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2225,Z3351⟩,⟨⟨Z606,Z4833,Z606,Z606⟩,⟨(R Z1461 u124 124),(R (R (R Z6782 u16 16) u28 28) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u49 Z2523 49),Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3996,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,(R Z5270 u106 106),Z1017,Z1017⟩,⟨(R Z1735 u38 38),(R (R Z7419 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2787⟩,⟨⟨(R u102 Z283 102),Z4295,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1171 u24 24),Z5593,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),(R Z7507 u24 24),(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z506 u78 78),(R Z4655 u106 106),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1344,(R (R Z6327 u16 16) u80 80),Z1344,Z1344⟩,(R (R Z2294 u106 106) u124 124),Z3422⟩,⟨⟨Z724,(R Z4884 u106 106),Z724,Z724⟩,⟨(R u93 Z1487 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2556 113),Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1033,(R Z5366 u106 106),Z1033,Z1033⟩,⟨Z1818,(R (R (R Z7435 u16 16) u28 28) u80 80),Z1818,Z1818⟩,(R u127 Z2831 127)⟩,⟨⟨(R u103 Z341 103),Z4355,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1196,Z5694,Z1196,Z1196⟩,⟨(R u103 Z2064 103),(R Z7748 u44 44),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨Z539,Z4771,Z539,Z539⟩,⟨(R Z1383 u28 28),Z6426,(R Z1383 u28 28),(R Z1383 u28 28)⟩,Z2435,Z3464⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4962,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),(R (R (R Z7071 u16 16) u28 28) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2613 113),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z5209,Z934,Z934⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z7296 u16 16) u28 28) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,Z2681⟩,⟨⟨Z167,Z4202,Z167,Z167⟩,⟨Z1112,Z5469,Z1112,Z1112⟩,⟨Z1854,(R (R Z7457 u16 16) u80 80),Z1854,Z1854⟩,Z2883⟩,⟨⟨Z392,Z4452,Z392,Z392⟩,⟨Z1247,Z5978,Z1247,Z1247⟩,(R Z2162 u44 44),Z3319⟩,⟨⟨Z563,Z4813,Z563,Z563⟩,⟨Z1411,(R Z6631 u44 44),Z1411,Z1411⟩,(R u113 Z2509 113),Z3539⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z983,Z5237,Z983,Z983⟩,⟨(R Z1655 u80 80),(R (R Z7403 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u126 (R u102 Z2768 102) 126)⟩,⟨⟨(R Z218 u13 13),Z4236,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1137,(R Z5535 u106 106),Z1137,Z1137⟩,⟨(R u102 Z1966 102),(R (R Z7481 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u14 Z465 14),Z4534,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1304,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1304,Z1304⟩,Z2235,Z3357⟩,⟨⟨(R Z613 u80 80),Z4843,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2528 49),Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1021,(R Z5294 u106 106),Z1021,Z1021⟩,⟨(R u102 Z1757 102),(R (R (R (R Z7423 u16 16) u24 24) u28 28) u80 80),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨(R Z294 u78 78),Z4318,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1177,Z5603,Z1177,Z1177⟩,⟨Z2030,(R (R Z7511 u24 24) u64 64),Z2030,Z2030⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4676,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1354,(R (R Z6338 u16 16) u80 80),Z1354,Z1354⟩,(R u45 Z2302 45),Z3432⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4894,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2578 49),Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1037,(R Z5398 u106 106),Z1037,Z1037⟩,⟨Z1824,(R (R (R Z7439 u16 16) u28 28) u80 80),Z1824,Z1824⟩,Z2843⟩,⟨⟨(R u103 Z346 103),Z4380,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1200,Z5713,Z1200,Z1200⟩,⟨(R u102 Z2070 102),(R (R Z7781 u44 44) u64 64),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u127 Z3255 127)⟩,⟨⟨Z544,(R Z4777 u106 106),Z544,Z544⟩,⟨Z1389,(R Z6510 u28 28),Z1389,Z1389⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3491⟩,⟨⟨Z894,Z4981,Z894,Z894⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z7080 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2617 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z954,Z5216,Z954,Z954⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z7303 u16 16) u80 80),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u113 Z2714 113)⟩,⟨⟨Z184,Z4208,Z184,Z184⟩,⟨(R Z1117 u24 24),Z5495,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1859,(R (R Z7464 u16 16) u80 80),Z1859,Z1859⟩,Z2889⟩,⟨⟨Z402,Z4494,Z402,Z402⟩,⟨Z1251,Z6006,Z1251,Z1251⟩,(R Z2211 u44 44),Z3325⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4819 u106 106),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1442,(R Z6647 u44 44),Z1442,Z1442⟩,(R u113 Z2513 113),Z3570⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3923,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,Z5243,Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7408 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2773⟩,⟨⟨(R Z244 u101 101),Z4254,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1146,(R Z5544 u106 106),Z1146,Z1146⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z475,Z4539,Z475,Z475⟩,⟨Z1327,(R (R Z6310 u16 16) u80 80),Z1327,Z1327⟩,(R Z2240 u111 111),Z3378⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4852 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2532 49),Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4023 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,Z5316,Z1025,Z1025⟩,⟨(R Z1788 u39 39),(R (R (R (R Z7427 u16 16) u24 24) u44 44) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u103 Z2819 103)⟩,⟨⟨Z317,Z4328,Z317,Z317⟩,⟨Z1181,(R Z5633 u106 106),Z1181,Z1181⟩,⟨Z2050,(R (R Z7638 u24 24) u28 28),Z2050,Z2050⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z519,Z4738,Z519,Z519⟩,⟨Z1358,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1358,Z1358⟩,(R u109 Z2324 109),Z3452⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4926,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1500,(R (R Z6942 u16 16) u80 80),Z1500,Z1500⟩,(R u49 Z2589 49),Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z5426,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),Z1831,Z1831⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z357,Z4403,Z357,Z357⟩,⟨Z1232,Z5738,Z1232,Z1232⟩,Z2075,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z548,Z4786,Z548,Z548⟩,⟨Z1393,Z6559,Z1393,Z1393⟩,(R (R (R Z2484 u80 80) u110 110) u111 111),Z3498⟩,⟨⟨Z907,(R Z5005 u106 106),Z907,Z907⟩,⟨(R u29 Z1556 29),(R (R Z7189 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u60 Z2645 60),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3855,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,Z5223,Z960,Z960⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z7308 u24 24),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,Z2747⟩,⟨⟨Z188,Z4215,Z188,Z188⟩,⟨Z1122,Z5511,Z1122,Z1122⟩,⟨Z1863,(R (R (R Z7469 u16 16) u44 44) u80 80),Z1863,Z1863⟩,(R u113 Z2921 113)⟩,⟨⟨(R u1 Z414 1),Z4515,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1255 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2218,Z3335⟩,⟨⟨Z599,Z4827,Z599,Z599⟩,⟨Z1450,(R (R Z6733 u16 16) u80 80),Z1450,Z1450⟩,(R u113 Z2518 113),Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3984,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R Z5261 u106 106),Z999,Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7412 u16 16) u28 28) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u126 (R u102 Z2777 102) 126)⟩,⟨⟨(R u14 Z261 14),Z4270,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1161,(R Z5568 u106 106),Z1161,Z1161⟩,⟨(R u103 Z2010 103),(R Z7489 u24 24),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u127 Z3037 127)⟩,⟨⟨Z479,Z4572,Z479,Z479⟩,⟨Z1337,(R (R Z6318 u16 16) u80 80),Z1337,Z1337⟩,(R (R Z2289 u106 106) u124 124),Z3393⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4861 u106 106),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6863 u44 44),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u113 Z2552 113),Z3635⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4030,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1029,Z5335,Z1029,Z1029⟩,⟨(R u103 Z1797 103),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨(R u103 Z333 103),Z4350,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1186,Z5657,Z1186,Z1186⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R Z7715 u28 28) u44 44),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨Z531,Z4746,Z531,Z531⟩,⟨Z1375,Z6378,Z1375,Z1375⟩,(R u45 (R u14 Z2336 14) 45),Z3458⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4941,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z7053 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2603 113),Z3715⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,⟨(R u93 Z1077 93),Z5438,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,(R (R Z7447 u16 16) u80 80),Z1845,Z1845⟩,Z2870⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4408,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1238,(R Z5770 u106 106),Z1238,Z1238⟩,(R u109 Z2121 109),(R u127 Z3298 127)⟩,⟨⟨Z555,Z4794,Z555,Z555⟩,⟨Z1401,(R Z6575 u44 44),Z1401,Z1401⟩,(R u49 Z2493 49),Z3506⟩,⟨⟨Z922,(R Z5014 u106 106),Z922,Z922⟩,⟨(R u93 Z1580 93),(R (R Z7193 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2667,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,Z5047,Z931,Z931⟩,⟨(R u93 Z1591 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2678 u124 124)⟩,⟨⟨Z164,Z4196,Z164,Z164⟩,⟨Z1095,Z5458,Z1095,Z1095⟩,⟨Z1851,(R (R Z7453 u16 16) u80 80),Z1851,Z1851⟩,Z2879⟩,⟨⟨Z385,(R Z4442 u106 106),Z385,Z385⟩,⟨Z1243,(R (R Z5970 u16 16) u80 80),Z1243,Z1243⟩,(R Z2158 u44 44),(R u126 Z3306 126)⟩,⟨⟨Z560,(R Z4806 u106 106),Z560,Z560⟩,⟨Z1408,(R Z6599 u64 64),Z1408,Z1408⟩,(R u113 Z2506 113),Z3531⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,Z5231,Z971,Z971⟩,⟨Z1650,(R (R (R Z7400 u16 16) u28 28) u80 80),Z1650,Z1650⟩,(R (R Z2760 u38 38) u62 62)⟩,⟨⟨Z193,Z4232,Z193,Z193⟩,⟨Z1133,Z5522,Z1133,Z1133⟩,⟨Z1868,(R (R Z7477 u16 16) u80 80),Z1868,Z1868⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z452 65),(R Z4528 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1287 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2229,Z3352⟩,⟨⟨Z607,Z4834,Z607,Z607⟩,⟨(R Z1462 u124 124),(R (R Z6783 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2524 49),Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3998,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z5272,Z1018,Z1018⟩,⟨Z1736,(R (R Z7420 u16 16) u80 80),Z1736,Z1736⟩,Z2791⟩,⟨⟨(R u102 Z286 102),Z4296,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1172 u24 24),Z5594,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),(R Z7508 u24 24),(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4656 u106 106),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1347,(R (R Z6330 u16 16) u80 80),Z1347,Z1347⟩,(R u45 Z2297 45),Z3424⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4885 u106 106),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2557 113),Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1034,Z5367,Z1034,Z1034⟩,⟨Z1819,(R (R (R Z7436 u16 16) u28 28) u80 80),Z1819,Z1819⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨(R u103 Z342 103),Z4370,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1197,Z5698,Z1197,Z1197⟩,⟨(R u103 Z2065 103),(R (R Z7753 u44 44) u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u127 Z3242 127)⟩,⟨⟨Z541,Z4772,Z541,Z541⟩,⟨(R Z1384 u28 28),(R (R Z6466 u24 24) u44 44),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R (R Z2457 u16 16) u44 44),Z3467⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4968,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z7073 u16 16) u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u113 Z2614 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z5210,Z936,Z936⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7298 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2682 49)⟩,⟨⟨Z175,Z4203,Z175,Z175⟩,⟨Z1113,(R Z5489 u106 106),Z1113,Z1113⟩,⟨Z1855,(R (R Z7458 u16 16) u80 80),Z1855,Z1855⟩,Z2884⟩,⟨⟨Z395,Z4470,Z395,Z395⟩,⟨Z1248,(R Z5986 u28 28),Z1248,Z1248⟩,Z2189,Z3320⟩,⟨⟨Z564,Z4814,Z564,Z564⟩,⟨Z1412,(R Z6638 u44 44),Z1412,Z1412⟩,(R u113 Z2510 113),Z3540⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,(R Z5240 u106 106),Z984,Z984⟩,⟨(R Z1656 u80 80),(R (R (R Z7404 u16 16) u44 44) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u126 Z2769 126)⟩,⟨⟨(R u65 Z221 65),Z4238,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1143,Z5536,Z1143,Z1143⟩,⟨(R u102 Z1969 102),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z2971 u62 62)⟩,⟨⟨(R u14 Z466 14),Z4535,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1307,(R (R (R Z6303 u16 16) u24 24) u80 80),Z1307,Z1307⟩,(R Z2236 u111 111),Z3359⟩,⟨⟨(R Z614 u80 80),Z4844,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z6789 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2529 49),Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4011,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1022,Z5298,Z1022,Z1022⟩,⟨(R Z1762 u106 106),(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u127 Z2815 127)⟩,⟨⟨Z300,Z4322,Z300,Z300⟩,⟨Z1178,Z5604,Z1178,Z1178⟩,⟨Z2047,(R (R Z7567 u24 24) u28 28),Z2047,Z2047⟩,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4679,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1355,(R (R Z6342 u16 16) u80 80),Z1355,Z1355⟩,(R u45 Z2304 45),Z3433⟩,⟨⟨(R Z750 u13 13),Z4922,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1494 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2579 49),Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1038,Z5418,Z1038,Z1038⟩,⟨Z1825,(R (R (R Z7440 u16 16) u28 28) u80 80),Z1825,Z1825⟩,Z2846⟩,⟨⟨Z347,Z4383,Z347,Z347⟩,⟨Z1228,(R Z5732 u106 106),Z1228,Z1228⟩,(R u102 Z2071 102),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z545,Z4778,Z545,Z545⟩,⟨Z1390,Z6535,Z1390,Z1390⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3493⟩,⟨⟨Z901,Z4986,Z901,Z901⟩,⟨Z1553,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1553,Z1553⟩,Z2628,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z957,Z5217,Z957,Z957⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z7304 u16 16) u80 80),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u113 Z2720 113)⟩,⟨⟨Z185,Z4210,Z185,Z185⟩,⟨(R Z1118 u24 24),Z5499,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,(R (R Z7466 u16 16) u80 80),Z1860,Z1860⟩,Z2892⟩,⟨⟨(R Z403 u80 80),Z4495,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1252,(R (R Z6042 u16 16) u80 80),Z1252,Z1252⟩,(R Z2212 u44 44),Z3327⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4820,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1444,(R (R Z6651 u44 44) u64 64),Z1444,Z1444⟩,(R u113 Z2514 113),Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3959,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,Z5247,Z989,Z989⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7409 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u126 (R u102 Z2774 102) 126)⟩,⟨⟨Z247,Z4258,Z247,Z247⟩,⟨Z1147,Z5546,Z1147,Z1147⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R Z7486 u16 16) u80 80),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,Z2999⟩,⟨⟨(R u14 Z476 14),Z4540,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1329 u28 28),(R (R Z6311 u16 16) u80 80),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R Z2241 u111 111),Z3384⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4853,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),(R Z6841 u44 44),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2549 113),Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4025,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1026,Z5322,Z1026,Z1026⟩,⟨Z1789,(R (R (R Z7428 u16 16) u24 24) u80 80),Z1789,Z1789⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨(R Z322 u39 39),Z4331,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1182,Z5638,Z1182,Z1182⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z7639 u24 24) u28 28),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,(R u126 Z3195 126)⟩,⟨⟨Z522,Z4740,Z522,Z522⟩,⟨Z1359,Z6350,Z1359,Z1359⟩,(R (R (R (R u109 (R Z2328 u101 101) 109) u110 110) u111 111) u125 125),Z3454⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4930 u106 106),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1501 29),(R (R Z6943 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2590 49),Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1050 29),Z5427,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1834,(R (R Z7444 u16 16) u80 80),Z1834,Z1834⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z360,Z4404,Z360,Z360⟩,⟨Z1233,Z5739,Z1233,Z1233⟩,Z2076,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z550,Z4788,Z550,Z550⟩,⟨Z1394,Z6563,Z1394,Z1394⟩,(R (R (R Z2485 u80 80) u110 110) u111 111),Z3500⟩,⟨⟨Z908,Z5006,Z908,Z908⟩,⟨(R u29 Z1564 29),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u60 Z2646 60),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3856,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z962,Z5224,Z962,Z962⟩,⟨Z1637,(R (R Z7332 u24 24) u28 28),Z1637,Z1637⟩,(R (R Z2755 u38 38) u62 62)⟩,⟨⟨Z189,Z4216,Z189,Z189⟩,⟨Z1124,Z5515,Z1124,Z1124⟩,⟨Z1864,(R (R (R Z7470 u16 16) u44 44) u80 80),Z1864,Z1864⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z434 65),Z4516,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1260 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2219,Z3337⟩,⟨⟨Z600,Z4828,Z600,Z600⟩,⟨Z1451,(R (R Z6779 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2519 113),Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3986,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z5262,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7414 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u126 Z2778 126)⟩,⟨⟨(R u14 Z264 14),Z4275,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1167,Z5572,Z1167,Z1167⟩,⟨(R u103 Z2013 103),(R Z7502 u24 24),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u127 Z3038 127)⟩,⟨⟨Z483,Z4576,Z483,Z483⟩,⟨Z1341,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1341,Z1341⟩,(R (R Z2291 u106 106) u124 124),Z3395⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4863,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z6868 u44 44) u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2553 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4031,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1030,Z5341,Z1030,Z1030⟩,⟨(R u103 Z1808 103),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u127 Z2828 127)⟩,⟨⟨Z334,Z4351,Z334,Z334⟩,⟨Z1190,Z5658,Z1190,Z1190⟩,⟨(R u103 (R u102 Z2060 102) 103),(R (R Z7716 u28 28) u44 44),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z532,Z4747,Z532,Z532⟩,⟨Z1376,(R Z6403 u24 24),Z1376,Z1376⟩,(R u45 Z2383 45),Z3460⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4947,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z7068 u16 16) u80 80),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2604 113),Z3716⟩⟩,⟨⟨⟨Z158,Z4103,Z158,Z158⟩,⟨(R u93 Z1082 93),Z5439,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1846,(R (R Z7449 u16 16) u80 80),Z1846,Z1846⟩,Z2871⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4425,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1239,(R Z5838 u106 106),Z1239,Z1239⟩,(R u109 Z2122 109),(R u127 Z3299 127)⟩,⟨⟨Z556,Z4799,Z556,Z556⟩,⟨Z1402,Z6579,Z1402,Z1402⟩,(R u49 Z2495 49),Z3508⟩,⟨⟨Z923,(R Z5036 u106 106),Z923,Z923⟩,⟨(R u93 Z1581 93),(R (R Z7194 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2673,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,Z5203,Z932,Z932⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z7203 u24 24),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R Z2679 u124 124)⟩,⟨⟨Z165,Z4198,Z165,Z165⟩,⟨Z1101,Z5459,Z1101,Z1101⟩,⟨Z1852,(R (R (R Z7454 u16 16) u44 44) u80 80),Z1852,Z1852⟩,Z2881⟩,⟨⟨Z389,Z4450,Z389,Z389⟩,⟨Z1244,(R (R Z5971 u16 16) u80 80),Z1244,Z1244⟩,(R Z2159 u44 44),Z3317⟩,⟨⟨Z561,Z4807,Z561,Z561⟩,⟨Z1409,(R Z6603 u44 44),Z1409,Z1409⟩,(R u113 Z2507 113),Z3536⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨Z979,Z5235,Z979,Z979⟩,⟨(R Z1653 u80 80),(R (R Z7401 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u126 Z2762 126)⟩,⟨⟨(R u1 Z195 1),Z4234,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1134,Z5527,Z1134,Z1134⟩,⟨(R u102 Z1962 102),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R Z2942 u125 125)⟩,⟨⟨Z455,Z4529,Z455,Z455⟩,⟨(R u93 Z1292 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2230,Z3353⟩,⟨⟨Z611,Z4838,Z611,Z611⟩,⟨(R Z1464 u124 124),(R (R Z6784 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u49 Z2525 49),Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,(R Z5292 u106 106),Z1019,Z1019⟩,⟨(R Z1737 u38 38),(R (R Z7421 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨(R u102 Z289 102),Z4300,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1173 u24 24),(R Z5601 u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z7509 u24 24),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u60 Z3054 60)⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4673,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1348,(R (R Z6334 u16 16) u80 80),Z1348,Z1348⟩,(R u45 Z2298 45),Z3427⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4889,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2558 113),Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4062,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1035,Z5368,Z1035,Z1035⟩,⟨Z1821,(R (R (R (R Z7437 u16 16) u28 28) u44 44) u80 80),Z1821,Z1821⟩,Z2840⟩,⟨⟨(R u103 Z344 103),Z4374,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1198,Z5711,Z1198,Z1198⟩,⟨(R u103 Z2066 103),(R Z7769 u44 44),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u127 Z3244 127)⟩,⟨⟨Z542,Z4773,Z542,Z542⟩,⟨(R Z1385 u28 28),(R Z6487 u24 24),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3488⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4974,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z7074 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2615 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z5211,Z941,Z941⟩,⟨Z1606,(R (R Z7299 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2688 49)⟩,⟨⟨Z177,Z4206,Z177,Z177⟩,⟨Z1114,(R Z5490 u106 106),Z1114,Z1114⟩,⟨Z1857,(R (R Z7459 u16 16) u80 80),Z1857,Z1857⟩,Z2885⟩,⟨⟨Z398,Z4471,Z398,Z398⟩,⟨Z1249,Z5995,Z1249,Z1249⟩,Z2209,Z3321⟩,⟨⟨Z565,Z4815,Z565,Z565⟩,⟨Z1440,(R Z6639 u44 44),Z1440,Z1440⟩,(R u113 Z2511 113),Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,Z5241,Z985,Z985⟩,⟨(R Z1657 u80 80),(R (R Z7405 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u102 Z2770 102)⟩,⟨⟨(R u65 Z226 65),Z4239,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1144,Z5537,Z1144,Z1144⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R Z7483 u16 16) u80 80),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,(R u126 Z2979 126)⟩,⟨⟨(R u14 Z471 14),Z4536,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1315,(R (R (R Z6306 u16 16) u28 28) u80 80),Z1315,Z1315⟩,(R Z2237 u111 111),Z3363⟩,⟨⟨(R Z616 u80 80),Z4845,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z6790 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2530 49),Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4021 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5299,Z1023,Z1023⟩,⟨Z1765,(R (R (R Z7425 u16 16) u24 24) u80 80),Z1765,Z1765⟩,(R u103 Z2816 103)⟩,⟨⟨Z308,Z4325,Z308,Z308⟩,⟨Z1179,(R Z5610 u106 106),Z1179,Z1179⟩,⟨Z2048,(R (R (R Z7636 u24 24) u28 28) u44 44),Z2048,Z2048⟩,(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩,⟨⟨Z512,Z4695,Z512,Z512⟩,⟨Z1356,(R (R Z6343 u16 16) u80 80),Z1356,Z1356⟩,(R u45 Z2309 45),Z3434⟩,⟨⟨(R Z771 u80 80),Z4923,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2587 49),Z3689⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1040,Z5420,Z1040,Z1040⟩,⟨Z1828,(R (R (R Z7441 u16 16) u28 28) u80 80),Z1828,Z1828⟩,Z2852⟩,⟨⟨Z353,Z4399,Z353,Z353⟩,⟨Z1229,(R Z5733 u106 106),Z1229,Z1229⟩,(R u102 Z2072 102),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z546,Z4779,Z546,Z546⟩,⟨Z1391,(R Z6543 u44 44),Z1391,Z1391⟩,Z2478,Z3495⟩,⟨⟨Z905,Z4991,Z905,Z905⟩,⟨(R u29 Z1554 29),(R Z7083 u24 24),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u60 Z2633 60),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z5218,Z958,Z958⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7305 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R (R Z2731 u101 101) u125 125)⟩,⟨⟨Z186,Z4211,Z186,Z186⟩,⟨(R Z1119 u24 24),Z5509,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1861,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1861,Z1861⟩,Z2893⟩,⟨⟨(R Z405 u80 80),Z4496,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1253,Z6046,Z1253,Z1253⟩,(R Z2213 u44 44),Z3328⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4821,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1445,(R Z6707 u64 64),Z1445,Z1445⟩,(R u113 Z2515 113),Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3974,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z5253,Z992,Z992⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u126 Z2775 126)⟩,⟨⟨(R u14 Z249 14),Z4260,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1148,Z5547,Z1148,Z1148⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u14 Z477 14),(R Z4563 u106 106),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1330 u28 28),(R (R Z6314 u16 16) u80 80),(R Z1330 u28 28),(R Z1330 u28 28)⟩,Z2275,Z3385⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4854,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),(R Z6849 u44 44),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2550 113),Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4026,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1027,Z5327,Z1027,Z1027⟩,⟨(R Z1791 u39 39),(R (R (R Z7429 u16 16) u24 24) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u127 Z2822 127)⟩,⟨⟨(R Z323 u39 39),Z4346,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1183,Z5643,Z1183,Z1183⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z7641 u24 24) u28 28),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R u126 Z3199 126)⟩,⟨⟨Z524,(R Z4744 u106 106),Z524,Z524⟩,⟨Z1360,(R Z6358 u28 28),Z1360,Z1360⟩,(R u45 Z2330 45),Z3455⟩,⟨⟨(R Z776 u111 111),Z4932,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u29 Z1502 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2591 49),Z3708⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4094 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),Z5432,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R (R Z7445 u16 16) u80 80),Z1837,Z1837⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z366,Z4406,Z366,Z366⟩,⟨Z1235,Z5743,Z1235,Z1235⟩,Z2083,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z551,Z4789,Z551,Z551⟩,⟨Z1395,(R Z6567 u64 64),Z1395,Z1395⟩,(R u49 Z2490 49),Z3501⟩,⟨⟨Z920,Z5007,Z920,Z920⟩,⟨(R u29 Z1565 29),(R (R (R Z7191 u16 16) u28 28) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u60 Z2648 60),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,(R Z5228 u106 106),Z967,Z967⟩,⟨Z1641,(R (R Z7346 u28 28) u44 44),Z1641,Z1641⟩,(R Z2757 u38 38)⟩,⟨⟨Z190,(R Z4227 u106 106),Z190,Z190⟩,⟨Z1125,Z5516,Z1125,Z1125⟩,⟨Z1865,(R (R (R Z7472 u16 16) u44 44) u80 80),Z1865,Z1865⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z441 65),(R Z4525 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1273 29),(R (R Z6175 u16 16) u80 80),(R u29 Z1273 29),(R u29 Z1273 29)⟩,Z2223,Z3339⟩,⟨⟨Z601,(R Z4831 u106 106),Z601,Z601⟩,⟨Z1453,(R (R Z6780 u16 16) u80 80),Z1453,Z1453⟩,(R u113 Z2520 113),Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1011 u24 24) u28 28),Z5263,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7415 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u102 Z2779 102)⟩,⟨⟨(R Z270 u38 38),(R Z4286 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1169 u24 24),Z5573,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2022 103),(R Z7503 u24 24),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u127 Z3042 127)⟩,⟨⟨Z488,(R Z4651 u106 106),Z488,Z488⟩,⟨Z1342,(R (R (R Z6323 u16 16) u44 44) u80 80),Z1342,Z1342⟩,(R (R Z2292 u106 106) u124 124),Z3399⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4864,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2554 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4032,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1031,Z5347,Z1031,Z1031⟩,⟨(R u103 Z1809 103),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u103 Z335 103),Z4352,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1193,(R Z5688 u106 106),Z1193,Z1193⟩,⟨(R u103 Z2061 103),(R Z7734 u44 44),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩,⟨⟨Z534,Z4769,Z534,Z534⟩,⟨Z1380,(R Z6406 u28 28),Z1380,Z1380⟩,(R u45 Z2386 45),Z3462⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4955,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7069 u16 16) u80 80),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2605 113),Z3719⟩⟩,⟨⟨⟨Z159,Z4104,Z159,Z159⟩,⟨(R u93 Z1083 93),Z5443,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,(R (R Z7450 u16 16) u80 80),Z1847,Z1847⟩,Z2873⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4426,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1240,(R Z5843 u106 106),Z1240,Z1240⟩,(R Z2133 u106 106),(R u127 Z3300 127)⟩,⟨⟨Z557,Z4800,Z557,Z557⟩,⟨Z1404,Z6587,Z1404,Z1404⟩,(R u49 Z2497 49),Z3512⟩,⟨⟨Z926,(R Z5037 u106 106),Z926,Z926⟩,⟨(R u93 Z1582 93),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2675 u124 124),Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24099 ok24099)
