import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s39199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 828740401325604878) (lf 57349)) (node (lf 125905692598437) (lf 1144013269854871604) (lf 1153056760375722092) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 1008901985317683246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 140754333843470) (lf 7986815079) (lf 7986815079))) (node (node (lf 1188959098322862084) (lf 3473761) (lf 7674593222366639472676) (lf 1188959098322862084)) (node (lf 1062944631225090188) (lf 1144031966183538774) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 7527136367765052981292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 1130522267014070342) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731956871) (lf 900809545336029200) (lf 9076861025044543668262) (lf 9731956871)) (node (lf 9002857885867424759972) (lf 7527082309176361648144) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134154915823764) (lf 9371810779537410097204) (lf 134154915823764) (lf 134154915823764)) (node (lf 16443662517) (lf 7969669054559328321544) (lf 16443662517) (lf 16443662517))) (node (node (lf 1252047979033059334) (lf 109962437656611) (lf 1108015258624950340) (lf 1252047979033059334)) (node (lf 8389140541) (lf 7379481341585722294300) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 9371909869724328706120) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544902529086) (lf 7674485122781442850828) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335431) (lf 3408183) (lf 9076689875064563744782) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1144014369366499382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 963875884648546368) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 1130517865746268182) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261177481) (lf 3211631) (lf 8707755005684329529380) (lf 110512261177481)) (node (lf 131403384938639) (lf 6346382602065745772560) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855843971214) (lf 8265105209906579554348) (lf 130855843971214) (lf 130855843971214)) (node (lf 17114734831) (lf 1130534362850115672) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957263) (lf 1134986279256612880) (lf 9076689898154307928120) (lf 5435957263)) (node (lf 135802102669479) (lf 7896071233846752313360) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 7896071254737473241142) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805995245751) (lf 1153012773199069192) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14563860629) (lf 810742501865848876) (lf 9076770970644182138950) (lf 14563860629)) (node (lf 16980091037) (lf 7379517370382741323804) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474257) (lf 9372026971011221946454) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224686273) (lf 9002839847275296391180) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 8560117993903508357140) (lf 2483200005)) (node (lf 101716168319113) (lf 1135012670153392192) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614601) (lf 1080981569588297814) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110232232) (lf 140754334023716) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 9003074047650059616292) (lf 81000834017446539126980612)) (node (lf 7583834129) (lf 864783497096069136) (lf 7583834129) (lf 7583834129)) (node (lf 15101206733) (lf 7896026214343152943150) (lf 15101206733) (lf 15101206733)) (node (lf 7584211025) (lf 140754334629998) (lf 7584211025) (lf 7584211025))) (node (node (lf 936828446616682632) (lf 819740898585133084) (lf 1153051259327840312) (lf 936828446616682632)) (node (lf 1405158271937331252) (lf 9298122862643030704144) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14564384969) (lf 9298122883533751631926) (lf 14564384969) (lf 14564384969)) (node (lf 7852597337) (lf 140746615717896) (lf 7852597337) (lf 7852597337))) (node (node (lf 85837127663780156267462668) (lf 1080958476085649452) (lf 1153040265822011472) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 8265042150715703230492) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 1130522262853320712) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 1153035863212032012) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3342673) (lf 936831191234412566) (lf 2617368583)) (node (lf 11745452171) (lf 1144024269602144328) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 9371729710346070769708) (lf 1925323) (lf 1925323)) (node (lf 68726792233005) (lf 1130531062167699512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552966797) (lf 107213659176976) (lf 140748628983846) (lf 112711552966797)) (node (lf 31339638579221) (lf 8855211853688846254096) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178546321) (lf 9298077843139431333934) (lf 132505178546321) (lf 132505178546321)) (node (lf 1153054011731837160) (lf 8707502788712033533960) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537312403) (lf 1080949679992627228) (lf 1062963868517138500) (lf 10537312403)) (node (lf 417819) (lf 1134999475544096796) (lf 417819) (lf 417819)) (node (lf 1810635) (lf 9371864829330008408128) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347548) (lf 8707836055084459556872) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6510092317) (lf 1080959579020197934) (lf 1153049062452035672) (lf 6510092317)) (node (lf 581699) (lf 9298239962830412316700) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1130533258238197772) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 1153003977508569102) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 9076626824669780443150) (lf 155655)) (node (lf 125906229502117) (lf 878307492667850806) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 819754099502661684) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 1130512368053829652) (lf 7449927751) (lf 7449927751))) (node (node (lf 1188989885118226438) (lf 3195235) (lf 9076626836764408348708) (lf 1188989885118226438)) (node (lf 1433647) (lf 1135030262339436640) (lf 1433647) (lf 1433647)) (node (lf 16040730827) (lf 9298023798844391161900) (lf 16040730827) (lf 16040730827)) (node (lf 1957999) (lf 1130537660177088582) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 918813493921603600) (lf 891813885987291192) (lf 11745239183)) (node (lf 9002857885867424645268) (lf 9297969740255699828752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 8265060178308352278580) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980596) (lf 7305649318299359805448) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237127) (lf 112163273637964) (lf 140753998102596) (lf 1237127)) (node (lf 4094009373) (lf 8855220867485170778140) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 9298239987019668127816) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953199) (lf 7969732107153134878732) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597579) (lf 3178809) (lf 8781623034677966864398) (lf 1597579)) (node (lf 127005875314855) (lf 918839888039215168) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 1144019869743693888) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 140747555692566) (lf 7584161865) (lf 7584161865))) (node (node (lf 1006739467) (lf 3342703) (lf 1153030367264423972) (lf 1006739467)) (node (lf 1071961176664260750) (lf 7084252365015470014480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418185) (lf 8855446056262632734764) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943791) (lf 140754334449752) (lf 16040943791) (lf 16040943791))) (node (node (lf 139277) (lf 1144021517400522768) (lf 8781587028970692018232) (lf 139277)) (node (lf 135801968320663) (lf 9371810759746200797200) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 9371810780636921724982) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280365782) (lf 7969822176946659196936) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12416360585) (lf 878307491996762156) (lf 1153049061244076102) (lf 12416360585)) (node (lf 4362592303) (lf 8855256896282189807644) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652184) (lf 9372081019704308629600) (lf 140752589652184) (lf 140752589652184)) (node (lf 1157564759124345024) (lf 1098955282677530636) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 1098959680724041748) (lf 10000343173)) (node (lf 828755251310133384) (lf 1144019866924638272) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668971721) (lf 1135030262674980960) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 1130517866820010022) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 3539325) (lf 1153055656032239652) (lf 95118293049483)) (node (lf 11216124835161132335120) (lf 1008898685172187152) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 16174948553) (lf 7379562416274619760686) (lf 16174948553) (lf 16174948553)) (node (lf 7584161873) (lf 5239505895649074839560) (lf 7584161873) (lf 7584161873))) (node (node (lf 1204243) (lf 900805692213452828) (lf 1153055657374416952) (lf 1204243)) (node (lf 12953526455) (lf 9371954874934276915216) (lf 12953526455) (lf 12953526455)) (node (lf 14564384969) (lf 9371954895824997842998) (lf 14564384969) (lf 14564384969)) (node (lf 1693418338862825560) (lf 8707754990291166740488) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 120956816359564) (lf 1144008874291871788) (lf 9003074071839315427408) (lf 120956816359564)) (node (lf 532543) (lf 7896125283639350624284) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 1130537656016338952) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 8707908114877520871436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3473751) (lf 8560181045397803286550) (lf 4765048839)) (node (lf 3020251173) (lf 1080976068271767619) (lf 3020251173) (lf 3020251173)) (node (lf 44535388872717) (lf 7896017206044386557996) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 1130538758749208632) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7527046286980976582794) (lf 783715955024183312) (lf 8707755006783841157158) (lf 7527046286980976582794)) (node (lf 64325255864357) (lf 6715398548333900709904) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761491) (lf 9371909855430677545006) (lf 1761491) (lf 1761491)) (node (lf 1153054011597586640) (lf 1152999579059339272) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1286293) (lf 1135014318951071772) (lf 140751447654468) (lf 1286293)) (node (lf 1548459) (lf 6715389547731715719196) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 9371909865326282195008) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 1153040260990173192) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 303139) (lf 1135002771931029550) (lf 1153052360986968152) (lf 303139)) (node (lf 1663171) (lf 810742502201393196) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1130538755796418572) (lf 7315693605) (lf 7315693605)) (node (lf 3227927) (lf 7305649321597894688782) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3211569) (lf 972855590743736334) (lf 548883)) (node (lf 8412526037914533249156) (lf 963877534855512118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 864791195288076342) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1130533258775068692) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342520455) (lf 3211625) (lf 972867685371641892) (lf 11342520455)) (node (lf 3154436111) (lf 1144037463741677664) (lf 3154436111) (lf 3154436111)) (node (lf 16040730767) (lf 8855337969871575646252) (lf 16040730767) (lf 16040730767)) (node (lf 13503521126143666995246) (lf 1130531063778312272) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222791) (lf 963877532305375248) (lf 1062950674377506872) (lf 11745222791)) (node (lf 65424767508503) (lf 7527091316375616405520) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 8855401024664405458996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 9002749773083725561864) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159251) (lf 123158389915744) (lf 8781587036667273412678) (lf 12282159251)) (node (lf 12953559213) (lf 7379508363183486566428) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 8855446073854818779212) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443678910) (lf 8707610877302113878028) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1089541) (lf 3522875) (lf 9076861011850404134926) (lf 1089541)) (node (lf 8486322021408760414342) (lf 963875879145463872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 1080973873006903368) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 137999715696676) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476787339) (lf 3375481) (lf 8781587017975575740452) (lf 11476787339)) (node (lf 3154485265) (lf 8264843985735028801552) (lf 3154485265) (lf 3154485265)) (node (lf 62127843418129) (lf 9372026947921477763116) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718383) (lf 1130538761970434152) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957257) (lf 878296495806578716) (lf 8707836081472738623544) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 9298059812248247402512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108004270018969750) (lf 8855337975369133785142) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1144050110474928310) (lf 891787497708224520) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 101165137297544) (lf 918828887084392492) (lf 1153052359779008582) (lf 101165137297544)) (node (lf 8523341871) (lf 7527136358968959959068) (lf 8523341871) (lf 8523341871)) (node (lf 876645) (lf 1130484879457419272) (lf 876645) (lf 876645)) (node (lf 1157563658807279808) (lf 8560181039900245147660) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 8707754996888236507156) (lf 11074183301)) (node (lf 1044936279962468488) (lf 963880277192015939) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044953874766045382) (lf 6641611587432091074604) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9224444023324234301610) (lf 1130534359494672422) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 3441023) (lf 9076626837863919976486) (lf 95117487743109)) (node (lf 3691421747) (lf 6420241635954756255760) (lf 3691421747) (lf 3691421747)) (node (lf 16174948497) (lf 8855301942174068244526) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107217) (lf 5534662808028219293704) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161207443) (lf 918841536836894748) (lf 1044943972181000260) (lf 14161207443)) (node (lf 12416622761) (lf 774711505353801756) (lf 12416622761) (lf 12416622761)) (node (lf 15101272265) (lf 7896107289032050409536) (lf 15101272265) (lf 15101272265)) (node (lf 1693417238545760312) (lf 1153030365385375752) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12819030159) (lf 864786796906020910) (lf 9076870055333542608976) (lf 12819030159)) (node (lf 106115624304824) (lf 9371864809538799108124) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 1130493675819008012) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 9003074034455920082956) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 8560262110191096102934) (lf 13355786375)) (node (lf 7315234853) (lf 1135019269370642508) (lf 7315234853) (lf 7315234853)) (node (lf 100344237589254090412032012) (lf 7084369473998944649260) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 138003205521476) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961448974183116652550) (lf 878300893047848976) (lf 8707800042780114944038) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 7895990169053459496976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449555) (lf 9372026949020989390894) (lf 16443449555) (lf 16443449555)) (node (lf 16443662547) (lf 666607516205088776) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626117) (lf 94569275613228) (lf 1098997064119550020) (lf 99516339626117)) (node (lf 2056383) (lf 7895981168451274506268) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 9298239982621621616704) (lf 8389402717) (lf 8389402717)) (node (lf 141304224522429) (lf 9003074032256896827400) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1400995) (lf 864790095440904244) (lf 9076861061328427384936) (lf 1400995)) (node (lf 11953832472922519257092) (lf 1008900885806055468) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906709733) (lf 1130512367651176462) (lf 15906709733) (lf 15906709733)) (node (lf 3211553) (lf 1153011674090078222) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 140747018371086) (lf 1204357)) (node (lf 10846928735012479320070) (lf 1080963977066709046) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 1080963977402253366) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1130494776001740822) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342520453) (lf 3195245) (lf 140748494766116) (lf 11342520453)) (node (lf 61026049777679) (lf 1144046255204073539) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 8265060173910305767468) (lf 16040648847) (lf 16040648847)) (node (lf 16175194347) (lf 1130538760359821392) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973581) (lf 1080953530431176720) (lf 7674737348549831868472) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 9297978747454954586128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 9298239976024551850036) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 65428660084791) (lf 7674593206973476683784) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14429905047) (lf 138551552704636) (lf 8560262136579375169606) (lf 14429905047)) (node (lf 12685058205) (lf 8855247889082935050268) (lf 12685058205) (lf 12685058205)) (node (lf 6510288977) (lf 8855446079352376918102) (lf 6510288977) (lf 6510288977)) (node (lf 141304358904033) (lf 7674674273965792755724) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 7674584206371291693076) (lf 4630585349)) (node (lf 128104447402149) (lf 1008913531800387648) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745161) (lf 1080976072030158924) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 1130531060825522212) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42333143965709) (lf 3187075) (lf 8560262117887677497380) (lf 42333143965709)) (node (lf 7583686673) (lf 774711504548495376) (lf 7583686673) (lf 7583686673)) (node (lf 62128917192721) (lf 8264952088618760306734) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 1130538762238869612) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697059469) (lf 810737553593761820) (lf 9003056044246666379320) (lf 114908697059469)) (node (lf 35737953558581) (lf 9298077826646756917264) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 8855355989767643299894) (lf 6510288983) (lf 6510288983)) (node (lf 7986913337) (lf 1062924286098440200) (lf 7986913337) (lf 7986913337))) (node (node (lf 118759605043336) (lf 1008900885470511148) (lf 8560262142076933308496) (lf 118759605043336)) (node (lf 17114341567) (lf 9298023790048298139676) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 1130504670667014152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 8707800028486463782924) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3490125) (lf 7674584207470803320854) (lf 1543577607)) (node (lf 7181033515) (lf 1080973874818842696) (lf 7181033515) (lf 7181033515)) (node (lf 1044953874766045320) (lf 7895990184446622285868) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 59930564993069) (lf 138001057873976) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 112711552868493) (lf 734172510832263184) (lf 972868784883269670) (lf 112711552868493)) (node (lf 12282388627) (lf 7379472327789397770256) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 8855337970971087274030) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347177) (lf 639585918440816648) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1243022085866012676) (lf 1008895937198424092) (lf 1107994367903711300) (lf 1243022085866012676)) (node (lf 1007677) (lf 864783497901375516) (lf 1007677) (lf 1007677)) (node (lf 778267) (lf 7896125303430559924288) (lf 778267) (lf 778267)) (node (lf 2089211) (lf 9002947931467330224136) (lf 2089211) (lf 2089211))) (node (node (lf 1556622) (lf 900827139535339566) (lf 8707908156658962727000) (lf 1556622)) (node (lf 140750441922744) (lf 9371909845535072895004) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 1130512367516958732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162383) (lf 9002677718788222386190) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 1153052356557783062) (lf 11208417415)) (node (lf 130303739125925) (lf 1008923977362178134) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301325) (lf 8855256905078282829868) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590573) (lf 138005084799044) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1215997189231337478) (lf 864770297587589136) (lf 8781623047872106397734) (lf 1215997189231337478)) (node (lf 101716973625493) (lf 9371729694952907980816) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832836757) (lf 7379562419573154644020) (lf 14832836757) (lf 14832836757)) (node (lf 7852679221) (lf 8781316786604770230280) (lf 7852679221) (lf 7852679221))) (node (node (lf 1237015) (lf 98967322124340) (lf 1108013059601662020) (lf 1237015)) (node (lf 1126004373065187498) (lf 9371720694350722990108) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8389369885) (lf 9298077857433082495048) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513899808129212) (lf 9076870015751124008968) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773348923200854310916) (lf 1008905283517022260) (lf 9076870070726705397868) (lf 10773348923200854310916)) (node (lf 1630279) (lf 864786797241565230) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1130533258372415502) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 7969741115451901263886) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 7305739393590442262542) (lf 90117)) (node (lf 99517145063557) (lf 1144021519816441908) (lf 1153055660998295662) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 1080959579355742254) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 1130494775867523092) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205138888510980100) (lf 3490145) (lf 1153012775078117412) (lf 9740205138888510980100)) (node (lf 1062952877763674252) (lf 1080987066810892384) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464460) (lf 7896071249239915102252) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368015970476) (lf 1130531063107223622) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9731956871) (lf 900799095143686160) (lf 1153051258119880742) (lf 9731956871)) (node (lf 9002857885867424759956) (lf 7896017190651223769104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134155184259220) (lf 7527172400960118521908) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980549861) (lf 8781325793804024987656) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237139) (lf 109962438402120) (lf 140753326932036) (lf 1237139)) (node (lf 4094074925) (lf 7527055294175667142684) (lf 4094074925) (lf 4094074925)) (node (lf 1810637) (lf 8855446071655795523656) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902398014) (lf 8707502790911056789516) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597575) (lf 3424567) (lf 1153030365788028942) (lf 1597575)) (node (lf 100617059377319) (lf 1144021519950659638) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964745) (lf 1008911880922333248) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 1130531059885998102) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490266249) (lf 3244399) (lf 8781541981979301953572) (lf 13490266249)) (node (lf 855780147877691534) (lf 6420169578360718196752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130855441318030) (lf 8855401020266358947884) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203907735727) (lf 1130537661385048152) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957263) (lf 1135014318145765392) (lf 1153030368606601272) (lf 5435957263)) (node (lf 135802102669463) (lf 8265006115321614434320) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 8265006136212335362102) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310323415) (lf 828737102790721544) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12416376969) (lf 819749701120606252) (lf 1153040265150922822) (lf 12416376969)) (node (lf 9298023808193998979228) (lf 7527091322972686172188) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345441489) (lf 9372081014206750490710) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304224555201) (lf 9076626823570268815372) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 891794094777991188) (lf 4630683653)) (node (lf 128105521160357) (lf 1135012667535679552) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906183) (lf 1135024765116842070) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992018976014504) (lf 1130504672680280102) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 86321394720907) (lf 3441021) (lf 9076861023945032040484) (lf 86321394720907)) (node (lf 1369129474180087824) (lf 900812294115098640) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 16174948557) (lf 8264961095818015064110) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695761) (lf 1130538762775740532) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114358941237388) (lf 864780749122306076) (lf 9003083065844430651448) (lf 114358941237388)) (node (lf 101717107974313) (lf 9371909838938003128336) (lf 101717107974313) (lf 101717107974313)) (node (lf 1777879) (lf 9371909859828724056118) (lf 1777879) (lf 1777879)) (node (lf 7852597305) (lf 7674737322161552801800) (lf 7852597305) (lf 7852597305))) (node (node (lf 103914386137229) (lf 1080971124496269356) (lf 8707908152260916215888) (lf 103914386137229)) (node (lf 17114325167) (lf 8855337961075482624028) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 1130531058946473992) (lf 1876131) (lf 1876131)) (node (lf 3383707) (lf 8560262104693537964044) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 972859988790247446) (lf 4764852231)) (node (lf 15772016811) (lf 963882476215304259) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 7084360466799689891884) (lf 1663115) (lf 1663115)) (node (lf 110016382146554406048989228) (lf 1130533261190987832) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6346382602072256233604) (lf 774708755769425936) (lf 7674737338654227218470) (lf 6346382602072256233604)) (node (lf 29140480991253) (lf 9297933711458680799248) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353681) (lf 8265105211006091182126) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587536) (lf 8781289765007005958152) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12147925139) (lf 1080971123422527516) (lf 1071971067906097220) (lf 12147925139)) (node (lf 94905178124558540946620442) (lf 1144006674798854172) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 8265105220901695832128) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347516) (lf 8781623031379431981064) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6510092305) (lf 1080959575597277230) (lf 9003074076237361938520) (lf 6510092305)) (node (lf 614467) (lf 9372026939125384740892) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1130534357749841932) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 6125057700878335901710) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286727) (lf 3326247) (lf 1153022669206519822) (lf 286727)) (node (lf 6641602578041397330052) (lf 900819991971561526) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430036103) (lf 864790095776448564) (lf 14430036103) (lf 14430036103)) (node (lf 7449927719) (lf 1130517865612050452) (lf 7449927719) (lf 7449927719))) (node (node (lf 1188989885118226436) (lf 3309923) (lf 1153022670682914852) (lf 1188989885118226436)) (node (lf 3154468903) (lf 1135030259721961539) (lf 3154468903) (lf 3154468903)) (node (lf 14027415695) (lf 9371810775139363586092) (lf 14027415695) (lf 14027415695)) (node (lf 69826572574767) (lf 1130538759688732742) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222795) (lf 918841536031588368) (lf 936849882932084792) (lf 11745222795)) (node (lf 1499191) (lf 9371756716550672252944) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 8855355988668131672116) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 7674584199774221926408) (lf 2023543) (lf 2023543))) (node (node (lf 1499287) (lf 117660831776854) (lf 7969930297422576746566) (lf 1499287)) (node (lf 8389107757) (lf 9371729701549977747484) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 9372026963314640552008) (lf 14832738461) (lf 14832738461)) (node (lf 1153061709118619886) (lf 9002749775282748817420) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1335443) (lf 3277113) (lf 9076770939857856561166) (lf 1335443)) (node (lf 6715398561535624495238) (lf 918839882200670272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 918844286421270600) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 140754333909014) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9597722763) (lf 3457393) (lf 7969930278730879074340) (lf 9597722763)) (node (lf 1071961176664227982) (lf 7379400270195359711248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388905489) (lf 9298167914032467279916) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718439) (lf 1130533264412213352) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 92369916755996) (lf 9002947957855609290808) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 7527172381168909221904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270019068102) (lf 7527172402059630149686) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1144050111280365750) (lf 8560117987306438590472) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14563844233) (lf 900814494413422636) (lf 9003074066341757288518) (lf 14563844233)) (node (lf 8523358271) (lf 9297978754052024352796) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652176) (lf 9372081028500401651824) (lf 140752589652176) (lf 140752589652176)) (node (lf 1157564759124213952) (lf 140746884153356) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 7674737328758622568468) (lf 11074084997)) (node (lf 1044936279962468516) (lf 1144021520621748288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311039013001) (lf 1144037461929738336) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 1130522264866586662) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093899) (lf 3359103) (lf 1153056755543883812) (lf 112710479093899)) (node (lf 1369155863667130384) (lf 1080956279210246160) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 14027399313) (lf 7527136368864564609070) (lf 14027399313) (lf 14027399313)) (node (lf 13577312605488510992464) (lf 7674476113383164837896) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 900827138327379996) (lf 1153056756886061112) (lf 1543675923)) (node (lf 12416639145) (lf 9298239956233342550032) (lf 12416639145) (lf 12416639145)) (node (lf 15101272265) (lf 9372026953419035902006) (lf 15101272265) (lf 15101272265)) (node (lf 1693418338862825528) (lf 8781541966586139164680) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 120958896808084) (lf 1144021519279570988) (lf 9076861048134287851600) (lf 120958896808084)) (node (lf 532541) (lf 8265060165114212745244) (lf 532541) (lf 532541)) (node (lf 1892515) (lf 1130538755527983112) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 9076842996352382992396) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9002902903167637831702) (lf 9597689991)) (node (lf 3020251149) (lf 1080976073842098252) (lf 3020251149) (lf 3020251149)) (node (lf 59928820162573) (lf 8264952087519248678956) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 140754334187576) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046286980775231620) (lf 878297594512916496) (lf 8781541983078813581350) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 7084333429808762830864) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990867) (lf 8855446057362144362542) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 6051198663690790535176) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 1144003926019784732) (lf 1044953867785797700) (lf 12147925125)) (node (lf 2056381) (lf 7084324429206577840156) (lf 2056381) (lf 2056381)) (node (lf 137453719142602) (lf 8855446067257749012544) (lf 137453719142602) (lf 137453719142602)) (node (lf 141304224719085) (lf 8707908112678497615880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 319523) (lf 1144009973803499566) (lf 9076897081329353392216) (lf 319523)) (node (lf 1728707) (lf 864785697729937452) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1130494775464869902) (lf 7852564549) (lf 7852564549)) (node (lf 3277079) (lf 7674584203072756809742) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 1062927584633323534) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1008906383028650038) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 900819992307105846) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1130534358286712852) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004103) (lf 3228009) (lf 1062939679261229092) (lf 13490004103)) (node (lf 7449468967) (lf 1135039058432458864) (lf 7449468967) (lf 7449468967)) (node (lf 16040681671) (lf 9298059827641410191404) (lf 16040681671) (lf 16040681671)) (node (lf 13503584177088541540398) (lf 1130533262801600592) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1171591) (lf 1008895936393117712) (lf 1098979471933341752) (lf 1171591)) (node (lf 65424633159703) (lf 7896026197850478526480) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 8855446060660679245876) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 1153011673687425032) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 131952670957680) (lf 9002947965552190685254) (lf 14429642899)) (node (lf 12953559197) (lf 7527082315773431414812) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 9298167931624653324364) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002353) (lf 1153012773467504652) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1153051256509267982) (lf 872488965)) (node (lf 8486322024707295297670) (lf 963877535526600768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 1135017068535447624) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789388457) (lf 1130512369127571492) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 909820592747806859) (lf 3408249) (lf 9002947946860493013028) (lf 909820592747806859)) (node (lf 7583686701) (lf 8855139796094808195088) (lf 7583686701) (lf 7583686701)) (node (lf 62128917192777) (lf 9372080991117006307372) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017710) (lf 140754334580840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5435957257) (lf 783715955829489692) (lf 9002983986652628320312) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 9371846788543219826704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 9298059833138968330294) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372058511608756486326) (lf 936823494653018120) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118757323341960) (lf 918841537910636588) (lf 9076897071433748742214) (lf 118757323341960)) (node (lf 12953575607) (lf 7896071240443822080028) (lf 12953575607) (lf 12953575607)) (node (lf 827459) (lf 1130485978969063432) (lf 827459) (lf 827459)) (node (lf 3162371) (lf 8707754992490189996044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 738671712145571973) (lf 3375437) (lf 8707800032884510294036) (lf 738671712145571973)) (node (lf 1044936279962452104) (lf 963880284506996808) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 972891882211819656) (lf 6715398563727063498796) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1941613) (lf 1130537658029604902) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787525) (lf 3506559) (lf 1153022670817132582) (lf 112709673787525)) (node (lf 12282405043) (lf 6641602564839673528336) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 9298023799943902789678) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363561) (lf 6051171642093026263048) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 945853788350218387) (lf 963859940924637212) (lf 1062958370958917700) (lf 945853788350218387)) (node (lf 12953526441) (lf 783718704608559132) (lf 12953526441) (lf 12953526441)) (node (lf 778333) (lf 8265042170506912530496) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 7969930263337716285448) (lf 1024123) (lf 1024123))) (node (node (lf 12751913102) (lf 864786790463569966) (lf 9076897076931306881104) (lf 12751913102)) (node (lf 1153027620231151800) (lf 8265105201110486532124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 1130494775330652172) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 9076861010750892507148) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 9002983967960930648086) (lf 10134610055)) (node (lf 7315234829) (lf 1144026463994478659) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947084) (lf 7527091331768779194412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 138004279394372) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1215980696489771014) (lf 819744752043212816) (lf 9002947947960004640806) (lf 1215980696489771014)) (node (lf 93091568025198314593337364) (lf 8264925050528321617936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564352149) (lf 7527091336166825705524) (lf 14564352149) (lf 14564352149)) (node (lf 16577880275) (lf 7305577260705321746440) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 107213927809068) (lf 1108004263508508740) (lf 10537312389)) (node (lf 1466539) (lf 8264916049926136627228) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 9372026958916594040896) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527037) (lf 9076861008551869251592) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1466531) (lf 864790088998453300) (lf 1153051262549065832) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 1080958479844114476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1130517865209397262) (lf 16443580645) (lf 16443580645)) (node (lf 3244321) (lf 6789149494732342476814) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 7969885230639977381902) (lf 1335429)) (node (lf 10847144912193109418018) (lf 1080971125167358006) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933703852103) (lf 1144014372185554998) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 1130504671606538262) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490004101) (lf 3244397) (lf 7674737337554715590692) (lf 13490004101)) (node (lf 96218744414351) (lf 1144052852273938499) (lf 96218744414351) (lf 96218744414351)) (node (lf 130855844004038) (lf 8855355984270085161004) (lf 130855844004038) (lf 130855844004038)) (node (lf 132507192090799) (lf 140754334384208) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140973577) (lf 1080943082922860560) (lf 7969885253729721565240) (lf 1140973577)) (node (lf 93696104703966975552176150) (lf 9371765723749927010320) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 9372026952319524274228) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975031351) (lf 7969741112153366380552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145159) (lf 139649252352126) (lf 8707836089169320017990) (lf 118209782145159)) (node (lf 16980091061) (lf 9297969746852769595420) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 9298167937122211463254) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904001) (lf 7969822179145682452492) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 828743699860488212) (lf 1409392645)) (node (lf 101716168335497) (lf 1080969474624847936) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877828) (lf 1135019267558703180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461608) (lf 1130533259848810532) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 42334217707533) (lf 3219847) (lf 8781623046772594769956) (lf 42334217707533)) (node (lf 4362444817) (lf 783718703803252752) (lf 4362444817) (lf 4362444817)) (node (lf 12396716465226405969936) (lf 7084369475098456277038) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584211053) (lf 140754334613612) (lf 7584211053) (lf 7584211053))) (node (node (lf 114908697059465) (lf 810733699330375708) (lf 9076843020541638803512) (lf 114908697059465)) (node (lf 3825655861) (lf 9371864802941729341456) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 9298077847537477845046) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 1071931485487398920) (lf 7986815065) (lf 7986815065))) (node (node (lf 237595) (lf 1008900880973979692) (lf 8707836094666878156880) (lf 237595)) (node (lf 12819292335) (lf 9371810766343270563868) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 137997836648456) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 8781587004781436207116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3178833) (lf 7305658333195195957270) (lf 2617319431)) (node (lf 11745468587) (lf 1135017070347386952) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 8264925065921484406828) (lf 1679563) (lf 1679563)) (node (lf 68727060930637) (lf 1130512370469748792) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95118293049477) (lf 702640711203520528) (lf 1062940778772856870) (lf 95118293049477)) (node (lf 16308953267) (lf 7527046280379342618640) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579089) (lf 9298059828740921819182) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 7305550239107557474312) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10537312403) (lf 1008892084880957468) (lf 140750776483908) (lf 10537312403)) (node (lf 516147) (lf 900812294920405020) (lf 516147) (lf 516147)) (node (lf 1007699) (lf 8265060184905422045248) (lf 1007699) (lf 1007699)) (node (lf 2056435) (lf 9076734907762302648328) (lf 2056435) (lf 2056435))) (node (node (lf 12751913102) (lf 1008901984982138926) (lf 8781695132953935151192) (lf 12751913102)) (node (lf 140750441906360) (lf 8855446047466539712540) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 1130517865075179532) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 6124994650483552600078) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 9076897045045469675542) (lf 13355901063)) (node (lf 130303739076749) (lf 1080981565829988419) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 9297978762848117375020) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 138005219033156) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731956875) (lf 864780748316999696) (lf 9076770953051996094502) (lf 9731956875)) (node (lf 134702591025317) (lf 6715425569931664982032) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449493) (lf 7896071253637961613364) (lf 16443449493) (lf 16443449493)) (node (lf 8389566517) (lf 6124994647185017716744) (lf 8389566517) (lf 8389566517))) (node (node (lf 1252030384766599174) (lf 100066833752118) (lf 140753058463812) (lf 1252030384766599174)) (node (lf 1548349) (lf 6641611578635998052380) (lf 1548349) (lf 1548349)) (node (lf 1843421) (lf 9371864833728054919240) (lf 1843421) (lf 1843421)) (node (lf 9335178535360133824700) (lf 1153052355618258952) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773348927598900822020) (lf 1008913530995081268) (lf 1153052362329145452) (lf 10773348927598900822020)) (node (lf 56630687899719) (lf 900815594260594734) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443547813) (lf 1130534357884059662) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 8707610878401625505806) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 7969822180245194080270) (lf 155653)) (node (lf 125906229469349) (lf 864791194952532022) (lf 1153056760509939822) (lf 125906229469349)) (node (lf 14430052551) (lf 1135002774884286510) (lf 14430052551) (lf 14430052551)) (node (lf 7047274535) (lf 1130504671472320532) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205138888510980100) (lf 3514795) (lf 7674674287159932289060) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 1080987063388209219) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472298815628) (lf 8265006130714777223212) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 9298226494919463764140) (lf 1130533262130511942) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745239183) (lf 900827137522073616) (lf 1153052357631524902) (lf 11745239183)) (node (lf 9002839869819446395028) (lf 8264952072126085890064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134155184308372) (lf 8265042163909842763828) (lf 134155184308372) (lf 134155184308372)) (node (lf 16980549813) (lf 6125057697579801018376) (lf 16980549813) (lf 16980549813))) (node (node (lf 12282159251) (lf 109964250382408) (lf 140753461166148) (lf 12282159251)) (node (lf 4094074909) (lf 7895990175650529263644) (lf 4094074909) (lf 4094074909)) (node (lf 2072797) (lf 9298167929425630068808) (lf 2072797) (lf 2072797)) (node (lf 14093884496544365527102) (lf 9002677717688710758412) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204363) (lf 3506487) (lf 7969930266636251168782) (lf 1204363)) (node (lf 96218610196615) (lf 900825483422752832) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 1080969474960392256) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1130534358420930582) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454313395251101828) (lf 3285391) (lf 9002902910864219226148) (lf 7379454313395251101828)) (node (lf 1071961176664260774) (lf 6641530507245635469328) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 9298122878036193493036) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 1130538760896692312) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957193) (lf 1144003925214478352) (lf 7969930289725995352120) (lf 1140957193)) (node (lf 135801968418983) (lf 8855301925681393827856) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 8855301946572114755638) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323383) (lf 7305739390291907379208) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14563860617) (lf 864785697394393132) (lf 8707908146763358076998) (lf 14563860617)) (node (lf 1564735) (lf 7896026204447548293148) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691536) (lf 9298240000213807661152) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 141303419248833) (lf 891789696731480076) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 936830091722784788) (lf 4630814725)) (node (lf 128104447385737) (lf 1135014321366990912) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125705) (lf 1144031964371599446) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 137999849914406) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743115) (lf 3473789) (lf 1153051257985663012) (lf 95117487743115)) (node (lf 1369155863667130412) (lf 918826692624613392) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 14027432081) (lf 8855256906177794457646) (lf 14027432081) (lf 14027432081)) (node (lf 7584194665) (lf 140754334679156) (lf 7584194665) (lf 7584194665))) (node (node (lf 114358941237384) (lf 864776894858919964) (lf 1153052358839484472) (lf 114358941237384)) (node (lf 12416639157) (lf 8855446040869469945872) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509769) (lf 8855446061760190873654) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852466233) (lf 7969885227341442498568) (lf 7852466233) (lf 7852466233))) (node (node (lf 121506572181645) (lf 1135001675037114412) (lf 9076843033735778336848) (lf 121506572181645)) (node (lf 2089151) (lf 9298059818845317169180) (lf 2089151) (lf 2089151)) (node (lf 1925351) (lf 1130533257969762312) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 8707836057283482812428) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 1107967979624628246) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 1008918473160097859) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 7379508371979579588652) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 1130534360702631992) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7526974222789667537028) (lf 774698305241579536) (lf 7969885243834116915238) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 9371720687753653223440) (lf 64324987412501) (lf 64324987412501)) (node (lf 8855446076609772716176) (lf 8855401021365870575662) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1153054011731837136) (lf 9002650693891923230728) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537312389) (lf 1134996726765027356) (lf 1098992666072973380) (lf 10537312389)) (node (lf 1564861) (lf 6420241642551826022428) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 8855401031261475225664) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675216444) (lf 9002983960264349253640) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 158333969596432) (lf 1080971124630487086) (lf 9076861052532334362712) (lf 158333969596432)) (node (lf 680003) (lf 9372080982320913285148) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1130537656284774412) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 6789140487533087719438) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 891790796243107854) (lf 155659)) (node (lf 8412526040113757855906) (lf 900827140072210486) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503777927) (lf 900818892795478068) (lf 15503777927) (lf 15503777927)) (node (lf 7986798663) (lf 1130522263658627092) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731907719) (lf 3342691) (lf 891802890871013412) (lf 9731907719)) (node (lf 7449468971) (lf 1135030264486920288) (lf 7449468971) (lf 7449468971)) (node (lf 16040730823) (lf 7527172396562072010796) (lf 16040730823) (lf 16040730823)) (node (lf 13503584177088541573222) (lf 140754334302278) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1171595) (lf 963859940119330832) (lf 972878680487919672) (lf 1171595)) (node (lf 31339772698647) (lf 7084369458605781860368) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 9298077846437966217268) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800691) (lf 7969732104954111623176) (lf 8523800691) (lf 8523800691))) (node (node (lf 1761431) (lf 123156577935456) (lf 8560226107782356140102) (lf 1761431)) (node (lf 8389107741) (lf 6715425576528734748700) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 8855401037858544992332) (lf 16980353181) (lf 16980353181)) (node (lf 1153061709118619838) (lf 1153011673955860492) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1153040261392826382) (lf 1597587)) (node (lf 8486322024707362447522) (lf 918841539252813888) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745221) (lf 963880282695057480) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 1130494776941264932) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 3482023) (lf 8560226089090658467876) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 7526974222785304559632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 9371954890327439704108) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 1130534363923857512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957261) (lf 107213659275292) (lf 9076734934150581715000) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 8265042144118633463824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972895731106496662) (lf 7896107283534492270646) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1144050111280234678) (lf 9076626821371245559816) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14564139157) (lf 900814488306475052) (lf 9076861042636729712710) (lf 14564139157)) (node (lf 4228309039) (lf 9371765730346996776988) (lf 4228309039) (lf 4228309039)) (node (lf 140752589619408) (lf 1130480481410842632) (lf 140752589619408) (lf 140752589619408)) (node (lf 9482770506746634698944) (lf 7674737324360576057356) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 7969885233938512265236) (lf 10000375941)) (node (lf 1044928033423917192) (lf 918844280247222339) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 1144046258022760560) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 1130531060959739942) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 3383707) (lf 7969822193439333613606) (lf 112711552835723)) (node (lf 1369155863667114000) (lf 1134999474738790416) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 16175079633) (lf 7896071250339426730030) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 9076428662987640897544) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 918823944650850332) (lf 936857579513495620) (lf 10134659219)) (node (lf 106115288703145) (lf 9372026932528314974224) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843417) (lf 9372080996614564446262) (lf 1843417) (lf 1843417)) (node (lf 1693418338862694456) (lf 9002902895471056437256) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 120958896808076) (lf 810743601377476654) (lf 1153051260938453072) (lf 120958896808076)) (node (lf 532537) (lf 8855355975473992138780) (lf 532537) (lf 532537)) (node (lf 1990891) (lf 140754333794312) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 1153049057351761932) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 8707800033984021921814) (lf 10134560903)) (node (lf 7315234859) (lf 1135019267223158860) (lf 7315234859) (lf 7315234859)) (node (lf 59928551661581) (lf 8855247897879028072492) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 138001997414468) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7527046286980976582788) (lf 810737552788455440) (lf 1153030367398641702) (lf 7527046286980976582788)) (node (lf 64324987297813) (lf 7379481334988652527632) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 9298167915131978907694) (lf 1728659) (lf 1728659)) (node (lf 7986913395) (lf 6124985639985762959368) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220741) (lf 1144000075715338268) (lf 1062968266563715140) (lf 1220741)) (node (lf 1564851) (lf 7379472334386467536924) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 9298167925027583557696) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 9076842994153359736840) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1351843) (lf 1144021519413788718) (lf 1153055659521900632) (lf 1351843)) (node (lf 42336097181701) (lf 900814494748966956) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564517) (lf 1130504671069667342) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 7969732108252646506510) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1071934784022282254) (lf 1106053)) (node (lf 1368103) (lf 1008906378532118582) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 963870387090407478) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 1130538756333289492) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731907717) (lf 3309929) (lf 1071946878650187812) (lf 9731907717)) (node (lf 7449468943) (lf 1135039055815114819) (lf 7449468943) (lf 7449468943)) (node (lf 13624729743) (lf 9371846803936382615596) (lf 13624729743) (lf 13624729743)) (node (lf 13503584176538450182190) (lf 1130534362313244752) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1433743) (lf 1008885487811190800) (lf 1107986671322300472) (lf 1433743)) (node (lf 93694038668630720082395158) (lf 8264961079325340647440) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 9298167918430513791028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975260759) (lf 747672309497905160) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12282159239) (lf 131954482937968) (lf 9076734941847163109446) (lf 12282159239)) (node (lf 16980123837) (lf 7896017197248293535772) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 9372026965513663807564) (lf 1843297) (lf 1843297)) (node (lf 141304359002337) (lf 828739301813977100) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1153052356020912142) (lf 1409359877)) (node (lf 101716168335525) (lf 1008911880586788928) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852041) (lf 1144024267790205000) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474212521) (lf 1130517866685792292) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1155085) (lf 3424633) (lf 9076734923155465437220) (lf 1155085)) (node (lf 4362461201) (lf 9297861653864642740240) (lf 4362461201) (lf 4362461201)) (node (lf 53331750363153) (lf 7084360467899201519662) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 1130534364192292972) (lf 1974385) (lf 1974385))) (node (node (lf 663569) (lf 783712101566103580) (lf 9076770962947600744504) (lf 663569)) (node (lf 9076653868811560468630) (lf 8265060158517142978576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 9371846809433940754486) (lf 1777753) (lf 1777753)) (node (lf 7986913385) (lf 972852292208853000) (lf 7986913385) (lf 7986913385))) (node (node (lf 118759605059732) (lf 963864889196724268) (lf 1153055658313941062) (lf 118759605059732)) (node (lf 12953575599) (lf 8265006121918684200988) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 1130493675550572552) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 1153030365653811212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3391821) (lf 9076861015148939018260) (lf 1105927)) (node (lf 1400875) (lf 1008916274136809539) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747592) (lf 7084333445201925619756) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930667) (lf 1130538757541249062) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95118293082253) (lf 3539327) (lf 891803990382641190) (lf 95118293082253)) (node (lf 12148170899) (lf 6715389541134645952528) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 9371810776238875213870) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 6124958618387998687240) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 963856087936163868) (lf 1071965570347876420) (lf 1220629)) (node (lf 864792845495992488) (lf 810740302372831260) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761883) (lf 8855337980866691924032) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 8560226073697495678984) (lf 1040507) (lf 1040507))) (node (node (lf 1228942) (lf 878307492130979886) (lf 1153055658985029712) (lf 1228942)) (node (lf 1153027620231151800) (lf 8855401011470265925660) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 1130504670935449612) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 1153052355886694412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 9076843001849941131286) (lf 11208351879)) (node (lf 59926403915789) (lf 1144026468625399884) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 7896026213243641315372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 138004547862596) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961448974183116652550) (lf 819734301515366416) (lf 9076734924254977064998) (lf 9961448974183116652550)) (node (lf 93091568007182266614972436) (lf 8855220860888101011472) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443400341) (lf 8264961099116549947444) (lf 16443400341) (lf 16443400341)) (node (lf 16577880243) (lf 7674512142180183867400) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147990677) (lf 95668787241006) (lf 140751984590916) (lf 12147990677)) (node (lf 2056371) (lf 8855211860285916020764) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 9372081002112122585152) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 1153051256106614792) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 878307492533633076) (lf 9076897090125446414440) (lf 1351717)) (node (lf 11953940559313576148996) (lf 810743601713020974) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 1130522263255973902) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 747675608032788494) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 8560181040999756775438) (lf 1597573)) (node (lf 10847144907794593103878) (lf 1135007169977540662) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 900825489865244736) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 137998776172566) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342585993) (lf 3309933) (lf 7969885242734605287460) (lf 11342585993)) (node (lf 131403384971407) (lf 1144052856904466556) (lf 131403384971407) (lf 131403384971407)) (node (lf 114362766901390) (lf 9298077842039919706156) (lf 114362766901390) (lf 114362766901390)) (node (lf 16175194343) (lf 1130531064315183192) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973577) (lf 1080971122617221136) (lf 8560181064089500958776) (lf 1140973577)) (node (lf 93696104730989123407757334) (lf 7379562399781945344016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 7379562420672666271798) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310421719) (lf 8781397851398063046664) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10134659209) (lf 139651064332414) (lf 8781623065464292442182) (lf 10134659209)) (node (lf 12684992669) (lf 9371756723147742019612) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961617) (lf 9371954913417183887446) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304358772929) (lf 8560117989505461846028) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 7305739396888977145876) (lf 2483134469)) (node (lf 128105521160359) (lf 1080969471201927232) (lf 128105521160359) (lf 128105521160359)) (node (lf 119311039013063) (lf 1144026466813460556) (lf 119311039013063) (lf 119311039013063)) (node (lf 8855486620552901755048) (lf 1130534359360454692) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 42334217805837) (lf 3375485) (lf 9002983975657512042532) (lf 42334217805837)) (node (lf 7583834157) (lf 810740301567524880) (lf 7583834157) (lf 7583834157)) (node (lf 12396716473473078722576) (lf 7379517380278345973806) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856913489) (lf 1130537662861443182) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114908697043081) (lf 878300893853155356) (lf 9003074058645175894072) (lf 114908697043081)) (node (lf 4362543159) (lf 8265105194513416765456) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 8265105215404137693238) (lf 6510288969) (lf 6510288969)) (node (lf 7986815033) (lf 1098953083654275080) (lf 7986815033) (lf 7986815033))) (node (node (lf 1286173) (lf 1008913530458210348) (lf 8781623070961850581072) (lf 1286173)) (node (lf 1564855) (lf 7527172387765978988572) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1130512367248523272) (lf 1925349) (lf 1925349)) (node (lf 3449251) (lf 9002947933666353479692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3211601) (lf 7969741119849947774998) (lf 4764803079)) (node (lf 11611234443) (lf 1144024267454660680) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 8855220876281263800364) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 1130517868027969592) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093893) (lf 878287698908119056) (lf 1071947978161815590) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 7895981161854204739600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353737) (lf 8265060175009817395246) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 7674485120582419595272) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12147925139) (lf 1008913529384468508) (lf 972891874627551300) (lf 12147925139)) (node (lf 516123) (lf 963862689703706652) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 8855355995265201438784) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 1153035862943596552) (lf 2056427) (lf 2056427))) (node (node (lf 4362313745) (lf 1008901980485607470) (lf 9003056061838852423768) (lf 4362313745)) (node (lf 1597507) (lf 9298167905236374257692) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 1130522263121756172) (lf 7315726437) (lf 7315726437)) (node (lf 3244303) (lf 675618013994729486) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 747687702660694052) (lf 13356032135)) (node (lf 846771849111306380) (lf 1135024762163740739) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472298815690) (lf 9371765739143089799212) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9298240007368016167116) (lf 17181925444) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96216999387275) (lf 864770297789153296) (lf 1153040263003439142) (lf 96216999387275)) (node (lf 134702322458773) (lf 7084360451406527102992) (lf 134702322458773) (lf 134702322458773)) (node (lf 134155184308434) (lf 8265006135112823734324) (lf 134155184308434) (lf 134155184308434)) (node (lf 7852564533) (lf 7305586267904576503816) (lf 7852564533) (lf 7852564533))) (node (node (lf 1252047976952643590) (lf 105564391891008) (lf 1071986461069115460) (lf 1252047976952643590)) (node (lf 4362575925) (lf 6715398554930970476572) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 8265105225299742343240) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 1153055654153191432) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 1080962877555081268) (lf 9076897092324469669996) (lf 99517413531813)) (node (lf 12027664485213765386246) (lf 918829992770109486) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 1130537656418992142) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 9076545759876487626766) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3260711) (lf 8781478919489890746382) (lf 90119)) (node (lf 99517413499013) (lf 864791188510081078) (lf 1153056760912593012) (lf 99517413499013)) (node (lf 15503794375) (lf 1144009974139043886) (lf 15503794375) (lf 15503794375)) (node (lf 7986864231) (lf 137998641954836) (lf 7986864231) (lf 7986864231))) (node (node (lf 1188989884648439812) (lf 3162467) (lf 8707691955289546227748) (lf 1188989884648439812)) (node (lf 1062952877763625100) (lf 1080987068958376032) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027415751) (lf 8855301941074556616748) (lf 14027415751) (lf 14027415751)) (node (lf 9298240007367613317292) (lf 1130534361642156102) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1187983) (lf 918823943845543952) (lf 1153055656166457382) (lf 1187983)) (node (lf 9002857884217955877012) (lf 8855247882485865283600) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 8855337974269622157364) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 738665110243147784) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642899) (lf 112161460944931) (lf 140753863868484) (lf 14429642899)) (node (lf 8389107765) (lf 8264925057125391384604) (lf 8389107765) (lf 8389107765)) (node (lf 1810589) (lf 9371954905720602493000) (lf 1810589) (lf 1810589)) (node (lf 115457101795695841518534718) (lf 7674584201973245181964) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335435) (lf 3522871) (lf 8560262105793049591822) (lf 1335435)) (node (lf 127005338443943) (lf 900827140743299136) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852101) (lf 1135012670488936512) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 1130538756467507222) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3309935) (lf 9076689887159191650340) (lf 1138699)) (node (lf 1071952929991475342) (lf 6715317483540607893520) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395977) (lf 9371909854331165917228) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 140751984877656) (lf 17114718443) (lf 17114718443))) (node (node (lf 1140957193) (lf 1143993478645571600) (lf 8707800052675719594040) (lf 1140957193)) (node (lf 135802505322663) (lf 9298023783451228373008) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 9298023804341949300790) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 7674674271766769500168) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14564139159) (lf 864785690951942188) (lf 9076843028238220197958) (lf 14564139159)) (node (lf 4362592311) (lf 8264961085922410414108) (lf 4362592311) (lf 4362592311)) (node (lf 123709823844560) (lf 9372026976508780085344) (lf 123709823844560) (lf 123709823844560)) (node (lf 1157564759124345056) (lf 972854491232108556) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 972858889278619668) (lf 9463472261)) (node (lf 128105521160329) (lf 1144019869408149568) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 1080987067146436704) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 1130512369261789222) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 3506557) (lf 1153052357497307172) (lf 112709673787531)) (node (lf 1369155862459154448) (lf 963862688898400272) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 15101206729) (lf 9371765740242601426990) (lf 15101206729) (lf 15101206729)) (node (lf 7584194641) (lf 140754334695542) (lf 7584194641) (lf 7584194641))) (node (node (lf 114358941221000) (lf 878307490923020316) (lf 9076897063737167347768) (lf 114358941221000)) (node (lf 106115288719529) (lf 9298167898639304491024) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272279) (lf 9298167919530025418806) (lf 15101272279) (lf 15101272279)) (node (lf 7047159865) (lf 8560181037701221892104) (lf 7047159865) (lf 7047159865))) (node (node (lf 103364630315148) (lf 1135014320024813612) (lf 1153049061915164752) (lf 103364630315148)) (node (lf 1581121) (lf 9371846795140289593372) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1130534357481406472) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 9076770938758344933388) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 7969885235038023893014) (lf 4764917767)) (node (lf 1417261) (lf 1008918479804039244) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 7527082324569524437036) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 1130537659237564472) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7527046280383705464964) (lf 878296495001272336) (lf 8560181054193896308774) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 6641611572038928285712) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 9298122879135705120814) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804368) (lf 9076437670186895654920) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12147990677) (lf 1134992876326379548) (lf 1107999865461932100) (lf 12147990677)) (node (lf 1548467) (lf 6641602571436743295004) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 9298122889031309770816) (lf 2056403) (lf 2056403)) (node (lf 14020088513050138345532) (lf 9076770936559321677832) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 158336117374992) (lf 1135002774548742190) (lf 1153051261475323992) (lf 158336117374992)) (node (lf 1630403) (lf 783720904437121068) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1107962482066153484) (lf 7315693637) (lf 7315693637)) (node (lf 3162391) (lf 738668408778031118) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 936826793187901454) (lf 286739)) (node (lf 8412490009117514285188) (lf 918834384642531382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 1008905283852566580) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 1130531059751780372) (lf 7986798631) (lf 7986798631))) (node (node (lf 92918464454791) (lf 3178857) (lf 936838887815807012) (lf 92918464454791)) (node (lf 4228243495) (lf 1144037459110920259) (lf 4228243495) (lf 4228243495)) (node (lf 14027382927) (lf 8265042159511796252716) (lf 14027382927) (lf 14027382927)) (node (lf 110621361578709332567834670) (lf 1130522267685158992) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11745222795) (lf 963849490866397200) (lf 1044936275599589432) (lf 11745222795)) (node (lf 65424767508519) (lf 7379517363785671557136) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 8265105214304626065460) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800663) (lf 8781388844198808289288) (lf 8523800663) (lf 8523800663))) (node (node (lf 14429905047) (lf 123156577386563) (lf 8707800060372300988486) (lf 14429905047)) (node (lf 12953559221) (lf 7084360458003596869660) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 9371909871923351961676) (lf 6510338135) (lf 6510338135)) (node (lf 1153061709118554302) (lf 7674593209172499939340) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 8781713106670514438158) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 963875884313002048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 1008916278968844360) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404841) (lf 1130504672546062372) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624254603) (lf 3252619) (lf 8707800041680603316260) (lf 13624254603)) (node (lf 4362461229) (lf 7895909104260166680592) (lf 4362461229) (lf 4362461229)) (node (lf 53331750395921) (lf 9298239971626505338924) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911023) (lf 1130537662458789992) (lf 16040911023) (lf 16040911023))) (node (node (lf 139273) (lf 774708756574732316) (lf 8560262128882793775160) (lf 139273)) (node (lf 9076653869361651925142) (lf 8855337954478412857360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270019068054) (lf 8265042165009354391606) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1112522164304265398) (lf 1153022668803866632) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14564139145) (lf 918828892922937388) (lf 1153051260267364422) (lf 14564139145)) (node (lf 8523341879) (lf 7379562406379015110684) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 1130481580922486792) (lf 843877) (lf 843877)) (node (lf 1157564758318907584) (lf 7969885229540465754124) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11074117765) (lf 3408201) (lf 8560181044298291658772) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 918844288233209928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 1144052855092527228) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 1130533259983028262) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720901) (lf 3408255) (lf 9002839861568947552294) (lf 86321394720901)) (node (lf 1466419) (lf 1144006673993547792) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 8265006131814288850990) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363565) (lf 5460875831733246869512) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161191059) (lf 918820090991370268) (lf 972886377069330500) (lf 14161191059)) (node (lf 12953526453) (lf 9372080975723843518480) (lf 12953526453) (lf 12953526453)) (node (lf 1777865) (lf 7527172407557188288576) (lf 1777865) (lf 1777865)) (node (lf 1693418338057388088) (lf 9076689871766028861448) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 990895282651824268) (lf 878301994572759086) (lf 9003083079038570184784) (lf 990895282651824268)) (node (lf 141300197728441) (lf 9298077833243826683932) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 1130484879725854732) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 8781713105571002810380) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 9002947939163911618582) (lf 11208302727)) (node (lf 3020201997) (lf 1135019264605519939) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947140) (lf 9297969755648862617644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 138002668585028) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 810727102260609040) (lf 7969930279830390702118) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 7527055287578597376016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 9371954891426951331886) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 6789068426640514777096) (lf 16577896691) (lf 16577896691))) (node (node (lf 1482901) (lf 1144021518205829148) (lf 1071975465952673860) (lf 1482901)) (node (lf 1564843) (lf 7527046286976412385308) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 9371954901322555981888) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653501) (lf 8781713103371979554824) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1368227) (lf 878301994975412276) (lf 1153056759033544792) (lf 1368227)) (node (lf 11953940561512800755778) (lf 963864889532268588) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6778560549) (lf 137998239301646) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 9002749776382260445198) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 1098956382189158414) (lf 1138821)) (node (lf 56628540203047) (lf 1008913531129298998) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 1008906383364194358) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 140754333892628) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454789) (lf 3342697) (lf 1098968476817063972) (lf 92918464454789)) (node (lf 61026049810471) (lf 1135039060579942512) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040681615) (lf 7896125292435443646508) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735787) (lf 1130537660848177232) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 140749836943416) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 8855256889685120040976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 9371954894725486215220) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975260727) (lf 7305658325498614562824) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14429642887) (lf 138549740724348) (lf 1153035867104346182) (lf 14429642887)) (node (lf 12685058221) (lf 8264952078723155656732) (lf 12685058221) (lf 12685058221)) (node (lf 6510338129) (lf 9372081008709192351820) (lf 6510338129) (lf 6510338129)) (node (lf 141304359002305) (lf 7305739392490930634764) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 1153056754067488782) (lf 2483101701)) (node (lf 92919941079177) (lf 1008911876090257472) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 963882481718313036) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 1130522264732368932) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 24740957921293) (lf 3449251) (lf 1153035864822644772) (lf 24740957921293)) (node (lf 7583834159) (lf 9371648630159615164432) (lf 7583834159) (lf 7583834159)) (node (lf 62127843385361) (lf 7527082325669036064814) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 1130537662727225452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724190736521) (lf 878297595318222876) (lf 1153040264211398712) (lf 79724190736521)) (node (lf 1515577) (lf 8855355968876922372112) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 7896125297933001785398) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913369) (lf 1044909887320522760) (lf 7986913369) (lf 7986913369))) (node (node (lf 118759605059720) (lf 963864884029186092) (lf 1153056757825585222) (lf 118759605059720)) (node (lf 1581247) (lf 8855301932278463594524) (lf 1581247) (lf 1581247)) (node (lf 843843) (lf 1130494775062216712) (lf 843843) (lf 843843)) (node (lf 3260675) (lf 7969930265536739541004) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 1153056754470141972) (lf 1006706695)) (node (lf 3154485291) (lf 1008916280780783688) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296258696) (lf 7527055302971760164908) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792478797) (lf 140754334040102) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112710479126669) (lf 107212852977692) (lf 936839987327434790) (lf 112710479126669)) (node (lf 16308936883) (lf 7084324422609508073488) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 8265042160611307880494) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363537) (lf 6789041405042750504968) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1243008891726479364) (lf 963877533110681628) (lf 1098987168514752580) (lf 1243008891726479364)) (node (lf 499739) (lf 819747501627588636) (lf 499739) (lf 499739)) (node (lf 778315) (lf 9371846814931498893376) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 8707800026287440527368) (lf 2072827) (lf 2072827))) (node (node (lf 1556630) (lf 900815593925050414) (lf 1153056758496673872) (lf 1556630)) (node (lf 140750441922748) (lf 9298122869240100470812) (lf 140750441922748) (lf 140750441922748)) (node (lf 1597603) (lf 137998105083916) (lf 1597603) (lf 1597603)) (node (lf 3293453) (lf 1153056753933271052) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 9076861016248450646038) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 1008923970718318659) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960662733) (lf 8264961094718503436332) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590605) (lf 138004682096708) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1215997189231337482) (lf 878301992559493136) (lf 8560262118987189125158) (lf 1215997189231337482)) (node (lf 134702322573477) (lf 9297942718657935556624) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443482329) (lf 8855256909476329340980) (lf 16443482329) (lf 16443482329)) (node (lf 2007157) (lf 8707529810309797806088) (lf 2007157) (lf 2007157))) (node (node (lf 12147925125) (lf 107214062026798) (lf 1062977062656868420) (lf 12147925125)) (node (lf 2056363) (lf 9297933718055750565916) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 8855355999663247949896) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345000124) (lf 9003083039456151584776) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773348927599370608674) (lf 900827139937992756) (lf 1153055660595642472) (lf 10773348927599370608674)) (node (lf 11953940561512599404548) (lf 819750800967778350) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443613413) (lf 1130531059349127182) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 7305658328797149446158) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 8707754993589701623822) (lf 1138823)) (node (lf 10847144912192639614982) (lf 1135014320695902262) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 918839888374759488) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1130512368188047382) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490069641) (lf 3162479) (lf 8560181053094384680996) (lf 13490069641)) (node (lf 105015105872015) (lf 756690508969115664) (lf 105015105872015) (lf 105015105872015)) (node (lf 130855844003982) (lf 9371864818334892130348) (lf 130855844003982) (lf 130855844003982)) (node (lf 132507192058031) (lf 1130533263338471512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 139279) (lf 1134996725959720976) (lf 8707755016679445807160) (lf 139279)) (node (lf 101717107859607) (lf 7527136352371890192400) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 7527136373262611120182) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421687) (lf 9002758780282980319240) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12416376981) (lf 783720904101576748) (lf 9002983994349209714758) (lf 12416376981)) (node (lf 16980091053) (lf 7084369465202851627036) (lf 16980091053) (lf 16980091053)) (node (lf 141302345474265) (lf 9298239994716249522262) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304224686305) (lf 8707691942095406694412) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 7674674278363839266836) (lf 4630618117)) (node (lf 128104447402121) (lf 1080971125838446656) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 1008923975550238806) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 1130538757407031332) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 1153040262869221412) (lf 80999653353768227677749252)) (node (lf 7583670289) (lf 819747500822282256) (lf 7583670289) (lf 7583670289)) (node (lf 14027432137) (lf 7527091332868290822190) (lf 14027432137) (lf 14027432137)) (node (lf 7584211049) (lf 1130538762373087342) (lf 7584211049) (lf 7584211049))) (node (node (lf 79724123619464) (lf 819744752848519196) (lf 9076861034940148318264) (lf 79724123619464)) (node (lf 4362543157) (lf 8855401004873196158992) (lf 4362543157) (lf 4362543157)) (node (lf 15101272279) (lf 8855401025763917086774) (lf 15101272279) (lf 15101272279)) (node (lf 7986683961) (lf 1107960283043233800) (lf 7986683961) (lf 7986683961))) (node (node (lf 1946329101) (lf 1080958479508570156) (lf 9076770976141740277840) (lf 1946329101)) (node (lf 17114325175) (lf 7896107269240841109532) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 1130517864806744072) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 9076734909961325903884) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3244369) (lf 891795194289618966) (lf 1543626759)) (node (lf 15772000427) (lf 1144024264971190339) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 9297942734051098345516) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 1130522266074546232) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552835717) (lf 92369916657680) (lf 1098969576328691750) (lf 112711552835717)) (node (lf 1482805) (lf 8264916043329066860560) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 8855355985369596788782) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419314385) (lf 7969633025762309292040) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220755) (lf 1080953531236483100) (lf 1044949469739221060) (lf 1220755)) (node (lf 417835) (lf 1008898685977493532) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 9298077853035035983936) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 8560262102494514708488) (lf 2072701) (lf 2072701))) (node (node (lf 6509797393) (lf 1008913530592428078) (lf 9076843038133824847960) (lf 6509797393)) (node (lf 565315) (lf 9371954881531346681884) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1130531059214909452) (lf 7852597349) (lf 7852597349)) (node (lf 3293455) (lf 7305586271203111387150) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3440993) (lf 7305658340891777351716) (lf 1122313)) (node (lf 1062952877763674276) (lf 1144031961552699459) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990906280989769868) (lf 7379562415175108132908) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9298240007368016167084) (lf 1130517868967493702) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956875) (lf 878307490117713936) (lf 8781713119864653971494) (lf 9731956875)) (node (lf 6936804533563976614036) (lf 7379508356586416799760) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 120960776290452) (lf 8855301945472603127860) (lf 120960776290452) (lf 120960776290452)) (node (lf 16980549875) (lf 7674521149379438624776) (lf 16980549875) (lf 16980549875))) (node (node (lf 10256777044238822162438) (lf 107215269986368) (lf 1099008059235991620) (lf 10256777044238822162438)) (node (lf 4362575901) (lf 7084333436405832597532) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 8855401035659521736776) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529118) (lf 1153056753664835592) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 95119098552453) (lf 1080971125033140276) (lf 1153055660864077932) (lf 95119098552453)) (node (lf 12027736542807803314182) (lf 963865989043896366) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 1130538755930636302) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 1153012773601722382) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p39199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b7c9d153ad8c8e42c29d5c08927531f3c9d3c833109a4c129d2c50b07f94e8e1f0860d0a1210029bad37f26e94e861e281d6a73f1f14043539da52242ca9cdd26910894dfe9bf880aa73307ac186817b26b6087a9cbc72d0e5e186c95e539590f220229c9c1af035242ac81c850b029605f29bac1eb043e4dd410e830b216a0a2430d8789263e4e462e686b2a71f00e41f9538d91521a429c5d2cf111d4e26001800126cd4e1e149821ca70b0f7c16582c30d76099c85790b70ed64e0e341846507e14e061ef85eb07e94dfe419884d26014df63a290b2a6f7150c954537980ae3faa9bbd37126e605fa9bac31326bd05f61f0840102fa4dce9ac8848a6e318342878400a6df21e43e643338c4201c4207433186620db4199536d808e04dc99a536b80be05f29b4c5f30c7d4b1e0f492c6a6bf07ac9af536783d60a4410e80f1100a4d9645787dca6c71484207536183d6087497a8086a6bf1814032821ea6bb07ac0a5830d043e05fc9adc80726b322943f55357899e169a9aac203061305dc182c30906ce0c12933c07d24cd4d4e0c6852ea6a313342d5534f8d421e2a939c3c324e54d3622d849c8d0f15ec2a585a68d071a1c2de8682a6971e7c2d5480d918a22b440653498b0e07229a3c0ab01c54d163778708a6870d940ec5341821a00ba99fc3bd078208ca99ec3bb06554cee2dd85bd0d654ce61db81d8a66f20cc44b47b58f6a223a0bac17506054cd605580e6a6671d643ab87aa8e6302ac0ec472d8e5a171c398415182a215aa998c1ef265f188c119532d8ac2126a995c57b0b4d4ca60a681d6a64f0e44992c3b707ad23562c085a6906323541b1883510614c8e18c932191a2208e45b8822a63f186c3c4872aa63b0edc1e85275878249d298dc72b0e520ca42965319864614b298bc3b50d654c5605580e4a62707c412e802ea6234c0496fd2df01114b8e02e92e2a61f0c3c10f530d876a0f42985c10302894c263e287b58f6a4c1e4219300a60b18449805303834e075a980c3e107fd4bfe97f87430e8244d297fd1470e8e47aa97ec3e100d2100297dc05b00d23d32897c7390e6e44ba97cc1ef0c3e176297bc1eb0626020410f92f5a43a1f12979c7590ad54bc604287f78fee4bbe45d87c6902722bc40952ed8c560874975d21d111d4ba645c880ea5cf04d40948fbca5cb4b3c42d52e387c20ffc970c08525bf210c45c87c4a5bb10dc20e8dbca5b7096c15152d98bb21d6c379856aa5af0f840f588011086087c3898400a5ab2b0c5ad81df185d4b4e309863a916b230c3a687bd8f7a22d23b0c5710ec14b461ef83f2a59f22e442152cd861e304a0fcc1e903f11d8e3a98762a59713c42b547618ea61d82378c75b0de14b261ef85e108520fca378c6f10ad54b1e17385e3008207ea414c801117220a2962c7050eed03b61e2878e81d303a400b80eca4430ef491052c38b0611fa960c7030dfe176295fc38b0cc21d9a3bcc75907721e743c6861b072a15fc3bc8649256d4af63ac879d25770ee43c752b98b121de295bc7570eee1de437785f70bb10f6e0f6804b0bf60bec120821087b30f6c1b283d8a56b123c29652b3a43221ea958c3c30f214abe2fa82390c794ab60f7831f047a08c2955c5e303f11ffe1f387fea55313a429752a78a3e103a952c61904614a8e31090d18dde0c8c39750cda19a1cec86852a18e8e1cf487d529f90720fd23c8c7590f2120ae452882aa53b13a42b5529b8b0615aa3f1c8bb0fc5227e45c889ea533121c293856aa52f37ec2b5529590f220fa949c8bb0fed4a46377872e8fff148421e840e8f771eec3ff528f817202ec5ba528d891e1234154528b8eb208cc30f86230f214a263118230a50f07bc11952858b021fba941c39d241d4a060b9927f82c200ba93ec15f02da00ba93dc5cd0e1149e608a825b0551483e2c3920ea4ef160c27f5275822a0762939c7590d621e3a938c1ef0c4a08ca937c83b0fab22bc3ea526d872a0f5a41ec83d0fcb22943f2489b915e226a935c7570ef149a645d8838a4cf18941184863919a218a932c8bf10f921ae442886aa4c71ef4433526190d62214412525f8b160e4c0e6525d907e21e43fe525b8b12120a070c58b01c149562c69254a4b320e445d8890a4af0b0415b8aeca4ab0e840e652538df60e1c3b248cb8c9219fa40cc8cb119a2062928c25b0549493e30a8638a49b17cc38485c70c71190e2dd872a8c8319042dd86429157186c39547bf8f7e22aa919c389246548a619d9228a497486445e524987220f4291dc3852475491e1a983d0a48b0d3c90a524381ba0732920c1f103e60de291fc25b050548b69168b2f0576324291ec757073e19ec3bd52258ea648923e1c7c3103e0c6291dc7530af21bec3b25239874e48a23f6c8c10fd948de0fe839704f905460a881d69037230440d523587d20fac2b552338af219743b3522f85a648ba918c38106fe2f12917c25b072e0de2916c2bd05822b62915c39902ce072a914c2d10631489e1a581b6a44b15e43b2522382de06e2910c18b03ad487e3fa921d91722002443c7b5110e16e290dc14d005d22fe46088bea43323344655217869a48561c783d0a4270e5c13f40e181c21fbe1ce81cc8f831f043f7521187421634907c169039548362e685c503ae06340c5872ea417028c0dc445d88ba11f2904c4610935) (ReplayFast.packedGroup 6 0x1b4c85883cd05264ffe10e82cb25d34ba440053ef834a4fbc85590b50e8a18549b490b2a7fb4204308806903d642149fd844f21561cfc3a290b5216e42cc37793fd0dd608741858293263e42c29fec61100d24dfa9fdd085079a069404e90ab163a1cfc3a283d9216a42cc30a85f30dde18e43cd93f98e564fde0c78728a7eb0da415153eba1021844034908507c24e5418690b50dd618544058833109a1004283850b2156113c9fa93eb182618fc1df85bf0e514fd62279081210a0c340bc93f3879a027458e8b0f27e30ecc195836707a1205e0f7823f0c3208c440b9059065242d49f7c1a527db1cfc85548178c3208fc0f78231045e0eec144806727d6113c855850b0e8a42cc2f9863b079a0f8435a82cb102e20cc42684010c124ede9db90b0a7d705e4561813703a54fa645c87e6800b04bc00253e7892a15aa9e7c617211e179c9e790aea7cb0c3410f477389f61dcc84753a3a7464e0c98753e388b6127a987c1eb261d16de187830d0b6e42d2331c6470cc5060645287eb03014f8637a8378a7a7052c0bf53c5809a486a9b1c61707ce110c9b1539587c20c4c9b893858dd64e0e9ca884aa62318441f0830b06461bac82c880b0a1620cc42684008d1b021c3e388bb10721a32953c3e70c2a110c95340898c124c02002d0ad01120012119c233215d1dce2f590b28b6b01749d140898b6a16bc98880890ee642d42ed93e326224f4c8558617279e4f823b9c5af262216d43b98089a102016c0444773a7c6022c11987cd10f220543e388bb107207bc2ed93e32622185c1f38e35211e00e42f590b30dde1764324864b0c9a42c43b9832724e24f1439582890a4a0f0c9c2878f0ad60f1c3b5857b0f610c9e192832706f11dce2ed85b30ee61c241cb9382a7a7185c22193d2a623426c02e85af26214f8e85785e7211d4f8639f9084a7bf07bc11853dd8e6e42ca9eac05b27974eec9dc529f91764a7a9ddd2ef0105229e425869110f2229a9d4c84526094b7e9d48082800b42b400293bb0c2e4f2c85a93d5210a4f3c84081eb00b6183c044c0890f9a21e440492df04394f6e85884991fd54f3e2f893cea7b307ac02d930f8c1e4c3a9ead3d521564f2c9e6c73f2169022e044800101154f2e9e593cca7af0c8411853cba796000402c808b20b21f1c2948329117620e49e253d58c2e110c2f893d3846618e29ddd3bb21354f4630892e2a79f08f4119863aa77701749d280850f8e22ec41c93a507c24eea119c6d9216d00168568233000a4f36840805b27974f3404452dfa5be4f2a9e6c7c7117620e49e453cb852642c29e4d08f27730f7c34652df893219661488fea8b6f14a482c426383d6185c10f860b21621b4c3c48639002310143944005a15e4ee4855861703de098c84292ad047a4164118822f00b20c2c1908289011242d43e387cf0f9a1f1428688bb106621e445c8889107222a440a87e702fe00440078005047a185c39b90b3216e17cc31d86b50da6423c16390b107e6196430392df0d1d098e0f790af0b6e098c93853c7821205129e2c6170e5e1bbc84793c32165098e85793b92156185c1f38e350e7e1d1485b90b5216617cc377931f0bb2098c2308650a5df4bbc41c53c380724e02346c03907e916de18593b9215607bc30b83e70e7e1d1485a90b3065217cc37790590bb2016404487c70f9e1f1445d8833117220e445487e70d1a16dc9d293ba8d1b191485a90b30dde42dc30b868d0a0e0602346c7290efa1e2485886bb0d194ee630b83e70886103c290851f20b242d402c80890f8e1f3c3e687c5117620cc43c88b9111222a440487e7277242049e0c1eb0c1e0c4c10f53b98c2e0f9c221840f0a3e42d4290905903de4ee4185831124ce08f484253b98c2e0f9c221840f0a3e42d429090590a0e07bc9dc9085047a08bc32082890d6a1a9485886470c0e1a429dcc0590e7205fc85990b70022003c2f986390d6a1b4c85886470c0e1a3496fc70d0b7108ce85790ad21364b7c856805d274a02143e68879101208cc18586eb210218643e78833109a0f849dc905926e242d49e08609216242dc3c486d3278a088c31d85bf27854f161f086b30b9a4f0e1fe85070e514f069d292e2a77f0f341a053b980ba4e9404287cd10f22024119830b0dd642043e7883311524ebc85a860d25c54eb62dc86d327591bae0f58611043d08ce02e93a5010a1f3c41988a9109a0f84119905926e242d49dc86ea84671f3443c88150f9e20cc45487c7117620e444487c5117208cc84293a921024b5e30c92ac8dd74c14840423387c21bac85a860d25ae42041e6861903de08cc14482cb0586197c1f9908e8dd70f8430a93af0a464204396872f03d6184437585b90c8e4ef68588789216d4eee1fa908ea77318640f783e104660a2485b93b90c1242c43c4872d0a0e0ff29dcc3e10802141c396877d0f1242c432386bb0d1d4ebe30c81ef0652148c119872d05121df485b87892162191c35d86090d1d4e9601c908ea5bf426c02e90ab274a42149d7908103de186411e823106424b7a9d7d3af21354ede36990b6a76b0a4410e53a580ba0f8439f8745011242dc85a90b30f9e1f3430a86ef106621e44268809276642049da8329274a41629dac3e10e5e4c7c28390b10c1210029d9c3e103d6184410f840127630c2c283872ea75f01749d552dfa16a)) (q (ReplayFast.packedGroup 6 0x3c2c0d28232a75f06ac81c53ab852203e29d3c00d02f51c8685a850f080508ce82c908504660604785908100d20b240d59039100e22943f5830d029605ea119c721215608cc02e80671e163e1e0d290588e430014192c415211d08ce84290ad064a3fac7c38721215a18640f780050822148c19482310e5e08fc2df8f0b0c724e9408e82329f0f0c94856861903de0604785823f045e08c41dd81d2864b42b484283251f0e1c8685a8721272717cc9d94721a15a186400284110c7e08fc390482d919a20b41b14f87a15a18640f780050822148c194872f046216fc11f86391e164e94097823381021f3c41988a9275e08ca192d0ad0c3242140028411064a42d40c08f0b047e4da49d9418183020012192d0ad0c3207bc842800508224b7c11f863f045e08c49b4908f0be20a6c19290b3215e4e4c024804720720c147c3828105d611b41398c67090b160c24253938b82001420880a501fa06ac017935d89da054a96fc0050e433c2c0c0c419211d0016002818100ee3fac0388f0b00fa420402a811d01161f1c3e688bb10f220e4404929f0b5e4f220c0c00521360604390806f210201b402a90590c224e4a390d0ad0e420012952d0b10c8e42ba94fc1eb2769229e097808a8e433c2c0978f0b274a1c8484d908100aa4b7a40ac6ef0e511c860c08055004201e403a909b20b23c2c7f5823d0c324e9408d80830f9e1c8441985070a1e213485a8089064242c4397872d045a16fc351863a83030604037806d01260244840908520b20c3440a483d8b5e4c02390c7cf106621341fec3e107f9060684d8055030201e403990811e163fac08d93aa8a0b05141e68ac1076e074a0c0d09b00aa421482c8f0b274a021c3e6887910120b240c0908085930c34375418180ea0752002d0ad000a3c2c16481170a0a185c2238181048e4da405290b3034606a402390592072423c7c392a5107a055a0c0c61707ce111c20790850e42185c2239059114e42ac0c0863f0be64faa0c0d0850c2e0f9c223840f0a0e08fc84085b720b2420403281eb023e3fac24c90b10526182c10e8181100d229e842861707ce111c2078507254e42d40d590390c8a21269b493a68c8b08fc84080650c1e4d72282c0051e1642b41648505034606bc4244505a136191422780a30a0a067484290ab211e40e49fe90810c2201a4021929f0a12229c30a90b4a53f0f842008845117620e49ee83f4914f421485593fd2102142485a85070e8a42cc377872f06164dda282d0852136191405190590a0a113c855850b00ce0f8445390810c224a7a453d08520b2426c855861903de08bc14488a68a0b0c2c1868504a7bb176c9f74645822e4f743229059034a42ac842823f21024e8c85a861526ee0c2c9f586ef031a1cba9f5d37d21094dde03493770dd5191684281170c8a4f76052804702523e1a322c067047e42040f58611061a4ddc10f42c9800a3c2c8568645059124060f792668c8b185c1f38447081e19149b18529215642d44809085048e4da49ee49018c2e0f9c223840f0c8a1c8629490b526c64fb2322c617088e19141239369035e06a42804645a10a416430b83e7088e103c9f59081061a019440a809d12022c3c19892a70e4242ac3a290b3216e17cc31c85d904c61ad43698645271b202c85888330c160a4c9c653eba10a185c223823f0c7e17cc85993a7275b1d1485553a7a166421495393eaa54b00c49c0908e8a0b42040f792a48a0314042af8504a74701a49d15377a74e202a41fc39104f90b2685680051e160b2484d883f089e068c424c0051e16426c82c8849213642ac82c850b00ce42b40028f0b048e0f8484081ef0c3208c40d4830b064240e485a814b26ed055e01f814b037e055a41fc83f0346416241fc247107e4204424c61100d24e4a41fc64107c207bc30c92ad046218fc9b4905906160c842ed85f12166019c85a90af0dda18342879371108a212445d88a511121fac0bf800f275a42da40bc3bd03b10b26842909b0592176c40b883f089e42ac84793ef8bce4fbc85753f381ea4d9442353ef8e7e42dc85a86d9280120fe842863f0c32185484090b5061e4fbc40a481781464fcc9fd90588593421484d88170592416441f94031f0e067481c81bf079a2a7c9f88ac0a807027c9f754018c2a18ea9fec1ef0c324ff411853b38e7242ca41fcf87210a0f8411f908100d25004318844f2156423c3a2873f216642d43779403107e20dc43c88b91012210c9d95403807e0fd2a00cf87210a02740ce9039037e0f345558b1d27e30e4c0e3538581524d9a164d08521360f840bc806727e60b248408611061a205422790ab0a164a7e9c28400902b42141e68c1327e23072164d09b27e6205c7c3908503de1864118822f0592426c847844f21563e1c01f83bb02f2074c1f080670a160a84858860908024a7c42242c9a11e00fc30c81ef045e0a241f086410c7e1ad42f890af08da0fcc41f8879102a09cc1e682c8a7e7019c0bc908507c208fc84081eb0c220c3410f880b10662134200850b2156113c9f94817902e426a9d4c839117601a49d453fd86524f32453c50b00ce0f843a290b3216e17cc31d86b50db21b4c85790b10c12191c4538400a7d71ce485a4817a10a205c84081eb00d218449f5905927fa4fbc22790ab0e7e1d1485a90b7216618542f9863b0d6a) (q (ReplayFast.packedGroup 6 0x1421c92672102098e13185b71001098e002860503d608748578262a4cf00140f7926726c70c8495847cb8fba06040028f0b02f6189c3e5824ca66f00d404347cb80fa001421c88a70f9e20cc3e592b18e7642d23e5c8a90f954a96087802e9147142c20047dd800a05ec3e6c747210914160f5938682f73c2c00287dd1e1642ac0bd81810a0a40e495887cd21091f9e02d92a503de42023e6c181215605ec78581a720b204bc02c808b0f8e1f3c45d88331072225c3e690b50fce2b0c45181448f9b1f3484081ef0642499a958d2b120b204bc04587cf1066225c9b190b5266e228c9bc53638e7a001299bc7cd210207bc1949266a56300d40028059010e1f1c45d8839211e4ab61ef85e107e921ce28888678aba219c45b88728a0b42ac28281ad2109212600690b48fcf00143f3908f08ca0f7c2f0938e8f9b001430287cf0f9a20cc43c88971012228c42452a580b60164840905925230c7c93350af8c0a4a7a856c0af0ad514160c090ab02f63c2c0d0812f011614143e78833112e228a71ac73d2169228e0028499211e42c4444c5e10bfe1afc3154849a53e3faa0c0c1812135210e03981d88fd3188c9eb418183023c2a1ffc1ef000a189c71a89850e861cf485990b5216e1bbc31187290f1242c435f8c310dc617dc2ec84f109ee0fce325856a82f70014313825302f6069c82c418180ba0014212860307c219641ff417b9e160164002862704a609340bd8411030201f484783df0bc200e404387c70f9e22ec4198839112e22a41f984650fce42d428f87ca8fcf001484785e10822180431587350d6a1b1435f90b7216642bc85885f70c921dac33e47cb83de0014190932f0e5a0a24358877d216217fc35f8692830305ec2088f0b00b200143138253049a426c1f086030cb24dc420090b50a0e188c19081808d1b1f3c99b862a82f73c2c002862704a609340bd830b0d1a426c1f3807d0c4a49c420785070a3e42d434a81ad207200d40a587cb0fbb10c484747d9a66e1f3a3e5c059010e1f1445c812f0fce4dac7f581090e222cca34ac6b125611a3602c800507c2180c212865926e2100485a85070c460606948872d2166177c0c09039006a021c3e78833216e225c3c4862b0d7e42c232cc005084a210c2dbc8b90f8a229a119c6c50c550606002842507c21dcc84780390d1905ee02c81ad207200d40a5817b21360f9c03e8625081e141c0bf87eb114a1f2c9f7417b835a40e40a5803500b2001421280870f8a22e43f3817a801b1cd4005c4fb21650016006800b1e1606bc85680050822060430b800d00163c2c12381a9001f4da4280400ba15a0604002800b20b201ec9b18232801716dc0058005062642d411985b70616002c02d81eb215a060430b800508224a9c28f80770e5e1cb47f585bf0c721a8400790b10522182c10e464580f64d8a303c80111721f1404044f389e615aa2dbc00b03d6016c2db90b50c1e087c9d2880111721f14005805b27dd16de00282330016016c0f58181215a4a9c00780770cb20862118c3e700f614a4207400f900a22bc3ee800b00b642b40c092a700ee3fac08e93aa8017420400690ad0302185c0028411047a4da4859807d03de08c419090b50dda0c2c117828907ce103c28392ad20b2190431f93cf211e1ad435285f107be42c485786070c8e1a4445088a3117622bc44487e90b72002c007400d8c8a42ac842800d26f9098e14993da801b19148559085279a42b42f986ef216e00348408181215a185c002841107ce1a54038840f0a52416403286390d6a42142db82630da64a949c64645a15a060434a8071254e42d484293b3215a060434a807126c6416495390b50c2e001420883e7081e141c84293690c8a4eba34ac00d21023c2c02d8181109201ec03b90591fd61f6484780390d2a42d4307811b25ed1a5600290ad211e10bc85585f1215e16fc8429059001a42041868feb00b6060430b851f0e521df49de81eb0c160a64323821f276a1a523ecc181001a42b430b800508221f62424d0851e1642b40c08005109242cc39c90b5254e08ce11990aa909306040028411215a185c00685f30fb3092431f400d8302001420890ad0c2e01f4842800d047e18fc2f990b3275a42b400284110302185c424400d9e16003478590ab000a08ce217908e801b42b40c0807d210a4a9c85a93930019003e007817e801b001420890ad0302185c31c908500fa4d8c82c8059254e42d418893a507ce103c28382331fd6047404087c511721f643f3817f001a03d414a93b68467001420890ad0302185c842807d254e42d41f3840f0a3638d424a856b09ee4eca0c0c1811e1608cc002909b211e1054390c1af215508ce84d823303023c2c03790810c2201b482c805507c242b484282c9101620cc42694010c2a1c82a00c23300aa426c0c08f0b00da41640379081210a0b244058833115201ac7f582910c2202440028411215a190431f85f1215e4edc32386bb0d214a9636986d9254906060c0909aa5bf0474040489991762262192c45b0ad508ce84d800504664b7c19253ff91721f629fec8af11454b7e0d792dea7f709cc2f3846d0cc54fbe0978080a7db4ba41634233a13608cc0028325864a42aa9eec61100d207ac14993dca7d707ac9ff42338466426a9eec647043a4f2634893b5901620cc45442338302) (ReplayFast.packedGroup 6 0x30ba921c0c3005d48f64058611052244ba91cc29127d548ce3d283d8a44b16040e4512f909a212410e50cd8da6190285bc61f045d42d685a909d0826424285ac42708364232859c0431e1542c62bd85aaa1570f140ec40138fca004a84dc625081d423e30b840ea10b188c98d508180b24bda0bec06702f941663029398a07301849b34feb80b64d8271ac60525d908ce2ee8232919b4a8486648c183de4a2a45dc6bb27f522e602d929e916f01a49ca48af87c24dc2164c069059122b639a912e911b07a4955488b8ea64afa442c75725891de63bc92bc9107162c92147698ea61da20fbc1e903ed07ee0f481fa838306ec0e043ef87be0fba1f8c3df07e10fde1ef83f690f30ce491c422183d6088210cc1eb043110061f08400843b07ac10e421b83d6086a3c0c7550f011e1e3aa87868f071d543c1477f8eaa1dfa43bc753246521d63a992528ecb1d4c3b2440387c2100a3b3c7530ecd1e163aa8784906b10b49584827906a209a417c885105d216644288829067221442c47cf90661f3a3dcc8790f71212e43c884a8fbf21e43ef47d790f21f5a42bc8ad10ad21464568850903b22dc40e47b791821eda1b1c8c106c52156460885490df2334437481f919a207a42fc8af10bd1fce45787f28fa722ec3e947b391721eca2dcc88d0b7121c644585b88abb21d42ae486f90de1572417c8770ab91ede438855c86c720bc1b140138f6e004a3d9c7b300251ee63dc80128113018c04448a98a7e4caa375c0690dd50cce1f383328b6b108c2da48a583de4cfa44bc759269d202e034930490031d5c95c47ff876a49223f5c75925751f3603d87fe8f1f1864957426583e209923c5c7590f151e363ac878c8ef71d643c7422f83de08ba116c1ef0459084e0f68212842307b4108420d83da0832107c1ed041d08ae0f7822a8ca31d7432847778eae1dda3bac7570ee9103e1f3840e85bb07cc16e420b83da082a349c7570ef519661c6922487eb01e41fa42318c4208c2131c07925ad03b63ac80ec82f701f4938400d8b1248f2005c183005d0016002909b001601a4840800d02f6068c1319084800b05ec0068005034a42aa143c23b1001001600680050e8e1cec3a09085216a42cc29492a2801b0034842817b20b2001434980670cb2426a140c28106d20a1a390c561093d1a4e005817b001a421400286598cb238d48554659801a1962008c6a50dc500360bd872102f6003411387cc801b41648409307001a42ac032800b000a18143498411211e178497690b10c3a1cec3a090b5216642dc377878900211a4e00690ab02f6019400580050c0a07ac98881a92072052c3f586931fd51fae03281eb05224dac9ad821c8d27126485886bf052608744058833112e22a434885b10c5610b4847400d82f6019400587e9216a0c4c002935f1016201c41988a511521fac349817f0296003481c4693800a05ec3f490b5088a01c41f386050a0e103c30e90b10d7e0a4c3878692a60f00148429373260d4c461f3931102f54dce82c9081210a0014032800b02f638d63f48e34a623141c286833321694ac602192aca513111403883e70c3a103c28d8493245f13dc2b547e9888a0f9c28f83328f97192433e4263800a1d1c13190aa8ee7158424e468f877648ba1ffc8130595002e84d817b000a002c85584210e8e1cec3a09085216a42cc85b82270dde4204988868e8017426c00283ff0015089e037823b0fd1002e113877321361f2c840800b210a067c82c90b7251222e444780050c064bb431590b10d6a4dd2424c83310151f2e0bd8227000a01bc3e5908504761fa442447cb844e002e00287430015098e39e90b50c46148c1948262844f001484d9039044e4ac4840937908421cec3a090b5216642dc377868f000a108430183e106160c8c82c850b27a64dcc200468f800a4c7c85881eb0c060f8435f829325da08742d8880b1066213445484010d1e141c3e5448188b612029bcc17b0e42089a3eec61b0fb94bb60f582930d7e4bb29b1d2eb0c554cbe301937ea563089c002817b00de08ec3f490b526c605ec0d78227844e4ac2983c74721554a260028603260d3e1e30d86490bb1089e002909b044e0ffe20b908e844f05ec1138f8687eb07bc1949288844f421481c909b02f60fd4840806f044e40e484283f52102153c842854307fd4a460f7933f03a520e69c5862a87eb00141f087e7100622ec41c908f0bc2010c1fa4227a0724214002909b0c4e092c2a1822684531594299422782f6028c0a5817904524a441138263216a0c442878d2ca52307bc0028603265e42d4287817c845307bc1149290a6c71cec85547e983de1fa2451c3e111454ac632c90aaa5234cfc0eb526783d60a6410e4f0b87be0fd210fc1eb043d1f9e0f5860527c91f763c487288f971df439645b780f207bc194932e84c700143a1939c8303180c9804003800602120bdcf0b02f606043ee87cb000a141c2db909b24ce42043f3843904c51f2e3ee8f0b02f6060400286270f9609323e6d2b100091f2e0028439114e001495885070b6e426c03e800508721f3c41987cb24e20a2445488970c4a00143a090b3216e1bbc98f872b21621df42ff86bf0d1e16c431547cba6c6001232cc7cd000916de002843907c2180c02e865908010606785817b03021f743e585b6900307bc94845b78fce)))) (q (q (ReplayFast.packedGroup 6 0x41dc8c080450bde002408b81e7239604ec09e90311fa6017c054826f03f24c1c3fa41e7a3ca44fc8c08009084e027c04e83cd0b32307461792532829029e8c08009022e47940538fd3027a472c2138599034644fc1e682870fe2079a3fdc8410f7607ea143c0450bde4ae2053c0450bde09bc0fc87f50ffa4ffc94a8f0b0012045c8f28415084e502c8d691cb206212348fc829501ed00268f28009235a029c0bec4152301029e0be80a721860a1c3f1c5ef23010a1e14390c2859701a43088504850f4604022940110821eec0fd819d034644fc1739054814f05f48f280a7282247c2053c04b02fa00248d6806d23ca3ae412294290bea02940d191010822113489f91cb079a4f5c2cc813523f22b2456086130b5a1e9431d400982fa01b48f280090062012c023918121863f4c13780a7050e47c4847852704de17bc75c942f03f2109ca0587f90ffa472c8188813252a121c246811907ee15ac8fc8465052a15ec16386b509c90a1e216942e814f1044a17400982fa4794053903107ce01b41439101001210442238441230247c48e585e10c0a1b2431593cd11223f4c93480ab281220d4861905503da486a004c287220201b4052819d0346415489f83cd282247c4122848f2186472c24c82e7008204d48fc82930c161b0416593eb102200243f18158850f0a1c247934f239647c424c86c908661b8c09a8b2e850f0a1c89f84472829029e0be91e501de029c22391f10ff644041439402814f068c89f80a728294d6603082910c0a4faa249c6c90d7e506c8e540a780da068c89f83cd023e067482a80a51d724d3c30b908f048a440429390c300c20a44173804126b24a7c2d7860b03f647e43fa87f909264ffc409856b01ea029c0548fd2814f0b0c13380f5014e4eb42c580e2a6b3200c4029293102607ec16585db0d6a18e23fdc411283d0a6e08f93a482fb05f4a0b907682fb1fec7e9804720ee4794035817d014a104414d910100ca1f9c8d6850b0c2210044268849059244fc0d4939520a91f9e208806b088e11048c091f10fce472a14dc06b0ff63f4c023817d015607bc14d91ad07ce1894480802f045e0eec16c832f03524d7214dc06b02fa42dc8fc87fb1fa6011c0528411015641dc8f28eb900ce142c3048401108a212c934889526b247c4a1486192302430c11785ef008a4b4414d846501ce4c541ce827ea6b347e435f817fa55e46020bec0a323ca41dc3fd8fd32832430c0bf913f0476091c0d4910123e2415403286050bc6052c9ac91ad084205f29acd3591c6a501a9acc433091e472a0bfc06b008e02ac83b83370e8e1d148f891fd240208fc2f99101066201941869425100e20249ac884b26b647e4305942b0c721b7c8e5942d235a0f9c847850702fe05248c0802f2816282aa16c50b08361002a15c5c90b96185c01791ad0292142c0bf535b8c264d6aa12c2190dd60a4ca0391ac8ff74794a129031285650b43fd941984820914a0c47fb825202d4861828104de2b64a0591808fcb1fec3f28158a85f17bc0fc925d1e1550b603580b5014a012c8c090c3050209bca05812915b150ae05a80a3025250ac8d684412302472c2428469158950ae8f29077014604a41fc850b0a622b1aa14c6190bea509e9ef822f04221a3c107542581de0752a11c36f050550860d2937082fb142c0be541f88825012a0ec1a503a9506e24691f8a833500c8f8541782f207529d4d3a91e15502e21384152816472aa0ac74723e1504e19b8331061a3052095d1cb1fa61214234812aa823068ca01540f82ce0e642c581caa81b059c1cc84790395502e24791aca81301142f1862b112249a494992d103f21194133936ca80f12648fc47e78c0a5024a038137014a1f9c36492ae8fcf22444479269243a4e1c8d6844523ca20d482a81a9033a44fc3f39076825704ac5625409808e501e7e986c9279950168e59181258a40c2a01c747227d50060228f0aa58b181496253fb8e8247f29f9c411087a46048e586bd255d4f9608a817aa7b7208418c53d78c2201a4149912ea7a719d437153cf83de0f9c312811503224a1a85bc2a1216d06460c8802ea79b4b5c94544f389f213ca451c0671145216e1a483d0907b00fc23484bb10ba216c93492cf10794ef60318089052a4fca9dbc2d305fd4ece311822e81f3159424f40f781f2001c07b53af852a1a429d6c2c301ea099c05380e6a757171433e53a580be03e2937c5e7015200fc13980c124de4b429cec5f325a54e6623392c8a5ef4bdc25d5395829605f29c9c3bf06f14e3e2bf87748fcf01943f3538d8af613fa962d0af0d924b129c5d3010d7a20e29c3d2cf10154dfe379872ea6fb058c0a9528b807e4a2a9bcc6ef0fb9496692c83eea6eb087c9c18400a6e7185431f537183a60ef41e0822aa6d70e4c0e5536180864e029adc6d30c714d3e11f806f0149205630a8814a67f162c0e4531ba6d2140a988c7d1260f4ffc079505982964162982c4ff0aca11fa97bc85f10754bb6038908ea5d7117c05947b98f722022972c46925a120f641e92d0a5af496495752c5a5d64aba95fd2af0bc2010c95dc891257349a478552a3a546202a857c061215d4ac6302821ca55f178431552ab8c3a103a951d2e509794a869c186eaa51711a4964523d80c648f2897d12f101549c62b2849ca4a748cc32052498b32) (q (ReplayFast.packedGroup 6 0x1f24934885f2302070c8618847009e1a3c7e941c3891e472c0048f730c8a479421a81ef00ee0f9c82c85051fa6415405593c4829b03dc24791cb00123dcc0e191f900123dcc0a69055006a02043e2921d053e44043e4885f0f8e49a407b848f239601dc75c91810d1e3f4c282934fa186013c423450580123dcc01a85ef1e15053607b848f239600247b9850525460532282c0091ee6070e2159180829b47e407b848f23961b0403b83e700123dcc04287c50f924874409885f053e44040f785051fa602ac02681c3005e053483b45058a0a12ea423c239285114162349180838705e48fc829f220207bc07b848f23961b0403b861707ce02ac02681c3250e08bc0178239029e0b6411e8505065e0d941b7827f0976119407545059d7207149f3429f8c1614120e1c04d23f203dc24791cb0d823ae414482c704ce4d3c0e1829f108d070e0e1804d015601dc1f3924124fd4d3e084934681ef03dc81852f5848617d4972c2f9042103de0048f7301ee4a8e01c9180a45f0ba491752898be618e207bd1f9052a00247b9811d00ae494c3e293ff01ed494e00480811ee549262f792d0a45f17b40fd50598bde4b925abc2d3065d211e880860b043920e61868c12905304c404247dfa5ea08721a0c341010d1a3e0048f73024e1b0423484ba8927112432044438c2e110c31f4341a5721f1a14dc625045d03ce20c91808013002407981af227d05f620e923c82571b2420e862a81e703cc2a6800881e70024a0e800901e6113c924806b0256011c09b80a5269e06ac1229101034a41541e690c320ee0b9c18687d710520d02095c17d23960024079844f1fa604b414d812b048a430c140826f15b22b7c253848515b504ae0be812b23010a6e7e98009013a06ac82a829b037e430c140826f05ce2d445f48399038d0a6e7e99055037e03cc19b80091d72012c9ca85f5034a0844107910120ee0cc41cb830d038e2d5a0bec493220249240be903100c20a4494f880526ca00240d2829b20ed05f62499101001203cc924848f092206ac8d691f920aa01a4149821d100e20ac0d29077079a0c341a082df05ce05f412290c289270024079844f254503ce00491f12302124c8d68417251203ca249d059220201bc8f8800924a6472c225874323fa3ae484d851b090e48ba079d1f12402002492991cb0b46112c8c0868f249203cc09d81ab20aa123c02191ad092620e498040f3a3e2480400492532396168c22591810d1e492481887df01e606ac82a8043257e124e35a849309ca46b4232930127364b423efc7df26ca225442392af2602124c8d640f3827a3f4c054811701e54d9e030938487b701841ed5059801247c40d59055034a41dc0329058a4a700248c0924924a611149b391aca74b4e1c880536788521b24957888f259e0024980928980ce4a22929c74323fa460492484290d924f347e98047255e224c4099253218617ec9b3910100de08dc052820f022e099c1e682cca6cf00248c0924908521b24957888f243a1f5c944c1a520ed494e92480090e8647f48c084290d924abc4489293258e13ec82a524980123ae492491f10e8617fc30191fd23f24a248d65249a4a649248e552538012113c9299101254708fc32086df2401494e308860b283646b2924c0092492494c88086110c1646b48fc8645093241dc8188065061a0a4410c52538012113c2fe85af066e3ae4037823f272a46040d593692186011482a83050fe20b9c60687fd08264a548d683f72136129c29f8c0ea49300242d78eb9100620149499365249244049ca91810356430c3f89054a4930024308860b235a47e4322849920ee40c41488123274948fe01e826f03f11fc602182e703f51f9e28384028faf0194186821e8d1f17848c043db815204649b3417d85d60b9c8fe90c30096029e2fd821080133ae48f280a72186012c0be807107b6494c8f88009220224043eb8625045e1a3c3f847d7a4a647c41ed80a72186012c8f287d7042100260be80090882494c8f8924907b61f9ca02400982fa01c492991f109260f6c924800918621344371861d0dc6004424c822f206248fc880525387b605f405390c30bea111c30b863ea4930f6c0be80a7218600248f28411249247c42fa86170c7a13448e58427230149268f2842d2301061e0c3815287b7029c861824523e24794120940282fb05f41ed523f85222fea0bed1ad23ca05f405390c324a6091402585f504220e5c9248009247e40c409b828306de4914951913f274f0f3460e52a39fa6494c1cb9249235a029c86191e505f2068c82a81c720ee14c40df850b177d48fe75c80a721864e548809253048a012c2fa8211072e492400482912546472c09e923f17f54a8e75c80a721864e5488082450bea49248d68009022e47942cc92a30d6a1b0431e861323f14e56122804b00de50a2983c5f5041d494e05390c323ca506405390c30096479410785f50bf64fec8f85249813e00223f8c20f0faf17ec9fd45b38bd6010c9d443dba3e2029c86191e50e8247f43a383db227d0a1e94988910c55079e054826f007a017c0f4814b037e02fc3e887d70f661ff42d981f881e3017c9ff93e9274e03c2053d18123ca029c004809d013e079c216841523e246b430b800e83cf46048f28009013a027c022942f04de3f4c09e91cb26564922053c1a9014e) (ReplayFast.packedGroup 6 0x88c152545785a20cec17854558f420f623b4c6610aea1da2a29c3a124d551462ba888aa89f116c23e544d89a21a94084849ea89702741a881b8a8931e7c9a840ff88c603fa334c66f0cd21762a23c3ab282f164ca0b54458dee1962a21c3ab0f05510626685ac90b70ecc42d543f82120a8aa1ec34707a150ee2c8923ea8370e7ca0d543781a250daa1cc68b0f0950de062802e81ff03fc059482f905e231aa1ac71310f146068c0846ea86703640a3527f8b0249faa18c57b26ad50be3ca85a8a4ff4a140e5804d019249faa08c3872821506e2bf941aa85b187c116542b8e221e0c976874aa85313342d350c3873a430aa12c57f279d507e90c8784a83b1a94152541b8f3e4ea2a0cc8bf0ec9505e3878782a18716048615415917a21d2a08c2f3103a230c3b2540b8ed609faa03c1fd06015016274852ca807133c2d553fb8a9a169a9f9c5470b4d4fa62bd93cf8a9a4d5a9e5c075005d4f1626790b0a75b0a2c18b53a98ce649aa9d2c8c7273b21642cd539b8f4a4d42951c7550e360b4495151fd878247f29cac8cf117e21d29c5c30726eb0dcc13f534f87a20dbc13f530987721e741eb478790d61e1a97ac74d25db1ef446852df905e234a951c8310f0d49861da83d6a4a71c6c3c1523f875e1c443c1521b85a220b28fec10503b147c62bd85a8a3cb0d4c1ec51cb8a7e16a28d6c10505513f267e4813d1ed521ae43588d2a30320cc463513f8bf60832880c8c510ae11ca861c0d5039942de13e825f0cf9416e0df9046a0ab17dc38485cd0cf93f4e028820a9ee7088c1514efd8bea083275cc581039920a61d9834907a91416282882900d2019c77d48298a0a3c5c0328efc8a0b016402d805d20b5111e2f7923e838b17d40bfc04b041d053622392ec8107015c96f403380e6486a004c0091ee64a8c0a68033010612648d680091ee612448e5841f0a0a20a20a6c033010612648d680091ee612448e5841f092e14140bf814d1d721f1c3e2926925264b3c4059301220216bc0f78075047208f4861913f247e00dc0fc81fb1fa6099c17380ab20aa01348c092d108ca03ac0e292350ad6053c017468f8c220872282c033010600242828f7282ff020c01980091ee605fc282c05d216d05fe0418033216e00247b992a300123dcc8f884250c064c2400485051ee505360418033093200cc0418491235a472c34790c30066020c2d891010c2205fc0048f73006e0532347c083006600247b9868f082212648d68425083e47c48e586130bea18f636a863c8d1f00cc041868f216f12648d65031912a18aa347c03300123dcc04185b12202016c81887c50d1d41de283830b26e940c60198083274a16c603a90b6810716c40048f7302fe40c402b9181007202143e392691e1605fc0048f732062015c8c080390b6202143e2921d010644042d7929e82ff00cc0048f73230210648d6842b02fd1fce027820e8fc70a4416145b18b6240c23e4d2610a2916c6004811b1ee5079602892f4810746042d891f120ee00247b99031023a015c0198039010647f42f581e5227e1f2486180810f8e49a494981fb05da41540d691e5085e4e023e4c23d0bea4b4a0f2c0091ee600e401992530f8e4a4c917938a810716c48f8907720624e7411c90c30fc600247b980392062015c08e80330c3e41dc2d891f1272a020c3e3926925264e7411c90c30bde4b44232939b227e48fc7e981f904ce1f243f982e720aa4d3c026801f01d606f41e681e4a73b4e74019539b8be608f4969534f8b6247c475c939b0bde4d3a9cdc0091ee600e48188057023a00cc30f90770b6247c49e593958be6104431c47e380123dcc01b811d00ae1f8a9c5d0c30bea4e2a3f1c0810f8e4a4c3f181faa71708e496952ad80f20c7c9ef520180a217ec17e82108b634ab48d685b100123dcc8188057023a48048c0538590ca1442956c0091ee61094301903100ae04749849384a0ef00247b99031023a015c9569076a70b00240458f728b6300cc00485b11ee54d962f1923ea55b00247b991810862480601c85e1279547e61d99244a0ef00cc8f886d32401416640982c68d1b180c21280370bc61a32423c039010d16c621b817f891a472a079c5e30bfe1afc143923e806716c40048f7302fe3f4c01980f323e2211c3e39269255a4602453c05b053d211e2d8817f1fa600247b987e5824a022a346c68d010916c60048f7301e616c48f8451b8a3615aa0bfc0f323e200247b9817f0b6310c48c041c38fca07ea0bfd1f901e647c42ff80091ee605fc86185e30d7e18ac44a936f114d05fe0e180091ee605fc81880570b62047404245b182fe40c48fc80f323e217fc3e2936f113e225435f862b0b624eba0bfc17f009e211c8d680ab038647e407991f1091e472c35e80770bfe00247b981330dc62cbc2028b3f20b247949f9889526de021402c805b20ee4f3c880505982661af404587c910be14e425e417fa3f203cc8f885ff00123dcc08b813923961af4045936f112a05fa423d1f900123dcc02e80f323e217fc98080091ee6017442687cf0d1f070c282c12f0109070e00492a31ee5053609992e281ef17fc9c540f380123dcc09780091ee603dc8d680f3230247e407b91ad0c1200247b9803925c503de07b91f900123dcc75c8077091e472c0a6800100b2016c83b91010c8a479421a808b0f8e))) (q (ReplayFast.packedGroup 6 0x56660ae802e950f2a0c54385d8ab2f197464c55958aea15e45e55279878649e2230c4610ca1564e16a802eab23540c183556d8e4a55b2ac7c4e70a29563615d8bf0ab17160c23e55838396560c0e65589856a561e15d8c5aab0b013c9a3557f875255faac1c04d01cd56060e681cb009a4cd2abfc3a7198555f616b8378aaf716fc2dd872eaaf30de4920825f0bb153ae1f494eaaaef01e44605575856a3002379c6f30bb155ce037822a816302c4132557185820aec654556f878a1e42ab6c71f0bb155462c39550aad713ac27e549f8a9e527aab4c3bd06f1559e0bc81b4aacb159423e546b8cb651aaab1c20f00961162142c37305091a6634c869d0bb155861cc81caaabf028c0fe82528d3f096c13f469b8d361a7c2ec542b875e50aaaabd5552aad0c7620b831c9147184445140f7883a03daa7bc60529ed557602d8086aab7108ca6945b5884616d2095c60302554f3621493cca58b10a49625439876250e2a91c5ed2a45539615a94e4a9ff0174a7f526f823249ba0bac39902e9501e1cb9406a53f018494f5253875e494aa96c0712a5949260229248aa0f186ca83468f80d21a3a106c5fb041951d61ca9474a78710bc9e1542f8afe50ba457c067115d556635d8609052a4bfe3238690a2674bfc39a873d0e7644ca1adc5f906b54e461ca9390a9571634a5541c5848a071284dc07d21353e1e1dc87eb1f0e1e32aabc0ed2a76488430d872eaaab0edca5c5553839a065c0735551839607340559280aa9f05cc0e7554d873605bc3828302a67b088c99e52538b26494aaa5c45b0982127aaa4c3c1022a076aaa3c49b0ad61884292840ea4ff0e7493f55458f361faa6eecddd0ad5550e1b7836504fd550624f85610b4954fe1cc920e802702a401d8012a4db1e84936553d820e07627b9c3bb1ee554ee1e2878caa73062c1de832aaa6f1a84076553586e60d9c0fe827ea7970a9415480ab27954dd61cb9375060154ce3cc84cd0b4954c62c581ccaa5f19ec400448189861202452c3c503b50d6e027827b04250d062fb94d6863b00e42f0834086370c741ad831a8abb22940eb435986b20d5c2ae52b180b64ac2a96c44129f554ae2c1845b2539228e45193830fad54a628f872caa4f1daca92c5a30f4d548e17681fa81ef01a407b52b9808a4ae29b1d3630439548625f934caa3f17842168e34aa3b0d4c124525d8bde49723fdc5ef008a1feaa8dc0d90cf9546605281af0495545e197817aa0b3047c82c512f80d244ba92ec04524b91fee9c082ed0ff554562a087dcaa2701142f781f8aa2319d4072525da5a249740fc512f8c2244ba3f8c5ef0fe1110e11e8442aa1f016c71a550d88ca542e2f092d0aa13184445c55078c921e2436786b2aa07013ca81550580a21402a81c5f904f6083aa80c76b0a05070e2f682ed038542063079080a9ff106498054fd809a038aa7dc13d008e0292a7cc5ef008a4bc697881f8a9ef177431554f58af20e343b3429b80fa0a6a9f6c811058d056614993ed053d004e0098158a9e709cc36282c6a9df01142f794ef088d53c630283daa9df497496854ed87ce1272a75c3e70935001e2348006907b126415240c185d22fa2003c413007e12ec41e885d000e1f4c06054e98c3218eaa73c6c10975181e02d8607053d538ea7194e515ae0acc59254e5855e0adc57054e395a2538c57a527ba4f619faa71c2bd15d54b8e30492e2a9c317c434085c50c714b8602885028b6b017497085b4a9bf204c161468d80ba1a32a6ec0691c694ef605481192779536e367867ea9b3017420054d78c924be2a6ac13f11bd534e02e8086a9a3171434254cf8f7616e2a66c5f10db6112431c4c09861e30223fbc7f70101532e2fd850283cf04a40f354c980b20202a63c04909fd53160548119018149be236926e913b227494a92d090234a4c40854c38a3e0cba9e4d3c904394a5e1499296a983028431b8454850f0a1c44648858b0a0e6c442420d85f60832336c22306960942333c6670cda1762a5fc5f709f952f60f881ef0545065e92a804d2925064e0c98197005d06661de819903ad52ee0c681d4a97306340eb54b7877a06540e954b58b1a19c4261944e845308a425154b389864f8aa58c94303be23eaa57d15f1eaa10648c654ad8d9e0a92417c753105d52ae1d08776a20314742b547698aea44043b454538b1a514aa49c58d292552a606b9348a92f02740a342ab8b1a525a153c2ab06de0a9a9a4c169269151c61cc9470a94f01dc207488b8ade4e9444554a58ce211f2a51c4cd0f510cc61118330a93b1e64351949ca9431c2c196482f905e1d9aa4fc16909fd52761e1877aa937138c3d454998b0248aaa4bc167292552562bf87950b55524e1d081caa89315fca2453cf8b024f3aa48c0d70391523e26b93faa91b1e94a2053918afe4e42116c6230459522e05a81c6a91315c443a44ef89de054aa43c3b5248d521626085a6a90715342d45481872a49aaa3fc55f0a5d51f61c9920ea8f701d411554038afe500aa3cc901094151de26788a8a8eb0ee43cb83d4a8e7118c059547182ce071aa37c5f9041d51b61da9244a7231e8c93545c78b8e4e42a35c5750ecd51a63aa871105a220c43c15467916a1962a32c6fb240d518e17181c0a8c316049a8545f8af64d42a2ec57b239511ce23985570b35516e3458780a8b3) (q (ReplayFast.packedGroup 6 0xee43c686fb22921bbcaab532187b20cdc1a396d32641594637d9650ada70edca9e5321ac622d245828b45162a0b4438883af076e075c93a817915e60c64990945aada30b44b5356cf8bf61c22b66c58709fd5b2e09781291d955b264ac81dd14695b1e4ae81dd14715b160d181d68de748d4379856aad8712642488450ad83092c12480a30c715afe5cb81dd19f95af65ee81dd1ad95aee1a8820301320922b5ccd6b03ba2f6ab5bc6f505b95ad60978f7ead6749d46675573845655cc03c81b0ad63161427e5415872a4c922acc559282959fea5c8365241d58c693a96b1058258c4b3f41c98b1605940e45665830a5992b58d6311ad607745ed9571a50655c2b31c2572cc558c699391e52c61553e2c3839d01b6553ab57c3b703ad565e32e9596abaf05e443c41c981ba072214bd2190eaa575c14b56ad87021d9ab45c4671aed15661c392192d16156491f56ab8b0e4a7218ac28b062958569a09615005d4b6631092d8ad530d4ca2a56a784ae0e0c1b1563d87264c92acbc6fb0ec5232e46586492ced364eacb8d931956197c6d25597ac7a196cacb563dac7a32a2a97c39f2a5d5a962a7920aad470e7c1bc56a184460d2ca9c567facfe333ab4fc1a503ad5a7624890aaabf318ccafc569b8bf219f2b4cc4912add57361e28759248249ac33595cca4370eb490d4cf5ad3233d467e5699867e0cec69142f185a20bc2b4bd4b90e5952f61e0811529795a5623c9234ac0f1c44b0356938b0a49aab48c6890efd5a3e33987a12cd15a361d9943cad170b44b3956898dd2124437056878eae1614274854327ce14b2b42c38728d55a0e0ff809904a55a060f681ef049559feacd82b91ad559f60ff80df050159e63ab858908b615ac91a867b09da59e492d567b808e0392b3cc0df019a0644afe56778b761aca923c3b7248d59d61c883d6ace71d5438882968f731eec0fc46fd87c21ee237cc6f90dfa16e2b38c6170bb159be2c292b6acbb1bdcb2e566d8b1219c4a27566b8f2654da67ac33d19e959a62c294808f7301a43dc868eaccf3dcc1b9933caccb0b6499e464f89da13ac16e429d853a193ab31c3ad0d16164c9515661875e1c6c9919252a4f717dc93d47c38f8622f2b2fc5f5042159760fa82f0acb748ecb2cd24b282d595e2fa8280acab135424256538be61c22b28c5792821029e141827f009e029ab27c4410a595936013801b01c9592e027804d05fd3526b2496071a91592638887131b39591e1da926cac8b178c0fd464b8c96128ab21c72d22955906014801d01c5571e10195c6901b203402582feac7f227c348563d8cc236423edd2930fb557ee08a954908b61ac434a849f2bf612fc118563b88f61a0ab06c1152c1955c6ab88c85057e35aaa3cd479054d17362e685c50e5d51ce2fb867e84c30984a39563983e207bc152480d85fe58a41074277901a09dab1bc5f90cfd1aa635486af0bb10656b199346832306540c85635ac2601e41514f9d9f3a3e8c3a18fca9f3b1ce439a8f9caafb1d6cabe5633809a013c182563197e20afc6235613ac260aa2240c5890ce21202aa3d56f0eb2551ab17c86b0a21575691a95d4ac5b492caf447f3ac521fcc17f562985fe17ec181561988b65862ab4c2d32ad15626ac49629199d58ae125825300de4a1ab14c2b505623212b13c5850ce21a4ab12c7572a55058e0b19340852f0eb490c881f052e20b2ae4c3b92b91588e22d958aa42b0edc90a56218c421caab0fc6230e5558761db9244ac3702c41bc56198986127c34e866708f9585e2b3856309fd57263cd95c8abef184cafb561583120752b09c6af27be0a8a17bc37305ee09faae6c7572a7603b430d95ccaaeb55d4611545b875a516a1eac3b707a9584630f86b2ac1f1dec3c686a72ad9583635282a6ac174d040ea560984961b641ec44618cd211842ec56078e1e34f2b02c4171e85580e24c8530ac030b4c1955511aa2209f2421c84303ad05c61cb817101b6071aaffc8bd2432494aafed34103a557ee22d84a2abf318bc2ec55f78c2a1e42afac37304f957ce3118075045d57c64679252abdf185439555ed889a1902af5c543036957a61d89416abcf062caf39538aba3075cae881d8abcf0cbc311822f00ea074aaf2c61b0b8e1caaaf1c82306354dd61049374abc301bc9ef533184a6092c0379330abbf164ca1c55dd82f2075a114c079045123061e288c0abb70e043b255d98d421e42aebc5590f0557569a081d8aba71614349545b8e22516a14bc2970f010a161cb828505fd57460c1934086bf0d7c17f464f8c9e02c2ae7c34505a65532ae6d235256d1ab61e186ad054a188cab755c58b0a0e6cae255cb859e5532ae4c6a10ef549ce3c99272ab8f05ac17f48018ce22002ae2c7050d25570e0358073036556f635295bcab83157c2b28482ab7f05bc16a95b0ab7b0454a5955bb831a5522adcc46d221549e63589278ab6f19d498a55b58eba097c1bc400b8312002aad9c06b014956c60c1935ca683044c9a055af8ca61bdc9ba55ad83fa092aad5c1b9036a01b40525547a966116c089954686bf0b3c416429786be0a5c18b55a9917e1d9a952c11125490c2610383089193209c46455a782de0bfa9e9c4d527a5557e31b955eab4b0cf460b55a3912618aaad0c18b2a91567e0b7830491832304acec07503b1566e15a82c119d5) (ReplayFast.packedGroup 6 0x1e8c3bb52658af2166c932865887e752fc33e875d07e55ca61ca87a307ad59e626385a6abb70d3c92283d907721e9a90ac8b52bb53e1e1c8885a8e3f0f0485581d703064a92008c5731f0e2aa490a9729002219c433d8ab3057a2a82008c5731f0e2aa490a95c5154a0cfcb3c80112e5215b42ca84c3097e2acc3d78aab0eea14f431486f724421c7ab3cc5731f0e2aa40089729098657eca7ecab3056e2a8a7c3c57311b2237490a97290ada0e5433b94fd156e1e5ca4087770dfe3e1aa7ed4fd242a5894b9455a1872a1e8440054fd8ae62abc00897290aa6130c55994fd287250ec55195a1154d53f62b9921529fa2a84b94801109862acc25f8aab0c521c3c29c839511a21ef43a7833705664c3455154fd8ae65ca400884c3156612fc55586290e1e14e446c9215001a1bdc3a488b12432505ca1d83a52cf22a9a008c573242a5ca42b68011154219eca2740118ae65ca490a8011155253f43388ab3072a0acc5519487153d53f6b94856d289d004690a97290ae65d9c55082bd055e2acc5518a9f0ce253f43178010aecf5ca422d92150ada19ec23e5765a4422a9abb1c62f0dc553f6b9492150ce215cc2b688dd11b253f2bb0c271000953f69e9848508ba159422f92c10a060034a7e575f8d56126a33bc6770e061a4a418c75504ae20c4a1c549f8b0e527aa93c6dd2a4d0c7602e831caab700dcaad5665869659929aac35126a956c60af95b0ab2b15c4aca55238af6520a130c0412a45043e0878260aebb00dc00253cbac724f2a417c381105d4a8e1d792a2a8d30ebca34541382f2504abadc5c10c7d5d661d78cbaa6eb17cc9ba57578a425d02baac3ab07520e9c66357539e6a10a47af575187161d92a76c3e929d95d3e0b5820705fd5d3600f801501d5061e0ae818683a30744ba5c4d12e93041c0a25747a8a22b5aba2d7030c7d3b2e08e811902463b2aba1c569093d3b26099812d1d915d0603d840eae7f007c00a80e2ae7b18942ec57399e46105c7924461a21e106488e425f8bb2097c2305737ae325c6e79a971b1ebd07460e881950b2a5cdc36795c52e715cde0e8933903a206542ca87ab2b8a1c142c286dd2e6d5cee2dd840eae734ce43d55737893e15940b78502ae6b0e6c34957338b22510ab98c36d06ca0c02b8fc1ed2e3d5cbe2c68692ac6758cc98a572d8ad2126ab95c5710ade30eaac9c38f261948562b8857315690746ac9921503a12ef625784b517790746a9f81152b2606542ca87ab26660e6cae287050b0a5c9c332923501625c24b81935503a15ca62b9856f1559564e0ca8595022a0d3c1a887ab2e4e2aea9bec43122b90746089810d2682564c27681d126f95c9e33995c4ae4b242c2538904ae470fac2e985c90e5614aab87c4b5094e5c3a184c397040e0c2417b82feae430fac2e985c90e5614cab8cd71922d610648cc571f83e209fab8ed7191e6a5c6e20b8f44ae331094218914eae2f17e434257159676129c5995713ae262dac15a8b64ae270aec1588b7eae2351ec9d98b56ae1f2ab4b86c1e1163d5c16138826f1f715bfe2f985f506015baeb758b1eadb3077c58656cb8e222e9217bc39705ed5a964b882bb12f91c7e55b871f154d55e67658f5708da3ccaaa3c1352d954f4e2c4847c8e3f50ec97687508b6f162c23e4195832a42aa1a1c35102de5a920cac1070329061e2768186832b55e4a9f96d90b6e1a84261845b093601dc2c187592ade551c27b96ff254e4b0c9e98343032916deb6c95790e3e1b7c350956f022a044c904835104a2157631185b70ab91c7eb6c871f24130f14b4f471f8d4254fcabc96d92e0a53acab78115021a0d442a195bf2e064d04b5d93552e1a230484d86230e0e482438f570383da5c0ab82c54f2db31a84abc835102de488c0da8099078a55bca5c92212e0a5b62b86c1770406014ab80d6e311f6274415889a4adc75b8c47482af11c55b8e15d82b5133d592eb2580ea9aa314f46a85579a6425c32069c0d3005d1c7e3ac82d3077e1e4438f956d2af25c0216ac5c30ba21a120bfc5f902fd061e16a8186a9a316eca6852cb85f25b8a5e7c5710ae615bc5e744f789ee4b2ab86c79b2a7e5c22b85d70b163a077c5d7570b83c607845555709ae122b040ef8b58ae13078c0f08a9eae0f55bc1e2823103ad5c162ea85cb0e5d55e61cb9578ab7356e48935599809a5662b81c1ef04914e2e1cb938aae03006c07556ffa7ce1884292937eadfb0124acc56fb80e2012c05256f9809656ca9c9c75905a64e4ab7bcb0d03be2e7a0b1c16b02c55bd629181d6ade717fc31556f186e60da418356efaa6a0d44a03537d85aa4df2292c52527cd5bb60c685490a5901d603980752c015bae57782af15b55ba605c8b6aadcf49a49dc56e585623332b6fc4e9253a121c2964abb95765b7ab71c2fb0a01357e2b8856f1abd564e920959306f156b61a895acadbf2fe4b718beaa1f30a5414890f895775b7c55d553181ae54c2b71c2b115815b862af8152adb715942514abbadb62aeab6fc2bb056a2f9ab6ec58f0a211da61c58768adb70abc55c56d9831a57442e985c90e5d5b5e08394ba8d53127c2b584eb0d515b5604e8144acdf0ef4a9e5321820e42aa377d6d30dde58c456446efada64c84b189221162a2c1419d8b050fd61a9c355891712260ee43c686ef168e0e54b3746ef86a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c1b583710ac61d5c3ac872707a20f346948eb30f521eac70188ab0dae3ac42d3870f0a7e3482701ce4d06ee0dc41528ead05264e02393ce4d1d060ddc1b88375065a380c393861b054a3ab41498e6106d60dc41e883cd199a14ec0d28e9c9c071d6c3ac8729105739cc29184151d39201e12282371c9a20f474182411cc20dc41ba832b1c460b241868807105639843ad836b06e21d5c1e883cd277e349c16f86fb2d9e3aba41ec245046e39341208e03107a39347308e23061a0dd41b8832b06ee4e8c24c82a527014e8e7268e611c460c341ba837106560ddcbd94e03848a08dc72682411cc214a4208837706e20dd41188eb1065a0c3c70193a32f670a8c9c0ce6106d60dc49c053a39c06091411b8e4d04823984294841104623ac4187837506e20cb41bb836b09320a949c0c3d1079a32ea701c245046e393441ec2931c0514a61208237048a0dc41ba93a3243a20f47308e4d2702388cbd98e830a521fa42228eb1065a5f2cbab57b3907a09149d18237270e3932294c83d048a4e8c90e82411cc208dc72693811c461d6c3ac97b31bee0a44030929f04324c3c2fe830b0a523ac2bd9c245046e090441e83e7274648747308e4d0eba15a42b181ed09323ab4305829304365b0c18792d91d615b0e2b185672fa14e0603282c9061a0a7c74182191c075f34756483d907a37fe1b881d6907b08dc12097b3112249a441e85fd0c0a380cbdf483d84824e8c90e875b0eb220f49c090af043e0c2c6ff96c30c4214a62948732ad874b3c90e829f043e0c2cb61875b0eb25f24399861b10163a1abe4c5070a461004bdcc7471d015b0e3ad87591cca186c39985070a52100472d4dffa746487414f82411bfe37b47328499270e396a6ffd3a3243a0a7c967930f1bfe3afc24c880b1d154e0641e823727464b3c9c093011c8d4e0611b82411c865ecc448926927025ee2701c23707ce1d743ad81ed0bb239142fd8e5326c20674701538187ce1d742b4856303da08c496c84410bf217ec7228e491c9e1794729483d848a08dc12093a32f662244934921d0eba15a43ad85630eb207b4000883d2f920f9c31087e90a5208c496c8733088202842fc85fb04020c2cb618e452702394ab61d0af04360a2414996c31bde4e046fe56c386d60dc4b6186e31d2a0f4409a94e2af9308dc120804b03da5f241b5837107a20f341b880a3144e574241ec237048220f4be497b900d21cf474557c99cb601a472148cd9c9201a473f483d846e090441e81a5119a0694be497cf1cd15f260d2830f0e8e3a92bddc37103b120f611b82412746487441e97bb215e37fc39e8dec907b0dd41b8823704820cb41bb97d3107a5f22be9c2372fa6395414984991d7d5f4e12081a52f9f1cf439d8e5ea747223c1208237048a5ecc7308e4d2f9e3a0cbe993a3116e3a740d28e22afa7091411b8241111e5eccbe78e832fa644bc72657d3848a3ac4be78e83046e39343ad875905263ab49bb830b115517962f2846707dd5f3e122875d0ad2158c2b381ed07ce5f3c75892d90fd25f462fd84fcaf9f091411b824107ce39843ae875b06e20dd40f6870b065a5f2c2ec85fb0e723ababe6c291093237dabe5ce4d061e0ddc1b8861d054a3ab414997c9814632f2bd9d7b32f871d741bb83710eb25f0c7218e590c0a22249578e650d6a1b2430e86b3251a3972be1c3e70eba15a43ad856303da5f0c96c85d90c3a5f2439e8e7aaf932224be3c73d1d7d5f1675a88891ce95f0e2fc85fb2f8218143a18e52af8308ccbdec7431d6d5ece1bb83712f665efcbde828905465f04be18e471c8a178409584911c915f0e3a182330eb244bc7428e6d1d124abc3a386c91d023a34a938e7eaf7b5efcbde97c19cb6390c72c85e102563974248923d1bd95efe30186051c8d5ef63ae875904665ef430d86b30d6a4abc73a95071cf95ef63a182330eb21cf473d80091d863a2c2f0874702563a9474c95271d8d5eee72197b98e7a3952bdbc7470e7639a2bdac73d1d495ecebd98e87111239b2bd9c6032f66399411987431d6a3af473b87590bc21d1c0958ea11d2a549c76057b391124f5c72257b1af6237c46f594dd1bf55ec6967921d215e39440448e46af5f3a0c73984191b85177e2f085df1cf15eb6308929f243f487ca895767872a5d9a7dac06f047602927d5cfb5082e3eaa408c81105895eae13881f8af535ea420b84211f4d5ea67d2842d1f5d5e9e08f9358af4b01841489362af4701bc025823701495e86138979d2a255e7e0fc979d90220b32bcdc59d0a355e66bcc8b4b0cc22cdabccc65f0cba2ce2bcbc6130c3e0932bcac0670a1e100a9b1c60526c55e4e84d848725395e462be9350a537116c94d578f8072179c7855789889653eabc3d7872f123d42bc6c49123d15e2e18586eaaef75dec8cb915b084e468abc4d15b085e468abc3d7871ed210648ba5787882a108c7a052e980d20a4c14f92e905895deebbd917508264702bbdc3f908365deabc2c03701095e0e02d8084af03219c28c52fd8c224bf244ec46d007e227445d577fa246105488b577da2321054885577ba2d210548cb5779a30610548d7503f85da40fabbbc58309055dd6876841521c15dce0aa8500aee315942b084fcaedf5dbc59784a7166d5dbe25a84af1aed5db6ad984a2aed712cc25c8b2aaed342a420a9098aecf) (q (ReplayFast.packedGroup 6 0x37243a08dc10eb61d6439a8dcb1b9a4f5420b8dbd2fb7188428f8728a7ab1d6c3ab8759255e222435a8dc70f520d1c455532f99c21412318c4bd0c624f54212805b265d4f56318880324d212f428293d519c2177cbed8e790e8239c2beec5e12fb553b63a08e80a7ab14146708631243a223c404936f100649a425e85df29da4f5421b84311cdd4f56302862b27aa1b2473753d58c0a18ac02d80392a1602142588e7f1c6a04749ea8e94a9db14146708631100649a425e85df29da5f6e21893b8a9db1d5c3ac8e6d1cf21cd473e8e7b0b4654a41a387aa8c63016c25e8631086e10c421294ecaabb1cd475f54eda15e0a7ca768e6d091a39daa76ce951cfe4f5624c8df28c6314143ad87570c6212f49ea889526de53b401c955ca9db016c25e888f053e42bc73b8def09324e1c73653d58bbe016c14f90af0c0a087c185862b0d9253b439a97db00724ac415c93d4afb71d6c3ac8e7b115639daa76cebd1d2e12446fe53d1adce2242670c75b0eae18c23ecc62b0fb25e0a65bc133011518c617d96ce897b5f6c28282430a52370c726805b00063a440998631097a3ab424c8e8327a200e473944bd8eae1d643058293053e1b049f58805078e217c25e85950f563aca318c505048614a46e18e4d2fb6000c748875d06ee15a43ad83710ac61d5c0f682a31bee5d0c24e94ed052218742ec8e730bf217ec1028eab289e3abc2338ce10df632da001c05b0c623a0c246848f1d5a37dc305829f023a202481c936f000518c69eb923d0c623ab2bedc505048614a46e18e4d00b639ccbd7803908563a442468ead053e20249b7848f010637da9fcc6bb02b1288e9eb8eac8fcf1aec09981588c6312446fb45058a0a14a41284505afbe14a41b883750ace07b42fa96710a0a18bc30a8631065a1f9c51185430a55288e1b583710eb25f641e98a231a6a34b47f5c70f1d8d288e3ac833d1aae1c4476347e783da17d4b3897d91c4e3a32282c1ed0bea59c43f397df0a0a14a43ae875b0bb2288c73680391fd610442158e7f0c724e0e36f8e8c9fd71d6c3ac93f91c8e3a2c9ec880926de5572511d38300721064bed8feb06ea0dc4196875914465f7431b8a610e222832beed7d91cad288e1878a230e1e4a827f5ce550c223fac31b97e127ae3afa7f5c6391fd63b1c14986d31d7d5f6e3ad875927f14a8695092fca7071d6c3ac8e450c225f6c73d87290e56141c291830b2fae1bac9c194d8afb73914308837106ea1c2c9ec830f065a20244258759144601743878e7d08025f6420f86df1cdd1f9ebee97df0a0a14a40f68dc30bea59c46de87e72fea36ea3f3cdb70c2201a41bb83710eb20dd430a8613065a372c1528dc7261e0c3c14988092fb6212c3f357f5ace236f46db875b0eb25fd46e590772fae148c39450778c2201a43ad87590e5241dc39557f59b7a36dc18793771b7a10442098dbf0c725fce36f8dccace31d743ad83e72ce15fc63ae85690ac639ec73697ef87ce4b62bf6c7470e863a8abf5c7431d2d5fa63a18dc8afcf186c6e357dfafbe3962bf2d7d91cd55f8e3ab87592a4a5f3abefc52904a214a46dc97df1cb6106472197e30c265f92bf1ce432fc65f969eb8e64afc75f843698e6aafc31d743ac86b3051244babefc75d0eb607b41f397dd1cc217d4b3857dd8a52189c12857d3891a371a423c431108d5f2602d83e70eba1d6c3ac81ed0bb217ecbe497d30e66147c3ad87590ace1cac29757c9af921d6c3ac8eb11ce63abc3998039010e147c3e38e9d24d24f0abe4c75b0eb25f247588e730e6610bc28f8e9caf931d6c3ac8439086239ec73897958a3e1cca70cc425116f10c4736450586ea0dc419585290ace0944bea88b70bfa18bc30986170a661414bec8ec68a0b14141b8837506565f2470c837706e20a943ac8e471d0e0c3cbee4e1986ee0dc415287592f2a386472883110a1e5f6c6a1868b1a7d5e563ac930f061e202442597951c4a5f7614997db99821c3c66357c986ee0dc415283750656390c70d8e5b1cca0c4c28797c89c4f39f420c8dcc916f07b41ba8371065614a412885f52faa1d743ad85d904a2159c1f3853306ea0dc419588b71c4e5f6cbee8dcb1d16106473d57dd8eb2284418783131c355f6e6db8e470832391245bc3e706ea0dc419584110c6e22dcbec8e570ace0f9c29987591d8e0c3c508ca230e1e2842becc36b06e21d5c3ac8e6987a21ea245bce431c36396c45b8e689c4f159c1f3853306ea0dc41958759141a294c530871b1cd239541868e26afaf5f5c6e08e81083239c2bebd7d71b76108c73657d7882a10bc6de57d58eb61d64af757cbaf9639c42148e8eaf9b5f3472d57d38e863b0abe6c7431d115f2e21684331cdd5f261498cc0af6f3a6439e8e5caf6b39ec39e8e588a5314a46ff57b39cd61cf47634529834a14a241ed7b7107920ae2468e6e8e4f0ddc1b882a506ea0cb473d8e451cb239dc18786bf05263312294c2410a52104441582310e4e20f441585290822090411897b70e4d20ae294882b0e4d4efe9df841d085239b29dfce7f082e39ba9d1c371270304ec0ec483daf6a397a415c1a5100f201c20b84211ce1201e740842d1cd91c9e2948241046e09143ac8e611c9a20f474180690c22201c393830b061e3ac4415861b1d5a0a7c404884b0fce1cb2415c75b0eb220ac39947279cc2) (ReplayFast.packedGroup 6 0x10546eb8def1c8a381c01d80a903d60a4437e4333844209ee13d83331d02104c7474333884e105473f427b9cda39bc20d8e7084431044110840904f6103401a804b00e25bec1f383770ad20dc41ba856703da22dca96848d02760aa4059829b005e36c4b7e818702a60ccc0d184d10e4d36c601a837706d6082c10885f9050533ce0d281ab02a522de110840904f61034be581af0fd25ed2206c4bd1ce5102611084bd1ce6088421c875b0eb239c415697db1cf50ab639e87351cb2338473c42998e6a3af213dcdbb04430f9c3ae875b03da08842ec840d03da1d6c3ae83e70442176430e85630ad24b64a94827b085210b42188411006a0ddc1b88759116e36fc6db8dcb1b8e102424782ad1b5e0a645ff870f180d08e61528238916f07b43ad875d07ce176430e9529006a0ddc1ba856700965bec1078267116e06940d58153005e50dc07f48b7822e3a3c750813b1bea392c35f806102b116e60d581af0605088613d8429085a10c420885fb044236fcbe58e97035e1d0c72e42218bf617e42f083df091e22dc02a807b00fa01c46d98db71b8237146e48daf0c0a12346e38647053208849af8dca844307ac37683130b72212411048b78bf6158c2b392e10b76103c24785fb0bf216bc6e08dc90a3e1cd46e545af87ce00d41bb856906d607b4a9680b3050600bc0c3820a84f712f4208803506ee0dac1b8827b1b865bec2d785f90bf63aac75788b7091a04ec09e84d11d5a37dc6ef928d050609cc35d829518b922de755856906d60dc42b183751d2211f421384671d3a06940d581af0fd2388c1978e0f2c523984758831105d633ca2d7c035097a09ec6e1841100e2012cb7d83e70eba15a43ad83710ac60dd40f6952925b217641088e4d1d6218742948e91084e3a740d281af1c460cbc73083111c0514a60f582df07be0ddc2b4813b027a37dc6ef80b300c200bcb7e81490026383a25ec1ed0bea59c213dc42b046a3a4211cc29317ed08d624797ba840b1d6c3ac86212f29022e48094c3213500d61bb837106ea14a425e8239046a022c20880350c4a426c13d85af1b8610ac2178e91040a3a722d7c411213618941bb837106ea10c421684291b8208146df427b8822426c312837706e20dd46dd8e73086e10e47378e71040b4a34bab851f2a2d00d60458035097a08e42948dbd116e3a0a045c035097a08d411c85af1cb63a0c04582051c09022e8188e6704f612f411c80350b5e3a0c0458e7f1b625ef4743962111115ef63ae875b25f25cf448e84cb14b15cf636b8e8ca603289c27088fea063399c04580350b5e39fc25e82391d061d743ad87570d6a1b1435f8e851d0e17e433e94d7098a12fc4824e67825e36c2702c75b0eae1d0cb678e888b5f12f411c8235011607b4a9485fb0c4a37fc2d78e912fd639722d7c5630ace1f3427e435bafda399c3a08e5e84f700d425e8235047207b47368e591ce654a42fd9300811700d425e81ed011617eca948e6d03da12f404585fb2a5200d41ad8e8504723a0c6d881330eba1d5c2d7846508d21a1413d8dd88b5f178401c92d12f7a21021adc4bd047200d40f6808b0bf654a474186c9094a14a43ae85690eb6158c329847d08aa39b42338a4f1aee4be4371408b9b6212f411c81ed0b5e0d6cb9e95290bb6022a430ce611cb2381436192be811704cc36388610976022c233936f206239ca430c8612f7b1f3c045573d86b6194c2d78db1006a12f411a82391cb63a0cbe081332c414e6601c9398ac4322549ead36f01150d6e9ea85af1b6212f411a96210bf2398c73a97c106b62242b10d3d5006a12f411a81ed2f9a54a63ae875b07ce5cf29eac035097a08e43ae875b03da3a0c75583e70c4a54a22d7cdb1006a12f411a82390eba1d6c0f685fd0b5e4f547418eab07ce54a62fc85d8a7ab12f411c8235006a36c42fe852903da16bc9ea84a50eba1d6c2ff94e70bf217641f384551d0e29643678e8ca9cf5ef473153d58d9200d425e82390eb63a0c75586c107ce17e4a6b8eac8b5f1b1c2d7932f9cb239cc980c7431cf116be2d7803908ce4b4441d885f026612ea6d8c035097a08d411c85290eba1d6c0f68dc31b7236f41f38625265e176217ec75d0eae58dc33e827b08ca36b401f950a806b00d42948dbb260212f411c8dc30c0608d46dc875b0eae1d0c6e48dcd2d9e0bf4bec8db10d6a4afa997c5fb2fd14c0625e82390a5200d46e1831d882e36ea01ac3f9097a08e429480352f5e0c723f2c73f1d391ed623294e6863b12f411c803500ba39cc01c93ef00ba1f14967831d1d621834980463186d60dc41fec5a307a24cca18ec05d0a0a141c1fe4035863a00d21add2692fb900d63188e79084a180c02e9301109a212c3e78895010e1f9411980351bae39d470382fd06b51cce3ad87590c460ca43994631897a08d431887431cb118c625e8235084a180c02e87b50c6114163ad87590a0918c630192af0e861ad4bf245058c461ca225ec5290a0a12f43188db71c8a395418e8e469cab4cbc7258ce11ca64d7c39a8e54a6bf1d6c3ac97daa65f0f9c3ae85690ac607b439d8e5525b217ec3a08e5291571d6c3ac96208c634cbc447921d0a52141431884bd19c2372439a87411b963704455830b06464d7c6d948ab8eb61d64a9488ab1b7a0b2c6e3532f8a5218c46dd85290a0a18c425e8605265e))) (q (ReplayFast.packedGroup 6 0x3aac000812a8b6700d490088710b722334a8185b31ba9233673187431d5521c601a8eb72a063792423c5e10bd63aba2dcc035240218c40d585b9108e540c2f58eb6908f004c01a85b92a06371402e8039277204cc9dd46318bea004c01a875d0eb61d5c3ac81ed08ce30ac4c48c3d0a82152c2ec8c370c2a18b438787a71d8d05d601a82332402159c2b184fd00a20224105801306ea07b474b85eb0c623a442fa81e52cbe211c0ba8e9310e211b46ed81ab1b7e017401c93b910821f3c0428117023a58cc6f948718eba1d6c3ab8759185626242a585d91d3618b43d346318466022410586311d26180c01a92011d2e17ac00986c50c560006448888f24d24b3c00048478bea1d743ab860d0cf920e61e883cd184e307c33082cc8c6300d49008e970eba1d5c2fc867d19e6397430687431d21183636c8e9a8b7317d4009875d0eae36b46f080390cfa1b3409992e31bc516ce3a18dde88970fe4b9642338112382c2d9820b002600d42b185670a06585c2fd844b0466383a2d9c03508ce11a470895031b9d112e3ac8c2b187a150461b88150e1e3852119c75d0eae180c1198dcf279a1ad4361867d1c2108ce2f08013006a540c708846724b208ca044c0890a6a124c04485350293158c2b384fc811316cc044814908961d0c72f444b829202242d9844b0b6618c2225c7431cd505262dc81491d623a743ad83710eb2112c2dd96f50e51112e2dc81491d6216cc74e8e730112004c01a875d0eb607b4306844b0c4614142ec85498a922612225ce61002600d41b883751c9a211c6e1844b034a388c1958838908f01a401c939f243a0b240d08e228c1b1bdc3064089908e05242d98e9d1d5e1d5c3ad85b91d6221c475596cf006a480473980131c1e010c2f38f0b1076204c41b92cf06d60dd475985a308924ccc36b86b5078e3ab444e80891bbe37dc3f98267058a0a2414995f31c9921c63ac95271d65211e3ac88470bc217742ef8e711cea549c73e484786e2211c448888f112a49a4967936f119a21c473c89812d3e37224c0c60329fd21c696785b9002600d40f685fb240221c473d8e07116e112c6dd805d266d22de967875d0eb626142ec862310163912438c01300033c2c0008180908f23343018013006a0dc443892010c561ad42248e7d1c2e010c78588410f9e211cb4f8dcc908f01744234871802618ac35a84491d891bf61b8969e8b671bf42d947158eb61d6431183210e551bf667085630ace06b428145b38b720fe400980350eb61d642b38e711d4a338475185b31c1a33cc2dd872926321caa2d9c3f90eb6159c3ac90850b66392a306c5630ace140a2dcc7150dfa052443888b719c218346ff81a50b72178439a8dc91822223c967898098231ad4009862a93031834a7f45b9829237fc01a81a519c218341f085630ace3abc6e185eb0dda260441b850319e616ec2fc92ad1d5639340f588870c8e3ab436b85b8930317ac00993b890e305246088e9c8e2b052438a97cf1d391c560a48ddd0dfa1c5436b8eb28e2b37740a480350dfa36cc70281a51b86004c7568eb30dba3aac2f38e030c8e13244c08e190c1a0f8438a8871109653fa70cc5e70c1a5364b7388449c0b398438583f906e20dd42b38e230a660cbc28783111829380e3ac8c3509c2112c567812f1b8537766d986fd0d6a183400992af111e4b3c457873d1c360694a7f8db89b67052445bc2ad1ce51c9e19692cc8dfb22dc60887270df933ce02892e498231cd4466c4931d4522de0a48e9d08923aca393cce10e165f8cbd946fd829211242dcceb30e6a3b12224c7570eb254920a4c1490892159c2b184fd092700d49009616844338449008eb68293052401a8221002610360978ac284430dc4a9e41498bea052431e86db097e00d43204149829217d41fc80350ad211340e2831d00765be4251403b86ee0dac01d41498bea00d4bf981491b92190431d84490c2a370439b8dca829300d490084932c2d004e110801302925f5c20685b9030a389a31ec75d0eae1b6c33e45b98b72107c20c8e6e8b7336fc2098dba881b004c11081492fae36f4736842b1cfe102674681858b46061218ec6130c7909ee6de8e871d0a016c35d812f02b106163ab87590309082e01a85690ac611fca81847c830b1b7c3d341498292004c11097ae8293004c11080fd9c320c746de40b3a5ba36fc2128e7e807704f4141401386e2004c035806d03b5004e0258221006a004c2e08211082202942e493a308220dac1ba827b277e16e49b480259d0639cc2098e90802715a41bb80350822012c052801300760094110836b06ea07b413d81ab035e02cca1b87f3041502ce01a804b082208842b48377014a004c01d827b035e06ac0d293bf022e1d743ad836b06e2158c3ab837503da02cc23f80fd07a236c4b889601101a58a413382830bb219f435a8149030a104c7238e5b1c3e0cce18683cd182106161b5837107a2158c0e58dd71c8a381c72c8e1d037e0f341868b9e82933a4472488cd0c26056474a403ba9f604ec0594013806a012c20880a504421d741bb85690eb60dac1b8856306ea159c0f6802f029233cc19994fb027636c416f96fd02a6068c0c296292c261764ab9880700263a0474e8ddd1ce237d4725861321f200fc05481eb0df9004e01d8e471bb237c47368e0903d601841ef80128077) (q (ReplayFast.packedGroup 6 0x2244447926902925e3c6de4149800239b401885dd002600d40bf97891d02052441a92011c1105fe035806f2f6100c600080311cda3a1401a95031bb200fc17e8e8302fe3a1c0098889112249a4a85846500a21b74746417f806a0fc46de817f04ce540c6ec803f05fa3a0c00987570eb21b4402884652a1620ec3ea94c51be204ecb7c84d30f4e3a321f8c0352a06376401f82fd1d0617e4009875b024e0fc44448e870da2014422584651c8e542c294d2ef2f05112ea6b84bf13090fc62f080352a06376401f801325750bf601a95031bb217e4009875d0eae18f436d84652c6e099c17e8dbd07e2391c25f878e87e3049c02d97830f8e1f143e9921d298a0a7c6f884911d0d0bf601a95ec8063004c01a875d0eb607b41f384bd006239cc75595030bf2377ca9485d9007e39342fe861d1d5a0a4c1568dc3009601c422096fb0a520842156c12700b61f7cbc14031891a00c214cceb70e6a4d7c004422188824e04b7d40318532088400980350eba1d5c0188eb52a0658dc0bf81811bc6371c26a84db024e2b0a018c013006a2224448926900620ab401c803f1b8a54b46f042ad8bc2004c7854031802600d4a3781810062543214cc00103da39d42fc8233855a5fc2110c3e700261d742b4856303da0884be288890bf254a496c97c31d7e338414c4221911e48740f682211d6a17e4a948e51215e123c6fd4221912249a42f08013006a1afc1198c31087a110411085f900a20bf4232803925a1088601a8e9f106a1d041104233911e4874119803505f30ddc1b882c7a51a0a6a119c03506ee0dac1b882a504661b741418e4f2a5a0a4c9588dc48467004c01a8e5705264ac45fd84411b9905d60008e7f097a3a440ba80011cfe12f474883e70eba15a42b181ed0bf64b6467097b683031d743ab971682eb3a5c39a87411d324d7c74740f78eba1d5c366867c811315a42d940518eba1d5cb4d40018112082c0098035000239bc07b8e07240205d473986030bbe01446eb95031cea1b0c315888f11264b3c4098135046633cc17c85bb1fa6099c1638289101606047228055045d08ce1b583710eae20e472c422780c60602028c0b502ea00d400080f71c0e48040288db105f24cba0bac0010112082c3ae87570bea08cc73a81750cf903de044800104160fe43ae875701ee39d42fc867d2e5a1b3c73e40f782aa02240008e6f0416004c01a875d0eb61d5c3ac81ed0ca608cc73986030bba1b0c315888f01ee261461886e3044e22dc97c8e7b07e23912113c5630ace532a07bc001046639cc3018013011239bc1fc845501ee16ec2fd844b1cf6089c83b8e44844f39e47398155044e1d0c430444b800208cc73985dd0c06004c0448e6f0d8618ac447820b07f200d42b487570eb20fc42258e450b6716c424e40f78466000473980f7089f0ab473d43f1a59e48741f081eb0dd64bf438c871b110e313c32b8c3c81ef00041198e730bba0224737875d0eb607b41f885d90c46186c72280f71ced0fc61fc8089046611440008e731cde1b0c32980350eb6265437495150dc508ce0008089041600d43ae875b0eae07b42fa8175046639ec30a85d91332262432d8994846700d40098089000217d40ba8e6f0eb21b1c62694e90e221c3c9508e4482eb0fe473e80078da65cb2000c08904160f8400980350eba1d6c3ab875903da000402180070bce05d42fa823308ce30ac61d8989130e30f496885d9106e17f430986150c5a30e435c86551d7e1c34443423382ea17d400385e70002010c0aa8089002600d4b0b8f0b106e210496787cf29a636fc22781a526e638844578e9882eb00040aa85630ace532c00385e70002010c044820b07c2004c01a875d0eb61d5c3ac81ed02ea08cc7488467187626244c38c3d25a230e432a85d9106e1ae42fe921d1d5a221c97c861b1c9a3ac438b86ea8467180c003800100261b1495f41758002004c35a81750d6a001c2f380010086022410583f9002600d43ad81ed1d22119c615898925a2115441d804b1136083c13386630d323ab2003c0010112082c009875d0eae001c74985f90cfa1ad43068e9102eb180c95f4007800205540039616825b00d43ae875b0eae07b4a8185f91bbe1764316867c800f00040aa80890416004c2b185670a0617ec670817503da1d6c2b4875d006a004c1fc85fb000e150429f8985185630bc2ec84ad18621a7424d400799c217ec1fc80350eba15a43ad83710eb20dd4003870b025a262c6228711182a0cb497c849a825b1c2c3ae875b06e21d641ba870f0e26267460d832d25f25cb2003c5fb002600d43ae87570466540c33e86850d6a099c1f88de9025a001a1f8c75b0eb2205428287291c9a186c51142338eb23aac40a800882eb1d743ab87590c064afc35a86bd0cfa3aec7318eb50f4e1cf4454937900110006044820b002600d42b187590ace08cc90084fd02ea000401f84691856262461e83f10a8220dc9348c37243a224438785b30c62211c09585b88c631d743ad875703da17d42ec86150c5a19f400445b3802616cc31885b98eb23ac4282872d2f163932000c175006a08cc90085670ac613f4044820b00261d6c3ab87590b72211c000865308ce30ac61e83ef0a82152c9348c3711221c3c2d98eb31d621e9c3ee86e28b67180c36192ae800300d490085b9108e004c2d98cf30bf2) (ReplayFast.packedGroup 6 0x1a2435e80511c9e0a6c37182a9026604245654051800239d404484bd1d56178401d80132a1d00060968089097a0f9c01d8031094a082c00980350eb607b4a8185f900a2060433495290c3a00042348ddf1bc6374c2f0950e800307b404485f9097a00041198e72825b022401884a5041600d41bb837103da04b473a820f0bf21a24a9482a502723912096c17f011212f41f3803b0062129410580130eb607b401c81e51d5617e402881810cd204b4a9485fd0c3a393475682930559079601d803900fe022425e8031094a05fc22c820b002600d43ac85e1259220dc934921d112230f40f28051058e1ad4b7941e5811200ec0f28e4f0c0a016c10f830b0e22081400441e5811207b4a9485fb053105fe01884a50416004c01a8c2a811300ec03f8031094a082c0008013006a39b4044845502fe3a14a818dd908d230aa0bfc0011cda022401884a5007601fc22a820b002600d40a4c4671855022601d80011cda00e401884a50416004c01a81ed0bea052474285e708ce4b4441d889b0112099c0f28e8702fe1ad496941e58d72198a044c0011cda00c40a48e8508ce00ec01c80130bce4b4441b921d0bea0f7c01a875d0eb607b477e9307003a176430a861903d63a2c7238e8927b20bec72d403b80621294105800103da00ec2fa84bd1cda02240a48e8508ce5cb40bfc75d0eb6184c2ec8a6b0da63a320a4c001097a00c4252820b00a21b647464089800200ec25e8031094a082c35a86c700a23a1201dc001007636f401880011cda3a0c0f28e8508ce012c252820b002600d41b5856303da05fc6ec80891c8e4b144c48df100d60522044c031094a5cb401a8031094a02220bfc6c30bc22274937817f1d0e16c46f841e5800239b401884a50416004c01a950300a206046ec86b504ce00fc234928b107649a43ea8891298a37c40bf85b111123a1a0bfd7bf279900ee01884a5041600d401d817f03ca37146dd950300a20b1c6d686b50bfe4f32163c3e70062129410580350eba1d6c0f695030bf201442ec86b50bfa18749e68de2841f0f9c3ae875b03da39d473b85f90c3a17620f2c6fd07ce00c4252820b0eb607b424981e50e821cec75b8ec300a20604310866883cb0f9c3ae85690ac607b474f8ea30bf21cd496c8ea482ff00ec1f38031094a082c01a875d06ee1d6c1b881ed1d5639cca8185f91bbe54a42ec84691c9a187475682a502730a4c5fe403b807605fc09c81e51d5904e61b88139038a39da09cc03506e20dd409c8901041e1fa40d281af065d083e0f681392d8654a209cc03108ce1b0c32983e7094a082c00980350eba1d6c0f681390c3a17642fd820f1ca60b1c3a08e4a858f158c2b382218356140a107c60508ce1b0c2ee862b1122224c934885f0932179425d81231bf907961b881c5893207620bfc03b07ce1d743ad81ed1b86371c30e85d90bf637240bac7350e82372c9af8dc0807700c401d8dbb08ce1ae43448653094a082c01a81398dc630e201dc0310d721a2432984a50416004c01a81ed009600ec371813908ce30e209cc5dd00e21ae434483e706ee0dac1b88563027205241548def05365e947224149826e02ac98a802f02b6072a09cc65306ee0dac1418dd708d609cc64d403b80621ae43298e7308ce1a2401884a50416004c2b185670dc635dc22297d1002600c4252820b1aee1a2401a837103da54a4ab18e4d24a20a4c66f4031800205d40188653027205fc01d8e830292370a01dc0350bea12f46de844d038a0c7401d820f1d0d05fe09c817500620004009803502fe39b474183df0bce17d411081e519c238247449361106e07ac74686df0c7507ae2fe86130c2a18647438e8b1c8e191c37681eb110d08860008e5b08123a0411086150e7e3a2a110c001044217d401880350eba1d6c3ab81ed0bb226649c189950cb612fc4c442218bea004c01a875d0eb607b411089850bb1088672d837106ea185430c8e8b0e4e391a0bfc4bd027205d4009803506ee0dc416380031c9904e6000813902fe39b44158e7682ff04e40ba817f000208841f88dbd1cb61bf4bdc422184420fc60a497d2844333840008dbd1d121bf4a76417f827205d40bf822100023a1c03f8627002600d41f884572e7a30c21f8ce872e7a112474642218d8a00c20bfc13902ea00c40098035044233842468ebd02fe1ad476084490e823a820bfc3f11ca205fca7b43f192020c84aae42fd80b64d8a110c13902ea0bf4246843d0c4e004c01a837106ea399411087cd01160cac7128e5118260c44be442fd827205d42468ea10e8e3992110c6212f8d083e0258689006a15a4bb64149806a0dc4110413982ea00c43298035029204e4025807108825bec09d803b0b5e5cec107413982ea05242ff80310d6e1774009803506ee0dc409c8dbb0c56223c90e82fd058e391217ec293256105fe44892692f1d04e60ba80310026177444e8149006a2224447889f027205fc14482930536374a0bfc5ff00621adc97f413980262224447889f02ea05242ff80310d6e191c01a81390d220a24149829b1b6d04e601a801302ea00c435b888900721a240a4889526de04e417e811d111e227c2ff864706ee0dc4348848f251a0a4c0bf42fd95961324561413986ee0dc408b81392f060214154805702ff0a6c6f5414980621a242ee8001002639b444e8dd91112)))) (q (q (ReplayFast.packedGroup 6 0x1e3e1f3914f082217242e0878f231610a431c91988f1f0f9c74083f10822173c2e485c10ba61e3c3e2813b123a468c2fd84e5150e077c91a858b12c51f161f3914f01e2427402280bf07e20074014901b0f8a446c1239199215e200c9499365111a3ebc13382710fa704f43e6c0e708f6466a3e2c3e720361e3c078909d07e20a444f287c5023e24723e2c33707ce04f47d783cd04de28fc3ff89c28f1f0f9c31485dd233103c61f3914f017e0fc41229199085218148c580f1027604f480d83db1f5d03c607883e7229e02fc1f88245233210a48c5824122363a0420883cd02fa247451f812907b23ebc3a0c5fb2d2a13920bec3e71d021b148d1919b0bf6139423b923481e30f9c8a780bf07e209148cc84292316090488d86b501e20f9c8cc860502fa0f9c35a914f003a00a48d186d70dba46748cd82930c8e130c34880e711423ebc44c88ba82fb0f9c35a911b23320f34302826723461b5c36e919d23360a4c32382c52c7e203a078c13b02fa406a05fc4110b92170431f80bf003a008c20883f1014a03c43a0812b22d51d061f8801d0046104405280f10e2e04eca7d80bf000217042e49427022e105c87b8fc30c224d9c81340f1803a02fc00080230b8217241f3942707e210440528117229e466487284290c0a462ca7d813b1f5e4d9c80d40bf882217242e083e70e8202fc31f9198817f0f9c3a0909d229e011400e802307e2104405281170b9210a48c594fb02763ebc80d826f26ca02a43fa87f9243a1f5485780bf21ca06fc9ef822f209a0c2c144819d01e2419a3a0c4110b92170431f87408ec30f9c85a80048e83007401183f10822029408b85c907ce1c5ca7d813b0e82105cbd49091202200f4054826f26ca1fd43fc921d0faa42bc05f90d920b64f7c117819d06160a2407890628e831724011916b21723f0c813826f2f5a43dc40b93de8e3342e413891d88e2f1c5c8ae841723711c5e20e841322d51bf620885c92eb51bb68de841322dd1956138921f053d0fc61f386550d7210442e485c10c720f9c32a83f10d721b7cbc346b9ae32108c21c842f22a119561f886550dfa1b7c35c86ec8dfb0f9cbc346b987ce1ae4311c41508423cda1f8c3f10c451bb61f3971a8dd3173c2e485c10ba62a1c533865b15191b0e1f596b08cab17042e484110caa0f9cb8e86391ebd19562e085c908220f9c36184150ca91b0e1f384110b9217047988f35084218e479b46bd803a00a42d4858101c91ae67988681885a3d1a32ac42d0c723d1a318c5cf0b8216a42bf867c8c5712447b1462387ce188c79a8f4508263d4a311c3e70c46107c215914e8c470f9c8ae84192315187e2c794b912ad18363ac923512ba258c4b489570a72163c2b6956f0d12160c4a8860d0cb612b42cd887d110222fc3df87610e6a1b2a306c96312d2173c2e089510cfa196c00445fd878207622fdc3e907d616842b545e58dbe18e22efc06905264f222eec4110b7317242e086388b5f0f9c8a6842d231a14d4bbd84110b824d6a1f8c3f107ce16ba2d9c4312c0916be2d78f3108363cca2d7c427082a3d0a1f8c42f07e114a62bc918129e9134e3df86ca897b027c22944a187ce0fa426484088927132c21e444f9ce248d2225c3e7298111162cf9234887b0f9c1f4810709391026350849a87eb1d6491a43f187ce10d4211914c8643011c22c431d8d7e0562113c6db050108162dd85c50d0105f61e697a6810f0164043412b8c06045c0be812b083a457409e813b1f4e40449b390d9040a089c886420580de0812113c06f26e20fd439e91728257041c1fc831d22ba05f40258603022e4044113884b094222540958fa7247a43640378320825705f4a81916d0bba04aa0bec23721b20fc47d38137027a40440be915c87e308dc86c8603022e0fc420e915d02764d9c80843f1846e436491e810720210c763018117027a04ec7d3901101520c7411b903921b10c7609e8fa7027640449de916f0152180c08b831c864339c430f9427045e176c2fc828922da53cc36288132b450c76808903921b2187c03795e103164a42163c05d006e4bc2043c037010d0ab61c99260853304bc08f8ede84670e2c32e85710ecd087e9109696841f11ec8d2420b88d253ba0f5c06f026e081410581eb00de04dc02381b503de002c40b80ad04560f04b09420b80de04dca10420583464dc20f5c06f026e06749b841e587b20f441ca87a683031924b3b867c82ff311c3148c2e827315fcbb340899cd61d1c75940519d3e00ee3a38e62806b5ecc759403180b61f9a009c05b27f100060f6808900a254a42ed8001097a00ec0188013006a39cc01c846725a204cc36392f6806b000401d8031002600d49cc88410f9e32da01ac1ed01120144a9485fb097a4cbc0448051006a2404190844e80a3000404484bd007600c400980510d86177409c8e452f4a016c6f78e35093239da09cc0310002004c01d8089097a0144361939924d22244a7b8e552f8501467398e4d0072179c23381330a524b42000c089097a00ec0188013000239d475580390bc20144727812d8c0a04cc36487d880a300040f6875b0eba02241f380511d6a18742ec85fb1d6e00ec73a8039097a3aac0188013006a16c46fc813300ae02143e3926927864d8474f8e11035a539a028c001011212f4755803b0062129401a837706e2) (q (ReplayFast.packedGroup 6 0x10b420a863107ce0f6c0788e83034617ec0abc4790a7a11da02fc3cd00c6109c216841507e210442e485c107ce017c8c691190153091c31f405f87e204f409d811700c610b420a863107ce17940078fb1203a02a401f82410476427c873844700c20a44361403f87ce3ec4054803f0b820f7400e81a3035241a4827815700be052c0df81e70fc2427c3d9821128e2235a007c3f1048e003a2f2c42d082a10442e485c107ce179488e46318d3e018c31e8631001f10441f881a90b92003a34fc06307e21a7c123863c8d3f018c318c3cd0c6118f631e8415084245ea31ec3e722b610b48d4463187ce5dfa2efc5810b5116e61f5938c88f314ec031447787ce501453c444f8bd25eaa078c0f1082a108488740f187ce44742169108817f0f9c05f91510866453205fc4210836457a031c3f107ce02fc07880630e2e08fc22790d908ee5dec35a87170da61b6437693dd22d911de07880630bba1c5a227c0f100c61c5c20885c90b8218e4078841300c6113c8dd871707ce1b64bbd444f81e2018c1f880bf0e2e08fc20990ef00d2091c22782450ec210442e485d302321fd490e829f0dd64c3c8de830b237e16e4350872a889f4434209912480c711dc05f83f100c6091485f80f108f201a423b844f22ea479c08c80f50fea40b490e829f2f1911e623b83f1017e018c11f90fc88ef018c1edc411025717242e085e4823309c4a8940f584e25eb2031c44f01e202fc1f8847700c61ad407a916b204e47642f381190dae476c3048647052a55642ef8631114243dc1f69293046e5eac85c4119a3c203d60318477089e03c420b901122da03d40788417017e0fc4031860308ee4044227916d0232424409583db21b208ec88687f9258e411c2e48023033a4a421edc6b505224a7c82c8804825703c420b83f1017e018c23b9011089e45b408c827121210466301823721b24a7c40280f5a7fa55648b786d722e9018e23b80f107e210442e083e7003a00a409580f50c06105c808806304ce046484897a3042643641ed97a901ce5034b20411980c6099c22780f101ea105c8b6812b0d7a0f9c00e83e907d600a413a81192f51018e078847701ea105c8088063089e45b430183f1025618f4848869f111a1fd4967840301e2113c20b916d07e2141c23c91730a1e418c0d1873d22191a7e02090470cab06740ea463d81e2105c301841107e202fc12097a3221a43643628291253e270c40295ad102618f44ff44798ba61fd444f955922de1f748ba411988f2039a07ac44f23b211dc813812b02323f0c13980f48233104409586bd0e82478207ac0f100c647648b583f108223f0c01f846d01520464a6288e70fa20a049ff97a301ea0a4487b412b88ee113c07883f1022e04f4095916b204e47647e18063007e09cc23680a926225312095c0f107e20f9c20b97a922da04ac13986c50502270a23bc65508ee12448ed44778caa113c8ec86bb0caa008c23b85c9022a48844f29287052643da32ac477089e03c420b916d0caa12448b786b713ca1a7c14990d88d3f1724011878e8cab03c420b86550cc712448b746558512113c078841722da180c23b83f1017e1adc323865521b201a49e44655a2da08ec11b8223221a424450d827113861a7c1c88397147e0ce44ff4477898611da31ec33f058918c68ec86470bbe1a4487b88a1046e226438c866288ef1ad41f8813b089e03c405f85c908ee1b5c318841723b6476430486470bbe43dc11d823721721c64a8987f5113e1a44144863c8bbf18242ef463188220fc407880bf22d645bc8b686030c8e18c4bd185df21b118c62e480290c624db4b3d839d04fe1a7c1b796c50c7b4884b154631a2da42441388fa7050204a44734477ad12113e1f88411089e04f423d8630889f113c23b86db0dba478223bc3e90c7a11dc1f5856b0b9e17043ab836b06ee000413e867e889f18f423b80f1082e113a31ec6550c791b0e3ed80f48c7b1044318c63d0c621b748f080f1082e45d235ec3e7100e3a72318c5cf0b8219f43ab86308c7b170436d863d0c61195605f817d813a0fc2078c0bf07e2173c2e083e7229e03c4872823b046e08fc88d909d23320114214918b0f8a1f343fc87d502fa04ec09e865520363ebc362826f298a468c8cd84650cfa1dac361417d87e202fc1f380f121ca08dc84e823f2332453c214918b0f8a3a04208817d0fa6466c13889c305021f6427285fb0d791f661f38e812d2911e623c856a8fa710441f383f1017e03c4872823f2332453c214918b0f8a05f448e8e810c6211ec0948fae8c6313942fd86308f9b0f9c8a785ef008a00740149365111a5eac7d782670fa51f161f3914f07e202fc07890e5047e4664214918b046e42742f780450476446c00e80290d6a19543e29365111a5eac7d782670f991f161f391a307ce0fc48a780bf01e2439411d911b046e427411f9199004610a48c586b5079a1fe440985c90dba466c13882c505121e3e91092868cab045c09e8faf079a09bcbce936481e30f9c8a780bf07e203c484e878f0f8a446c12391990852462c1f3914f0346419c03291a30dae1b748ce865523351f163c780f1017e0cdc1f3909d042a453c12587c5079a1ad42f78045026a462c36a86db233a466c149827110225eaa3e2c3e7229e17bc02291a30d6a1b4c36c919d23360a4c13893ed2f55) (ReplayFast.packedGroup 6 0x1e9c1dc955514f248849818a170e5e1c4c92283f1951a17042e989fb0e121bec19d9146805b1d5c2eb802d003a0fc41d985852ba90fc61f883db122e58c43cb8a910ba617042e485cf150e02fc0aa8a1707d6153c2a195c50b0a140c52b8a7913f61bdc3148593067650aa1f8c3db122e58c40aa83eb0eda54021edc3db07bb47944c843db87ba299c1ed8a8d28fa25743cb8a910ba617042e485cf150e02fc1f3854f0a86295c31c8a790e5212a4314870f22f2469c8e281bf08323f2c09e8f6c87bb0f6c546815507d20fac2c483dd0a061bbc3b584c527a50f761ee89bd0ba617042e485cf150e51b415989de87bb0fa433d80d924b50f6e0aa875f07b617042e983eb0b06140caed870887b71d7ca3e895d0ba617042e485cf150e02fc1f38a670cfa1ba42a7863914ae18a48d284a9238645dc0df84191f9102fe1ed80bf07b90f6e0aa83da817f003c52b81550b9217041f385d307d61404a4f870907e20d4405f44478a1e41ca1f8c91702aa17042e996c7069e14041ed870887bb003c52b81552416264205fc0bf013e18ec22b43db87d6161427f42c5aa6a501a11bc3b3065508be25c890a82af1ca47f5412b87260e3c49e40f18142115a073d2b30b3502fe1f384e1097900ee1f494a4804715ec2d384cd004617242e08639098e4caa011c0230afe1d5c91a4023801e02fc07389050046289c0ee894b0b020fd401d40e787ce131c22840bf817e008c1f380e709be1142073c00f144e29648fe82b713b102fe01194410f3e1e6405f803b09c610f205fc3e709ba114201dc00f0b820f9c1f485d307d624145138a5b03ba252c910972329321604506872d14a627dc384856b0e261bec7614023804648cc8f8803b015315f4a42403ba65617ec3d18023098e00ea031c06314d619844e140638cb619744d9403b8b9e170433e800f14b2296c527865b1d3e00ec7554023ad5e067c2dc400f81ce02fc20885c90b82008c00781568047018c0118415084202a40738e730bf618f2073c0630a7a018c073853b14f1039eaaa80bf80be018c09580a9099a15ec2d483e907d60fd42b587570f5100fe1c8934e80470fc401184110b82172431f823f048a02a431c86d50db61b7c35a803f00be018c1f397692ef246c4bba827102320a4c408403f8152008c20885c90b820f9c31c86df22b5008e02f80a907ce00fc7368023017e28e42fd915a817f14f40314023807e0f9c00e841100460fc4031805f015202fc052915106a61d1c07840bf87ce454473685c90b82008c00e813b027a40347d280bf01ce4234108942721aa0a444bf946d12ed039e1f385c900464d94137897f0fea25cc90e8391215e216c9ef90d4817f0f9c09e8fa50276403408b91510b92008c05f908d26ca09bc3fa87f9243a204c85782c321aa0a24b379286817f0f9c8069151046e53c486a403f87ce018c2168e830152017c1f885c90b82008c00e80bf213e00fc09d809d203a25fc108942728da439c1488976807f018c216805f07e210442e083e7003a5e8c01f8213045e23fc4d480e7281e59044a380b71f61039e4d488ff07ce00740148a2d01ce02ec7d8422f803a008c052820f871e491a01fc3e700c610b4873801d004610441f880a503ce00fa0bec3b525b500fe1f38063085a017c47f803f02523ec201fc05f07ce018c216803f223a0fc41f5817d24ee0f9c0ce9069061a4884504417d803a0fac01480e502d25b3205fc3e700c610b401f911d0152017c1f8801d005217bc02280bf21ce05f411788ff02523ec410782672a261ff494a83db25060392107c3e7003a00a410789a8845f0f9c031842d07e200fc88e80bf21ce007402f80a902fa00a411782c504ce083e138820f01cd0b1600e80450bde00a4a8987fd252a0b1407383db88ca0fda162c5c900461ffc7c39286845f0f9c1f88411003a008c0528fb104de04a447381e78722491a0bec5c907ce008c09e809d1f6225fc117826f0ffe25ca01fc063085a02a41f88411004600740be803f014905f61f881a900be018c1a985b9025714f451c403f87ce04ec09e809d007e407205fc21503ea018c21680a900be0fc420883e70046007419b80bf0ff2204c12580a529f6045c09d8fb1203a09bc3f140bf866e0854031842d01520fc420881f507ce008c223824b29f63ec2054c06307ce02a405f8415085a109c8c640a980c60fc41f3801d005202a420a84270dfa091412387612efa027409595130fe2111c133904b1f5a05a4071412b88220fc4031805f0152105421386fd048a1d841f3823f21c617242e087f9102618e4bbd85af0d6a1b648c8918f052609c416240a9882217242e0863f07ce02a48a6805f00c60fc4208824702fa04ac2cc813522aa23fc48b86c1246624720abd2330c7104ae1f3914d0b8204d447f935b07b102a61f3977b082217242e0863f00c6106c2ee86d922c21b4c8b186b507e2017c122823f0ec2435c13892e880bf018c0f3841b00be04ac05f83e708220fc405483cd2ef904ae03181e70842017c318812b1ce617ec0ab83cd01e104ae208812b0c61079e02f83e70c6239b40f385fb079a44240abc06307e2068c0ab41e780be0f9c20883f100c602fc05483cd221102a62e485c10151017e0318415085a109c1f8841107ce008c00e805f014a0f340f3918d048e44620f3c3f100c6))) (q (ReplayFast.packedGroup 6 0x1026a2984a10812078c0f084d111b9102600e802901d60f9c51689471352077c05e93011f563f321fac8dd09c2252a117ca4b042758f44b7403b8076119403186b507ce0fa411785dd042616dc36783f4846722fc3b386532b1508be117803b08ca018c35a83e704661b3c36886cd07eb45a48cb91c70eda178430183efa5ae0fba119c06307d2562c3ea84db0dae1f4c9939640845f00ec03183e90b0608bc261958a845f018c00e83e9005219d436786d10d9a11fc3b680e312960f6c49642138986018a01dc3e9094a562c252843d094a018c01d86530cea084c11786cf2c7a0fd4119892303c62912119c57104661d9a1fac4a500c600ec3298675042608bc367963d07ba22f490c83f51396292c15795bd13d90fd603186890b220fc63c283ab07621a944ea423387020e2c4d4422f80c60f74344896f12d224c42c8857107161a943b38937117a0ec4a0f421380c61b3c32984a500760f74344821329ea165c0ef88bd24320fc449487d30f0a0f641d7834911ed084e25281df087a248a031c7510fb21d4438b80630eb2112a031c2130ea2018c25283e92b1600b4990822e84271d442e785c10cfa160c1fa40638ea2102403187510e2e0fd42cf85850f61018e2eb87510f8a1e243ce87972da6084c2e785c10cfe00b438b85350d1259043ea806300121f3411988e703be24c2119c05f097a08cc46288c70f7e216415f86cb0b36237448587350aae02f43b444bd897a25a2031c063152e271c32f8a708f8b1f143a847d98af60fd23eac3e92eed1f162e995568baf175c3a8460da70e1fd408c42138ea2175c1094445a95613eca4942138f8a1d4438b84450ea200b4109860d0fa7077c0f088fe8c1b1c5c3a8839107724c0c1e842138fa61f54aaa9221042618323eac5d30f2e555a3e9c02d11ba078c4a347d187224c223e6c963005a077c48e47c5a6421d42222c759088a10223d9ca110e221c4c540478f800209fa3b6c3e722d2465c20b91c688970fa41f584f309ee112a3b0c0fd2f5d1d462e785c90e311d06000837706d609fa38bc5c90b9e1c5c38cd2750d6508be117891d095e29aa38bd0ab0e3212441f3871708a51cf61c983d08e33008c016800f07ea161c4a581df2642241238bc5c90b820f9c22880a30c751bf608290aa845f12b411746ed870251aa361d76f095a5daa2f2c3e70bca52bc20b8631884a3cca2f2c3e7229a16cc8c645dd87d21b5436685b687bb0f742ebc58707e916e619f86fb0e1648521eec3dd03c6078499088dc897b077c49144a1873e19ccb494409aa76488410943dd8d4255142508a27001e14d41ee84c3145a15bc20483c52a6e1e4c0ca8a4513ea21d446388590b36163ca5c8a32892719c4a2944798ae215bc5384409894a0f761f383e90811017e2b9856f12a100b60168a3907ba51f44ae402d805a0f1c2dc96c72642245a016c05f13f611e454685dd15220eac0168659117a03c490c84bc88f3017c23c89fa81e30f9c0c681992e4100b61e6805f13f60f1c078802d0a9e175c0b396c70926245a2ebc6f70a0100b637b802d0b92170452b816f0bca0c142eb82450c7d17962e485c106a218fa2ebc3e7207640f420c8eee81e30f3402f89fb005a0f9c2f28a57001e18c42eb81ad01e1175e01686310bae0f9c3614631801e0f9c0d781ab2076410420b903c8bcb0f9c2a78457014626422dcc05f0bc90fc6252843c80bf16e454686fb0c6225741e396c7122e16e4546802d067e1964b2888c305a21ef450b805f03160fc2318c5b905be17042e983eb02d218c202fc33f0e9a1d2c29a862700be2642374c39f27511b6e31387508077162401d447982de11e225ed41714f11186339955281e312f42308f2a80bf0f9c02f80f114ad1b0e25e90408d3f0a2c41643dd87ba1a7a35ec26f03811a7e34f8a8d0b731d5c1f483eb0b711a7eb0e89fb0af20e140168875118e1f040e083b707a20e444de80b72da6245a318c70908ed17ee2e085d32a7e524c38445e5aa7e27ea2eed53f12b911de2c38502805b11dc4fd802d0baf0d444c842138b92174c397872b017f0f14a5c402d805a05541098a39017e0cf450b8991031602740d840bf82aa084c05f81b1013a264205fc0bf042617241f385d3034a062c0c68a170e5e29e438991211e5a445420c849314ad11de0168155017e28e429a85c907ce174c19f854f0a86295c53c8477034e06940c58a170e5e1c4c8908f2d0832445223bc33f07d20fac23b87570b7316142b545af8b16524225ed739084a10c4884447987d61c14225c5850a050f6e270844a842700b405f8155122e084c1ed81a7066e28e429a96c7292611de54682df0b82174c1f587090df60fc490a856d0a050fc638583e707d6075c9108533078a592450b43db87b6245a109c917005a084c1edc9fb2a7e5b1a109c917005a055451c833f05be17242e085d32d8e524c54687090df645243d583c52972488453c8a170e5e1c4c1f8420f8f5e58c2016c02d07b611dc8fc83db151a27ec37d85c10ba61c240aa802d08ee0d24107801d10b60e4c1c8895d2c82084c0df8f8b05ce3e8223bc5c90ba6285cb0e83dd07b21e6c548872b0e220fc2107c5c90ba60f741ec879b1522264404e81b10316285c3958711041e0fc21eec35313210f6e01687a107b900b61ed89172c62174c2e480bf005a) (q (ReplayFast.packedGroup 6 0xd603c81ef010e3a34a94862500de39ac0008e41006a373401b837106ea17cc7628e7d245e1ff494a93c31d524a9cbab832e810f003c03c81ef006a39ac0008e410eba0ddc3ad836b06ea021c75986190bb217cc2f896ff1d8a389c75d827f05d209c4632408787f201e473580011c8200d46e680370eb60dc43ac83750ace10942f1819b1c560cbc04387c72526421429581fa833701e419497b280f30c2c73580011c8200d46e6803706e21d641ba8e57065a0cac1188e8d0dd6200c404929326de48bcaad8ec51d5214ac29181fb102a178c759406f9cd6000472080351b9a00dc1b8875906ea01bc185807903b6395c195819b00f63a34375880310124a4c9b7922f2ab63b1475488150a56591475941db86e2567203cc37106ea0cb403c832e80df39ac01a856700de01f403c8e8d1c56076c76385330622143c7138d2c83b71d6c3ac961e80df01bc76381db11563a320edce571cd600d46e6861103b620243eb8e2b00e622e470041db80de3b1c01a8dcd252a5f5473e97dd1d6501be72b8e6b006a0c3c037807b1d1a389c9bb406f9cd6000472080351b9a395c02a930f10124dbc71580871c4e3a341b8807703b500d6735837706e20dd42b3803500d601bc038806d1c020a8c72b8e8d1c560cac148830d0b9e3b1c299850f198100d61e980350ac6159c110821180021d6c1b5875706ea0844b2940359cd60f4c29580348b6f08449a2452b8002390417482e71d8a13ec70b40359d660f4c01a87e91d1a000472085e31cfa011420b81fb0ffa4a54a0043d39cd63aa42e083d31cae07bc295952906ee0dc42db823f0be24ecc320928d0d4a1b922dbc0891d5114ae3ad87590ace16dc842852a8b6f3aa46ff8e6b0e6617021e9cea91cd60f4c71585b71d1a165c45145b786e20dd410a832b115638ac10a8ea9000239ac2b38ec70a5e1434847824b28250f4e7548e6b07a608c42e043d39cd63aa410a836b06e20f4c1bb8e8d0b9216dc76082a50526165c1e68cc88b9f00043ad875917ee57bc99845c99d5239ac2e0c73f1d8d16de30d90770b2f105473e45578b761ca22a4c61b20ed13861b883750e161c9a0a7c14f02a20d940e540d389d214fc27e40c786e60da417f40638eae1d643d4405f801e031c069402d801e033c9214023804600b47db84671f4d00b6235846d22b9008e8dd8fc508d245b200ec3bd03160d145ab400f80c6008c02f800f003a00b43e981e311b90f9e12d83e68047003c01144a3820a205a011c06300be251c3e9802287d31ebca9743e7878246b2007c00f07ce0fa408384a2897b234c42c85390b3511e62c8943888ef0ed4928445581aa09f2228c0e72875112e3cb87ea80bf017cb69801d005a51f447081df1259017ea3e805e82570ec4418405f876e0d4cb69805f094a0074016921707a20e54aaa812b11ba248c47889110df6163c29c926482570e5400e802d03be25a409589570c3e10f62b8840990ea14e49d243f582120a9a1f8d26924910fae1c9885a87b70dc4981421380025d82078c3770f1d017e00794ea8077492ca2840298f4a517a007c00f004700b400ec54d0045003e344803b003a084c014805f001e078c014805f00c61f4c4a34063889605a42fd400f8b220fac48588ff0ade0eac3c281e111a6237442c859b0a6a003ca4f890480bf018c3528029042600742c8803b0d1251f402f922107b61e1446988590b3614d400780f11296077c48240f1876e03c403183e708a2114c36983ddad8a0f621edc3b1075e273a117c3b724d9084e078843d0d1200742c8822f00c600ec48586a511d60ec43c288cf117e084c07883e707ba23fc1db81d724da248ca2888e7072259d41ed83d087bb0fac0f0949f11b908be01d84af045e078c516422f8076018c10980f107ce08bc1c983b703ae1cf41eb83db8da6068c22a422f895e00ec0ef895084275c9425784b5149d007603183dd01e20f9c1fa801d0da61154051899c842313ec17f402981e210f200ec06307ba00ec53a80f1003a12bc108401d87ea018c1ee801d07b6267200ec06307ba0fc401d80f1003a00a41098fc101ca06f4117421380c60f7449483f1149600ec53a80b904250fd61f8806307ba00ec53a80f114c2129c1fa806307ce17943699169232e10647ae43f580c60f74525806307ba267404e892903be25bc1c9924687e303c403183dd03c6084621e892881e3018c1ee821101e2292c26881e3125103c62c882110076018c36b86d1081212941ee868907ce03c40cc83f10f0a234c42c859b0a6a5c8a1f8c3ab075e2822078c591042203c401d80630dae1b4420486d5094a0fc42cd863d08ee078c0f0953f07e911de29c8a3287e3018c344887b24320fc2108c0f1071e0842204c47928a6017a108c0630dae4c92078c0630da21b5436b83dd0d6a03c4b3485c10ba61c2400e83d906a608442e483490e560f1c204947d097a2a744b48477143d12f637d8a0313de24f423bc71103be00248c497a1219510262e485d30e560f9c8fb9187236a481c20b87b30e7615248f640f180c61b4436a86d7094a00ec1ee86890b82174c20484790e1203c452589f5148a164443a86fb117a231c8fb921910b21dfc39d859a81e317042e9870908f203c4225c3eb02d211da078c1e103c60f744b78969127a0fd4078833f0df618f44ab870f2429) (ReplayFast.packedGroup 6 0x1b3c1a096111b920a840ba849c838b00046da85e10061066e01a800700ce03dc21485e10d920004099819b038a1b3c71e93d11111071621483712a7a2cba0cdc133006a001c0ab84290d921d743ac81c5165e066cb0882a10289066e2b4819a838b1b24099868d0852178436781c5006300c444441c5801e07bc2b483711d0e54a424f85f701563af43fd8e13009a00cc0eb415788521b240008569049a055c6db813318622b0c367819b820e127a0abc4290bc21b24000837706e230c436782a517f60a4c71e8dc7008a04b207bc6c9000238c42f180f704ce09bc6eb81571c8a066c6dd8437006e04b20cdce45000238c42f1836b0ac6011c0cd97a51bde04dc9a381a90395066e0238e4500024efcbe580712a32045c09b8def26b20f1c03186cf2e85055e00780011c6203dc1378dd702ae36ec023823b03d63ed20abc0011c621b241b881330d1a39b484d81d903324f9207bc0011c6201e46dd8437026600dc44693d50ff901e61b896c480cf001c01a800106ee15a41b585630eae1d6413f847d00ce39bc7188e731cea1b240f485e904e201e46498c95191a26b45f6865708d6375c07b824d1b761c5401b8e7b111a180438694ce81ef08ec07b407980f216ec7398371277e5f2cbab81d680f339cc0008e311cea09c42f48e6f0d921d6c3ab875902ae10dc9df97cb00f236ec73c80710e1204d416f81f70ff2204c16683c726661ea429f92ab0dc5055e0078e73000238c473a82710bd239bc36485630ad211f41bb836b04fe1d743ad8c8d192226ac5f6846b0dc61764bcb8dd725f203de9b68e452f4a37ba03cd3bf2f964d7c39a8e7a80cf001c03385630ad211f4000837706d609fc07b80790c0218140ab815908ce32341388e3f0e2a38b20acce990e2a39220abc429277e5f2c9af8e9881ef00041bb836b04fe001c1b88e391d2209c423386c7191a326c20986e3038a3a0a03cc07908520226be58431035e36fa03cc6c50bce0004037800508ce0fba037c6c50bce0114138828680cf00047498e3b1d561b242f7842900ce180430280090e2a393a033d2af00634ae4448400786e2001c13181d6800f00d43ae837706e2158c3ac8567000e185c03380310dbe061494484fc80cf185c24c86d305461aca018c6170ac6159c0ab807902ae00043ae837706d60dc42b187570eb2091c03382a504fe00c46e38ea11d2a3ad403784350d8e26ac07b8c90806300040ac80891c6e392c6e080311d3d056600080051c923a4c13882930d760562044c0010d8202246db8db51b8a0a4c138815998ba267c07b4089800210d409980891c9e38ec149860b00b61f7cbc240898d8215a42b181592ce218cc23e968b0111056600089ab13ae09c41498e2c82af19146ff40f78c6659c2044c0011cde391473a8dbb1c6239dc018c2710061001e01a8089030a001c0c2875d0ad21d6424d86130e31022601a875d06ee0dc42b187570eb2022436986130f4e1acc15184910b4d022601a80850eb21d5c2b4849b0dbe0d4c3d440858c821b4c36f972c80df000471e82711d69019e2f886d90f4e19fc33e827d08f6169a01ac03500de3a3403385971d5206bc7134067810a3acc01a875900ce141c0448e57047a14147f58c348113003c0378e8d010a3acc033875d0eb61d640448ec10c2603dc2ec8a5d0a0e1d6c3ac815681ef000472085f11cfa183475d408980de4f5c7464067810a3acc0378e8d006a022407b8ec10c12019c426884902b20b2c72b41598ace0562033d2fd0802395c03382631c5503de0078089010a3acc0378e8d006a0004720875d0eb6159c30980f7130617642ed8e7d2572211497e8e5702b3098c38a853281ef184c0008e410eba1d6411e82471cae3734308806925fa00dc42688490f9e0874bc1828902661acc36a8e9a81130214759806f1d1a00d40008e41185a08f41238e571b9a184403492fd006e213442487cf043a0a7cbc18ec102660ae474d86d51afd02160428ea9011200d438a8e5700de3a3407b8ec1010a3aa421080011c82178ca6e40f780de3a340428ea90eb61d642b380f71cae421404280891d5103de04484210a91021e61a8711182502161ed803480df0dc4037848f03b101be1088dcd033600047208e7d0bde01140438ea91d3604cc0378eb30c8a38ac02c808529f21f1c13892691d764b4423280871d5200d430b875d0eae17c431c844301ee1a1435a8e571d82099c0ac406f8422373474d8133033600047208e7d0bde01140438ea900de3b1c300812d0d924abc72b889521364dbc290808500b238aa108c0871d5206bc01a419b9cfa021c754803503363acc21881af1b99066e0008e411cfa01140438ea90c2e066c6e6842b1d36123ca668e011d7604640edc7fd26de020a0cdc617010e3aa401a85630ace091c0d5931a810f01bc763837106ea159c29a8e7d010e38ac297850d2136395c19a83131a5a10b42178eb3029a3732043ce7d006a021c21781a31b99021e007807b00de3b1c39d8eb3211e185c3ae875b0336021c2ec419b8be61cdc76240898e763b1a043c75914ba1c440c78a0a80f34da427e406f846237fa01ac0351cd601bcbea8ec70e721cfc76282111d5101be73580010eb60dac3ab875906ea3acc04487432f663aa4762872b0b7616da01ac079010e3a3484d80351d660224bd9851f1d51)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e63a3802480a3000c012800700a21bdc1ad405180a2397c2168e5880a31d1c0f780011c6e3a8c2f197cb100e39c4a94848d008a123c2fb8ea11bea3a7c2ff86b70c8e4ebc45092932f55001e012800700a201e46e0842d1b7501e621c84311ce101460128003000e1d643ab803506d60dc473486b5000201e43a38dc11c6e392c73885e3006e1814037812d00a21b747474079907a000472f8e2f1b72390c72c85e305fa181402d951f00de0a24732950700a1001e1b880072c2d019e1e885a70f59018e72f82e91d45015602a806318ce196c63640638cc2197468540559a1a31bc32f8d18804b0094001803500021d741bb85690eb60dac2b1875700c601e4b29807f030a5f6436c827f010a019c02a847d010e001472e82e91d2d021e0438089085639641748e7881131d5c6198bed0df609c475b4087800238c471d842b02910156000837706d609fc6068be900aa10ac73a82711c61021600797032bf1019e0008db91b6a019c0608dc880ff00d400185670eae1d6c03c96530ac613f203cc00f00021d743ad836b06ea5bfc03c96710bb2186403f82490c8101fe317808480f3172cba24063804a00d4001837106d60f4403c803500060dc41b583d100c61d5c3ac87ab030a01fc454814c80ff1b4c0c2972c80f3158c3ab87590f524ccc36f85a680631b6433f4025800600d403c802500fe00c40078e0f00020dd41b582ff2d0239841b8856307a2072c1e68b8f037e027404c8ddf15fa047c6fb80ab0016075a018c03100f101fe0008e391cc201e41738e0f00630dc4003402580f2000471c8e6106e239cc0128031181a0b9c0038e0e806301e4000836b06e20dd400382fe804b00c4741836b06e2105401283fd1d3900c603c80011c7239841b5837106ea021c01882e71c1e06747118e7300fe0f44726832b0665021e0008e6106d60dc41ba82ff033a388c739924500fe3934b00833280631d6c1b8875906ea39cc03f80311c9a39841b883751d620cb4604407f86e20dd417c909b1d22109c74e8521011501e60008e391cc20dac1ba8dc304a600dc03f83011d5e0ba49178c0d0fea487403c8e730ec210ac17c8e9080f3370c730875d0eb2393402d930f053e3ac475680790c363a0c059868f0dae0a24359407f8002094c6e18e610112021c748813300fe2b0c07b8e4d00f2138475840f7930615a4a94829b0bee513475586c71861022600082531cc20dac1b8876107a24e9a043c00104a60dc41ba808705f201e419640878002094c730890100f23934758830f0002094c1bb8371042a021c36b82391d59021e73084490fc901fe2158e7280f31d6c1b8875906ea00c6118862106561caa003c19d03ad000e01a8007006201fc00180791b85000e0008e39006e000c38a8eb1010e3a0c0448e9d0892168c35a86dd266604bc75583c704e217a4bcf4089800238e401b812f0b69021e07b82f8800739340008e39006e04bc00186071d59000e726848d0dae3a0c2248e9d0846000a03fc031000e00d400087570eb2021c07e807f049a02240ab86d70f4e133c206415786ee0dc41528bfb02ae307409796d31585022603f800106ee0dac212843102b211242d186b50dae1b74999827f078e0224723817504f5022672286050302123c044418180b604bc9f54159884a10e4000837706e238dc7258e8100b604bc24682a51d421afc149831d180609c436e8e9e82af0dac15782b717da30c436e80f081fb03f411a803081fb055c0ac80fc82eb0004719875704e209bc7428dd90dba58ea0acc1af100d055e043800702ae01e400087591b6e09346de8c350e1e1c449504157800201e46db8db51b9636f42f1907729ba5f9a07bc71506ee0dc42b3909b251a05ec18f83470a5e168c999408786d6021c01a80310eae1d649238156810f01e41b880f706e22404043812f01fa0764561810528f5021e48087151b9603f43ac808682af528c99940f7863e075a012d3bf004902ce0598e911b86107c74140898ad2158c2b38291252d019e0008db504e2371202ac2131d2500c6007800700021d6c03380311c723a4473985ef0112099c07b8dc3085604cca7c82c700aa015c02c805b1d0637dc7118e4d09320c7c0f78625250e3ab433481090d822cba07bc00104ce38e42f7804503f21ff494a81af03523a7470784272165022600380311ce63a44044842b084e370c0d78e9c8113001c0188e73000238e42f780451d22019c01a875d0eb6158c3ab8567011203dc3428465249221043dd81fb05be1c2427e40f78ac6159ca5f40898eae1d6404486b50d823ab493a88ca81130dc40eb81d9026a000471c820b1bbe01143ab875902ae3ab404480f708ca0fc442e41578d9e232c8fe8b2e81ef1ed4044c75729a24db4bab8dc325c63a0a018c067006a000407b80051cde17bc0ab8e950062022473741579cde0004002875d0eae1d6436780791b7e10c40ac82670d06232ca39846505123a5c9248837243a4ac40ab415988621b3c0008005008a1d743ab875924ba223423287f5030219f490e82890bee4ac474b81578e6a056207bc079006a001c03380f708521784364800106ee15a41b585630eae055c23f827d0d061b3c0ba85ff11124f3444892b91ba105d60008e3d0416378a0abc00f006a001c03380f708521d742b4875b0eb2055c0cd81c51b8e) (ReplayFast.packedGroup 6 0xf4c4d282b7137d0f4e15782b314750b562b8975084e702741ed426f84e21d9a078c29505263ffa018c3b701e200c43ab85c30baa1c241b583d10ac6159c28181ad09f908de26a847c81e300c41b5834f07a1028626f86868063127401896c504dd00c613780310ca6172c2e1801b004e0f441c980a1138a03c411b89bf0cb626bc31c82d50c7508de1c789a1138a0e4c497823701e307bc0f680f0846f07bc0f881f307b248cc3cd86d3137248ec4e482a5117a16444cf9219076250ec3c194a1134502861e8826f006207bc0f9838f07260f641e9865d014224ac11b8978814319742ea96812ca611342e585c3003607b4013851f0c7209cc05080e2889b1754b409653003607b40139233089a24e42958273013a038a226c01b03da009c1fe80e304e613840ef850487a725944cb968107a648cc54481df013a247a1e9c6530b96170c00d80271526197c536863905ab028422680e3090909ce13982711f1509be018826f05aa0e3c1ed83d30b8617540f6870912e20f7613890c885ab0f5c137c03103e207cc1bc83cf2e060e4c1c781ef03e624ac4bc899712e2197411bc99324661e6c4c6899b2476164445e9219247e54e44bd403185aa00c41ed96d311bd00c6920838f07260b541bd80312da60d4c46f40318036009c1ec823701c6236446f891f29ea231c3e0857911c623b42e885c30baa07b4b4080312ca609bc270854884df421c1378f9e846f08dc04e83d90ba2170c0f781f10baa25e44cb87090df6433c89e867f0d9e0a948a1829312e908de1ec85d10b96170c0f785d503e60f74b40892b12f2265c4b894f5118e1f042b0833b0cfe25ec3cd823727ee0cb22b0c9970af225e42e185d503da1bec3848549a1820b9c35e43dd8b96170c04e809f0c7d0f6e0f781ed2a390b56920838f07260f6c00d8027022e038c2e885c30ac219fc16a84c32a8e152436783dc8a9304d40f781291f1e07c415285491f75158608f813502523ee47c1849103de04a47c881f1054a3f3c2a4c29313b6077c49943db8036009c08b80e30b86175438483db0a9204a409a8fd11f72133428f45498ba2170c33f82d50a671e94bc843db8036009c08b80e307b514ae37d896487b717442e186b50cfe17543848129057e0f6c7e8452383e207cc1c883788a3f27f437d8a928a0b27e437d8a8889c3247c37d88ec89b319ec1cf971e89770edc24ec39524810be62be82f888ff0e4400d81f103da009ca88971e889327c451d96851451110e054894c884b17442e180e1073a19f4b8f440d85760b044df440181ca0a021fec09d2e0508de0f781f3046d0fc63ab83a124810fbe3d7926a87b7268437d89c487a725e437d899686ef19943bd836506de49ac2b0865086eb1c8c3c5435b813207fc12443418d461e42093cecb1d923b740938f8086672d243888b14865f0cbc898873722790cbe39c873f23c50ca6039807b0ee50c7ebcc8adb15c2196c571431d90b22092154c6231e6103ce1549639024503c61258970800300041bb80f104fa1b3c0794311803e00540724301880a5482163c3b72e5108469a482111a8a0b1c6928a1903c62c5c06780c300160bf608381d484bf0f0408281d282a30f14855812d08b60542007c3c1001d08461638d2504be15349e78b170b0228642d487a904220f0415a8cc484bf4f3c58b8a19078a210c0608c790562097a028c0510f190be626085aa85370e4c2c08eb90536072a163c3b707262864150c1d9108603da14dd6af04264ce2143c4050a5909ee24880ec84c71e741dc878c801f076400781d684bf49d4662423b813a06e211cc79507361dda11ac57f0f1a01443bd42218df60cfc90a421d8d561a9c01a40938136024c01742138156013400741cd83b20d940e642118afe0e840e58eb9032e07640eb80ab001d014630d926b0c920142105c6490c3a00d20fdc3ab0b261e1c28c41f98afa13642d541eb8dbe1902019c72f27261ca2007c00f006507a6007871e838b003c12f4163801e058a0cdc00f2b31064e00786a88323003c0c84185801e5852005c00f00150606007960a82eb003cb0c4159801e1a620abc00f2bf9052600795d08267003cb07412d801e4d02091c00f254903f6007956c81ef003caa840f3801e4f2a060c00f24fd02ce00786688117003c34d4089801e064a043c00f24f90216007866680ff003c9404079801e50da037c00f2625019e00792c080c7003c3bc4051801e4ada01ac00f0bb100be007802e804b1e9cb184007827656ca001c0350006001c1b5837107a21534999400780a2001c0f780250006019c738806f2a52018c42e889111123a8424684991d1e37d4364812309760d6c23385f71d3d018e0008e37008a178c949951303f6018c2fb82711d3d019e00380250006019c037c75b0eb2159c842883c80cf0094001800100ce1d1c7174067800e01440128003006a1d743ac80791cb201fc033806f0d6a1afcb088e6480df396404380851cca01bc0798dd4810b396400083770ad20dac2b186d70d9e3974731827f08fa09c42338c8c80df399404285ff0dba01bc73140878eba1d64b088cd91cca0a542ff80f31bda50246ea406786ee0dac1b885630eae1d649468e5d0d92082c6ea80850d4a019a042ce652e8617fca04407f8c4e00042b48db904a60be414d8e5d0d9204cc618944d1585)) (q (ReplayFast.packedGroup 6 0x276a010c29703de07c40f681f300420a2420683c9079628ec4a181bb0b1a17ec520837b072e1d4c2bc859703f20a0405a80d91452112432d88bd118e440c86287c105160a3c0e082e3105907e62c68a4103da07c42068943147617442e186530cfa53d445e921903f228d49908479148d0f2e15b85dd0b1a14ba1e4c1ed03e20a5c144840d004207cc2e181ef0baa0fac200846108860f241e581bb03c20f5c54483fd0ea60d441a585970e121414509923b220e0b4434f88bc88c30a5c200828903e60fac51a8a4108c207b40f8840d12865c7c23e8653148e53d445e9219287659bc5024401873e17fa1f5c29700420a2427190b0851300840f9828911f64a0ca9185ee85130ad40f9828900420fac48981e1250623621f5d41b28c214ba010c1f307d60a2420082b511be008446c81e11226506c297402183de006c01081ed073a0384b8f847d0bfe241c32986d90dba249448f85752d5a093445e92190f562354a8c95e90a8a2432200c1f307d60a240f781ed11f6038c4be8401073a5c7c23e86d90dba09343d581ef003600840f688d50d0e5462200c8fb12fa04bc09481350512172c00d85d503da009c2f787992442291c3958a050e2211dc26b86dd080111de0f7801b004207b47ad90f51f7e028c149964d23a202a4369951885130a2423b8a3b0bca23ea1f5c3eb0b1a11842fd43eb87d611861b2953c87d707b40f8840d03e6172c0f785d52e3e09f423e85ff0ca61b641f583a5077a1eac2978943148e2904502872b29ea1c4445e92190f020a4c14a81071ff90f5e4be83d712550fae0f781ed03b204dc126897d125614bc1ebc1e1131907ce0f881ed07225c7c13e84610ce619d4b6981f30036009c07283eb07ae247c492890711e615d4b1e87a5122650ec46788bf2a7e21d447643d7826a0edc0f7852307ae1b3c36e8e9505263922230c3912e3e194c0f984bb0bf6109423f85cf29ea22f490c860508c20ecca1e88de8c0b0ae4923899288c32464230892481e303c481a8291220907ce0f881f30eb20ee41bc447f88fe247c15c8a928b9f236423f82b912bd11de15a82b7123110463ab96a282fb0a240f7801b03e207b423b85e9072205f4001827d262a1044232849903de07b42e7912f1c5a497472245cf9c664974736445586a2173a206c39d08a90a5e4b88031134a18141e483cb24ea0f4c4cf96e307fa0d2c1a889a103de07b404e824d0c4e18dc4d596d713460b442e585d50e5e26d4389853b0e9e22c44598297117e2724206953a8c130b44b30460580620f344d2460387724c5a2fdc5d10b8607c40f6827d2a365c7a24ed3570b96170c0f781ed013a154424e458d87e212ec2c6897d13260adc2f3c4df12e916361f885cb0b8607bc0f6809d049a18e41f884cb2e91148e291803089b3078448943f187e212ec26c4461a8b623ca1f8c4bb01c623ec1f8891907820adc47440e38bf60fc41de80e30976180c51a85fb07e2179c4f88461119e0f041e289d1148e11e451d94b50b19179ea9f85fa88c3206c23086f70c06179c25d8a0505a217eca4981550b1a03844d2838306760bca2c6c5fb0742163408b80270bfe560a230c5fb0742163408b80270d26179cb1384608bcf17ec25d860307e20f042f346038bf60fc407181e307820ad44ed46018e220a5a2ffc6732e3d17ee25d80e30bdf5b2408b81e32961147e0f781f10a3d17a61da85228bcf274415c8a3a8bcb0b0415c89d081c7484407145e387560ea44f544d98036009c2f183db09b20392071c11701c651242f1c1f103da178c1ed839f04f9178e0f881ed072a09f401844bb8eae12ea071c1170036009c07180e50cf6116c26093d28bbb257c0f08a828b2f165c4f8451f8786147a2cbc52f0b2d1766b01956e8b9313344544569a8fe1692297c5c90ad2151c1e385cb0baa48840c6872b0a5e157c2da45d78f5251722e4c0bf0ad317242b487990bb115a62ee844303ba175c2e485d10b8619fc2e585d524421cbc990856911c6246448687130cba00222f0c54d2655177622185c903ba175c23e83c52442075c1cb8179264215a448684e111da1c4c32c88c910f117662e585d524421cbca9d45d78b92110c0ee9321123d174e2a680a88b9f07cc0f695a68b930f1c2e0c57b0b6f15342dac5a90a57528c2d3444d8f3254da221c44d2442172c2ea872b017e110a226c4430a8613a49a94443a44224fc19e84430b96175439789530e26452c29581ed03e605bc17f8397089a0f1cab785b50f55113649781ed2112113413880088a57170c2ea8709127214ac8a3444392ca488449f844312a61c4c2da89590ae214e411085b7127116d62a6857b2442172c2ea872f078e548c2d394a30af6169cb4c90aa888706344b29221127e110c4ac85710b6e24e42da8535044252e438883c512d5110e4b285470b8215d422145c18a8e16d42dbc351125516d6910893f067a25941e3893906aa14ac168941102aa06cc04e88d9056a52e41e089328b2f24e40f089f88ad323cc0ee893e8acf28142e585d503da291c395871128d209a4865456193720abc4ed4549917e522228fc6a30549137e0f781f1078250fa24ec639049911f63ac83c5248111362e885c329b510363c98799138a52244dc43db87b6103447182bd12310f6e47d8a3b057e26921e9c3d3133e274415e89e087a7) (q (ReplayFast.packedGroup 6 0x16aa270c3e507c21c3c28c44dfa4222512269c3e507c21c6c28c449d82d2258222fc09f02811016202895488ab117c04344418af215d44a744258cb653d2206c65b0a510ff61ef83e10882453a1eec15503650f6e3ce85a887a725b453994a9124d0cc6ae287052b2101fe2c3807f0a050b561f183e50f6d024e2a7858302d2527c015930509da13ac04280cb012618b422c42a180ee423a14dc57f0d250a260ba81d684df15c49ca943a84970ecc99e833104460dcc3859691054908760c58817036203ec0808086829f053c2b5400187720e542c48000843313049a6421389a62312105c6490c9504f609e804700d6019c98a40518522018410c4001800201420f9c001051107c600082128127000404941ef8002082a0f6c001043905460008150801f0004007417d800205f20f4c0010541071e000829a805b0004016405f8002017a0e2c00103d1066e00081c48327000437941638002058a0c8c00103350616000819283030004bf74175800206420acc0010309002e000800a82af00040c04149800205d2099c00102b104b60008156824700040a440fd8002575207bc001026503ce000812c81c7000409140d5800203f2060c00101ed02ce00080b281170004045408980020222043c001010d0216000808480ff000403f4079800201e2033c00101810196000806680c700040314035800200d2017c001005d00c603293c0805708dc2b29276804f071c010c36503ad006e020854a8003035401083dd03e6006c9908595004e07c40f6840d09be0f4c00081170b8607bc2ea87ab00560abc4f38455013a1c244e6824d0df600c2015c5950f560004520966f071615c452385cb0baa07b43958a0528761c4446790cb117e09ba00dc0d5004207cc1ee802703de000413383db003623ec158960d13a1006e013800104ce038c00d81f1005614bcb71891f124a178c1e0859101e61a243c288cf117e138416a41f381aa0084013824b146a07cc297891283e707c40f6840d09be07ca125c0d50042009c0f881ed0496103426f83d309c6041cb6a424b81aa0084013824b099a10941ed424b81aa00842c083dd004e23542d5800104ce0f6c1fe8365039606b40f781ed0496092436f81ab11a90ff60f781ed089a075c2da9303034a09221eed211004107ce2b08a3481c70f6c28f9700806307bc0f6910721923df400080370c0e0f7490186cd23fd009e018842506a600c41c8971f03de07b4b04402181aa009c0f980e3004200c44d2894311f60e240dd83fd06960d4450289f1093a28d426f89d104ae163429180bf148e1644a34452381c623ec26f89d104ae28142e585d5145e1cbc2c785230f2651a45234523aa76159a24ec0210062038c24e88fa83e7009c06a81f30a460d4c06a802703e6148c01885dd87224c72291c5cb0b8607bc0f694b1146a148cb6081ef03da17741254523a96228d49108a0512860d444f882d10a451776a91854d0dbe4caa2d9c4cd2655148e520835113e21bec2e185d50e120cdc2bc941102aa0fc62a6850083e703540f781ed03e600c430683b70a460e4499387410bf64ce436c8137049907ce01380d51482250c1c681bb09be27441fe8351066e0d2c4f88a0505a248ec45e96730bcd009e1e3802707e2137c0f982af00010fc61f88021125e009c26f82af12650fc606a802709be00841f8849d8afe0f5c24e43f183c21582013c5dd078e009c46c83f103c216ca2eec3c701c617722f1c6050756178c26f89248c0b23ec52383b109be27422f3d321148d158e0ca95368a5f0aec00043d78afe138c9a540d587ae03544b8897d2d4a0abc2f388de81ab0f5c4be80d500424a0c29743d78062099c00040d5931a03541eb897d03c6041c46f43d7931a00c41db839107a2158c0eb96d311be077c495819f26d5035606a933912f90356302898d078e078c1eb88df01aa137c4b882af12e918164c6860d12fa078c30294d48c1b07c40f6883f006118161e383d703b207541b2819d038d17fe91083548bdf041c0e645638ac649022f4c6a12965179616883628bbb14bc2f745d1898e1a1a2e7c5512cf111561cc845489c354fc27045b3a892244a208c3c1082116be2c486928b2f1534272454b8296070a2a2c4eb253514162b886fb116a21d226cc3a12e5d12ee2bd863f0c76152c26e87990b4911fe1a4872c88fb05540e042378b0608da212c021084911de02183f688c3108c31143c3885216ca1bbc79306ed0d061e1834081a715ec06944498b1219da221c5f3268910061088ba887d70e0cb3143cb8b264a8a184c16b061107160ac81c487930e0cacb42e38be24dd214bc39f2b990a3e1a895c682670efc0994289872a0ee40284287896a12e4618423589d2150414340518f2e014422541f98ae215cc5b089972e5615b40fc8acd0b5e54c40b9816106ca0dacaea41f98ae215cc5b081e328fa309a0bec7950469000614b8001004310042c6400180420a5c0f781f102fa00041b28391073a50740f940e586761822013c8fb11b214bc26c4001a5065c7c33a81f103da09f400d802701ca000426f81f28003006c01581f924c20ed400085e884e71e9499341f9ae3e07c40f6827d0036009c33a80e504e625d20bec021052e109414485fb03f205f4923897482fb10940be4289884a0e440fcd4bd03e724cc4e881e10a5e) (ReplayFast.packedGroup 6 0x522c23841cfa8fa05a43248625028224545328141146e161c0e785670cc24a0c4dd456787be0f8c2b396ac839f050405a80bb039e0e744dd42198b260f941f082188c932484537816902822a2c32493f103c6290a324c141151615bc2c784af07be0f941f083e3016a11c442988630a2605e40f196af148518b690793490c3f0d9c1b280cf0186187a312c1410ae215d4532461fab62178c2f7c00b03a5065ea4992550186065c237458d87be0f8c2c645e7839a178e08080fb005d177e90781c906ca048a2ead47d02820f7c1f0920f03924d241b38365019656c4005802f2742074c03b87ab22b517461db81228b97002c9d045c9820252da2dac5b5253514be1d0852e8b6b13b407945a58b0a07ca297c3b703d1147e99088da89bf4c8448a444182f24e82206d3a124aa524c0f890aa879317241ae85ca84330ebc38d85d4828305042068441128a086452484df1462174451292832932153490889a713e6177c9958a430f32129451e853b08760f2445f884e888308640a0840d149215ec26f85d10a9a50bc9ab85a50152290c28f88fc881b0864220851112da15ec9fd854d0bce153425295230bc610342da45118af61e742d58445257913861f283e10bdd11162489338888308640de84410f3a14ba220c5810b52160422285ab0b024dac27d953f07be0f842208a0115361bec73c9157090e13ca220c58126d61d6495e848909e5086610c85110882137cb5781c702f22554270926311a249d4af489348a23050428883af2442281a288c14109be28c42e886251449110626f8593038e255210cc1bb028217441f283e10c9219442c9870f088228943168a2b0a7615e42888a4324c62344a248a3d287208644e944418ca206f40dd96af02f2187c2a6856d0b4e130422046518c92137c2e98a628c93137c0dd85770c5a19242bd854d0b4e175c2d484a514fa1e942068a7a8c9318b430f81792d5d18b626f81410ba22894518853b0b91187e3aa83e507c6164c43384e08b931d541f283e107c6164c387887288770f7c1f0843a89bf14fc26f44d78afa135c2d345b5815229ca26fc5b5038e16d42c0814109be4d5c47e45c387be0f8c2ba918128a1137e0548141145616d4a4c89f30c3e28f426f8a430aea170a26fc1410b6a06f426f45c3870e170a2dac1410b6a5554a5c83c113a60ae42e445e78bae2a6a2f1c7a50f3a2a622dac5b50bc65234a3b891a8bc705042e4c5c9147916d605481410ba216d4aaa8a2511fa28ac9ab84a90afe103452145d78afe1e8c2d445b58282127646d96d3128911062b685a9028211043d189450aee28aa220c44112ce15dc53741418ba6050217cc3e507c216d20a0c2f90bce19240a08a7314d20eac31285c914c50be624e85e70c92050417c857f0ba629cc4a783ab0c4a298c29f93570ca114664b685e312a90be635a83c70bce1ea417c85e70c92050453983ab28ba1894531449d8bce19240a083c7093a1ad428c8a730756189453192110bad146624e85d100061ad42f383c701520be422d87a909e6524a24ec5810bce050424e8a99291e29ca24ec649093a1d7c0a083ab0a9a189446a851909ae59fc53145198bce0f1c3d4945d14f512760de86570a322a5424e94928a33179c32484d70a321e7c54d83ab0c59146626b85188caf05045348a6f0f3e51822f3c6570ba605042f386570ba6050416082bd1212430c4d845e78bce29a232bc5d30282253c990865183ba2422325d0ab09325c1a324c5d10282174c526463f8f3e221210cc45b0afa552408a954b04321abcba085270c7b000c2b5463b878a048a2d2c7990d42225c26695410b4a4cb431094a68c5b22a453e86258a76172a311d4bb031a13a495a41418a9a05042d9932b0c4607744b0927513c60ac494189c08b6715342d9400f873a4a1406481cb01b6003a302c57f0c09188e267891a8c3f1604a1446058f3e16a22f7c2d52709179e3cc94608a5305e417e427baa7a243a0a0c14104f649d415b893483f707ec855427ba42209ea23ad255032e524c064846f82b6056213dc27b24ea0adc4f4427b828217441ef83e30cb615d41c0946b0bce231442b846f08ea12a405a8949120616042f7414183ba050430f90ab2642103449081fb8f2a09eca4a414183ba17440a08a5f124e12a4267966f05fa5b5c2068a2114fe2a6c2bf9357034e1cb419e8713225905060ee8577037617441f283e30eaa050448184a92442103447a892103f6243c2c992df24a507eea5d818d2d0d050693a8577037611942e883e507c659bc17e814103f6196c41785290b26063452841fb82f20eac4f4868b031a07ec53e414185fa05e408384cf07560f7c1f0857f0b4e14d430284a9028210ee314843a828315dc1ef83e3109e215423880b5034a0502302c5d10a8e1814528461f8ba212a49908902881b0f7c1f1840c8a530f7c1f184a90a5107ee1f283e10b2607ec3c2871b119e287450788bf0dd9187629a85e28c1b15fc3d446058b26505c43584e08bf716041ce928503e2072a2f3c3810aea170a2f1c3ab0b970f941f085ca8bab58bca0b45cb8e1e505c2c9962e8b870f7c1f184b10cb64604a3545b585aa2194289458da8a219842b3c8c510ae11d22b0d53d11b5152eb6b8a308a3f28ac28f8a3c8a5f071c4b645238f4a59d228fc3df07c612c420645198b02)))) (q (q (ReplayFast.packedGroup 6 0x96c1e0875906821a8c356837924a21bd4193872e86bb0e9c66041e9873a07a21acd57d00650c0615d96e482e32ffc1588bee82b30f143ab839508961e5caab829d27c254ea064c0c90a9a4cac0ac84cd167d05660ac817116410b561e085fd03ae0a260c180e284f71534a144171856e09ea0b3c5811d72072c02683bd0e620a220acc0c902b21e741ec8353158d056606481c701920b1c5578b4316820564b0e8b0282b348ec45e881f2d5e48840bc8b13075e0b52064cb3d01922c8493a8af103c22abc9418158819303241ae8add158e0d4c1ec879b167e0acc13d40c984f62cf45a1835916420d845a080c902b30abc56e40c983c22abc0648301160503260b8922b28e2059c2af80c90016075c1b6815302b10d860f09211155d0d6659e8b4306b22cfc1598add06bb0e449238ac686b30edc9228b0324da2d04180c26f24422c4a0bec39f02f90be62c4845b0cf657042b542ad8ce6116c26193d284f749d457841418c2a12ea06bc7a5055902d628084eb2ca5024e3c986e88003000405a81e103be024c0a088fd1492035c2a541418126000405a81df076e0504a9e89268283000405a81df01ae52e413d40d7800202d42b985390791024e99093a102f2000405a81df03c215cc0dd88fd2442555447a890f0e2614e42c7809309c224843cb9475034e3a9a032c58500ca1dd205ac141016a2a3c06b8a3700020c042c98a772dae0be2180c35902820c041a5898e8603050450a8301131d0d660a0898f02820c0450a8359122a02740a080d7146e02d4547818b077a52e40db861d14ed0d660a080d7146e077400043018282035c51b80b5151e1d5400081bb07ca0f8c3889443119e1edc2bb8a6503ba245404e830123fa2772180c14101ae28dc00081dd122a0adc1578a851376136ca1942d58e2248a206bc14100020b542bc8a8b0aee299406b962514ed035e0a080d702820b5405a8a8f0aa6494c468926306b10b560a080b5151e1d5400081bb06020b54432955514ee0d660a080b5151e0edc0eb922102f2134c50a4301828202d454785932aaa29da17cc1dd1229086634b8376816b050405a8a370002077426f40b582820ee405a953d1229035e9108a14816b0504ae49275150a0ae44ee4093800215e43a981bb07ca0f841f197808003035c0a0895b28fa28dc1808a8b000229943129349250602d417c40018602050406b895b0002086453b947d0a762954a548093122a0d5e3d896308603050406b921112b5086606b81412cfe256a0f9c0992cca024401741cd8a1a45620e4c4bf2b15065e2ec88a481af035c000853d0a7225244aa840509d25bb206ec4e90602116c93b81f12585032e06580dd005d05862f985f109b1056e205852c81af035c000967f242214e453e40d782b6078c0008161039a59fca5480d70a6e065a0adc00102b605842c3947d241e07cc515836b039205420f9c3d303c629220b0c59902c24a0ca3e81f303c6269a0adc0012cfe056a0f9d283241e4d2430f88e4839b18b4484415b8a72056a049c4d50125065e481920f03924d24a4f8365019613b4421802e82b7065c53180d782b6035c48781e303e5056e2c5925f267e28c40f1890f0392056c2f341978b3215c41ef83e302c226dc0cb88c510ae07320cbc59902c226dc2b883df07c6065c0e6c471016a161c3f741978ae216443a983e507c6214c42b921910de0d641ae87650e6e1e0a0cac407010905ce05581b32b86011c017408989d2161c0ea81d9039a02241b890ac82c319842e14001800206541b081972cfe0d5a013c161031a52e4a5d802706da0d9408081cb2dc200b20b0c58702c205cc2f181d5043207321abc35714c615c49419349016a16344db43578ebe17520cbc197032a00041ab8169292655545214357a42229f20cbc361032a00040f1835714fa065c4874357831a52e4a5d836d06ca0d5ca49802703962484067855f02a6178a1abc16506ad0d860ca8001028259fc53b435782b603ca17cc5670cc226ea10cc0c3011107cea3e8a30839f1e343c886a10f6106560e781950939073e0a0895b039e078c46d41cf80025b5c4aa4195832a073c4a24195800255544aa400182820f941f0819512b6163c00081f3128a0edc10c896d274248840bc89410a260be4432886d06ba0d5c1b088bf104e1c4c18c83fd066e51d44b343fd8eca1bec922893a8433065410c83fc85f306540f98945000205044ad858f05f21d4c4b3879728ea3a9c0d38e2883e707cc0ca83c50b7215820e7c141039d07ce0ca85070a3100060ca800103e6062c4a0851f043225b20f9c19503e625140a0895b07ca0f8421d96dd24c62344b9993a112d910ee0ca871307fb48844a041f3832a00041e3849c800306540a0895b0ae2259c2b7894f0b1e0f941f085b9128a07cc0bc851324c62344000818b12da50ec4a041f3832a05044ad857112ce16e44a2856f129e56844b084b90a0e0f7c1f283e103e65b744348851087625242a7915d22e600041fe847f036d07ce0a0895b0ae2259c2b6870f03e625b22dcc141032a073e0f1895a832b177c31692110c9218940b4947d039e163c32b88fd12121944256891b244223d410c89272a6e0f140ca95d90b7223ba328c3df07c6166c445887d0ca2239232bc58f0c4a0f7c1f181e3145612bc2cd888b10fa269c328c855073a) (q (ReplayFast.packedGroup 6 0x10bc7aa4279ae6e1ae415440c784f2031a1f3c3870bc90efe114837308150a0e3898504841311bca71420784fe597434941758d460f9a06ac1fd0eb20e5cab4825d077e0b4cada8209040e03540ba956f050622921acc61b06b115b643d887d243222fc9298ad528a22c622b3d27516fd1586082963504bd154eb698d688a9757a45bf45458cb6479a2a0c81f0635092e1a3824a8a7b5d1c593453782121344a3c44738ade216441984728a675dcc0e0452d8b22039c3bf45238cc236aa28fc3b10eaa5b42047c08f0289146632d865f18f5144e99d935a88e30ac415c8cb084b30964b8a403d875e00f206ec54101b904f609e936c86630e6c198446f88e2045c23741ef8b8e07ba270c75b0a8911de2c085ce838717ac23b40418082070a26fc39f0ce61a4a26ec5730ade2e0a26ccd2728a231c226ac0bd15ad134e03c814288a3164422844bb9962196c659449d966e2cec3458aee88e311c466882bf18a911c615c82b1190d11be16094e5057631720f7d33b03dd112e1d7844a88ab44cc8ee444b87622ba221dc3912d191046121827e881717dc18344058c22100a1fec2e9207d0f962f8965687c716fc321406d80da01c4a0241cb83fa072a1efd287065b09441968248845b094412485f526b50806100824c845716ec9d54229a16e0a020bdc17b28f650b4115822d04510f767b4811d20590f2621c842d1e650f0e2af9564874b2c3c2538b1086eb0b0415a8c0286830ad45c44335897212bc5e6432d8bea18e2120c25b082103360798241019a00ba180c3512abd0be62568b1e85eb32ec19d8cb485e71a8444b83750e3a02cc0cd86330dc10bbe0fe9212850716c41698334848309040174273a95e0f0c318914c84df0eac1d8975884b312d42578d7a848301bc975421786de210c03740c184de2a9a044d43b0e220cec97a4001800202241ce811301810226aa78088800349d4aaa8000807b1c44991943a800309cc00081e303be2dfc0f181df05722edc2a181e3017e077c5dd8199173e50ec467881b29720dbc1b294bb031a0be40d981b702aa0cdc1a88b8f04de0b445dc8673050609fc02681f5262a00f417a4001a9720dbc1b2818d017e09cc0cc800115462aa455382b71566150c55b943b11a6216446887bd119e206c2c8871115520cf4008821706a22a94137837d05a22ad4339827f03ea09041ee82ee842f16540db80a32e1614f42cd91370e9a5c3c3d5803d8dee589a000c27304ce150c05f81e116520664586943b11a2208c467881b0fda164438888f915d606ec00894b9074a063417c81b3036e055419b835115fa0e14168946905de0704179831704b217b401e82170f72000217cc099051352e41b6818d2b62055a139d5552e1108de93a800f02e21e843d180d7019208dc6cc82b919c508de3d081df17aa0ae45c241cb818e502c18241a1a65203f20b8c3410192003ca24927507c505260d081d481c71dac28040df88b61bc40a4402bacaa08dc015973f08a9035e908800e80cf037c17c400f8192019c00780e3194a0afc6cf8c4306a6035c1588ce7076a310c1a9873d0395038e007806703ce310a06bd2331b35003e03380c91ace0aec15a8ca519ce003c1a0406781920f94033827302e20ed40719233293a035c1a9834908fe101c094812f0a665b140748ecc81c703241f2806704e605c41da844b06a6521c1ec873d06ce0da4144966504463dcc19682a50c361f7407184910b7e0264aa395852d810a260b883b508960d4c1ec879d248a04bc180809926720a24b5743018e5a0f2415f8d3f07be0c0468843c98e5a31d41e48c6906030cec796417182e2102c1a9923284e749d4139428d9ad21c44690427386020ff2033c3e501920a341c887d110b609cca438407025204bc1da85230722521c3ff946d04b61f4442d872d26725abc98196c50216067c766800b01be019c280427387ca0a34064827303ce10121efcda10e2234fa146d27505190d7e3cc84cd0d424d443738721265a18dc150428d819211c41f183e50ea64884941843b0af20e3409481dd199a34841d6849d08de1c441ef8cfb072e0d440fe828d0cb256bca7a428d837622f446392190f821e040e0828d02aa0d7a24ec0c907ca11341f1447198420ad45ff446f9ad20ad4674443b97660ad45c243e581920d041f2927508750f261e48ca688972fbc15f8c40887710ec65082b119c510eea3e81df16e20ac45c2440b8816339415f8c5888170ae41588ca287cb0d041f28391248e30fa1f2c3e5068203240f381df16b9101e60a8711188910165ff82b918810f96a3e834181920d041f281e303ba2f4a1fecc59056a320a1f2cd6303be2eca1a0d27501920c041a082b5250631621a0c0c906020d021f1c3e3199a0b0467243e3856a0ae46b243e1abc62342007c1dd001e2f5a0e5c1df17ad019e82a80a6803f1604aa7839d00ce072c00f846e87bf1bec1c383b124423484388833b05a2180445888bd0e9a21d429a857509ae35620f9c63303e619b21aec3a906b905462c5875902a10f4e660826f19d10f263888c7486ef5b2c5ec436186c202ec05c8b7086c3325c05b8bc886834a0c64140db876e048c0b280db27e1053e26e8686801f160400740cb88b615f40018341029e072c91280cb02264d0a000c0010df1059e1ce81668683116c27980a8864f) (ReplayFast.packedGroup 6 0x37c05f859502e206240b780d501fe14e407680f7158103b6592816f078a2c9c0e787b10b9a55ec07681ed05ae13843808303163e19f4981854481ff0e5c90781df08bd03de442816f072e0d440e540d5872e0d1406a401d81be0f14922801c80eb06fc829401d81be0f140168595031256fc07f82d3102e0d1400e95cf00ea03cca9c87b1276603dc383935481ff165405f82ad11820c041e280fe86030f1409196bb16b103fe09196bb01fd0ab61e282ab073248842f341898ac6037a07fc1df1581037e01680df2da606c42ca81891a525b5c17e872d1ad214e438982350f5e35cc8f781a701fe0acc6454235820e1344b6a8c28831306c406185950b220ec411a87af2a7a5b5c17e80cf06da0d941b8872d0466060c0c4878311a621640b788851abe0ab4252859908de47bc03c81a70606592c23184f6855b475c2cd84cb051b14e46a842358362041ca9e96d709a20bf4b6a836d06ca11bc0c1818909a608cc396859502de0cc43f987ab034e475c2cc91ee84671c3c14640df805a587406f41318e262c6a06fc0df0ae6165411987af02622ca4592868b041200040b8870f0a7214b42599221163a1cb42a791ee8467037c2b981bd0b2a04c45948591046600040b885392bd2233c46988bf10b2166c560835106022c74b8782ad0cea2c9ca2282c4846704c459483b10b221d5406f85730376165456b838904ae08cc0b8870f0a7257a446788d3117e0d8c42c82cf0b361294910872d15760d44adf954d06861eac29e800323de2c7c94d84f108f24d5411a4233830e0634a5c815706da0d941478aba8263077c06fd61d2a7e2aa45dd859101be2ec42b784af2e2600041de8bb281bf54fc554859501be00041568bbb176657a446988590a7216445dc85710b3612e425a8bb7175e0c045ac40df97762aa45b581311772037c22f413188b60ec42b882b907162edc26180dd1766505c11988ce824304c40908f7f26da40da22fc2b9176d0fbe26c8d1e877b14e407395e8846b03cca59416bada6322a06ed52b000612fc06e8234805b05ac01683ef03c218b45bd402d87de4c84016816b07de07842c496d7077a18b42b78b9d1732117c5ca4589819e0fba22fc5390e1e117a016c16b005a0fba26ec5390e1e14b2016c1e100590ef63168b92805b041c17e84d10306062423796d5005a2d520b5c3ef077a033c0f080c309ba4c8406181b116fa2e2c0b58b850a72114425281072daa2d4a0b5c54302d512161cd858888f31a7422d84e1010a562a1dec3ef26420ef206ac0d5276d0ef60d880c3019e07841de82af027e2de21dec1e101865b5c157813f16de2dc45b4856f0a72114425281072daa2d420d8c3bd05a6205c1a2818b2bce17240d8445f8d1612b4296419188f210049298bd481ff0e5ca9e80ff06da5d3a067d6d7020e0bf40c1818908bd030e9159471019e030c0c8416b8c3605ac30d818d012a06ca22fc4c5269a017c9f1845f25550fbe24283ef03c62b9a2c4c705110a589c3d743ef83c612140f0953f15450ab62c4867b055a0fba242c48503c6078455282af25062b4a242c1e30cda0aac242972703c20adc55940678eae019a242c2ab0909120629c817081bf16241cd88010902589c0e880df0cdf011c9a345e7839e1ec42e685e68cdb54fc1e381e30b2a07849108aa7067a1214000800f0e260adc55997090ac60d443d59642890b07841578aa081b3136c06c8675090909de2bc8753070602f413b9451117a231c41687c128c519a616883ad2d4e4f6a13bc661017a09dca2846678cce0f2633483c9055119a62138433086a3cda333d7531ea519960ce82fc8cb34c843d745d598461754623465786de0dcc1a5832a8ca30df438882f11032510a10cc13f0431066e0dd838505a2081c46741338ce616140cd84df0e0604ca0cdc5850dfe137a099c19b02665d8a053c585014d18762c282068c3752ec0c385e28323002c2af81d703aa0db408085e30322054a2ecc35122950b6604e880c80cb19c403242198bb208bc2ec861d0c2a308a0afc2d902be4d72032c793043254ec076861b00c919261578c008c8705e412f4631981e0b4460b45d9ada617620acc15921550fbe1cd83ee840f206c1b18255040d18962c286f709bd187e38792f52bd1187693a85d90c3a1854600461d8bb20abc5f88615813a5d2a300c087036506c607d809d02ba06c22f6c09d069608722f3d0ab078a54ec07680b106b104fe07f810701a2025409f4103820600ba2ecc5e71846179c2ec96b31ad60acc64245e78bce311c93a85d481ff54f417e836f03060624005807901fd179e93a85e70bb302742ec45e78bce33ac1578ca88bb30bf40838183031201e409f456186a2482a082c25b04be128c1e08105030606242b080790bb117ae046802e8bcf0af415b8c5a840f0e7c10345e5a642369a2ecc09d027d05760ae816b005d117e265845e8bab0adc60045c384ba03fa2acc33b0ab10f2e12b83ca8b7319048f9403b8076505a194c2fd020e0ca439092ab0ee516c6aff9450892f125cab744fb89f6169a2c6c7a92789023e081808e86bf1c4419d858b05a24eb2179c5350db50506179879909c61a8444b86e50dce19bc0a042f38f320bcc1af458b870a51a2237c1070285029e1cf86932b8a029a17bc2f7014d102e1cf86790be61a4a154d15f2372))) (q (ReplayFast.packedGroup 6 0x2aa457e81bb2b7a488457583ef04c900ae2a7802a85c303b40f082dd855e49d455141bf8a72030a0c8c0110b1e0eac25e9416802f005c076947d031349d410440dba4ea2be200bc0db03be49d400e922101b6005c07680e90a0e06243aa81bf179a2dd45c48401251e0e0c1d6819104ae1c6c16888cf06c61cb46f341bf8312005c06d833524ea488416e856f05c22d9429c81be85c3197c05d82b316fa494c469853908e50b7615f8b6e831349d45bc8be305662e2a06dc01701da49d4910801d031206ec1c282dd05c2036c5708af507de2c5a06dd27501da488400884ad05ca0acc06d8ad485cb036c57442e195b6127457783cb16210b765a68ae505662be20c4cab315420acc55140178bbe005c076818924ea48840ef8ad5162e0acc574426583c25b620c4c01701da48845538b69057e100200bc017037603b493a801d03120edc0eb817903be00f40af418983c206220afcaf902be2b920c4c1bb07c2077c5928ad707d62baa00bc30b0b0603b41de927508b6138400e8209076e17440ec81d7002e00640bc82dd05c21d5c1ca837904ca1714326845d031216bc241848f251213dc0238279007a2f1a170c283007a2f9213bc463007a0f8210ec271224d03b699080ec82d7163c2048baa82bf0eb4168858f067614e438986690632156c3e440edadae18b406780ed02d6057c93a801d2cde34dc6a18c75174a0f4c0dd83b10439057e0b580ed24ea057c17082e508be59bc00e96d304ee31c222fc0cf01da05ac93a801d05c20b94b378cbf069358b4a4442e5acde5b4c69442e183c2057a13bc1bb04de087465d415f81da49d400e816b04ee057c1708549119d0b8631696d30a9509de93a862d0a6e2e2c1578b7882d703b406796d70c5a05ac93a801d04ee0b842c881e108bd0b860dd8ca71b1e1214674427796e22e14b6982af176508d664096a71995087612b827681db5b5c11a80ed043a49d4b378d411a4231d4660822f056634fa076c235019e03b410e834924ea59bc00e8573099614e4b69838503761d541378c711976505c05e8257119e0d8c3f681c105ca0b8430f44cbada6347a1a4c21d046a18b493a966f16fa2eac5b48b9f056608bc200421d846a07840afc62d24ea057cb3784ca82bf59bc5be40ed846a49d426980ed1a9a31f4663822f0566352a076c8170b92062c1a480fb02be03b410e44d3846a134cb378d2889a7078411a862d2cde2eb211ad6d70c5a05ac11a859109a6078493a801d08bf5b4c0dd8c8308be3332269d1fd16e22f5c5c284d305662ecc1178bd4846b05acb6b82350aa5134e2698b84846b05ac0f084da82d705ac93a801d05a20bf40bc833b2cc100f619d82d1007905ae296816b0a5a49d4b698cd5046a136229bc62d2da62eea296c52d0e36494c468882324ea007429488788a5b07843168b7924ea0abc5c544f1a73a209226dc62d2dae2f6226cc2b31ae5134e0f082af16e1132e1578b68897f05c40ac800e89770e5441444b39776494c5cf40c3a442030a242c257075a09da18ec59b063a0c62141c539050511fe3878713175903060608ab48113589c37b808888c72a940f18b8e88c32ee40f18ab485070cec141445f84ae162a1f7c51f2be10c962cd887d117e21ec90c83ef08be222c192445f88a235d2061c58f01865bdc0f081e3154d0f861f08ab703c22ca21f0c1df03c62eea1eac3e124a50ef616f838ba4ea00721b8cad5163200ec588434589da06c2192c3251ab10cc625d8c9e85f715c42b98b7682230beca82402d8216044401643259ac2494c68f4303857a2b02180c6a50a6d0b663878c1a84f35cdc13c86b908c21a02169cf671e02143c7a242ad85762fca0e8d1730a1e418a0dfc58f0972039caef41b18eb20c920aec0950bd503fe0f881b681db0254017409f85b2488a016c15d03710076016801d01fe027c07640c381ce494a04fd6d3027e06c465d8c5526423354a1d88cf117e027c6699451037d027e0d88cbb01862dfc2b9932119aa5b5c666853908a2129439682ad2876233c3f6871118aa0e242ca839b090a332c05e84a703823324083953d05fa11bc0aa809f2daa0db40e887f3034e47ba156c1b119764c8466a943b119e22fc62a80c316fe165466887af10ee221466941bf819e332a07fc01d005a03fc57381bf03be2dea0dfc02d003a03fca3e8cb481ff587457581df2a7e2dfa076d6d31969036e29c845080bf4e8485580fb001602540c183c51086136c02f8146803b007499080da803b036cb6980db003a00b468085910c5a2e3c2b996d719f614e4af488d310b2166c25281072daa302a06dc01d005a03b406d8afd03ce2af206dc0ed003a00b407f81e701b60ab207fd28301fd03b600e81bf05a603b458342d3837e00740168afd2b9206fc00e802d15fa5554064858f15a62c2c1d8947d00222a9429c870f2bd2233c46988bf10b2166c1698b092b421e841ca8b0101d20f5405e847f1fad0b4e2528ad3154a5554064803b29ea2c043299622839355ecab741bf837e00740ef81c8855b077c5aa41cb813217420dfd47d037d07261588b66837f007401682b118c5062622d81c882a30e4c441815081ff077c5c740ed81aa0acc56940df834a094206ac2b9056231b200ec0df078a54f400e40b1a1560f14058829d241a55ba00ec0df078a491400e8397005a) (q (ReplayFast.packedGroup 6 0x32e2062c0c50b8503fe2a1862281fb04fc00b40ed8b1e102206fc4eb0e11037643a8aa481875c1400240c1865e0022044c0ff037102160c7922680ff19746cb4075a4222c9a029c4c32cd9008607c81ef24e1005e1de859501da005c010807f28fa57242e890ab01d2022406180530d8601d2029c16d0136014c042845880eb03b4010801700fe572493a947d0ba205b4aaa84bf0b2a0ef407490ab0112030c0ac8075003a48840608065aaf60192060cbcf0a7246fc0ef871302d5022603f801701da57242e8816d2aaa12fc010947d01d205642ca92090a9e1394361954700e901fe0108017078a1d6407683bd01ba59acaec870b011259fc2c3816901ae488493a90ab2742210c9a481230aba48342c7957b021a05e49b6804f268a01fc28084e70aca14d498185150326060493195f72ebe21fc12784a50181022600b83c501ba5764b3583bd074642ac08a83c529720f143ac93a12442060c04440dd81da0622061c113021a021c272848f0136115c02980858372090c280913f00a501d634180e9077a0d8c18f80751f7101969a285008043005c1e28759077a160c0328159244257ec0d884e12b921744058864f02da555c1bc83cf004214040dc927b008e5702010c065002e138407695c92bf6555c1e28759077a48842c181b10c9e02c41bc83cf0ba205b4460801d2156116caaa84bf0b1e4e840ac85df0a6a48242a7864b010a55bc24d957b00421294927926301be21fc060c1f90b3502162c1849103da08b4a2785f1010a0a1c05acabf05062b32042c59504e64b52032c5df01ba160c00b83c501da0ef42ca95fb0362138427680650746073c10487590bd2130c044944f0e4a0212032c0172bf603b4032820881131734b5b961a80431c2c2c1817903161454abd84e7268a140a00bc0ed002e0084044947d2aaa03a4064800f046e0d841ca88290e5a077c1bb8fd68113005c07681710a8613a40c6815b077a52ec0868087033206cc0da828901320d52010c01701da03740078171046e505200bc5950a0e0084908947d241e4d242c3816906ce0d941b595b1011202d400b9275244203f400e804f0f561cb429c870f20ae030417390ca802f02d404480c300424d24a3e9211002e141c2ca87ab24421cb40af870f0241057e283872d0b2a1eac2c781e31abe1c3c19291d709920a3205ac08901860084076920f06ca51f4908927524420e2c0eb826f016a05e41b880db85a20ce4b3040b5963e14f4aff8b0c8113008490880c301b603b49a4920f06ce56c41b5836502d2161ca3e83bd24ea03f400e8089094a09642a7949f016a0c82044c1e30111036e010947d01da2b9459482af01b5030e2ef802081831c3c28281e3191102262c7843d1ae90086076802101120304061815f095e077c5b7415f81da03a41de8ad31542064413240c395ca12bc64f40c18182077c061808901da0084074815f0716064691083b70ba2075c0b681790322153c04d81b90a02014c1a9820c832300f41d2415f8186030404480ed004203a40af80bd094e141c2cc970b0a9e1c3c910872d1f8d057e076970c818703040ef80ed018206ec1de8b0b07c20edc910927503ae2c6c0bc815e8183022425280ed004203a41de80c1018606445de85d10136551a0c8c3b7155a2a942538aab244217442a781d7154e05b404d817905a206e419b96608187008404480c3095e078c5d840c381da0b7455440c1956e12bc5e84089802e03b41de8089018615cc06081950322077c2c780ed0a7210242288ae315aa1e8425d419583be2b92060c0c1018506460ef8ad28187022401080170b1e03b41de8b6f15422d9c2b780c3076e49b42048b768187078c5b5408981da008400b858f011215cc0ef80c3076e06441c5926d032a14e42cd92210ad906562c78409167106462c783bd161610249368b4e81870224060c0ed07c215cc07681be8113008400b83bd01120edc06080c324da2f3c0c89253244205aa0c8cbcf0b1e12f2061c58f003a2e4cb23853911162e6a060c089076e005c1de926d04950226076802101120f840f18bb10a7215bc0614089956e0644554402ba4422c32010c0c103be0084060801701da00ac25284b5032a2db2015c3bd16ce163c0f18b6b2b422ddc17d8408804303040ef8277002e0084ad080c101da0b8425a8089070600ac2b884a5076e160c2c7870f0b32116c23c849b03ae0fe40bc944f0a2e194cad488648057129423c802a85c309dc01080170b1e0ef4170843d2b420edc9108bab2bba00f2170d5a1173615c429c845124422e3213bc0170042568406083bd03be092e5ce8be5050648845d640218182005c01081df096a129407681e3032a2eba015c4a5178a116c270802a832b116c27084790057126c0ca802a811356f400e40218182163c07683bd049610f4076801701820ef412583e103be078c23092210a720ef45cf8277011205e4010424b83be118a060c0170b1e03b41de801101822b4c5508ae504ca5684571828310ea2b5445e818b24322ae4af4824b15a1099607681e115ad03060768011002e0ef413295a105c203040dd82e507160a0c43a88bd243257a4910927515d10b96584922124ea0b92060caa5244203021b1c0110b1e2a942048ab485cb2c641f78af685c356845858b4f0506488458d4265877a03b400b83e105c2) (ReplayFast.packedGroup 6 0x32ac0828cec81db1df407641918df61d8c362874a830300040c0815b01b21df435a858c81b3056c9f48191000203640e3c13f1941036600083ab0b26505c46788d1117e208c06c965b195604146768165189217b46a340d980022dcc0008bdd17b621d406c9594832300040c0c13f18d5051e27185e080f301e40a3416583760d7a0adc001284a08620a8c14908aa44cc89c873f23e9052637b88ad2266477c3a2913a8263005cb3f80d6825b0004ac641218cce056c09082a9085645aa090c43726f903f605880e78002562206ec001184502c60008b2315be0abc5794075825e047c77240678002566a027c00106ad00f6000838718ee326443c85752832208200bd27528fa005c01e92110b0216da01ec44d25060822012d5ff0ec9005e00b80252a7e0452012d53f0002005c5829283056231aa00eccbb24a6335200bc017003a00942c081c70ebe16da012c1c724421d7c16f90ab078a230422692830bbe11dc0918165244a4db4027854d037214041aa924d04990076000801d28fa333c57992832b0d007e00082b118ed007600e82b50002039a00ec017003a51f40008d6f25060ec4642803b00790076000801d002e0b7c91093a12b92348c0bc8cf5075a0b443898319104222fc3a988750aaa15d494185df0469007600b80dd0002005c3af82df003a00943d386ef1645007600080170ebe0b7c3ac922127420f140c18067003e05441c9801d250602c46c9868306f25adc3898008803b0004158928318ed005e03a81c7003a005c9088cd305764a0c62f4075800200749088cec803b00742c0827b003a071c03a921101db1ea4a914075802e007415a93a1215617ec20681c70562322201ec5df1ab5007600b82b50039007e0009570803b0004908947d1ad9005e01e80ed0b0201d400f801d0742524c00b941b0c0a56040a4401f81da007c0e3820880eb03b40e3807481db00049088b4681cf0abc9418ade81bb00041e3875f0f6258c457982b716890336387813080f700046a44067800251f4591403da4222bda00ec2af25062b8a00bc79f092500462d386632021002e3778001a4ea01ec07e800b03c6078400880170002032401e801d06922a8a01ec011007a007400581e301fa005c00080c903c201ec55a8aa30a720cfc0c8403d8016078c07e81e100f653f2008c0fd002e002c0f181e100224a0c55b400ba4ea002c0ef80fd002e0004064803d00ce0e4442d801d019a112cb2d40cd803a019c00b839110b6002c0ef80fd0002032401e801105062c6a033c00b03be03f400b8001019200f400e81bd00220f841a48aea807b0e2c93a800b00ce077c066801703ce0edc91081d702f203f401e8abe819b005c0f380fd03be004456740678016077c07e8b27002e03f400581df15d6019c0de801107c20004064858f0ae657a429c88d310b2166c25281332e11019e008800b037a03f41f081df164a1a2c00581df01fa2c9400881bd07c2005c00080c90ae616543d784dd2a5e0be2005d275002e002c07e875f0002003c00e8067026a03b2033c00b00f6007416f80fd0ae2019c46788bf01b9019e07e8011156e1d7c00b8001001e494cbb24053976e0ae45bf400b80f6033403380172d1e005c073806700f6002c0298bb08017048408b8017000205c4005807b0b2200442b784af0b3621ec90c92210965039e090811700021202033c06700f603365dc801703ce2d82033c121001603340c09275002e019c08b80170002164419a812d17122f545e695e90a7215bc073412d802e045c000801d076e48840eb8179007a2df45d2812d1745060629780cc825b1a2c2b784dc819b01ec5db8017019a04b42b340cd8ade03345d8412d8242002c3458117002e00040b884b909b9048603d81212da6005c0f38a9e824301ec07e8aa8801704840058011022e0f8400b81e716c5048607e8011156e51f459440cd802216541f4406780ce1742005c0cd076e4ce40eb810d0016553c00b40cd802235d423a8016816b5aac06b401180220e2a049cb190dda2c4203dd283002d004699080cd046602d400b9221017e4e840b881790b1e14e403d81e303c20cfc0088aa705a20e9c38981810632207c2c288b101261d3c3648ab280f702d406680bf02e214e42c793a102f208cc00b92212dee0b44389833b0b0a024c03d96f724ea04b42b981df163e2c9457584ad024104b65548bb116fe12bc2b78121875a0c72066c40d046501ee00686ff073e11241e2875902424a6c03385b503da0334096807b2db508ce05a80fd002e00041198171250602d407e92210486078c0f08283154d090e14196f68467005c12180b501fa07841194243816a03f459381df04674a0c23040ed8ae203b205ad2750b4a005c94195c9002e007407e92212aaa003c2c781e7046602d40ef84b9087a2d8205ac0fd016908ce11981df17c20a0c200423396960a0c58b422da476486c45e4227add23202106c7570b0a5b7a0fcc47f06ed07be15c82bf17cd06fe38787131a5106561d8965a832709bc66a83ad1a5104060a2814701f60404068800b0c010646312861e82eb02740ba90ab27420f14910810101f6060c005957700f207fca4b82270499040e062810283031c4c29c84f110f105ae38d83d482d31df4119415f86e60bda0adc5350791056626797488243160c1a24115803a))))) (q (q (q (ReplayFast.packedGroup 6 0xfa45bc82e124422da421e95bb16ca11245bb844b16ea135c5b785750ab1112e21e955516d656ec2254449887a55545b595bb16ca0b84221860508a110f65b883d524422da416882df07d22de421e966102f25abc0eb8b6b078200bcb898aa088870b8422185a30bc1110ea9182e087ab49d41ea844916ed0f565b283d508862dac170879f08a30adc5ba444988860f541f482e10ebe16cc3d443d5888611245ba83d516d5112e15b8b648893517c1704443ac3a2d9a0a3c57b09d2051c454443d867648845b443e985c214445b582e12a461e645ba83d5856e2d9416091fd15410eee2bc9253004a233c37b87ed08fa0c12198d47d05190b6eadd872c844748841c141f38afa513a0cdc19b18ba198466f419b8cba196c62b407f8662066c32f807e8337148c6ca40d7863e4e441c583270cbe0ef2059c2b905620c5200fc1f324420f541f4833d07a6066c059801701ae007cadd838283e7037491083e924ea0e8405980e681170eec111818b2d42599c32b82db021651640f9808a881b03740ee828c81f349c495580f8865f0d9cafa41c7838e0cba000c0010c61102600085d488030004324421980020862199c001066505fe000817e87df0004b1843eb8002364a1f4c00119e90f86000957487ab0004ad243d380022c521e7c00115e50f2e0008c5a8793000467643bd80022d121d2c0011b490e8e0008bdc87430004591438b80022cd21c1c00119850df60008d2e86ef00046a34373800232821b8c0011af90dae0008d9886c700046cd4361800235b21afc0011ab50d760008d5286af00046b54349800231aa1a2c0011a110cd60008b04865f0004689432980023452193c00115bd0c960008caa8643000464c431d8002321218ac00119510c260008c3e85f7000460742f98002300217bc00117e10bbe0008c1685cb000462442e180022dca16ec00117810b5e0008bca85530004558428f8002312a146c00116bd0a260008c46850f00045644283800230ba13dc001168d09de0008cdc84e700045c3426f8002338a132c00119d5097e0008cce84bb00046c8425980022f6a127c0011a89092e0008d84848700046b742358002369a119c0011b5108b60008b48844300046774217800232b2107c0011b0507b60008d8683c7000459641e1800234120efc00119ad073e0008c8e838f15eca4181c70002344c2a6857b0b4e03fc0008d13244233dc2bd854d0b4e08dc00b8b99039e33fc3ce96af2672346c38781790b26494c46892630b9e122c0018d070ad614ecac741cf83ba2c1a0e3c00127d2344a0a3c48b0c7902ae05581372cf505060008d6d039e050429f8d66828300040a38d6d0a0e05042678329038d073e00094311ad9071e2d593210f5105ce00085e11ad9056e07f88a8828f00040508d6c828300040a38d6c82670d94a11407b8002333c0ee8b86803301ec00c80f302460db4ad84019a44200040a0928303ce02cc0b9811719ea00640ad93a1078a02fc0bc81712a6e066c3c98713030204ccaca887504b61a8c15288bd042a15020cdc001174e0774691417380025afa0a0c6752cf904ce94181e70032056ca9b80bf078a4e840ff8099002a02cc4608249049a073c35081a70c6e110c84786df2ee2126a00cc1ff0132006403d80b303ce4a0c09994b9031a0d941b7827d009a150c0b9413380021df467a811702e2581c396819b0eae19cc2c281330dd2137c264848b091e1b7c27b8279028207745e0419b8f565ad203dc0b303ce4a0ca5d8817215601ec1b781d8832301c4207407b8002045c0b8815b0b2633d4396807b03be19cc1cf827f03ea161426f86f7028207745d38651172d050600087551a462ed467e83af0336494a059c00103ce4a0c08b81410322056c10780b3020a205c3969607038e0bbc33981df8f56047c81b41c786de09742f74105820a02ce1cb83512d060c24147862f05ae02ca082c10506de048a0c8c1e7250605041cb8351022e42ac9d092210306064419388c106b6085c08241918002079cb1880f70f61060600096bc82eb0004b5c415b80022f7c0ee8d6e828300041cb94b906da0a3c1b79283022e52ec05f820f020b0bbcadb92368203426c076c4950a3503662c0956080f300bc93a8001199e04fc000966f1a4608646b6875319fa2ed41c281bb190a00f612b822c805f0004017803d27d208646878bd31b3648ec45e881f055e338c25186fd04be34f403d95d680bf548ca4d85e0807b4c849f4802f00be47f40008219007a4884000957f055e33b4b2d8cee80bf47f41578114807b00041578b86805f000401780d927d20adc9908cad020a33ba017c0ed01b2056c0178001007a367c6d18d9b0282329201ec001007a36646508d9d02ea30fa01ec753067e0df401e81bb247622f440f81471b4248848fe93a11a7e0d74672817905a20c5490d403d97b22f540a08b70805f000406c815b005e4fa46d28cab1b5205d4624402f800203b406c81810af24fa42f284d100021bec08083c5274242ac02f9221108605e40c180fb005e025403c8c770e2600f2080c001195a312c04e85ed020201ec29a8220830300049f48bdb16e62f7c000817516bd03b600080d927d24c8468b40d982b603640c0800101da1df435a87a92a46071a076c001067e0df435a83ab0e1e505c15b88cf11a222fc3de819101da) (q (ReplayFast.packedGroup 6 0x4b433983bf04b6029a096c22f025903ee0de833081cf09bc158837281c3045c07040cf816e02c401e96a9003249d407340b78162045c05b82e5007a0ddcaaa947d076e079c8f2836307464914192879b04661c4c2c981bb0652162c929872d075e0cec12b88d10792208c0bd40b78302005c06740b181620b9405880b702ea1eac13d80fb031618b41d1418b86c206f405f802e81f702743d5835101f6062c12440fb8f56080c07d418b8dfa23020bac0b1016e09ec01e817503160c040c5836106ee0d4419e95bb06c61c4c37e964283170d841e4813f055e0c920bac0b104f605d4b6b836282eb02c405b836104f6141c0b5c62d005d02de058827b06ee5874194955506c602dc8f282e4816f0cec16882330a525982058c03d01620864b548286816308641e9803d07420e9c00f80b10f2608b4199816b05520554a2188d1104605d419380fd078256ec143872d02f60cd41a895c504321b643b58671228e03a405b8f9c82f706ec168858b062e09541368215295a00220bac21907420f4c199816b05520dfc00f83a7045a0554a2188cf03761d543399727066a0b4430e416b843204c2058c219026200f4250821907420aa40dd83d3007a0c9c442833502d608b419980b102aa0f042c594b902e21cb406d826904d605e48658fd72b0a074a0b5c21924e603f20aac593013504b609680dc81c3061c05b8320819f044c1b1409b8226032203cc11302e100f601e818900f20dac00b80cf02e901e6aaa844b007b038403c83f504ca1144910824f0136071c0c5862d04b20e340dd87530079026e070807901360d441a783f5081103868fe932101c2071c99d85c7046a062c10c9221049e1e9caf287090e225192070c09b06a20d3c2044079a4420384460807881c31bf403cc21501360cdc910824f046a03841b580790c8605aa03cc0e101360994067835705120abc1a88315250601e2070d5bb019e0d5c13282350136488407081c706a205ea070c18b2442093c2ac82af0af215d418a825901c20832067c09b06a60a2204dc09b019e045c22540cf83124c84067409b819e488412783b928ea1cf41d28259071a026c0c49245038e0b4491d86fb067659444618155103a1ef4a2b828903ea027411d82f304a5026e08b83ef0136555411b409b819e0ee439e825928ea0e9492281c7247622f440f9221049e026c0e283ad04c90716910824f0e260b4437d833b2ca2519c18c81550a6a559a04dc0cf2442093c38983b90e7a0964a3a83a52b26071c16886fb06765944a3381550a6a14ec0dc820f01360712067c11306d6033c00b818902ea0edc0f240cf831608d4089836b2442093c09f83150b62033c1064451827e0c52225c189026205d2224c3952ba508ee1a9823a87ab1aec1ea41438b7e155a084c109028502f605e834884271a241094143899e050a1c5c57f043108ce11987a50f3a36aa119c2330f360e9205ec3290cba071a05dc117026102de05b838b017a0aa205bc0bb016e0b5a221c4cf04310f863059266844f061c11380b717610ea66bc865f1925092e2bd929c848712ac25b820c83c3078412f83b1048507861d583a9044106660f086fb0495061e05c80bb05c1058e15882f682b749d41e741138a86056ca5d810d0226021ca5c836d033252ec0c38163031a55540da84ef06aa02640794187822604340c6860082c7061c0c694bb02c606ca0c3d4bb030e5b5cadd955501e602641dfc3e1050d05fe09f96d324ea05fa140c39705020efc13e4213842653d221ec2ef05f600043e1923a880f077c10743bd8abe169a1ccd0e521f6143c82e42df8a12142c83a42d98afe102a159c4070e260b6212ed111224e11a47cf40fba15603ec2e5420d84ba08340e3949905660834b0e81c6841b0e64106818902620ef2106d6d707320f1c16f8d8d087a00bc0de820c887b0e640c48017077b07745e643999aba55546ae8399244234e21cccd8d05a20cec12e854d0af65abc2d481790f3a59846ca42b39aba09742a6857b179a07742d384cf031108369f4862d04b1062e10c83a483130ef40c58b4b05664cac0c480c9031a08320c4c18b169606241cc81c701ee2b2a1ccc3bd03162d2c15985d7164a0e645a683ab282e23444118593087a2acc9108b170e2221e40b281792a922bd221ec18b24222d2a0c4c3bd03162d2c15985d703110e6615983bd031650bc5a542b38a9a0ef2016c2d50bfa0264016418b8316548c1de418b85662c940c58b17067a1d7c3d493a107322cdc855843d038e02fc06487130aea110c37b92150a762cbc1a18aca88870acc0c58b170ebe1ea49d08399215610f40e383bd07e305bc1f8443d966e15d40bc82b3164a0ef443a88bd0af6207ca1a887901921c2c274849725e50e662e983bc83170acc3af87a903164e82159c3b7056649140e342b3877a488458b9555019251f4559838d0af21beca91879d004a2d3211cc57f047103661cc8eb901b242ac0f893a082ff05fc18e82b7079505fe15982bd04bd027e0ef86b527d2027a040c05d0101027e10c96d32a7a4c8409f82fd019e18b4b6b836d06ca1eb41f5868300f210f40b7809f06a205fc2dc443d834a3dd48c18431083247cc32291ae82d305a40df8d6883bf4fa40ef43e98b5a18342d341df87d249d40ef43e9ada60adc1ae43d58d8e4742170c44307aa) (ReplayFast.packedGroup 6 0x5204007414787de002a096c2df20e2143c8ef412ba366467c83585310a1a05c409c800e824341a48cc850d234d041e1a08bb681c300a4070811701d21a0c1f584e504863ee2082c11f2001040e08b933525064c52076c61701da103a07cc6ff2ad503460908459005102de0bb80b680430084068844308dd03162548028811b11acadc4021820e040c10c839f00420a6c06284430716169c0a285cf27e602340ae809d034a057c07c8152820708641c5839f00420a6c22184fa811b023498540218432110c1c585ab0256040c0828219283619e4221838b0eae1e543b585030aca0082095c105071604ac3b584ed0a0504aea018218820b0864332815880430614010403b843200ea067c38b0afe00ea066c071090e092c20740cb827e002a013c027079102e606680c8816309747ca84671f3101ee13c802880774884b0e803b00160aac93a807a80771d7c05382b9001704c40054029820a00a4058803b1aa902c6014810506ba1334082802906ba4cac08280290a9a0d7201dc105019e00a601d80292a4500ee01491e5050500a691080290f46032c10c812d0ebe051c0534029819602e491080290f4a1ad40538579071a1e6c0f680b12aaa0dc4012961d033100a60148d8903be2cc493a82b919b500a6aaa8167244202c406580b9071a15e40aa879d00520ebca0b965b004a00ec46788bf29ea04ac0b58d07084a17842608d02825732442e9812a82d70d3c3ce83b7043e079c320854d0291059e00781df1afd00ee06580b9282e00ec46788bf10ee174c6bb4155819600f40968407028f0afc005412d8002073a065d47d020a0d740658105025a051ca3e8d4f1aaa11346ab84cd24ea51240b98cc90aea18b458e82b118fe059c05885592a7e33e20a3c10528fa0d72096d47d020a033e09681050d6a0ae4067412da4ea3322095c3a90cb619746464105820a4c840958105026202e40ee95230f3205aa082c113244202c409680b903ba051c59981050e220cf4396815502d7062493a925682ab04ac302941b0f3e2b648a582af26060f04576414782564884058812d078e077c0a3810507ae5b5c017854d02de512c6184147822600a2096c62d026104ae09582192cde02c4082932103d9048e1e387b0820b0414091812b83c6077409880b8824704141d5877d078e048c05c923103ba2cc42bc95230a9a17843d480a901fe1b7459581711586596c012803b15fe1bdcb778ad8824704c4082c10502460f1cb6b816a82470f1c3be87ab0e220cf418596d70e5a176414141058efa0f1c02f4029820a07b4014812303ce30d2091cd8b03be2ccc15f8c94820b041405c8d5703da077459981df1b160f5c02f41059b0218b400b40cf9aaa077c58e40b985ba02e45e2857f020a0b1c5d78123019e113414b922c819f0b7405c8bc50afe048c8e58bbf020a0b1c5d780cf178d048e16e80b9178a04141638baf15561e7c091410581722f1416e81df07ae2f0a05cc0b9175e0414b0e8b90820b02e45d796af02f204145df812b178e488407280b0825702e45d7851105b9041605c8baf05ba051c99c40b982262efc05c82dd155604145e3844d02470b045e141058172033e91080b115560ad45c082c105760f042fe8bc316da2d6c0eb810502f2036c5c840b9a6420b741e3875f00bd02c605c80cf024602c402f837c82474c8405840cf81620df40ef83d71a6102e6b6980b186fa174c0588d1d0172079c60940b9816234741be8b0f28fa2e841638d33019e34c4695865b096202e499c868301d23ee42489275257a3f3c65e868b1a69033e0588d1d00520df2058cb0f03ba04c45d04027804e02c4ae4803c81635b4c1e7800101170afc1e54027804e5b4c05840278442009c139923b117a48640f09417022609ba013c0b104421bec1c3966f0706009c045802504dd02c61e782210df60e1c09882730af201ecaaa826f004a088a045c575295209da000d61d28fa04fc99381e7051a0becaaa8237000248843cb93a105de0b940bc8713067610f41d6927505f1000693a813f03ce0be4147961d05f6488400083b1264e555411b82ef24a62344411871b076e075c0bc833b0631002e91080b1078a022c0058123019e49d407e40cfa4ea23041ad82868163022c154800b0742007c19980cf01621ad415b87af079e0b6c8a540cf845a0e840aa83332886233c45f801f0ebe48ec3d58335229605bc396818d2bd5022e14392210552002c1d0808b045a0ccc0aa9443119e0d4445f8335247604b4067408ba4420f4c00583a1055202fc9d08351019205e419a9435104222fc1a88335074248ec06782b7057a0f3c93c8326801705d4154961d066a002c0bd857910ea22f490c83d90f3608b40aa923f07a60a1c095808b079d05ee0ba800b28aa09ea0bac353050d04aeaf4809a80170aa4095817504f651d43cb834f001505d69d0817924420f4caaa80c902ea587419a4175871a1c4c19d923b0df622f44619467103e20743de853b06360bc43a581e3042a07d4143862701460932095c12b24420f4a095c2a9013608b401e83b702560f3cb0e81e5066a0cdc168966102b705e4aa4412b845a0a1c0aa83af0e221e0c46788bf0376079c1a98327071221dc28f812b04f6572c19a412d856e056a05bc7052de1029e05b80b1007a033c096968f0162045c01e80b7019e))) (q (ReplayFast.packedGroup 6 0x27c1af82bd005d027e0578635094a17c404f809d028a07bc24c82a10a8e05943608f6e813f041c05780ad0c6a03142fa85f10cba027c09dc13b1901041eb6980ae81d75cc490b40af8c6a08cc25285e1001502b631a80c5046612942f885f3020e02b4005813903e62ce2056d6d3020d025e31985bd0b76025c123823f02f603ac1ec80ad015e1e7424f86b30c060a8a083c6350466041c31a80c5046612942f8816b03f207cc59c857f0816081e15e8ada83f307cc58f41ef83de07140f68f3883df454c1178f4883cf100c3088f1903c2435a0b9c70502e507767b081ed233502c605891931eb207848b240858a8e02120e4d16f22aa080c79d41bf8e1e505c9768748837b1dac27e41ab9eea46bc0f09182832b084428c8d3b0cba31ca0c9c1831ec23ce411c8f6a8307060c8b6819322ed060e11d802923b105d60ba8f491ec2073c79c417582d245b4101915282d300a40f0919a82cb08bc110916c81670014bae80451e6502c6058915703da3cf2058c22f0165023612e808d0161054e0a9878c82c746ec8c7975720d9057e0af9175238208bc7b4415f82be45a41108f4082bf059c0148f5c81bb057c06e4157825a083c3a74135827e045e00c800a822b5b4c005410782fe002a07ec07701d903de28e957a81cf3f7c7ee81e11da103961b293f4805f00bc1af40d58356593a05dd167232a07847ad40b39e9a07147ac408b857e0b0418e401d803a07d40e79178803b477c0ef9172803300642d980190116045c93a82090166044c0b8801d2742060c91088c1215603cc04c81ff049a1784029c3c52bee131c24881c90c71007693a808b017603f493a808b0166045c104801d06a2488405d805301ca0ae406a80f71ae103563af812901a9039693a80bb0116014c059801d06a2045c10481fd2442039c09480e481cf49d404580b3022e03dc104401d81ce0064910808b24ea05d408b8209017603f4029811503760cdc3d481290afe041c15c8cb51976335400e838505a21d5446787ed040e15343b5867b199615dc299411581ce141c00c9221011649d40ba80b3022e082405d872d0f5204bc08f8129026a15fc07e81bf00a606ec08382b9196a32ec66a801d05ea0e141688755119e3cb47d19009225a081c04c847b0205041e6688d25038e35cc929859311a2208c0b240fd8582077408340e7aa46006206ac0b3022e08240fe80e5057234946b880d51ae5039665d8cd319aa03561c683ba8167045c1ba81568117006491080bb24ea045caaa961d058e5abc0078179011602cc8f2879d01ca0ac415c80d508e20b840ca8cae81cb039415f82e118be3184629824b18a103960e38cc501ca33c2059c1ef18060ac45f9408b80325abc0bc8117058e555400783b72c3a488405d927503ce0e443e883d1066e022c5fa8b53180a301c1258bf681170ae40e38c190c12313200cd2750116000400c806780ce00f415c825e803349d40458001022e00641df408ba4ea045c07e961d076e022c93680b30562009e0138114816749d4045811701fa5554073961d28fa0f2c1708349064a058c8f2879b032a085a045c03d0166022a06fc5510af6021c27f80df0a0105560aa82bf05822faa0aac2ad1849053e0b481dd03f105267a78f67039e3cfa07fd0d106464dfc27e40cb868e1eba050c13f07d5017e05081dd0af20e043af802f02760f1c2bd805f0a9a032ca99820d24ea0adc57740cba4421d7c02f8b110bc21534a91816f0af62cec3d486df0dba03fc0aa872d004a1bdc0a492cb27150286065802f0ebe0f1c02f409faa8654f202fc0a12a46017c04f87990419032e065813124422e8a065c02f078e54fc556811302e2548c065879905820832065c54d0bc21c4c185875f078e1cb43d4814f025e047c094820f1ece3f1c09e902a805f04ec01780cb2a7e0b5a065c1dd019500be017928305ad00be0de81dd00165b5c017413b82762b6c0ee80bb05c104ee9f48320825704ec09541d182fe00f209dc13b088e47aa0d7c0fb0129054e1ac877a8277142c284907a814f07448a74095835206bc0d180a7012a07540a9813a82af309456082b917f1054e0d481af0346029c0eb836506da4e8402585ff060e15eca9187050a5504ee0ab95b2812b075c1b681d5012a04ec2f183bd02a5055e0eb836d2cf25b840ab40a7a442029a07dc1a32d5d029e0d180a706aa037417e8242814f068c000834f05ee0bec124800b01f6093c15f80a6849f0a34177955527420c24147824b875e596a124c33104320b942bc834f05f61bec00082f705de068cba888bd243255549d0830924a60a3a121c3c7001654fc2064029885e00a211dc431005108e62168028846b12ac0144233896e00a2117c42b005108b6214802884470fb40144221886a00a2107c53b0051080e211802883eb108401441ed883e00a20f2c41d0051078e20d802883c3106401441df882e00a20e7c41500510716209802883330fec0144193887200a20c5c437005106162198028825b18a40144121825a048206bc65301ad00b61a8802c83031b4c289402f878e00ba07cc58501f105ee09b866e82ef01841f04175aeaa064a0a0c141164d00ee31f803a82e708e401d416ba7d205fa067c0cf2e6905961d7816480c705c4031800e82cf109c014415f88020bda0aec1c7058a321a0aac23702e2) (q (ReplayFast.packedGroup 6 0x9c4009844f0fea4874a848010804f006c2f885f30c6618d401e802701da08641ca839f0103022c00540278c6600f435d8635013e16fc2f885f50036010402187b10f4e0d340409095015a124434a8fe70522009a040c03d006e113c3fa87fd243a4dbc34782b90101027e02082471e82456c2f88041230601042fa90990c6a18cc2f885f5003601040218037089e1fd490e88a72a1240642489184808708f412390db1e2a41f401b844f0ffa4dbc870823d21aa091c78a820321b2168c01e86bb21ba12440418ff48083006c11e85f50be218cc31a804103c200e4021809f20fe43a408c87fd26de039c875849101063fda073c6bb007a168c876409f808618d402081e1003617d42f8809f01ce168c8d888a710064a4c05d40e78082016c01c80e70f8e4fba073c633007a010c020863503c217d42f885f32526039c8d590a104c206b482840e782321aec851409f808200e431a81e1003617d4248809f10062024949936f01ce04640418fe881cf010401c863503c217c4041901e817742a408c91ae813f006c24880430c6a01040f085f10be618cc04f80bb07de032e062800a8177124405d91b70912167426784c1271e032c80f8e850ad6014428e830b2af5032e81185bb0b7e0474028831f06161d04880872e8177183c45c9022813f010c020863503c2006c2fa85f10c6616fc2d180ad013e00c430788b9034e3f7a056d31f0f12032a04fd0a7001240841388119052204743fc800b1026086409182c2808718d402081e10052006c11e82470bea17c42df80ad21ca427408c87f5243a229c8ce91a30922406c028929f0616183c98f91a08083006c11e82470bea17c42df80411e123c5c7a480bb02310106020823d048e18d40e7809f008606b478d409f8082091c2fa87f5013e06b4786409f848e17c408c81ad1ec1010e31a82470036073c020921d0c224a7c034829f0086027c7718dc7091613ca04fc491091236bc27940438c563b7a020c01b047a091c2fa85f10be618d407380430082027c7a68f1f1ee2113c07a92fb0fea3b9490e829f09223dda073cef31dda3bac77b8069008a113c07a87f51d9e487414f84911df1010600d823d048e17d431a8137039e0d2c0a280e71e363c140d3804102963bea0a2c01b048e17d431986350fea20dc13081c31e1a1194062859681cf1844034921d259e1bac14f929f0046141cabd80e709223d8c7bc81a706263c0a073cedf1dce069c18980e6826f006c11e82470bea17c42df8f091e2e3d2413080bb8fea487444f80b31e96124476d8051253e0c2c3078f4f263e3d42059c6bb0c8e0a4c3058690804701a4202401b826e006c0d38144803718d40178247047a17d40028137035a006c2f980b1016617c4057844f0fea487496780bb0ffa4a540f0904b0046070a05dcf3321ae453402d86eb0616079c283957b0e2602ea00dc137035a17d401780050be619140a69165208a006c830414d826e0fe40d685350bea00bc00285f10be618d42dd814d2392058c00d9052829b00bc2fa8247016600142ed814c828b04dc0d685f5005e091c00285f31eb23bd400d8efe826f17d401782470166001411e85f10c6a16fc2ed8137028a3d5c0a6c44f0ffa4a541fb8023818a008c08b4145826e049c01490ef2376113c3fa921d114e46f424c902500a24a7c185860f237e4c7c0af4137824e458479990d7089e1fd43fe921d26de229c8b184990106403a093c12722ba3ccc101914c824f049c01481e12315049e7a181cf1ea502be0579160820f0f0c94d40ed843216bc27240778c6618d423284e50046123c11e848d0c6a18cc06284650bea17c42f98077026e0a9c1f2820880ef123424782a704120e7413f836f03d1008e0628635048e00bc083807708ca17c42f9875702c20a6c2bf82d906ca03a4abc80290046191407e81d280ef15ec31a810706a618cc07686350c660314083835300ee119411e8247005e17d42f885f30c6618d4313813707ca030c0938209063e2b8c170818904260a9a076c00305424f9c29280fd0a4e15a40cb87a880ef1604001814500ee03b42d341458b0216ac85587a8826f0c44069908e820f18d40178247020e3d0c0e7854d1ea5041e01481e10a9a462a062c08f048e0562047c17f011d02be8c781e11ead02b60b48f49039e3d82047c08f0c66178401e409fa14a0784788408f8c66133c01e402f8bea17c42f986330c6a16ec2528003005e00f404f820d046a0624056816708ce08bc0e28469044602bc06282471ec23dd42cf8145011e03b2062c03d046a062423381c508d2088c05780c50203034c0a640c5845e059c00184a51ec23dd4196859f02020512057d0a103de46ac7d98247047e04dc88f90e9203e0f34917829107fe1fe2056c02f0c6618d404f820d046a06242fa85f10be602b4057809d03de05ac08381ed211a0314884416b86a2071c0b58f071e620bb40f18ef1035a3cd20b5c22103da42348a782ed035a410a083cf071e4603161e6827105d2057407581c6815f08d4252917f0162455c2358247047e3ea488990df026e0f3430880692472405a056c02f0c6618d404f820d046a062404e86350c6600bc04f820d046a062425281450c6a18cc2f9802f007a034c150409f8c6600bc01e85f1013d00be2f8802f094a588a04fc4a503e500be31a80c5020e) (ReplayFast.packedGroup 6 0xba4631953d05822b4a04bd16501123ef202ac07f0be218d431985f300ea0394017810303e617d4008813907260e441c78055012e03ac06180ff01ae061c64e86fb25cd03fe04b86330be217d400880750c6a00bc08185f301ca07cc09c807f071e01540028013021203fa04bc6330be217d400880750c6a00bc08185f301ca07cc09c807f071e01541c88393000a004c0748097278e03fe0c086bb021d01fe2f885f5002201d431a8633020617cc14d87a9269e03fc07281f300fe004c2de85bb07a25a3430183e3032a1c441ea40ff8c6617c42f98635005e01d4081829b0f5203940f980110bea16ec07f80eb01d2025cba6930d2d1a0f7a07fc5f10be618d4319802f00ea040c14d80e503e601fc3d485f5000a004c00885bd0b7609d407f83d100aa0ed4301810f0d16066c62f410fa39e0ba489440eb8f5200147de8f9905d203ac02a41038be617c408140e58b461e9c3d7839501d901d62f885f30c66041408d84cf01ca058414d82d90f46048c00886330372133c10484cf098203a40878075044a021a092c0d30285048e11f820900eb0da41b280750549039631980e482374cac082c5f10be618cc081c7a708921eba072c7a90022072c0dc816d0ba102262368275027501d624880e480ab1ea401f80548027004c319803d0a9a18cc01e80752862062203ac6330c6a004401785f500ea08fc01e932b007a02a4106808908da040c08f8ff3200a3f940e7811920061fd4246889f0166401a081c48f027a3e5c0e78f9a8113041409e81291f2901d603a81031e46049408d8f9501124002081c03d0982083423681031e52073c792848f023e3b5a081c11b005240140448f9a80eb442c89280291e4d004e31980110bea17c42f981230c6a18cc2f985f10bea00bc0088137007a051426781890206004c174812b00ea04bc78681cf1e1101d624787450531004e009848f00e904ae0978f06820718cc2f985f10bea00bc0088137028a040c174812b0e8a4242095c633007a02a4106846d099e06242fa811f0e8a3e2409e8fec820718cc01e86350be617d401785f1002204dc0a284cf0312040c85e9097023e073c7f7848f2149040e319803d0c6a17cc2fa802f0be2004409b8145099e062405482e70256412408f81290092405c0818fa8825700f4054820d08da0b9c01e84cf031202a42f9812b033a3e1408f813d1fb104ae01e84cf0be616ec2df814b01a608dc394812a829700f400180cc828b4cac01e4137807a168c00280ff038e0ba48b280e704e20f343fc881300320b32091c1c701ff033cb9892170f51039e0229513043a48bc13891c88197442c88c81e11e4d031689190d3211603d480540ad802217d42f9959e813f18cc01e80110bea17cc32e86fb2b3e0d2202ed0991e82010c02e915a806f00dc3fb922e80b7016c7be40778072078481191232152076c917401b9efa00a48c340138036004a02dd18703c246d2020c041040600a48ad40419ea2073c7a0401b80363cf40e78f4c804f07848d1401b840600a48ab4013a2e2467c0f08f648023010408f80130082004400d823d0be212340138295052243fa013c01b0022123c11e848d054e009c02d80c506a601da02dc05b2a96133c577405b8016131413b40138c6a009c0738029015a04643fe92950ff2204c13880450036027c009805b0b42010408f8011047a091c31985db091a4d5c0c486bb1e3a0a4406583f681cf009c05681190ff2204c138801b013e004c02d85a10082047c008848f047a12349ab84c1054e43e457780cb85860f1c03b40ad8036027c009805b0b42010408f80270022091c2fa86330c6a032c2469357015a42ea065c11f005212349ab8f0f015b1aec0c4409f8022191400d848f03a9016e020811f0195004e0098041004e006c008823d048e17d47908f1302321fd490e8177091a3dea009c0270bea18d401490bf008218d40138029047a047487e801b002209c4009848d23d1010601380410072016c00d8011091e08f42f8809f1ff6181c246902e813f009c02080390c6a00a402d801b0022123c11e85f5013e3f8c7fc81190c8a1ff47ed936f2991027e01380410c6a00a402d801b0022123c2fa85bb091a0754ba085211fda40a413880128083009c00d8011091e08f412385f50be2010202dc02700360044247823d048e17d42f8812f00833b547698ee102321fd444f848d01663b8a013c041025e010400d8011091e08f42fa85f1004e3f9c8098ff504e2004c2469014804f0104008801b047a17d42f8805b2126436c01b8607004d016e02080570022006c11e85f5008641f424690950c164e243034043806e1fdc227404180360044247823d048e17d42f88f071e2a3ce476c827100c2047c9fc848d1e75009e246917c8023006c12385f50be218cc31a80410086004484691531e6200dc02d844f0ffa4dbc9f740118be6027c00d80270b46168406980110082091c79a8f3d0b7e16ec39b8f3f01fe4e8439440278be2091c02080111e7217d478385f31e7a027c2df86350c66006c021803d0d763cec0568f3f004e1cdc79a4027848e3cf430880030922122476c929f10064a4c13084f31de1004604f8041003617c431a8203002245b42d181170c66027c00d85a303a1004631a8203013e18cc2f885f50036010402180270b461684848812f006e)))) (q (q (ReplayFast.packedGroup 6 0x440078ad700160edc163821f0a9a02a40024011801615ec007939b15ad003e00d800f15a6002c9108ad5067a1c4c22681890022230c3de815706862ae2008c00b00360044571844d0bc2003c56980d905c253d4260831e803700441e385c100150046008800f15a60e6c3ab850700160c2c1d3833d0e2605cc572872d288e2344411801b07820b540eb817906320b3c1bc954d0a9a044405b401b878e002c1048abb0f3e1762007c00f15c6003456b800b24422b542a68605285e062457282b701b6056c568400f8262003c572800d15ae0b84910923b15aa22f440f84412869003e0068ad70756596c09882e0801b002c006801705c20e140078ae30af215ec2a683db15ca0094008d22115a9003e163800a801b002c37b86fb02722b8a004d0cd00024d6a002c0d70d060022000c00100220f640068635000a00042fa85f10be6003c8c191ff218a011491787f50ffa48749b7801b2066123c24881ab235e47ec11f82cb2205006e00d81ab235e08fc8818611253d006e24691fb02ee440c11f80831ee9003e01180ef001e00143198001001a00dc26784c10be217cc9c786350bea004400d802f00b601dc78982e9079a047c57e82e3063d00be011800f000a18cc000800d006e133c26085f10be64e3c31a85f50022006c11f802f052200c4854868f079a047c402979929bd00c6030811901ea1fd490e8051261e0c2c8db80d32af500be9c79083220e0ba41e6811f063e0b1457e4023801e00143198001001a00dc26086350be617c42fa8011003600bc106846d00861fd490e889f00461244018823f027a3e4c0598fd4806318d400080050c6617cc2f885f50022003400d80370982003c017820d08da010c3fa921d004600fc138805b05d200c201fd0a91f1a078401f4043817604640f08ff11f1a00fe09e8f12805f000400285f5001e1aec0178803252604647f88491218d00be00780050c6600040068037098218d42f985f10bea004400d86bb0046124401f90c7027a0f940448fd4804700042fa863520463fc40f081191dd21fd411f92cf1ffe01a49878023206d003e3198001000a003401b86350be617c42fa80110036176c8c3909905d209c40fb802f0fea1aec90e9185001e124480c4037828e086426280a0801f456c9c784cf01a6003c0cc929f21c208fc7a0811d00b900be00680010be6461c2fa909905d200442f886330061006e247848d005e08fc84d848d0006006c35d9203218e3dec81a811d00ae00da00dc487007a133c0c4979b07ba1d1400d402f854e03c4021802f2106441c88282e904e21aec62e82c5038d00be02780530c1605dc017821b04620c3c81b4053a40640d439c8051240a0c341189078809f200c402929327fa046405990c68087438480c918501664ed40bb40238b7616fc37593b1004500fe8d881e11ef500be30581770fae3f82006c6350c66000c0028001002217d42f891172282422c08c87f5113e003411f8f2f03c200a48919137091a121c84d91452f361aec01e400da1a602cc8a2848d09220312002c005000242c2002c5f5005e001400085f10be618cc0a391cd23aa0864138813f013e0c92000c0010a9a0032018c3cd02b9004e94c9740801b000400680130c66044c91080532155007e0868086801b4cac000c0130c6a000c01785f10be618cc01e8001011e002c006801f01021e5cbb8958b01c20fac05a820f2375007e047800b002217d42f8863300621614205400d811e002c00885f50be217cc319863509ca007c0068031807e013a00fc633011e18d427285830c66023c31a84e50016000401e80130be217cc045845b0906000c280804d07720682000c01f2da6000431986350062160c27240318c6618d400084e5002606c4018922101ed00c6009801f07721e442228000803f000431980130be217cc31a87b10cb203b4272922106ca1dc40d880f72d3a1e42000c013002200bc2f8863300021964005801f224e00f435d80670d6244a2000c5f5005e0014319803d002600442f885f300aa010c11f80012256459487980e70d761fd48e7921d0f12474c987803100d241bc32291928003015400987970bea00bc0028633002217cc02c830507fa000405e4059802217d42f8863309f2513c01f83ea8087004c01780110c6a010c32580ca808717d40178055000a18d42f980751eb202c4322906f00b2006402140758bea00bc00282e900aa004c3cb8633007a18d400180110be201d432d809f05c6041c1a24075815a0ca202ac02f002217c431986350b76015419680af213601f432292a726f5015604e8116802704142f8802f002601542dd86350022449c8b085f5000a17cc8e48045245e1ff49b787f5243a1d1403a8f57025e0784a64816280eb08fc87891bb00ea0b240d2906c80eb04048c740558b46015400980110be217cc03a83b3010901d602a801100ea0f4203fc48f267101d62d185f30be2004c008836700fe01d4042c3e3018101fe00885f10be616ec2df8729018101560098011005e17d42f885f30c661ebc3d480cf02c20a6c16c836500aa168c09280c080eb02140c7823f065501560029127239207cc174809701860f346314013802200bc2fa85f10be618cc31a801300ea039408181f300fe0d9402a87a9019e058416c808d012f54f4074408d800a030c09d808d012e) (q (ReplayFast.packedGroup 6 0xb2011c06100ce01f4033803b00ce018400f80550006571401e961d0f52008c1a8809503d6192c0174023803e0184033803100aa000cb0e816f2446009404c804b008e0a14011402580ce007c030805500065714b0e863b0f51001602d805d010a0012010c4d51551007e01b803c8013002400f802503da080c03391ba80130094004801f231e088401040258012007c7a48f5703c6008603381dc803f00240ba80510355007600c81888013002403381928013185c0368009003e00740108f5702ce3d840228f748043002400f801d005208bc8dd80452399007e6e2822f1d250076029864501fa0752004c01f006e00740049176803f3ce48b0806702c9007679c86270306062c8b080512305002630b802c800f001c00181750d760022009c6130059002605281c9039e02b2003c04122ea009c7b4400380ce00d4001802d001208ac046803f0379000e01a80310072013c003802f00061dac04180f909fa140400e96db03520282001c0350072001c0188013009e000c245801d0ad5004e01a802f0072013c105867d0bee52fc28081a9014d001e01a8039091a123c003822b0025001e00380350072123c0104007806a00e42478007004a0244207801f045500e6068808f00ee01c4207822b007e014a018c031010100d636e8080801300b4115876b0c2e013c028800909f90086010876b00a2013c27e80f90cd619e401a8501000e00e4004802e8073013c00197930c2e07540cf82508067083c8ef4021809e014400194e1040a0084019802e80430144341801f8ed61954280401d80a20024276801f0d0601ec02d801c803f0144004802f010e1244274823709d6001c00f805900b60e4421d8075004214040ce8121013e006411c81df01724682010c5f720aa07f4114401f89da0144004802f2db6021c003801d00be007c280905503fa0a0200fc02f033a4e8200ec02f0f521dac280804901e5002627684e9000e01442f8924f00120084a70802d046e08acb6d876b0ede140400f806b003a0124037401f803e027c0168619041e0b4c1cc812f03c200e483390812341007e039801e803b0914043827c8027004cb6d804f00a202ba009c01d005a001c009819121360932009c04f0006004c02896de803b013c001801d0067004c0ea401d8bf20144105867d01f200d2003c007022648843208051005e192c247872d03aa4ce43d4876b0a02067c0a840078062013c0288003000e067400e801301c608aa00ec0b10aca01440d78007033a56ac0258113244214043208051009e17dc3b586f120aa1a0c11587cb072e031c17f803306da1e4405982b3003a018c3a391a081670acc00e91a68163001c0ce8051035e56ac02794c6800f06bc02881b50092001c0ea40af837a0fca053d6db09d213ac27a80a18fba054204fc0a7013e14242859064813f073482f40218db20084016408f8142027a00dc1270036049c0478f35038a3d12056c1e11ec50296052919c8153053c05c40a5839200a47a5409780c20152047c12703da08bc8a74063814a4472012c077004a02a4051806309d2025c0ce80032552188404740a980c613a404b819d280902968848239223501b601b802c804b018c04e806100ee13a403694c7012e009405240a18152061405040a98152078c0b391508153457c0e7918c8143027c0fa82392299027e04f915d229e07948b5409f813e462c0ef91b8813f07141169198813b00c401e400b83f6002a04dc0df0015025e9c6800a811f0334005408d877a002a045c3e9001502262e7800a810f04f4005408584c6002a041c0d300150206995800a80fb59e4005407ba85e002a03bc8a9001501d69cb800a80d31a1c00540678a9a002a031c547001501862bd800a80bf1e54005405d8f4a002a02dc7a3001501663ce800a80af131c00540558b52002a029c5a7001501462d1800a809f168400540458b3e002a021c581001500fe2bf800a807b17840054021840a0084115403b8152002a002c0b9000900de266800a8063133c005402f88ae01ea016c641000218e2005c02d0032002c0bf8615007900b60169275026a0372016c019022900960ce80d48047055400683030311006e11081e302ce3cc2008c6410002493a007c00b001e2c7c1638b3928fa2ab42bc838d2442008caaa8b11167603240088b01004a1bdc1f8401180164884588800f163e008c59d83af2aaa03241638b3928fa596c556400f878e004459d800f1602044c0b8801b16724884588833905a200bcb30815b15dd006e0088b3b078e044c0b8800f16020eac3aa9221002e2c44556833905a21c6c92980db0376233c468817907ce208c0eb831707820a2c577400f8016006c01680c90a8e56ec302800e805b002c9108b1100222cec00d8711067a511c46887bd0a9a00ec0b7818902ae1584562400f801e2bba00dcb3900160f1c02f82672dd615340168ac48023006c008402f80160adc157818928362b6a00dc3c5001600c400d8adb02fa2ce49d08179005e2c04a5c806324762324a1a403180162ab422693a1031242ac2fd8206805f05cc59c801b0046017c58f40238a22002a00dc00b0036144458f401b80360af40c4401b889a002a008d22116210036006809a801f0adc0c4400d801e2b5c0068ad3071e141c005801107721e7495e9339053a054a008cae50e1e) (ReplayFast.packedGroup 4 0xadc40f87bd063650d40ab821500460274855800b15ce2af416a810b0146000400a4011813a008c9108031026200449d090ab017e02ac0f883c50016019c00d80650f21006e24884990035004604e8023006a0f1c098806700620044016802503aa00740d94025803e02741e38131004a48840c6872d015203240118035002200b4033808b006e015c247802922e5009600f809d2442063439683c7026202a40648023006a00441aa8067011600c4074818903b24d0c1b7803723de015c00184110049004600f809d00ce022c910813100220324054872d226a00de02b820e806b027419e833f24422bea019c01f013a062415b8ae88063019c01d4011831a004200ac0150135000600082008023019c008402f80ce1402010c09d044e00840074011802206da014c149005207848d0401b88a6006a016c1a30021004e0ce801185fa019c01d81d503ae0d94008804325065602008d54903aa075c0088013005a007c00180ab000a04cc104402d807e0222009c005003e00449d087a88023019c04b40078022004c3c5400580ce4884003809d0032555407d83d90076177402c872d000900960968032800f001c017807f01a1001e012803b004e001a00ec04d2629001e018801f0026001c00e402780ae01a2012c025087e00f2012c617003e))) (q (ReplayFast.packedGroup 3 0x1c013809d041e01e2003c09d003e00040a081890062003c32d8067004e04b40038003004600248ec924d002600ba003c01f000e4782000c09d003e06241e3806700021df41d5808b001a0cf438881130192505c00a88d0801b02741e3807900020eaca0b801f013a48840188189119e22fc0498011056e0af4574800d157e0b5412081ff065d0006910800124ea00ca000c001003e02740c49275056e2be200ac7bd0029000600f809d067a062400593a1017e05e406487130002008c5848879103e22c4030808902ad005602b81568003007c04e80bf01921c4c9d08179067a00c400781890dda0af445e88c3001a) (q (ReplayFast.packedGroup 2 0x3400181412cb21092001c01f013a0034018800f0002002c00b8aa90aee00240338007031200fc02a870f00ae000c107812d282e06fc46788d10dee1fb43de95d3019e055c1bd839f15fa0bac01081c0801b02740038001075e00aa005c09d00f1002600f8067000e1df40454007800a02740008b290016) (ReplayFast.packedGroup 0 0x64002801f013a001c0008031001e062400580171552)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39199 : (runProg 6 (evenMask 217) (s39199,get4 s39199 0) p39199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h64 h76 h79 h80 h88 h98 h103 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s39199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R Z7118 u98 98),(R u1 Z3 1)⟩,⟨Z922,Z4467,(R Z7848 u64 64),Z922⟩,⟨Z1789,(R Z5335 u20 20),Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R Z6168 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3761,Z7493,(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1144 u88 88),Z4692,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1974,Z5455,Z1974,Z1974⟩,⟨Z2783,Z6576,Z2783,Z2783⟩⟩,⟨⟨(R u79 Z331 79),Z4010,Z7625,(R u79 Z331 79)⟩,⟨Z1355,Z4829,Z1355,Z1355⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5607,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u106 Z2982 106),Z6772,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z4273 u20 20),(R Z7761 u98 98),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1504 29),Z5105,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),Z5778,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3233 u64 64),Z6893,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,Z7143,(R u65 Z26 65)⟩,⟨Z962,Z4511,Z962,Z962⟩,⟨Z1826,(R Z5367 u20 20),Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z6264,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z186,Z3820,Z7534,Z186⟩,⟨Z1193,Z4753,Z1193,Z1193⟩,⟨(R (R u103 Z2028 103) u111 111),Z5494,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u103 Z2821 103),Z6640,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z362 16),Z4043,Z7703,(R u16 Z362 16)⟩,⟨Z1395,Z4853,Z1395,Z1395⟩,⟨Z2224,Z5657,Z2224,Z2224⟩,⟨Z3041,(R Z6817 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z595 76),Z4318,Z7780,(R u76 Z595 76)⟩,⟨(R u93 Z1536 93),Z5128,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2475,Z5859,Z2475,Z2475⟩,⟨Z3305,Z6989,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,Z7242,(R u1 Z43 1)⟩,⟨Z1029,Z4546,Z1029,Z1029⟩,⟨Z1851,(R Z5404 u20 20),Z1851,Z1851⟩,⟨(R Z2679 u124 124),(R Z6400 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z270,Z3875,Z7558,Z270⟩,⟨(R u24 Z1221 24),(R Z4788 u20 20),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u103 Z2058 103),Z5526,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u24 Z2850 24),(R Z6700 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z401 u80 80),Z4143,(R Z7726 u64 64),(R Z401 u80 80)⟩,⟨(R (R Z1434 u12 12) u20 20),Z4892,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u106 Z2270 106),Z5696,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3066 60),(R (R Z6847 u64 64) u98 98),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z696,Z4355,(R Z7802 u64 64),Z696⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5152,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2509 113),Z6004,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3337,(R Z7015 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3696,(R Z7354 u98 98),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z4588,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5430,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2754,Z6512,Z2754,Z2754⟩⟩,⟨⟨Z293,(R Z3988 u20 20),(R (R Z7596 u64 64) u98 98),Z293⟩,⟨Z1310,Z4809,Z1310,Z1310⟩,⟨Z2075,Z5557,Z2075,Z2075⟩,⟨(R Z2888 u88 88),Z6743,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u106 Z492 106),Z4175,(R Z7743 u98 98),(R u106 Z492 106)⟩,⟨(R u29 Z1478 29),(R Z5086 u20 20),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2315 109),Z5724,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3179 u64 64),Z6864,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z793 16),Z4406,(R Z7822 u64 64),(R u16 Z793 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5188,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z6084,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3412,(R Z7067 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,Z7126,(R u1 Z9 1)⟩,⟨Z927,Z4472,Z927,Z927⟩,⟨(R u103 Z1808 103),(R Z5340 u20 20),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2587 49),Z6200,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3767,Z7520,(R (R Z166 u12 12) u20 20)⟩,⟨Z1148,Z4702,Z1148,Z1148⟩,⟨(R u103 Z2006 103),Z5462,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2787,Z6592,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z336 103),Z4015,(R Z7688 u98 98),(R u103 Z336 103)⟩,⟨Z1359,Z4836,Z1359,Z1359⟩,⟨Z2197,Z5620,Z2197,Z2197⟩,⟨(R Z2994 u124 124),Z6797,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4280 u20 20),(R (R Z7768 u64 64) u98 98),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u29 Z1508 29),Z5111,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),Z5784,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3242,Z6952,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,Z7154,(R u65 Z30 65)⟩,⟨Z971,Z4518,Z971,Z971⟩,⟨Z1830,(R Z5372 u20 20),Z1830,Z1830⟩,⟨(R u60 Z2645 60),(R Z6291 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3825,(R Z7538 u64 64),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),Z4757,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2042,Z5499,Z2042,Z2042⟩,⟨(R u103 Z2829 103),(R Z6652 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4048,Z7708,(R u24 (R u16 Z367 16) 24)⟩,⟨Z1406,Z4858,Z1406,Z1406⟩,⟨Z2235,Z5662,Z2235,Z2235⟩,⟨(R Z3046 u124 124),Z6832,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4328,(R Z7786 u64 64),(R u76 Z605 76)⟩,⟨(R u29 Z1555 29),Z5134,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u111 111),Z5868,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨(R Z3312 u124 124),(R Z6998 u98 98),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R Z7254 u98 98),(R u65 Z63 65)⟩,⟨(R Z1036 u88 88),Z4551,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1861,(R Z5410 u20 20),Z1861,Z1861⟩,⟨(R u113 Z2708 113),Z6420,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,Z3879,(R Z7565 u64 64),Z281⟩,⟨(R u24 Z1225 24),(R Z4794 u20 20),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨(R u103 Z2062 103),Z5532,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u24 Z2859 24),Z6713,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z406,Z4151,(R Z7731 u64 64),Z406⟩,⟨(R u76 Z1445 76),Z4897,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u76 Z2277 76),Z5701,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6851,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4366,Z7809,(R (R Z719 u77 77) u80 80)⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5159,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u113 Z2513 113),Z6020,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3353,Z7022,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,Z7364,(R u1 Z104 1)⟩,⟨(R u24 Z1096 24),Z4607,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1937,Z5437,Z1937,Z1937⟩,⟨Z2764,Z6528,Z2764,Z2764⟩⟩,⟨⟨Z297,Z3994,Z7600,Z297⟩,⟨Z1322,Z4814,Z1322,Z1322⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5576,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z2892 u88 88),(R Z6747 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4184,(R (R Z7747 u64 64) u98 98),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u93 Z1486 93),Z5090,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z5742,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,(R Z6868 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4415,(R Z7829 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5314 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6096,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3425,Z7086,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,(R Z7130 u98 98),(R u1 Z16 1)⟩,⟨Z933,Z4492,Z933,Z933⟩,⟨Z1818,(R Z5352 u20 20),Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6216,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3794,(R Z7524 u98 98),(R u76 Z175 76)⟩,⟨(R u24 Z1154 24),Z4708,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2013 103),Z5469,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2810 u39 39),Z6608,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u79 Z343 79),Z4028,(R Z7692 u98 98),(R u79 Z343 79)⟩,⟨Z1370,Z4840,Z1370,Z1370⟩,⟨Z2210,Z5639,Z2210,Z2210⟩,⟨(R u60 Z3006 60),Z6803,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4296 u20 20),Z7772,(R u79 Z550 79)⟩,⟨(R u93 Z1528 93),Z5117,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z5807,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3263 u111 111),Z6966,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7165,Z35⟩,⟨Z986,Z4531,Z986,Z986⟩,⟨Z1834,(R Z5378 u20 20),Z1834,Z1834⟩,⟨Z2664,(R Z6364 u98 98),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),Z3858,Z7542,(R u65 Z232 65)⟩,⟨(R u24 Z1204 24),Z4763,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2046,Z5505,Z2046,Z2046⟩,⟨(R u103 Z2833 103),Z6668,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z371 16),Z4132,Z7713,(R u16 Z371 16)⟩,⟨Z1410,Z4866,Z1410,Z1410⟩,⟨(R Z2240 u111 111),Z5668,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3050 u124 124),(R Z6839 u98 98),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4335,(R Z7793 u64 64),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1568 29),Z5139,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2491 49),Z5964,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3316 u124 124),Z7003,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,Z7260,(R u65 Z69 65)⟩,⟨(R Z1040 u88 88),Z4567,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1865 u98 98),Z5418,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2731,Z6436,Z2731,Z2731⟩⟩,⟨⟨Z285,Z3883,Z7586,Z285⟩,⟨(R u29 Z1255 29),Z4799,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2066 103),Z5538,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2869,Z6732,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z447 65),Z4156,(R Z7735 u98 98),(R u65 Z447 65)⟩,⟨(R u76 Z1453 76),(R Z5073 u20 20),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u76 Z2286 76),Z5711,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6855 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u79 Z767 79),Z4378,Z7813,(R u79 Z767 79)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5164,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6048,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3372,Z7028,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7377,(R u65 Z118 65)⟩,⟨(R u24 Z1108 24),Z4616,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1946,Z5443,Z1946,Z1946⟩,⟨Z2774,(R Z6544 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R Z321 u15 15),Z4000,Z7607,(R Z321 u15 15)⟩,⟨Z1329,Z4820,Z1329,Z1329⟩,⟨(R u106 Z2165 106),Z5583,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2927 113),(R Z6754 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z502,(R Z4254 u20 20),(R Z7751 u98 98),Z502⟩,⟨(R u93 Z1492 93),Z5096,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z5748,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3200,Z6875,Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4426,Z7835,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1734 u42 42),(R Z5322 u20 20),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2549 113),Z6136,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3470,(R Z7094 u64 64),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R (R Z7136 u64 64) u98 98),(R u65 Z21 65)⟩,⟨(R Z957 u20 20),Z4498,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1822,(R Z5359 u20 20),Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6244,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3811,(R (R Z7530 u64 64) u98 98),(R u76 Z181 76)⟩,⟨Z1167,Z4719,Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z5476,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2816 103),Z6624,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u24 Z356 24),Z4034,Z7697,(R u24 Z356 24)⟩,⟨Z1383,Z4847,Z1383,Z1383⟩,⟨Z2215,Z5648,Z2215,Z2215⟩,⟨Z3015,Z6810,Z3015,Z3015⟩⟩,⟨⟨(R u79 Z557 79),(R Z4308 u20 20),Z7776,(R u79 Z557 79)⟩,⟨(R u93 Z1532 93),Z5123,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u16 Z2453 16),Z5853,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3298,Z6984,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z7207,(R u1 Z39 1)⟩,⟨Z1019,Z4536,Z1019,Z1019⟩,⟨Z1838,(R Z5386 u20 20),Z1838,Z1838⟩,⟨(R Z2675 u124 124),Z6380,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z262,Z3866,Z7546,Z262⟩,⟨(R u24 Z1211 24),(R Z4784 u20 20),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2050,Z5516,Z2050,Z2050⟩,⟨Z2843,Z6684,Z2843,Z2843⟩⟩,⟨⟨Z383,Z4138,Z7720,Z383⟩,⟨Z1414,Z4874,Z1414,Z1414⟩,⟨(R u60 Z2248 60),Z5676,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3056 60),(R Z6843 u98 98),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4350,Z7797,(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1583 93),Z5146,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),Z5988,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,Z7011,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3677,Z7312,(R u1 Z90 1)⟩,⟨(R u29 Z1057 29),Z4576,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1870 u98 98),Z5425,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2744,(R Z6496 u98 98),Z2744,Z2744⟩⟩,⟨⟨Z289,Z3978,(R Z7590 u98 98),Z289⟩,⟨(R u93 Z1292 93),Z4803,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2071,Z5547,Z2071,Z2071⟩,⟨Z2877,(R Z6738 u98 98),Z2877,Z2877⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4170,(R Z7739 u98 98),(R (R Z483 u12 12) u42 42)⟩,⟨(R u29 Z1472 29),(R Z5077 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2305 45),Z5719,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6860,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4384,Z7818,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5182,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6068,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3382,Z7050,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7394 u64 64),(R u65 Z128 65)⟩,⟨Z1128,Z4676,Z1128,Z1128⟩,⟨Z1965,Z5450,Z1965,Z1965⟩,⟨Z2778,(R Z6560 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4005,Z7614,(R (R Z325 u15 15) u39 39)⟩,⟨Z1347,Z4825,Z1347,Z1347⟩,⟨(R u106 Z2175 106),Z5598,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z2950 60),Z6760,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z512,(R Z4262 u20 20),(R Z7757 u98 98),Z512⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5101,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2339 45),Z5759,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3208,Z6879,Z3208,Z3208⟩⟩,⟨⟨(R Z906 u20 20),Z4450,Z7844,(R Z906 u20 20)⟩,⟨Z1765,(R Z5329 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6152,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3491,Z7100,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,Z7119,(R u1 Z4 1)⟩,⟨Z923,Z4468,(R Z7850 u64 64),Z923⟩,⟨(R Z1791 u39 39),(R Z5336 u20 20),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2578 49),Z6184,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3762,(R Z7500 u64 64),(R Z163 u12 12)⟩,⟨(R Z1145 u88 88),Z4694,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1975 u98 98),Z5458,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2784,Z6580,Z2784,Z2784⟩⟩,⟨⟨(R u103 Z333 103),Z4011,(R Z7626 u64 64),(R u103 Z333 103)⟩,⟨Z1356,Z4832,Z1356,Z1356⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5608,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u106 Z2989 106),Z6775,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4274 u20 20),(R (R Z7762 u64 64) u98 98),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u29 Z1505 29),Z5106,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5779,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3234 u64 64),Z6896,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7144 u64 64),(R u65 Z27 65)⟩,⟨Z967,Z4512,Z967,Z967⟩,⟨Z1827,(R Z5368 u20 20),Z1827,Z1827⟩,⟨(R u113 Z2616 113),Z6272,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3821,Z7535,(R u76 Z187 76)⟩,⟨(R Z1195 u88 88),Z4754,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5495,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2822,Z6644,Z2822,Z2822⟩⟩,⟨⟨(R u24 Z363 24),Z4044,(R Z7704 u64 64),(R u24 Z363 24)⟩,⟨Z1396,Z4854,Z1396,Z1396⟩,⟨Z2225,Z5658,Z2225,Z2225⟩,⟨Z3042,(R Z6829 u98 98),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z599 76),Z4322,(R Z7781 u64 64),(R u76 Z599 76)⟩,⟨Z1552,Z5129,Z1552,Z1552⟩,⟨Z2478,Z5862,Z2478,Z2478⟩,⟨Z3306,Z6990,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R Z7248 u98 98),(R u1 Z44 1)⟩,⟨Z1030,Z4547,Z1030,Z1030⟩,⟨Z1852,(R Z5406 u20 20),Z1852,Z1852⟩,⟨(R Z2680 u124 124),Z6408,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z275,Z3876,Z7559,Z275⟩,⟨(R u24 (R Z1222 u20 20) 24),(R Z4789 u20 20),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u103 Z2059 103),Z5527,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2852,Z6704,Z2852,Z2852⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4146,Z7727,(R (R Z403 u80 80) u88 88)⟩,⟨Z1441,Z4893,Z1441,Z1441⟩,⟨(R u106 (R u76 Z2272 76) 106),Z5697,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u60 Z3067 60),Z6848,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z714,Z4356,Z7803,Z714⟩,⟨(R u93 Z1594 93),Z5153,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z6008,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3341,Z7016,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R Z7355 u98 98),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z4599,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5432,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2757,Z6516,Z2757,Z2757⟩⟩,⟨⟨Z294,Z3990,Z7597,Z294⟩,⟨Z1315,Z4811,Z1315,Z1315⟩,⟨Z2076,Z5572,Z2076,Z2076⟩,⟨(R Z2889 u88 88),Z6744,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u106 Z495 106),Z4176,(R Z7744 u98 98),(R u106 Z495 106)⟩,⟨(R u29 Z1483 29),(R Z5087 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z5738,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3180 u64 64),Z6865,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z797 16),Z4407,Z7824,(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5189,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z6088,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3413,Z7082,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3506,(R Z7127 u64 64),(R u1 Z10 1)⟩,⟨Z930,Z4474,Z930,Z930⟩,⟨(R u103 Z1809 103),(R Z5341 u20 20),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2588 49),Z6204,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3773,(R Z7521 u64 64),(R (R Z167 u12 12) u20 20)⟩,⟨(R u24 Z1149 24),Z4703,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2007 103),Z5463,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2796,Z6596,Z2796,Z2796⟩⟩,⟨⟨(R u79 Z340 79),Z4016,(R Z7689 u98 98),(R u79 Z340 79)⟩,⟨Z1360,Z4837,Z1360,Z1360⟩,⟨Z2198,Z5621,Z2198,Z2198⟩,⟨Z2999,Z6798,Z2999,Z2999⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4292 u20 20),Z7769,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u29 Z1509 29),Z5114,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),Z5785,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3258 u111 111),Z6956,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z7156,(R u65 Z31 65)⟩,⟨Z983,Z4519,Z983,Z983⟩,⟨Z1831,(R Z5373 u20 20),Z1831,Z1831⟩,⟨(R Z2651 u20 20),(R Z6292 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,Z7539,(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z4758,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2043,Z5501,Z2043,Z2043⟩,⟨(R u103 Z2830 103),Z6656,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4126 u20 20),Z7709,(R u16 Z368 16)⟩,⟨Z1407,Z4859,Z1407,Z1407⟩,⟨(R Z2236 u111 111),Z5663,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3047 u124 124),Z6833,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z606 76),Z4330,Z7788,(R u76 Z606 76)⟩,⟨(R u29 Z1557 29),Z5136,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2485 u80 80) u111 111),Z5871,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨(R Z3313 u124 124),(R (R Z7000 u64 64) u98 98),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,Z7257,(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),Z4552,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1862,(R Z5411 u20 20),Z1862,Z1862⟩,⟨(R u113 Z2713 113),Z6424,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z282,Z3880,(R Z7566 u64 64),Z282⟩,⟨(R u24 (R Z1226 u20 20) 24),(R Z4795 u20 20),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨(R u103 Z2063 103),Z5533,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2861 u64 64),Z6723,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4152,(R Z7732 u64 64),(R u1 Z408 1)⟩,⟨(R u76 Z1447 76),Z4899,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u106 Z2279 106),Z5704,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6852,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4368,Z7810,(R (R Z720 u77 77) u80 80)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5160,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u113 Z2514 113),Z6024,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3355,Z7025,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,Z7367,(R u65 Z115 65)⟩,⟨(R u24 Z1098 24),Z4608,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1940,Z5438,Z1940,Z1940⟩,⟨Z2769,(R Z6532 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z298,Z3996,Z7601,Z298⟩,⟨Z1323,Z4815,Z1323,Z1323⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5577,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2893,Z6750,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z499 76),Z4186,(R Z7748 u98 98),(R u76 Z499 76)⟩,⟨(R u93 Z1488 93),Z5091,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z5743,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3195,Z6869,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4418,Z7830,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5316 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6120,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3427,Z7087,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R Z7132 u98 98),(R u1 Z18 1)⟩,⟨Z934,Z4494,Z934,Z934⟩,⟨Z1819,(R Z5353 u20 20),Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z6220,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3795,(R Z7526 u98 98),(R u76 Z176 76)⟩,⟨(R u24 Z1155 24),Z4714,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2015 103),Z5471,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2812 u39 39),Z6612,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4030,(R Z7694 u98 98),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1380,Z4843,Z1380,Z1380⟩,⟨Z2211,Z5643,Z2211,Z2211⟩,⟨(R u60 Z3009 60),(R Z6805 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4298 u20 20),Z7773,(R u79 Z551 79)⟩,⟨(R u93 Z1529 93),Z5118,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z5809,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3292,(R Z6970 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7166 u64 64),(R u1 Z36 1)⟩,⟨Z988,Z4532,Z988,Z988⟩,⟨Z1835,(R Z5380 u20 20),Z1835,Z1835⟩,⟨Z2667,Z6368,Z2667,Z2667⟩⟩,⟨⟨(R Z244 u77 77),Z3859,Z7543,(R Z244 u77 77)⟩,⟨(R u24 Z1205 24),Z4764,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2047,Z5508,Z2047,Z2047⟩,⟨Z2835,(R Z6672 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u24 Z372 24),Z4134,Z7715,(R u24 Z372 24)⟩,⟨Z1411,Z4867,Z1411,Z1411⟩,⟨(R Z2241 u111 111),Z5670,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3051,(R Z6840 u98 98),Z3051,Z3051⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4336,Z7794,(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1580 93),Z5142,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2493 49),Z5968,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3317,Z7004,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3671,Z7267,(R Z87 u98 98)⟩,⟨(R Z1041 u88 88),Z4568,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1866 u98 98),Z5419,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2734,Z6440,Z2734,Z2734⟩⟩,⟨⟨Z286,Z3885,(R Z7587 u64 64),Z286⟩,⟨(R u93 Z1281 93),Z4800,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,Z5540,Z2067,Z2067⟩,⟨Z2871,Z6734,Z2871,Z2871⟩⟩,⟨⟨(R Z455 u77 77),Z4166,(R Z7736 u98 98),(R Z455 u77 77)⟩,⟨(R u76 Z1456 76),(R Z5074 u20 20),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2297 45),Z5712,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6856,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4379,Z7815,(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R Z1654 u88 88),Z5178,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2518 113),Z6052,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3373,Z7029,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,Z7380,(R u65 Z125 65)⟩,⟨(R u24 Z1111 24),Z4619,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1948,Z5445,Z1948,Z1948⟩,⟨Z2775,(R Z6548 u98 98),Z2775,Z2775⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4002,Z7609,(R (R Z322 u15 15) u39 39)⟩,⟨Z1330,Z4821,Z1330,Z1330⟩,⟨(R u106 Z2166 106),Z5589,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2933 113),Z6755,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4256 u20 20),(R Z7752 u98 98),(R u106 Z503 106)⟩,⟨(R u93 Z1493 93),Z5097,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z5749,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3202,Z6876,Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4427,(R Z7836 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,(R Z5323 u20 20),Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z6140,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3471,Z7096,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z7138,(R u65 Z22 65)⟩,⟨(R Z958 u20 20),Z4500,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1823,(R Z5362 u20 20),Z1823,Z1823⟩,⟨(R u113 Z2612 113),Z6252,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3813,Z7531,(R u76 Z182 76)⟩,⟨Z1186,Z4731,Z1186,Z1186⟩,⟨(R (R u103 Z2024 103) u111 111),Z5477,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2817,(R Z6628 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z358 16),Z4035,Z7698,(R u16 Z358 16)⟩,⟨Z1384,Z4848,Z1384,Z1384⟩,⟨Z2217,Z5649,Z2217,Z2217⟩,⟨Z3018,Z6811,Z3018,Z3018⟩⟩,⟨⟨Z558,(R Z4310 u20 20),Z7777,Z558⟩,⟨(R u93 Z1533 93),Z5125,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2456 u64 64),Z5855,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3299,Z6985,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R Z7238 u98 98),(R u1 Z40 1)⟩,⟨Z1023,Z4538,Z1023,Z1023⟩,⟨Z1839,(R Z5388 u20 20),Z1839,Z1839⟩,⟨(R Z2676 u124 124),Z6384,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z263,Z3868,Z7548,Z263⟩,⟨(R u24 Z1215 24),(R Z4785 u20 20),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2053 u39 39),Z5521,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u24 Z2844 24),(R Z6688 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z386,Z4139,Z7721,Z386⟩,⟨(R u60 Z1417 60),Z4875,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2250 60),Z5678,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3060 60),(R Z6844 u98 98),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4351,Z7798,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),Z5147,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R Z5992 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,Z7012,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,Z7323,(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z4584,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5426,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2748,Z6500,Z2748,Z2748⟩⟩,⟨⟨Z290,Z3979,(R Z7592 u98 98),Z290⟩,⟨(R u93 Z1293 93),Z4804,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2072,Z5549,Z2072,Z2072⟩,⟨Z2878,Z6739,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z486 76),Z4171,(R (R Z7740 u64 64) u98 98),(R u76 Z486 76)⟩,⟨(R u29 Z1473 29),(R Z5078 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2307 45),Z5720,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6861,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4402,Z7819,(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5183,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,Z6072,Z2522,Z2522⟩,⟨Z3384,Z7055,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,Z7395,(R u65 Z129 65)⟩,⟨Z1140,Z4679,Z1140,Z1140⟩,⟨Z1966,Z5452,Z1966,Z1966⟩,⟨Z2780,(R Z6564 u98 98),Z2780,Z2780⟩⟩,⟨⟨(R u79 Z328 79),Z4006,Z7616,(R u79 Z328 79)⟩,⟨Z1348,Z4826,Z1348,Z1348⟩,⟨(R u106 Z2178 106),Z5602,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z2959 60),Z6766,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z4266 u20 20),(R (R Z7758 u64 64) u98 98),(R (R Z533 u12 12) u15 15)⟩,⟨Z1500,Z5102,Z1500,Z1500⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5760,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3209,(R Z6880 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z907 u20 20),Z4452,(R Z7845 u64 64),(R Z907 u20 20)⟩,⟨Z1773,(R Z5330 u20 20),Z1773,Z1773⟩,⟨(R u113 Z2557 113),Z6156,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3493,Z7102,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,Z7121,(R u1 Z5 1)⟩,⟨Z924,Z4470,(R Z7851 u64 64),Z924⟩,⟨(R u103 Z1796 103),(R Z5338 u20 20),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2579 49),Z6192,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3763,Z7514,(R Z164 u20 20)⟩,⟨Z1146,Z4695,Z1146,Z1146⟩,⟨(R Z1976 u98 98),Z5459,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2785,Z6584,Z2785,Z2785⟩⟩,⟨⟨(R u79 Z334 79),Z4012,(R Z7629 u64 64),(R u79 Z334 79)⟩,⟨Z1357,Z4833,Z1357,Z1357⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5612,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨(R u106 Z2991 106),Z6793,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4276 u20 20),(R (R Z7765 u64 64) u98 98),(R u76 Z541 76)⟩,⟨(R u29 Z1506 29),Z5109,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5781,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3235 u64 64),Z6914,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,Z7145,(R u65 Z28 65)⟩,⟨Z968,Z4515,Z968,Z968⟩,⟨Z1828,(R Z5369 u20 20),Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6280,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z190,Z3823,Z7536,Z190⟩,⟨(R Z1196 u88 88),Z4755,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2030,Z5497,Z2030,Z2030⟩,⟨(R u103 Z2823 103),Z6648,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z364 16),Z4046,Z7705,(R u16 Z364 16)⟩,⟨Z1401,Z4855,Z1401,Z1401⟩,⟨Z2229,Z5659,Z2229,Z2229⟩,⟨Z3043,Z6830,Z3043,Z3043⟩⟩,⟨⟨(R u76 Z600 76),Z4326,Z7782,(R u76 Z600 76)⟩,⟨Z1553,Z5132,Z1553,Z1553⟩,⟨(R Z2482 u111 111),Z5864,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3310,(R Z6992 u98 98),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R Z7249 u98 98),(R u1 Z45 1)⟩,⟨Z1031,Z4548,Z1031,Z1031⟩,⟨Z1853,(R Z5407 u20 20),Z1853,Z1853⟩,⟨Z2681,(R Z6412 u98 98),Z2681,Z2681⟩⟩,⟨⟨Z276,Z3877,(R Z7560 u64 64),Z276⟩,⟨(R u24 (R Z1223 u20 20) 24),(R Z4790 u20 20),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R u103 Z2060 103),Z5528,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u24 Z2853 24),(R Z6708 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4147,(R Z7729 u64 64),(R (R Z404 u80 80) u88 88)⟩,⟨(R u76 Z1442 76),Z4894,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2273,Z5698,Z2273,Z2273⟩,⟨(R u60 Z3068 60),Z6849,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z715,Z4362,Z7806,Z715⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5155,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2511 113),Z6012,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3351,Z7017,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R Z7360 u98 98),(R u1 Z102 1)⟩,⟨Z1091,Z4603,Z1091,Z1091⟩,⟨Z1924,Z5433,Z1924,Z1924⟩,⟨Z2762,Z6520,Z2762,Z2762⟩⟩,⟨⟨Z295,Z3991,Z7598,Z295⟩,⟨Z1317,Z4812,Z1317,Z1317⟩,⟨Z2082,Z5573,Z2082,Z2082⟩,⟨(R Z2890 u88 88),Z6745,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u76 Z496 76),Z4182,(R Z7745 u98 98),(R u76 Z496 76)⟩,⟨(R u93 Z1484 93),Z5088,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5739,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3181 u64 64),Z6866,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),Z4408,Z7825,(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5192,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6092,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3417,Z7084,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R Z7128 u98 98),(R u1 Z12 1)⟩,⟨Z931,Z4476,Z931,Z931⟩,⟨(R u103 Z1810 103),(R Z5342 u20 20),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2589 49),Z6208,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3774,(R Z7522 u98 98),(R u76 Z172 76)⟩,⟨(R u24 Z1152 24),Z4704,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 Z2009 103),Z5464,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2808 u39 39),(R Z6600 u64 64),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4026,(R Z7690 u98 98),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1368,Z4838,Z1368,Z1368⟩,⟨Z2199,Z5623,Z2199,Z2199⟩,⟨(R u60 Z3000 60),Z6799,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4294 u20 20),Z7770,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u29 Z1510 29),Z5115,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),Z5803,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3260 u111 111),(R Z6958 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R Z7157 u64 64),(R u65 Z32 65)⟩,⟨Z984,Z4520,Z984,Z984⟩,⟨Z1832,(R Z5376 u20 20),Z1832,Z1832⟩,⟨Z2660,Z6352,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z226 65),Z3830,Z7540,(R u65 Z226 65)⟩,⟨Z1200,Z4759,Z1200,Z1200⟩,⟨Z2044,Z5502,Z2044,Z2044⟩,⟨Z2831,Z6660,Z2831,Z2831⟩⟩,⟨⟨(R u24 Z369 24),(R Z4128 u20 20),Z7710,(R u24 Z369 24)⟩,⟨Z1408,Z4863,Z1408,Z1408⟩,⟨(R Z2237 u111 111),Z5666,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3048 u124 124),Z6837,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u76 Z607 76),Z4331,Z7789,(R u76 Z607 76)⟩,⟨(R u29 Z1564 29),Z5137,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u111 111),Z5956,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3314,Z7001,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,Z7258,(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),Z4555,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1863,(R Z5414 u20 20),Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z6428,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,Z3881,Z7581,Z283⟩,⟨(R u24 (R Z1227 u20 20) 24),(R Z4797 u20 20),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨(R u103 Z2064 103),Z5536,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2867,Z6729,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z434 65),Z4154,(R Z7733 u98 98),(R u65 Z434 65)⟩,⟨Z1450,Z4900,Z1450,Z1450⟩,⟨(R u106 (R u76 Z2281 76) 106),Z5707,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6853,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4370,(R Z7811 u64 64),(R (R Z721 u77 77) u80 80)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5161,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2515 113),(R Z6028 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3357,(R Z7026 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,Z7372,(R u65 Z116 65)⟩,⟨(R u24 Z1099 24),Z4614,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1943,Z5439,Z1943,Z1943⟩,⟨Z2772,(R Z6536 u98 98),Z2772,Z2772⟩⟩,⟨⟨Z299,Z3998,(R Z7604 u64 64),Z299⟩,⟨Z1327,Z4816,Z1327,Z1327⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5579,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u49 Z2895 49),Z6751,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4187,(R Z7749 u98 98),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u93 Z1489 93),Z5092,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z5745,Z2329,Z2329⟩,⟨Z3198,Z6872,Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4420,(R Z7831 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1725,(R Z5317 u20 20),Z1725,Z1725⟩,⟨(R u49 Z2531 49),Z6128,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3452,Z7088,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R Z7133 u98 98),(R u65 Z19 65)⟩,⟨Z936,Z4495,Z936,Z936⟩,⟨Z1820,(R Z5357 u20 20),Z1820,Z1820⟩,⟨(R u113 Z2603 113),Z6228,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3799,(R Z7527 u98 98),(R u76 Z178 76)⟩,⟨(R u24 Z1158 24),Z4715,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2016 103),Z5472,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2813 u39 39),Z6616,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4031,(R Z7695 u98 98),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1381,Z4844,Z1381,Z1381⟩,⟨Z2212,Z5645,Z2212,Z2212⟩,⟨Z3011,(R Z6808 u98 98),Z3011,Z3011⟩⟩,⟨⟨(R u79 Z555 79),(R Z4300 u20 20),Z7774,(R u79 Z555 79)⟩,⟨(R u93 Z1530 93),Z5121,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z5813,Z2435,Z2435⟩,⟨Z3293,(R Z6982 u98 98),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R Z7169 u64 64),(R u1 Z37 1)⟩,⟨Z1017,Z4534,Z1017,Z1017⟩,⟨Z1836,(R Z5381 u20 20),Z1836,Z1836⟩,⟨Z2670,Z6372,Z2670,Z2670⟩⟩,⟨⟨Z247,Z3860,Z7544,Z247⟩,⟨(R u24 Z1209 24),Z4766,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2048,Z5510,Z2048,Z2048⟩,⟨Z2840,Z6676,Z2840,Z2840⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4135,Z7716,(R u24 (R u16 Z373 16) 24)⟩,⟨Z1412,Z4871,Z1412,Z1412⟩,⟨Z2242,Z5671,Z2242,Z2242⟩,⟨(R u60 Z3054 60),(R Z6841 u98 98),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4346,(R Z7795 u64 64),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1581 93),Z5143,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z5976,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3318,(R Z7008 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z7285,Z88⟩,⟨Z1042,Z4571,Z1042,Z1042⟩,⟨(R Z1867 u98 98),Z5420,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2736,Z6444,Z2736,Z2736⟩⟩,⟨⟨Z287,Z3886,(R Z7588 u98 98),Z287⟩,⟨(R u93 Z1286 93),Z4801,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2068,Z5541,Z2068,Z2068⟩,⟨Z2872,Z6735,Z2872,Z2872⟩⟩,⟨⟨Z459,Z4167,(R Z7737 u98 98),Z459⟩,⟨(R Z1461 u124 124),(R Z5075 u20 20),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2301 45),Z5713,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6857,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4380,(R Z7816 u64 64),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R Z1655 u80 80),Z5179,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2519 113),Z6060,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3375,(R Z7033 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,Z7386,(R u65 Z126 65)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨Z1949,Z5448,Z1949,Z1949⟩,⟨Z2776,(R Z6552 u98 98),Z2776,Z2776⟩⟩,⟨⟨(R Z323 u39 39),Z4003,Z7610,(R Z323 u39 39)⟩,⟨Z1331,Z4822,Z1331,Z1331⟩,⟨(R u106 Z2172 106),Z5593,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2934 113),Z6756,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4258 u20 20),(R (R Z7753 u64 64) u98 98),(R u106 Z504 106)⟩,⟨(R u93 Z1495 93),Z5098,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z5752,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3205,(R Z6877 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z883,Z4428,Z7840,Z883⟩,⟨(R Z1736 u42 42),(R Z5327 u20 20),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2552 113),Z6144,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,(R Z7097 u98 98),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7139,(R u65 Z23 65)⟩,⟨(R Z959 u20 20),Z4507,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1824,(R Z5363 u20 20),Z1824,Z1824⟩,⟨(R u113 Z2613 113),(R Z6256 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3816,Z7532,(R u76 Z184 76)⟩,⟨Z1190,Z4732,Z1190,Z1190⟩,⟨(R (R u103 Z2025 103) u111 111),Z5479,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u103 Z2819 103),Z6632,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u24 Z359 24),Z4036,Z7699,(R u24 Z359 24)⟩,⟨Z1385,Z4849,Z1385,Z1385⟩,⟨Z2218,Z5653,Z2218,Z2218⟩,⟨Z3037,Z6814,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z593 76),(R Z4312 u20 20),Z7778,(R u76 Z593 76)⟩,⟨(R u93 Z1534 93),Z5126,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2472,Z5856,Z2472,Z2472⟩,⟨Z3300,Z6986,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,Z7239,(R u1 Z41 1)⟩,⟨Z1024,Z4539,Z1024,Z1024⟩,⟨Z1849,(R Z5389 u20 20),Z1849,Z1849⟩,⟨Z2677,Z6388,Z2677,Z2677⟩⟩,⟨⟨Z267,Z3873,Z7549,Z267⟩,⟨(R u24 Z1216 24),(R Z4786 u20 20),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2055 u39 39),Z5522,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2846,Z6692,Z2846,Z2846⟩⟩,⟨⟨Z392,Z4140,Z7724,Z392⟩,⟨(R u60 Z1420 60),Z4889,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2259 60),Z5693,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3061 60),(R Z6845 u98 98),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z671,Z4352,Z7799,Z671⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5148,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2507 113),Z5996,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3333,Z7013,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,Z7325,(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z4586,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z5427,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,Z6504,Z2749,Z2749⟩⟩,⟨⟨Z291,Z3980,(R Z7593 u98 98),Z291⟩,⟨Z1304,Z4807,Z1304,Z1304⟩,⟨Z2073,Z5554,Z2073,Z2073⟩,⟨Z2880,Z6740,Z2880,Z2880⟩⟩,⟨⟨(R u76 Z488 76),Z4172,(R Z7741 u98 98),(R u76 Z488 76)⟩,⟨(R u29 Z1475 29),(R Z5082 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),Z5721,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6862 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z791 16),Z4403,Z7820,(R u16 Z791 16)⟩,⟨Z1659,Z5185,Z1659,Z1659⟩,⟨(R u49 Z2523 49),Z6076,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3385,(R Z7058 u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R Z7491 u98 98),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),Z4687,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1971 u98 98),Z5453,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2781,(R (R Z6568 u64 64) u98 98),Z2781,Z2781⟩⟩,⟨⟨Z329,Z4007,(R Z7617 u64 64),Z329⟩,⟨Z1353,Z4827,Z1353,Z1353⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5603,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R u60 Z2961 60),Z6770,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4270 u20 20),(R Z7759 u98 98),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1501 29),Z5103,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z5774,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3211,(R Z6882 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z920,Z4454,Z7846,Z920⟩,⟨(R Z1787 u39 39),(R Z5331 u20 20),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,Z6160,Z2575,Z2575⟩,⟨Z3495,Z7105,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3503,Z7124,(R u1 Z8 1)⟩,⟨Z926,Z4471,(R Z7852 u64 64),Z926⟩,⟨(R u103 Z1797 103),(R Z5339 u20 20),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2586 49),(R Z6196 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3765,Z7517,(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1147 u88 88),Z4696,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2004 103),Z5460,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2786,Z6588,Z2786,Z2786⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4014,(R Z7631 u64 64),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1358,Z4834,Z1358,Z1358⟩,⟨Z2189,Z5613,Z2189,Z2189⟩,⟨(R u106 Z2992 106),(R Z6796 u98 98),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4277 u20 20),(R (R Z7767 u64 64) u98 98),(R u76 Z542 76)⟩,⟨(R u29 Z1507 29),Z5110,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5782,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3237,Z6951,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z7152,(R u65 Z29 65)⟩,⟨Z969,Z4516,Z969,Z969⟩,⟨Z1829,(R Z5371 u20 20),Z1829,Z1829⟩,⟨Z2628,Z6288,Z2628,Z2628⟩⟩,⟨⟨Z194,Z3824,Z7537,Z194⟩,⟨(R Z1197 u88 88),Z4756,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2041,Z5498,Z2041,Z2041⟩,⟨(R u103 Z2827 103),(R Z6651 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u24 Z365 24),Z4047,Z7707,(R u24 Z365 24)⟩,⟨Z1404,Z4857,Z1404,Z1404⟩,⟨Z2230,Z5661,Z2230,Z2230⟩,⟨Z3045,Z6831,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z601 76),Z4327,Z7785,(R u76 Z601 76)⟩,⟨(R u29 Z1554 29),Z5133,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u111 111),Z5865,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨(R Z3311 u124 124),(R Z6994 u98 98),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R Z7250 u98 98),(R u65 Z62 65)⟩,⟨Z1035,Z4550,Z1035,Z1035⟩,⟨Z1854,(R Z5408 u20 20),Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z6416,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z277,Z3878,(R Z7563 u64 64),Z277⟩,⟨(R u24 (R Z1224 u20 20) 24),(R Z4793 u20 20),(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨(R u103 Z2061 103),Z5531,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u24 Z2856 24),(R Z6712 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4148,Z7730,(R (R Z405 u80 80) u88 88)⟩,⟨Z1444,Z4896,Z1444,Z1444⟩,⟨(R u76 Z2275 76),Z5700,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u60 Z3072 60),Z6850,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4364,(R Z7807 u64 64),(R (R Z718 u77 77) u80 80)⟩,⟨Z1606,Z5156,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6016,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3352,Z7020,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,Z7363,(R u1 Z103 1)⟩,⟨Z1095,Z4604,Z1095,Z1095⟩,⟨Z1936,Z5434,Z1936,Z1936⟩,⟨Z2763,Z6524,Z2763,Z2763⟩⟩,⟨⟨Z296,Z3992,Z7599,Z296⟩,⟨Z1321,Z4813,Z1321,Z1321⟩,⟨Z2083,Z5575,Z2083,Z2083⟩,⟨(R Z2891 u88 88),Z6746,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u76 Z497 76),Z4183,(R Z7746 u98 98),(R u76 Z497 76)⟩,⟨(R u93 Z1485 93),Z5089,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z5741,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3182 u64 64),Z6867,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4414,(R Z7826 u64 64),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5313 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6093,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3422,(R Z7085 u98 98),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R Z7129 u98 98),(R u1 Z15 1)⟩,⟨Z932,Z4479,Z932,Z932⟩,⟨Z1815,(R Z5347 u20 20),Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z6212,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z173,Z3793,(R Z7523 u98 98),Z173⟩,⟨(R u24 Z1153 24),Z4707,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u103 Z2010 103),Z5468,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2809,Z6604,Z2809,Z2809⟩⟩,⟨⟨(R u103 Z342 103),Z4027,(R Z7691 u98 98),(R u103 Z342 103)⟩,⟨Z1369,Z4839,Z1369,Z1369⟩,⟨Z2209,Z5638,Z2209,Z2209⟩,⟨(R u60 Z3005 60),Z6802,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4295 u20 20),Z7771,(R u76 Z548 76)⟩,⟨(R u93 Z1527 93),Z5116,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z5806,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3261 u111 111),Z6963,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7163,(R u65 Z34 65)⟩,⟨Z985,Z4530,Z985,Z985⟩,⟨Z1833,(R Z5377 u20 20),Z1833,Z1833⟩,⟨Z2661,Z6360,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z227 65),Z3854,Z7541,(R u65 Z227 65)⟩,⟨(R u24 Z1203 24),Z4762,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2045,Z5504,Z2045,Z2045⟩,⟨(R u103 Z2832 103),Z6664,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4130,Z7712,(R u24 (R u16 Z370 16) 24)⟩,⟨Z1409,Z4864,Z1409,Z1409⟩,⟨(R Z2238 u111 111),Z5667,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3049 u124 124),(R Z6838 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z611 76),Z4334,(R Z7790 u64 64),(R u76 Z611 76)⟩,⟨(R u29 Z1566 29),Z5138,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z5960,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3315 u124 124),Z7002,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,Z7259,(R u65 Z67 65)⟩,⟨Z1039,Z4556,Z1039,Z1039⟩,⟨Z1864,(R Z5417 u20 20),Z1864,Z1864⟩,⟨(R u113 Z2720 113),Z6432,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z284,Z3882,Z7585,Z284⟩,⟨Z1254,(R Z4798 u20 20),Z1254,Z1254⟩,⟨(R u103 Z2065 103),Z5537,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2868,Z6731,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z441 65),Z4155,(R Z7734 u98 98),(R u65 Z441 65)⟩,⟨(R u76 Z1451 76),Z4903,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z5708,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6854,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z722 u77 77),Z4376,Z7812,(R Z722 u77 77)⟩,⟨Z1645,Z5163,Z1645,Z1645⟩,⟨(R u113 Z2516 113),Z6036,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,Z7027,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7374,(R u65 Z117 65)⟩,⟨(R u24 Z1107 24),Z4615,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1945,Z5441,Z1945,Z1945⟩,⟨Z2773,(R Z6540 u98 98),Z2773,Z2773⟩⟩,⟨⟨Z300,Z3999,Z7605,Z300⟩,⟨Z1328,Z4817,Z1328,Z1328⟩,⟨(R u109 Z2122 109),Z5580,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z6753,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4188,(R Z7750 u98 98),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u93 Z1490 93),Z5093,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z5746,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3199,Z6874,Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4424,(R Z7832 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1733 u42 42),(R Z5321 u20 20),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2532 49),(R Z6132 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,Z7092,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,(R Z7134 u98 98),(R u65 Z20 65)⟩,⟨Z954,Z4496,Z954,Z954⟩,⟨Z1821,(R Z5358 u20 20),Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R Z6232 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z179,Z3800,(R Z7528 u98 98),Z179⟩,⟨Z1161,Z4716,Z1161,Z1161⟩,⟨(R u103 Z2019 103),Z5475,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2815,Z6620,Z2815,Z2815⟩⟩,⟨⟨Z353,Z4032,(R (R Z7696 u64 64) u98 98),Z353⟩,⟨Z1382,Z4845,Z1382,Z1382⟩,⟨Z2214,Z5646,Z2214,Z2214⟩,⟨Z3012,Z6809,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z556 79),(R Z4306 u20 20),(R Z7775 u64 64),(R u79 Z556 79)⟩,⟨(R u93 Z1531 93),Z5122,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2444 16),Z5816,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3294,Z6983,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z7172 u64 64),(R u1 Z38 1)⟩,⟨Z1018,Z4535,Z1018,Z1018⟩,⟨Z1837,(R Z5384 u20 20),Z1837,Z1837⟩,⟨Z2673,Z6376,Z2673,Z2673⟩⟩,⟨⟨Z261,Z3861,(R Z7545 u64 64),Z261⟩,⟨(R u24 Z1210 24),Z4767,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2049,Z5512,Z2049,Z2049⟩,⟨Z2841,Z6680,Z2841,Z2841⟩⟩,⟨⟨Z380,Z4136,(R Z7717 u64 64),Z380⟩,⟨Z1413,Z4872,Z1413,Z1413⟩,⟨Z2247,Z5674,Z2247,Z2247⟩,⟨(R u60 Z3055 60),(R Z6842 u98 98),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4347,(R Z7796 u64 64),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5144,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2497 49),Z5980,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3323,Z7009,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R Z7292 u64 64),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z4572,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1868 u98 98),Z5422,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2742,(R Z6448 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z288,Z3902,(R Z7589 u98 98),Z288⟩,⟨(R u93 Z1287 93),Z4802,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,Z5546,Z2070,Z2070⟩,⟨Z2874,Z6737,Z2874,Z2874⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4168,(R Z7738 u98 98),(R (R Z481 u12 12) u42 42)⟩,⟨(R u29 Z1471 29),(R Z5076 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),Z5716,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6858,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4382,(R Z7817 u64 64),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5181,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2520 113),(R Z6064 u98 98),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3378,(R Z7036 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7390,(R u65 Z127 65)⟩,⟨Z1120,Z4675,Z1120,Z1120⟩,⟨Z1964,Z5449,Z1964,Z1964⟩,⟨Z2777,(R Z6556 u98 98),Z2777,Z2777⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z4004,Z7612,(R (R Z324 u15 15) u39 39)⟩,⟨Z1342,Z4824,Z1342,Z1342⟩,⟨(R u106 Z2174 106),Z5594,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2946,Z6759,Z2946,Z2946⟩⟩,⟨⟨(R u106 Z505 106),(R Z4260 u20 20),(R Z7754 u98 98),(R u106 Z505 106)⟩,⟨(R u93 Z1497 93),Z5100,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z5757,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3207,Z6878,Z3207,Z3207⟩⟩,⟨⟨(R Z905 u20 20),Z4432,(R Z7841 u64 64),(R Z905 u20 20)⟩,⟨(R Z1737 u42 42),(R Z5328 u20 20),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2553 113),Z6148,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,Z7098,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,Z7140,(R u65 Z24 65)⟩,⟨(R Z960 u20 20),Z4508,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1825,(R Z5364 u20 20),Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z6260,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3818,Z7533,(R u76 Z185 76)⟩,⟨Z1191,(R Z4752 u20 20),Z1191,Z1191⟩,⟨(R (R u103 Z2027 103) u111 111),Z5480,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2820,Z6636,Z2820,Z2820⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4042,Z7700,(R u24 (R u16 Z361 16) 24)⟩,⟨Z1394,Z4850,Z1394,Z1394⟩,⟨Z2223,Z5654,Z2223,Z2223⟩,⟨Z3038,Z6815,Z3038,Z3038⟩⟩,⟨⟨(R u76 Z594 76),Z4314,Z7779,(R u76 Z594 76)⟩,⟨(R u93 Z1535 93),Z5127,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2473,Z5858,Z2473,Z2473⟩,⟨Z3304,Z6987,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,Z7240,(R u1 Z42 1)⟩,⟨Z1025,Z4540,Z1025,Z1025⟩,⟨Z1850,(R Z5403 u20 20),Z1850,Z1850⟩,⟨(R Z2678 u124 124),Z6396,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z268,Z3874,(R Z7551 u64 64),Z268⟩,⟨(R u24 Z1217 24),(R Z4787 u20 20),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u103 Z2057 103),Z5523,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u24 Z2847 24),Z6696,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4142,Z7725,(R (R Z400 u80 80) u88 88)⟩,⟨(R u60 Z1426 60),Z4890,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2269 106),Z5694,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3062 60),(R Z6846 u98 98),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4354,Z7801,(R u16 Z682 16)⟩,⟨(R u93 Z1592 93),Z5151,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z6000,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3335,Z7014,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3691,(R Z7353 u98 98),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z4587,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z5429,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,Z6508,Z2750,Z2750⟩⟩,⟨⟨Z292,(R Z3986 u20 20),(R Z7594 u98 98),Z292⟩,⟨Z1307,Z4808,Z1307,Z1307⟩,⟨Z2074,Z5555,Z2074,Z2074⟩,⟨Z2883,Z6741,Z2883,Z2883⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4174,(R Z7742 u98 98),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u29 Z1477 29),(R Z5083 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z5723,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,Z6863,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z792 16),Z4404,Z7821,(R u16 Z792 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5186,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z6080,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3388,Z7059,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7492,Z141⟩,⟨(R Z1143 u88 88),Z4691,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1972 u98 98),Z5454,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2782,Z6572,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z330 103),Z4008,Z7623,(R u103 Z330 103)⟩,⟨Z1354,Z4828,Z1354,Z1354⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5604,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R u106 Z2978 106),Z6771,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4272 u20 20),(R Z7760 u98 98),(R Z536 u12 12)⟩,⟨(R u29 Z1503 29),Z5104,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),Z5775,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3232 u64 64),(R Z6883 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z921,Z4456,(R Z7847 u64 64),Z921⟩,⟨(R Z1788 u39 39),(R Z5334 u20 20),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),Z6164,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,(R Z7106 u64 64),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39199 ok39199)
