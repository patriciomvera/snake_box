import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s14000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8560027923010472411158) (lf 57349) (lf 57349)) (lf 130303739125901) (lf 140752589668572) (lf 10939990040)) (node (node (lf 110511187435657) (lf 1108015262517346412) (lf 110511187435657) (lf 110511187435657)) (lf 9002857884217955877012) (lf 1135037413930598572) (lf 1008911880922071080)) (node (lf 1237015) (lf 16980091053) (lf 2072701) (lf 140754333794312)) (node (lf 6641602578041397330052) (lf 7449665551) (lf 3522863) (lf 1130533264412213352))) (node (node (node (lf 4630585349) (lf 792724804888477732) (lf 4630585349) (lf 4630585349)) (lf 11142328850567594852390) (lf 1876069) (lf 1144009973803499566)) (node (node (lf 1155085) (lf 9076870070726705397868) (lf 1155085) (lf 1155085)) (lf 105015642742935) (lf 7449976937) (lf 9372080991117006307372)) (node (lf 31337759301653) (lf 1581121) (lf 9445881521099733975230) (lf 1130533258775068692)) (node (lf 8486322021408760414342) (lf 1761367) (lf 3547567) (lf 6125057697579801018376))) (node (node (node (lf 1543577607) (lf 8707691955289546227748) (lf 1543577607) (lf 1543577607)) (lf 106114751783057) (lf 1892455) (lf 139653010448510)) (node (lf 11745239183) (lf 12416639145) (lf 9298262528114529304756) (lf 1008911881861595190)) (node (lf 221195) (lf 581699) (lf 3449251) (lf 1130512369261789222)) (node (lf 128104447402149) (lf 1843401) (lf 3309923) (lf 1153051256106614792))) (node (node (node (lf 11208417415) (lf 1107982276497424422) (lf 11208417415) (lf 11208417415)) (lf 64325255864357) (lf 16577781927) (lf 900819991233216536)) (node (lf 945853788350218387) (lf 2056383) (lf 17248985321) (lf 17047289982)) (node (lf 303139) (lf 1035945575395639430) (lf 3211553) (lf 17181925552)) (node (lf 8560118009301034123400) (lf 2056403) (lf 3441021) (lf 9002749776382260445198)))) (node (node (node (node (lf 1204357) (lf 1107982275423682582) (lf 1204357) (lf 1204357)) (lf 130304007577741) (lf 106994141370981130044981282) (lf 864783498371137576)) (node (node (lf 7379382255801213173892) (lf 140753998577782) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 31339772698647) (lf 138554371768492) (lf 1008901985585709100)) (node (lf 10268893319) (lf 4362592303) (lf 141304224719085) (lf 738668406630473742)) (node (lf 8412526040113556504708) (lf 14430134419) (lf 3178809) (lf 140754334580840))) (node (node (node (lf 4630683653) (lf 8707610890496253411364) (lf 4630683653) (lf 4630683653)) (lf 97318524510375) (lf 7047258149) (lf 864791194952532022)) (node (lf 9731940491) (lf 9076653869361651826838) (lf 202317522370664) (lf 1144024268192858158)) (node (lf 18143619751945) (lf 1441187619047702560) (lf 17249067233) (lf 1130533258909286422)) (node (lf 22542605918217) (lf 12618104422856248672278) (lf 3260741) (lf 1153011673687425032))) (node (node (node (lf 2617368583) (lf 8560181053094384680996) (lf 2617368583) (lf 2617368583)) (lf 864788446912544936) (lf 7449927719) (lf 11275468840)) (node (lf 97316510998665) (lf 12416524441) (lf 17114783959) (lf 1135017069474971702)) (node (lf 14765162636) (lf 1728707) (lf 3227913) (lf 1130537658029604902)) (node (lf 128104447402121) (lf 778333) (lf 3285391) (lf 9076861010750892507148))) (node (node (node (lf 9740061028098481635332) (lf 1153022670817132582) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 99517816152213) (lf 1621353597059760168) (lf 105563317338136)) (node (lf 83418980840614172431630340) (lf 4362575917) (lf 2007225) (lf 17047486590)) (node (lf 1400995) (lf 13490512009) (lf 3326245) (lf 1130534360702631992)) (node (lf 3154468875) (lf 16980386013) (lf 3441023) (lf 9076861011850404134926)))) (node (node (node (node (lf 1204363) (lf 891802890870751264) (lf 1204363) (lf 1204363)) (lf 8707655931444491223180) (lf 1876131) (lf 123156577935400)) (node (node (lf 7379454317793767399556) (lf 9076861034940148318264) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 65424633159703) (lf 909359) (lf 1008911881190506540)) (node (lf 14429642899) (lf 8523341871) (lf 9335178535360133824700) (lf 1130511268139532302)) (node (lf 56628540203047) (lf 51132995510293) (lf 3391803) (lf 1108015258960576620))) (node (node (node (lf 13221568645) (lf 891809494249029668) (lf 13221568645) (lf 13221568645)) (lf 131403519221903) (lf 6778560549) (lf 123158188548160)) (node (lf 95117487743109) (lf 35737953558569) (lf 16577880243) (lf 900819993112264756)) (node (lf 84122774184073) (lf 141300197728433) (lf 1157564759124213952) (lf 138004279394336)) (node (lf 57727112241161) (lf 135804116066455) (lf 3211591) (lf 1153012773199069192))) (node (node (node (lf 4765048839) (lf 1153030367264423972) (lf 4765048839) (lf 4765048839)) (lf 3691421747) (lf 16040927463) (lf 900812294651707416)) (node (lf 96766755192968) (lf 417835) (lf 16577896681) (lf 954873085050912832)) (node (lf 12751913102) (lf 1026930679425286276) (lf 3178765) (lf 138001864065092)) (node (lf 101716168319113) (lf 104576584825608356753915930) (lf 3309941) (lf 6125057700878335901710))) (node (node (node (lf 1188972293469052934) (lf 1153051258119880742) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 101716973625493) (lf 7449976939) (lf 123158725328920)) (node (lf 12147925139) (lf 8389107757) (lf 1908921) (lf 138000521560072)) (node (lf 88253503491431971867082756) (lf 15638012041) (lf 3309863) (lf 1130534361507938372)) (node (lf 8633859947400709554314) (lf 1826911) (lf 15033720899) (lf 140749300727828)))) (node (node (node (node (lf 1089541) (lf 1062977062656868384) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 1990891) (lf 123156846370860)) (node (node (lf 11476770955) (lf 9076861042636729712710) (lf 11476770955) (lf 11476770955)) (lf 105015777091751) (lf 131407344877742) (lf 15033794604)) (node (lf 7896026202252887867526) (lf 1564855) (lf 115457101795695841518534718) (lf 1130494775867523092)) (node (lf 127005875314855) (lf 16443416773) (lf 3375425) (lf 1130538762775740532))) (node (node (node (lf 13221666949) (lf 140749300858916) (lf 13221666949) (lf 13221666949)) (lf 8781505959233624260750) (lf 15906676901) (lf 1835203)) (node (lf 1171471) (lf 35737953443865) (lf 68727329169461) (lf 123158725558324)) (node (lf 10268893321) (lf 1153027620231151792) (lf 3219847) (lf 1130533259848810532)) (node (lf 57728185999369) (lf 1761433) (lf 3539291) (lf 1153022668803866632))) (node (node (node (lf 13355786375) (lf 1153051257985663012) (lf 13355786375) (lf 13355786375)) (lf 1482805) (lf 16577847527) (lf 95667712540696)) (node (lf 10134659219) (lf 1548459) (lf 2105591) (lf 15033958464)) (node (lf 122058542596238) (lf 12027736550504384708614) (lf 3277077) (lf 138004682637422)) (node (lf 128104984289417) (lf 2056413) (lf 3219847) (lf 7305649321597894688782))) (node (node (node (lf 84122371432581) (lf 140749837828152) (lf 84122371432581) (lf 84122371432581)) (lf 134702322458773) (lf 16040943787) (lf 138548666662936)) (node (lf 12147925125) (lf 12685058221) (lf 2072827) (lf 1130533257969762312)) (node (lf 125905692598437) (lf 778311) (lf 3359023) (lf 1130533262130511942)) (node (lf 11068316684945203691532) (lf 1843423) (lf 774708756306296856) (lf 6125057705276382412822))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9076536757075279380502) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 103915728511141) (lf 843877) (lf 1134996726496591896)) (node (node (lf 110512261177481) (lf 140753327489132) (lf 110512261177481) (lf 110512261177481)) (lf 9002857885867424645268) (lf 130307833233580) (lf 13423149096)) (node (lf 47832447000599) (lf 2072765) (lf 14020088513050675347516) (lf 1130484879725854732)) (node (lf 8412526040113757855906) (lf 5839167571) (lf 3424565) (lf 1130534363923857512))) (node (node (node (lf 2483134469) (lf 6789149506826970382372) (lf 2483134469) (lf 2483134469)) (lf 11142328842320922066958) (lf 7315726437) (lf 819754099167117364)) (node (node (lf 1206988890263601156) (lf 1153052362329145452) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 135801968320663) (lf 909421) (lf 100067235512366)) (node (lf 18143619768329) (lf 35738356228129) (lf 9445881521099197104318) (lf 1130534358286712852)) (node (lf 8486322024707295297670) (lf 47834326425623) (lf 3178821) (lf 6789140484234552836104))) (node (node (node (lf 2617319431) (lf 9076626836764408348708) (lf 2617319431) (lf 2617319431)) (lf 97318390276241) (lf 7986815079) (lf 1144052854756982908)) (node (lf 783705509597364358) (lf 12953526453) (lf 2023543) (lf 13423263798)) (node (lf 12684796045) (lf 1614019) (lf 3547567) (lf 1130531060959739942)) (node (lf 101716705222823) (lf 1843353) (lf 3178857) (lf 1153052355618258952))) (node (node (node (lf 13355901063) (lf 140749300875302) (lf 13355901063) (lf 13355901063)) (lf 64325255864341) (lf 15503777959) (lf 100065759117336)) (node (lf 46732801155093) (lf 2056371) (lf 2105589) (lf 15034122324)) (node (lf 319523) (lf 128106595147973) (lf 3244321) (lf 1130511270958104632)) (node (lf 1400875) (lf 2056395) (lf 3359103) (lf 9076536752677232869390)))) (node (node (node (node (lf 1335429) (lf 140749300744214) (lf 1335429) (lf 1335429)) (lf 103915460010125) (lf 1892581) (lf 109962438402088)) (node (node (lf 7379454313395251101828) (lf 8707746009480191049784) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 65424767508519) (lf 1957999) (lf 1008905284120641580)) (node (lf 12282175639) (lf 8523358271) (lf 9445872513900345131196) (lf 738668412469018638)) (node (lf 1368103) (lf 8929188018558074372242) (lf 3211577) (lf 1130534364192292972))) (node (node (node (lf 9463472261) (lf 8781397866791225835556) (lf 9463472261) (lf 9463472261)) (lf 105015240155303) (lf 7315693637) (lf 109964250497078)) (node (lf 95117487743115) (lf 1515577) (lf 7986913395) (lf 15033810990)) (node (lf 31338296188949) (lf 1441187619047669792) (lf 17249050849) (lf 16845766688)) (node (lf 57727112241189) (lf 16577650887) (lf 3293509) (lf 6789149491433807593480))) (node (node (node (lf 4764852231) (lf 8707755005684329529380) (lf 4764852231) (lf 4764852231)) (lf 864788446912544912) (lf 7986798663) (lf 109963377770550)) (node (lf 792713258540826760) (lf 7084382990303170461848) (lf 17114783927) (lf 15033876534)) (node (lf 14765490324) (lf 1459221259480481796) (lf 3260681) (lf 1130538757541249062)) (node (lf 101716705222821) (lf 761939) (lf 3375473) (lf 6051198666989325418510))) (node (node (node (lf 1188963496369373188) (lf 8707908129171172032550) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 134702322573477) (lf 15638257833) (lf 1008911879848329240)) (node (lf 10182981059645284720644) (lf 8389140541) (lf 2105577) (lf 1008923978502946900)) (node (lf 1466531) (lf 128106595147913) (lf 3162407) (lf 1130512371275055172)) (node (lf 11745468587) (lf 1843421) (lf 3473791) (lf 1153051256509267982)))) (node (node (node (node (lf 1335435) (lf 1062939679260966944) (lf 1335435) (lf 1335435)) (lf 8707709976289488486540) (lf 1925351) (lf 1134999476013858856)) (node (node (lf 1006739467) (lf 1153051259327840312) (lf 1006739467) (lf 1006739467)) (lf 93694038668630720082395158) (lf 8523735087) (lf 13423181868)) (node (lf 12282159239) (lf 12953575607) (lf 14093884496544902529086) (lf 1130531059349127182)) (node (lf 88858040197222780681601030) (lf 64327672045589) (lf 3473723) (lf 1130538762238869612))) (node (node (node (lf 10000375941) (lf 1044931881579905060) (lf 10000375941) (lf 10000375941)) (lf 131403384938639) (lf 15638241477) (lf 1638595)) (node (lf 11611021453) (lf 35737953558553) (lf 2007157) (lf 1008906384169156660)) (node (lf 101715094462613) (lf 141300197695665) (lf 3162371) (lf 138004682096672)) (node (lf 31338833158153) (lf 1761493) (lf 3293511) (lf 1062946278210371592))) (node (node (node (lf 9597689991) (lf 8707908128071660404772) (lf 9597689991) (lf 9597689991)) (lf 12282405043) (lf 16577798375) (lf 94568200896536)) (node (lf 96766755176584) (lf 94905178124558540946620442) (lf 2023669) (lf 963880284305670208)) (node (lf 14899396750) (lf 8412670170696942895236) (lf 3195149) (lf 138001998282822)) (node (lf 128105521160357) (lf 1827037) (lf 3252619) (lf 792723703900438542))) (node (node (node (lf 1188972293469052932) (lf 1044936280431722552) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 134702591025317) (lf 16040960235) (lf 1144024266716463128)) (node (lf 14295408787) (lf 12953559213) (lf 1153056760913526968) (lf 1130511267736879112)) (node (lf 88255274378863047984037892) (lf 1044945627757707400) (lf 3375405) (lf 1130537660042870852)) (node (lf 1417261) (lf 8523604055) (lf 100066498052150) (lf 8707691946493453205524)))) (node (node (node (node (lf 872488965) (lf 1099008059235991584) (lf 872488965) (lf 872488965)) (lf 25841409253391) (lf 1925283) (lf 1135001675037114412)) (node (node (lf 13624254603) (lf 8781713156148537688168) (lf 13624254603) (lf 13624254603)) (lf 101717107859607) (lf 139654017663150) (lf 138550008840236)) (node (lf 1253401) (lf 17114325175) (lf 141304358953199) (lf 138000521658388)) (node (lf 6715398561535624495238) (lf 14295802005) (lf 3408193) (lf 140754334695542))) (node (node (node (lf 13221798021) (lf 7231952429390097743908) (lf 13221798021) (lf 13221798021)) (lf 97318524526761) (lf 16443547845) (lf 16912769148)) (node (lf 3154239499) (lf 11511025036863824265240) (lf 13724904574675183108148) (lf 1144024268595511348)) (node (lf 10268876937) (lf 1153027620231119024) (lf 3293443) (lf 96768163627035)) (node (lf 97318121824421) (lf 1843413) (lf 3318163) (lf 8707908112678497615880))) (node (node (node (lf 10134610055) (lf 828759099599945766) (lf 10134610055) (lf 10134610055)) (lf 31339638579221) (lf 16040911047) (lf 1008901984243531800)) (node (lf 12013707411) (lf 2056381) (lf 17249001657) (lf 1135030264285593664)) (node (lf 158333969637400) (lf 963880284776317062) (lf 3293461) (lf 134152230699035)) (node (lf 6789194545579406164104) (lf 1827027) (lf 3375485) (lf 8560027918612425900046))) (node (node (node (lf 92919001325701) (lf 1062958375522631750) (lf 92919001325701) (lf 92919001325701)) (lf 9002857885867424759972) (lf 68726792478765) (lf 139648178307096)) (node (lf 14295408773) (lf 1548469) (lf 2089211) (lf 1130534357481406472)) (node (lf 99517145063557) (lf 909383) (lf 3408175) (lf 1130534361642156102)) (node (lf 11068532865973856059428) (lf 17114587351) (lf 810737553325326360) (lf 6789140491931134230550))))) (node (node (node (node (node (lf 1106053) (lf 792724803948953622) (lf 1106053) (lf 1106053)) (lf 97318390243469) (lf 827427) (lf 774711505823563816)) (node (node (lf 110512261243017) (lf 140753461706862) (lf 110512261243017) (lf 110512261243017)) (lf 1499191) (lf 138554371817644) (lf 963880282695057448)) (node (lf 10256632912558071889926) (lf 1564735) (lf 14020088513050675216444) (lf 1130534357749841932)) (node (lf 8412490009117514285188) (lf 14430150867) (lf 3359031) (lf 1130537662458789992))) (node (node (node (lf 4630618117) (lf 7305658340891777351716) (lf 4630618117) (lf 4630618117)) (lf 11142328850567594852366) (lf 7852597349) (lf 864790095440904244)) (node (node (lf 147335430619140) (lf 9076897092324469669996) (lf 147335430619140) (lf 147335430619140)) (lf 9076653869361651925158) (lf 909417) (lf 1008906383766503470)) (node (lf 31338296188951) (lf 35738222010401) (lf 9408965512754617893054) (lf 1130538756333289492)) (node (lf 1384489) (lf 52232641372183) (lf 3195205) (lf 8560027915313891016712))) (node (node (node (lf 4764803079) (lf 1153022670682914852) (lf 4764803079) (lf 4764803079)) (lf 106114751766673) (lf 7047274567) (lf 109961364504600)) (node (lf 97316511015053) (lf 12416622761) (lf 69826975031351) (lf 954873084379824182)) (node (lf 14832607381) (lf 1630403) (lf 3178761) (lf 1130533259983028262)) (node (lf 97318121824393) (lf 1646745) (lf 3211625) (lf 6051171644292049518604))) (node (node (node (lf 13356032135) (lf 8560118003799113007142) (lf 13356032135) (lf 13356032135)) (lf 93091568025198314593337364) (lf 9076870068535266164902) (lf 1008906382290108440)) (node (lf 10182836929063844724740) (lf 1126004373065187498) (lf 17248985273) (lf 15034138710)) (node (lf 1351843) (lf 110514274869385) (lf 3195173) (lf 1130531062167699512)) (node (lf 3154485291) (lf 1126021967398977738) (lf 3383707) (lf 1153011674090078222)))) (node (node (node (node (lf 1138823) (lf 9076861016248450646038) (lf 1138823) (lf 1138823)) (lf 6936768500368374268044) (lf 1925349) (lf 109964250382376)) (node (node (lf 7379454317793297612932) (lf 8707908139066776682552) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 65424767508503) (lf 1040495) (lf 900819992575393836)) (node (lf 14429659287) (lf 4228309039) (lf 9445872513900345000124) (lf 1130494775464869902)) (node (lf 30239724216359) (lf 1744981) (lf 3277113) (lf 1130537662727225452))) (node (node (node (lf 10000343173) (lf 1153012775078117412) (lf 10000343173) (lf 10000343173)) (lf 97318524477583) (lf 7852564549) (lf 123157517459510)) (node (lf 11610988683) (lf 35737953558581) (lf 16443662515) (lf 139649654702126)) (node (lf 31337759285257) (lf 1441187618913452064) (lf 17249050817) (lf 138001863180320)) (node (lf 31338833174537) (lf 14430036119) (lf 3342661) (lf 8560036922513145774088))) (node (node (node (lf 2617434119) (lf 8781541981979301953572) (lf 2617434119) (lf 2617434119)) (lf 864788446912512144) (lf 7986798631) (lf 1638544)) (node (lf 79724123619464) (lf 516157) (lf 140204310421687) (lf 139650191573046)) (node (lf 14765490316) (lf 11953940565910645915652) (lf 3293449) (lf 140754334040102)) (node (lf 97318121808009) (lf 761883) (lf 3408241) (lf 6051207674188580175886))) (node (node (node (lf 1188972292462395396) (lf 8781713119864653971494) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 134702322573461) (lf 15638012073) (lf 954873082366558232)) (node (lf 10268876947) (lf 4094074925) (lf 17248886969) (lf 1144052858850623612)) (node (lf 29140078370853) (lf 15638012101) (lf 3211559) (lf 1130531062973005892)) (node (lf 11611234443) (lf 1810645) (lf 3506559) (lf 7305649324896429572116)))) (node (node (node (node (lf 1335443) (lf 129754184122400) (lf 1335443) (lf 1335443)) (lf 8707709974640019669132) (lf 1990887) (lf 810742501865848876)) (node (node (lf 2885787659) (lf 9076861041537218084932) (lf 2885787659) (lf 2885787659)) (lf 93696104730989123407855638) (lf 139654017663206) (lf 1135017068803883052)) (node (lf 14429642887) (lf 12953575599) (lf 14093884496544902398014) (lf 1130533258372415502)) (node (lf 88859811084653856798556166) (lf 64327135043605) (lf 3522875) (lf 1130537662861443182))) (node (node (node (lf 11074117765) (lf 1062946280089419812) (lf 11074117765) (lf 11074117765)) (lf 7010555477762724118670) (lf 15638241445) (lf 15034024099)) (node (lf 11610988677) (lf 35737953542169) (lf 68727329415221) (lf 1008911881727377460)) (node (lf 10268893333) (lf 869299194305118384) (lf 3187075) (lf 96768029392923)) (node (lf 57728185999397) (lf 1843415) (lf 3424599) (lf 8560117987306438590472))) (node (node (node (lf 10134560903) (lf 8781695104366632828964) (lf 10134560903) (lf 10134560903)) (lf 12148170899) (lf 15638257863) (lf 1008900884731887640)) (node (lf 1204243) (lf 1564861) (lf 16577896633) (lf 123158725656640)) (node (lf 14899724438) (lf 1026937276495052932) (lf 3244301) (lf 138004279984232)) (node (lf 128104447385737) (lf 1810643) (lf 3449251) (lf 6789140487533087719438))) (node (node (node (lf 84122371432583) (lf 1062950678941237304) (lf 84122371432583) (lf 84122371432583)) (lf 103915996881045) (lf 15906726059) (lf 117657945423896)) (node (lf 10268876933) (lf 1581245) (lf 1024123) (lf 1130512367248523272)) (node (lf 88255274414891845003001860) (lf 128656485138570) (lf 3391789) (lf 1130538759554515012)) (node (lf 24741897609229) (lf 1040479) (lf 1335440) (lf 9076861015148939018260)))) (node (node (node (node (lf 1409359877) (lf 1108015258624950304) (lf 1409359877) (lf 1409359877)) (lf 34637770711055) (lf 1990819) (lf 1144008874291871788)) (node (node (lf 11476787339) (lf 9076861061328427384936) (lf 11476787339) (lf 11476787339)) (lf 100617327796375) (lf 139654017630382) (lf 1008922876306948140)) (node (lf 18143619768341) (lf 1564847) (lf 141304358887647) (lf 1130512368053829652)) (node (lf 8486322024707362447522) (lf 121510330671253) (lf 3473729) (lf 8707529810309797806088))) (node (node (node (lf 1105927) (lf 7305739405685070168100) (lf 1105927) (lf 1105927)) (lf 97318524526737) (lf 16443547813) (lf 123159530725460)) (node (lf 9731956875) (lf 11511056563710483300376) (lf 16980549845) (lf 15033860148)) (node (lf 12416393353) (lf 1153027620096901296) (lf 3318163) (lf 138000521805862)) (node (lf 101716168335525) (lf 1745097) (lf 3514795) (lf 8781713103371979554824))) (node (node (node (lf 11208351879) (lf 1044931881714122790) (lf 11208351879) (lf 11208351879)) (lf 64324987412517) (lf 16040911015) (lf 900818891721572376)) (node (lf 12013723795) (lf 1564851) (lf 2023657) (lf 1835208)) (node (lf 19327623192) (lf 1035937878814244998) (lf 3162391) (lf 138005085290612)) (node (lf 8560118009301034123428) (lf 1827019) (lf 3391869) (lf 8707601871202370748430))) (node (node (node (lf 110512261111941) (lf 140753059053672) (lf 110512261111941) (lf 110512261111941)) (lf 9002857885867424759956) (lf 8389500973) (lf 1008905283852206120)) (node (lf 14295670933) (lf 16980091061) (lf 2056435) (lf 1130537656016338952)) (node (lf 125906229469349) (lf 581647) (lf 3440943) (lf 1130538759688732742)) (node (lf 11068532865973856059404) (lf 1827031) (lf 819744752580083736) (lf 7231862349700968775702))))) (node (node (node (node (node (lf 1138821) (lf 828759098526203926) (lf 1138821) (lf 1138821)) (lf 130304007577765) (lf 942183) (lf 783718705078321192)) (node (node (lf 6198790635083801870468) (lf 140753864360052) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 31339772796967) (lf 1135037413930598572) (lf 15033761832)) (node (lf 10268893331) (lf 4362592311) (lf 14020088513050138345532) (lf 1130484879860072462)) (node (lf 8412526037914533249156) (lf 14295916691) (lf 3424567) (lf 1130538761970434152))) (node (node (node (lf 2483200005) (lf 8560036937906308562980) (lf 2483200005) (lf 2483200005)) (lf 11142328850567594819598) (lf 7047258181) (lf 123157383241780)) (node (node (lf 147337511018500) (lf 1153056760375722092) (lf 147337511018500) (lf 147337511018500)) (lf 9076626847213796245654) (lf 893033) (lf 13423198254)) (node (lf 31337759301641) (lf 1441187619047702584) (lf 17249067261) (lf 138000521674774)) (node (lf 31338833174565) (lf 65426780905495) (lf 3227973) (lf 8707601867903835865096))) (node (node (node (lf 1543626759) (lf 7305793448880598712356) (lf 1543626759) (lf 1543626759)) (lf 106114751733905) (lf 7047274535) (lf 10201727000)) (node (lf 97316511015049) (lf 12953526441) (lf 17114783975) (lf 963880283634581558)) (node (lf 12617678988) (lf 1663171) (lf 3211529) (lf 1130534359494672422)) (node (lf 128104984289447) (lf 1008923978503880856) (lf 3309929) (lf 7305649320498383061004))) (node (node (node (lf 1122313) (lf 8707691956389057855526) (lf 1122313) (lf 1122313)) (lf 101716973740197) (lf 1908841) (lf 900825488791437336)) (node (lf 10182981044251920580612) (lf 4362575925) (lf 2007273) (lf 16913268860)) (node (lf 1368227) (lf 15638012103) (lf 3309861) (lf 1130533261190987832)) (node (lf 7181017131) (lf 8389369941) (lf 3408255) (lf 8781713106670514438158)))) (node (node (node (node (lf 1335431) (lf 1153051257046138902) (lf 1335431) (lf 1335431)) (lf 8707709976289488486564) (lf 1990885) (lf 11275624488)) (node (node (lf 7379454317793767399558) (lf 8781713129760258621496) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 65424633258023) (lf 8523735087) (lf 900825490133614636)) (node (lf 12282159251) (lf 8523341879) (lf 9445872513899808129212) (lf 138000521609230)) (node (lf 30239724199943) (lf 64327135158293) (lf 3359035) (lf 1108015258624950299))) (node (node (node (lf 11074084997) (lf 828759099465728036) (lf 11074084997) (lf 11074084997)) (lf 131403519221927) (lf 7852564517) (lf 12886237248)) (node (lf 9731940485) (lf 31339772813337) (lf 16577880275) (lf 1144037462332391470)) (node (lf 31338296188937) (lf 141300197744817) (lf 17248821441) (lf 138001997414432)) (node (lf 57728185999399) (lf 16577650839) (lf 3162439) (lf 8707610875103090622472))) (node (node (node (lf 4764917767) (lf 9002902910864219226148) (lf 4764917767) (lf 4764917767)) (lf 864788446778294416) (lf 6912794663) (lf 1835152)) (node (lf 96766755192972) (lf 516139) (lf 9372058511608756486326) (lf 13423345728)) (node (lf 12819030159) (lf 954873085387358340) (lf 3326217) (lf 138001058758712)) (node (lf 128104984289445) (lf 778267) (lf 3482023) (lf 738668406630514702))) (node (node (node (lf 9740061028098481635332) (lf 9076861025044543668262) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 103916265447589) (lf 1049465172316979368) (lf 963880281621315608)) (node (lf 99516071190675) (lf 8389107765) (lf 2105529) (lf 1130494775062216712)) (node (lf 29140078338053) (lf 13490495625) (lf 3260711) (lf 1130533261996294212)) (node (lf 15772000427) (lf 2072797) (lf 3539327) (lf 1062946279015677972)))) (node (node (node (node (lf 7158066364012550996100) (lf 1062950674377408544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8707709976289488437388) (lf 1892515) (lf 11544059948)) (node (node (lf 9597722763) (lf 8781713137456840015942) (lf 9597722763) (lf 9597722763)) (lf 101717107957927) (lf 1144045712696983726) (lf 1144024268058640428)) (node (lf 14429905047) (lf 1581247) (lf 14093884496544365527102) (lf 1130534357884059662)) (node (lf 88859811120682653817520134) (lf 117112149942421) (lf 3350935) (lf 1130538762373087342))) (node (node (node (lf 11074183301) (lf 1071953479344177188) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715651726) (lf 15906676933) (lf 1835171)) (node (lf 774698310208405636) (lf 31339638497305) (lf 68727329300533) (lf 954873084245606452)) (node (lf 101715094462601) (lf 1153027620231151800) (lf 3195139) (lf 138000521789476)) (node (lf 57727112224777) (lf 1761481) (lf 3490135) (lf 8707691939896383438856))) (node (node (node (lf 11208302727) (lf 9076861023945032040484) (lf 11208302727) (lf 11208302727)) (lf 8929043885775664726162) (lf 15638257831) (lf 900815593186639896)) (node (lf 1543675923) (lf 1548467) (lf 17249001705) (lf 1144024269400817728)) (node (lf 14899724430) (lf 1630279) (lf 3195157) (lf 138004548419692)) (node (lf 101716705222793) (lf 1810635) (lf 3187075) (lf 7231862345302922264590))) (node (node (node (lf 110512261111943) (lf 1107986675215024184) (lf 110512261111943) (lf 110512261111943)) (lf 134702859460773) (lf 16040943819) (lf 15033630744)) (node (lf 12147957909) (lf 16980123837) (lf 1040507) (lf 1130531058946473992)) (node (lf 95119098552453) (lf 614471) (lf 3457325) (lf 1130531063107223622)) (node (lf 33538124849165) (lf 17114603743) (lf 15033720976) (lf 1153051256911921172)))) (node (node (node (node (lf 2483101701) (lf 140753461166112) (lf 2483101701) (lf 2483101701)) (lf 11142112669538808283150) (lf 8929278100447367282850) (lf 123156980588590)) (node (node (lf 909820592747806859) (lf 1153051262549065832) (lf 909820592747806859) (lf 909820592747806859)) (lf 135801968418967) (lf 1144045712696983726) (lf 1135030262943416364)) (node (lf 13745439023113) (lf 2089151) (lf 141304358887615) (lf 1130531059751780372)) (node (lf 8486285992611741450374) (lf 134704470204565) (lf 3522881) (lf 1062924286098145288))) (node (node (node (lf 1006706695) (lf 8560118002699601379364) (lf 1006706695) (lf 1006706695)) (lf 97318524493969) (lf 15369543845) (lf 138553498820732)) (node (lf 9731956871) (lf 12953526455) (lf 16980549813) (lf 900825490804703286)) (node (lf 221203) (lf 565315) (lf 3350935) (lf 1130511269750145062)) (node (lf 92919941079177) (lf 1745049) (lf 3162467) (lf 9076861008551869251592))) (node (node (node (lf 13355835527) (lf 1062946280223637542) (lf 13355835527) (lf 13355835527)) (lf 31339638464533) (lf 16577781959) (lf 1008905282778464280)) (node (lf 14161207443) (lf 1564843) (lf 2023609) (lf 16913072252)) (node (lf 1335331) (lf 8486466154191170060422) (lf 3277079) (lf 138005219508342)) (node (lf 8560118005452542083208) (lf 2056415) (lf 3416479) (lf 8781388847497343172622))) (node (node (node (lf 92919001391241) (lf 1099008063262589036) (lf 92919001391241) (lf 92919001391241)) (lf 9002839869819446395028) (lf 138554371817700) (lf 900819992306958376)) (node (lf 7822230218758660702340) (lf 1548461) (lf 2056427) (lf 1130538755527983112)) (node (lf 125905424130181) (lf 909327) (lf 3457327) (lf 140754334302278)) (node (lf 97318390292645) (lf 2089183) (lf 864780748853870616) (lf 7305649325995941199894))))))
set_option maxRecDepth 524288 in
private def p14000 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23ae1f5814891c72084467c37d06f61f7a419c39b121520863ec837f1099179641981af1041177e11785d988ba067a2ebc46306bd174e22a835e8343070c0d04283888e0a0a2b7c0430add17060d688e280e3111c03845bb8086246207dc16701f516e602988ce8b67114448e45978086246a2c9c05111d5112e1a0844a8ab70144487416182c2156a0b8c16102e105d60b08174852b0ab414a419382c6064a1acc34106b106560b181948a2713dc289451989ee146228ac4f70a29141627a85048a0f13d4283451789ee145a2a7c5970a9d14ee2dd853a8b2316ec2d945338bbe14ca2c2c5e50b09158e2e985628aa717642a940038bae000a204c5c108110f462dc83d085a7164c16945338b220b4a001c533000514ee29d80028b7b0144482458982ca23ba1a3c3470b7914860da858884ef059413b41f182d207c2286c4fb0a41067e0b3819e833b059c0ce4375868e0dd20c4c1650311061e0b28186830705940c1418582ca06120cdc16703350d3e1a1834e86ab0d0c1aa450b89f214321c5c4f90a150d7e1a2835e84af05ac12b434986920e2a0c0c1650301144627c8510923f117c48f41c780ba071a19ec4fb06790d461a183508097012c02887d09253041c00b49278192021a46ec0bd002d065e223816311ba065a10bc05702ce0714116819e8423084416c8216919f075c06380868b93116c1ae43ab8886237447b42a986d20d141d582a88ad711142b588cf11e516be0d785c88ad7058c1a0856b0b5e065c1ac8285074204622d2c31d02ad157e0d7855e869723cc01483410b8a17642d2834a80e306bc03888dd91ba11a221bc087000e030a0d1c167034605420d0c1670342067c14b8228873b082421b4397873a0e5a492c395069b0cfc1a6492382c6065a2e4c163088e17222d0c06102ce0a8c2d0409b81360f92490c42511e50d9e0318366923f0d1403183b106bd24760ec846e923704b41318918897710b41ca84ba923306b448ac28b0a7201c2481c4330736240a2c7c5e50b1e0b4a32bc9150cad245e23c8498922b0c740a8491388321262488c31702a1243e1448904921b04ec016808886a70d0c1a9490b87da0522484c40d0931241e17a81468abb175c2ae45c98512065a038c16300e10d9e22a834506ce17220e3c22d038d23e610c80c291d70d04148844b120a23e42d945d182ce06822d5c5d10b55113604b80c5018501ce0b1804300e31134475400180e2000403948cd867e00841a6447388e61262099c1331199240e1a1890291bf237c2d249038072240a482c163089e065a481c36d06a5238e0b181270512238c0384901845e071a47fc13d03ae023a47ec31f11f70ffc0aa455f8512098c29c855e8b6316dc2d8428382c6049414481af020a0a0c0cb48f98b7615c205bc209016d236e2118468887711642678419093d0e6621d839911b523de148855e8897112c1d3835891eb23cc02285c700de15362dd854c91c304e402a808c8553117c02c835e854f0a9c16e82a88b1305842c4455f82c6157a2e7c219093517261d6835e8adf058c0d6819511c201ba2afc447009a065a141c56f0b92157a13fc28305ae09fa244c165006a0602242c489081a12122bbc5cf0aed23ce222846891e3079411248ef887e06221cbc39707c923b61fc815683470c6418e81a29157102c2068496886f10dc24445d5844a13dc45540df81be0f922d0c4610345165616985a10b29161e2ea858683db05a40f6801691d70a2c0cb48e9868201441ac48e784a60b92472c16708ba107a471c19711c312742a2451d8a3a126a46fc5d90a8d237624e85c291b70d0c1b7803106a512be20f84fd095e0f9246cc309064d235e175850291ab0cfc1a548d38bae16ba0b9c16102e5140e27a850291a30cfc213834a8b7f12640f582e48b13097c214802702e914e615d856b0bae1622291c31f063a126a19ec3ff063e148a19dc3190b7d024619e82d50675023e0488005011d14de00185390a6d16f623b837486c3018c1a283b108be0d822adc42902e514f611985bd08c60d1408b836088af159c072853d0ab5071e0b38457038e067a13bc43b0076080c13b81888b1715942c548cf8bae170a466c0d90231149627d85248b1b17242c648cb8686059401d8016919309ac13b82e4918f230c23445578bb2155a2e8c53d0ba1231638b83e4918715942e24351887e00ec1a845658bb215922b4c0db05c914fe29f85688457027c00b4229845608a4172435b868a0d6a1aec34506b903ee27d81a308ba118429240f381f603cc00b48c188be22fe1a28360917b0d1423183608b7b059c23181a28aab174c2aa45598b921562287c4f90a1d16de2ec85a48aeb177c2ba45b58b7a16da2a0c5410b6917861f785e0917711a445cc5a50bb217122f0c3030299160e2c185d50bc122de205840d092922d60b4816b05c90ca627b848d06510a561838294916722c4193469585d60ba434a40df81be05521c1c383075122c62ee859a915f0bec07b814a915b05340a482fb01fd0a5612882948b7f042c0aa449d8bae15aa24dc49b082612722cfc5ef064e150e2a1859e8b03150c2c045358a6a16fc20448ab8a2e22a62f5857f8b9e15fa2bcc5e50af1178e06c80168bbb177c2ee432d8bca178a194c30b07ea145c19485e30bca1662195c2ff02990b3619682cd0655) (ReplayFast.packedGroup 6 0x72602981c88293052444041c991021294450814984621132090c881018e1922015c02f005a00ac42b87f50f92056c2d684a50a7e228445388810a4208c4063889103ae0722082c44703620652067c49d014a16f400880ce814b113c028849d11f2065204cc0d911b9025611985d88097035c09081048007012c13f87d90006233c3fd87d2809f0b941008475009d012e1be804a80ef104c23f405788f2013e04c81f08097000c02b804b0006013c02b85df04fe2132027c057038a012e45e883080930c5c19c40038092000c3e9404986fa000c418805906fe22fc22d88368007013c1b88003009e09fc02487d10fb61f6404a804b06de1f5c21383c500ee03243e280a502b501de21380a502b61f140a485c3093a234c1ac807700aa1f342d783a707221f520a4c4a711e61f740d782090fca05243ea40a58b6e17141d188f2809309fc001804f06de02941be80951092211c024834e83930ccc12641498666093a024c427035e11a42e285c30b6e01240ad8055027201dc2a840bb85b20532024c049093a16bc3fc40b7809a16ba03bc02b124d011e22d88be8007013c2368003009e0da435c4003809e000c3ed837d10921f6c03b81c88007000c0eb81a5008e1f443ea804d0512065c21284270fc20e643eb40478006013c02380a500ee0d4a023c36f008e075c41d842700ee06941d5884306fa230441e4047808e0694144837d06d205244234003809e01dc04281a500061f343e887db06d21f64025836f0fae109c0cb8285023203641a587ca8007013c00187f903ae01dc1b288c107b5000e0278077010a09fc00183c7014a025402481a50176046414280b7124502ee02481a501aa036405b80bb0329101618f839d87fe055a05dc04902c60df40d288470fda0cfc213802908d2171405d8536816f12742e1837d108e01f62138468800709fc001804f078e029403b8085034a02dc142807d023102de0248197080a10941be884f073a1424428407d810601f400880b706fa23ba202c049032e108c1be884a874b0a140cb435386fe22fc22d882a8007013c03b8085034a09fc1e3836f0aa202940b1837d00060cfc42340038126012404a837d108e0094001427f86d2013a0e4c37f117e116c42a4149884e065a001c15b0b461274001892301aa033e1428118809f013c0a480570bae1f6445d88ea809f052402b804f04fe0724047808d0056175c067427f8292015c2eb804f04fe023400c803100560df442488470daa1f1a0d1c42508d1056e01288d08293068c3e9814903461f343e8804d02b6174c3ec804f03b2023c06487c5119e16cc21084330fae009446a85a30fca234c26b844b0fc5068e1be81a2864710b41a641a382b6068c2e988308347056c2e9804f029207641be87ff104a20440d18323024a13c441e415b86a61f4c1a987d10fb605243e6804f02b6068c1d1c1af120a1f521c8c4df0fc5056e3e687d102b61f640eb87d5072204943e74391834a164c3f188cf08b2191411f8473094e1f721a9c04f04fe0d6c0a4837d0ffe212441281a3035e0d3e419883c8647195c0a8818d063219820d1c323034509fe1ad890f06b6013c0a481d70ff20df441e8811024a246433841a38ca21a14081867e82b701641af84a50fbd033e0678901109902961be8824812b111c2278848809f02540ad804f01921f4a027c15b06b6052404a802b009e015c45d808a809f1f343e887d302361f6409d87cb027a1f5402787db119e16cc273843304fe1f8405287d6809f013c2d7855f0ada1f842db83990fae00a4468415b86b60254015814903460d3c09e815b06fa1ffc41e882505120c8c32541a3827a04ec1be81a285070bd40a541a38ffe21243f68811107a011c06b8283104a015c0d1845d11c50d3e064890e86470c640a8425b84aa03820adc1c900ae022a073c3bf06a5029e2f2882e812b046c0a4834f027604f41ad84050e161c243e287d70f9a1f2c3e787d50fb202543ed84e70fc209fc052c263072a0efc35b4095809e035c01285b111a20e8c1d285a70b5215542b18559014a029c07380e506ee0254176839104b60f442ca832302b510161ad84050aa30df43e3440582920d3c09d835b0ffa0cfc3fc8047012600941be87ed01ae02942a885550006169c20288d48ffb0df442345b1804a111446885b106b11fee0e280570bbd1fe61be87fe87b720043fd87fd10061fe4213804900e10d3e018813b12160d3a115c15307b608aa48cc3f902a5243e1be8830909b0dfc1be884c86b701641ad45d380b2174a115c15102a60b7416f83dd01c208aa0acc3ff02b10f1e1be884882930f1c00480550272046418c814891d7233c2ef87d2829300b4015815707a6052245dc1c50fa51b5604988d10b4e155405243c780aa0d6c1e386d51176023236ac055078e23ac36a490589de1f9245dc137117523ae02a835b03ae22ee3ea837d107920ce277885086bf116c1af43c7878e01541ad87cf06fa20421e3c8e100aa0f1c0e286d4904302a400b43c7878e015436ac35b0d7320c41be87d2878f069402a81d9120a01fc11f80c9048e2084467837d093622ec1e386710daa04ac15a87cb01fa1ae2410c35b104a21244108447093620cc45dc3f711d6036408c831902ad20ce3e383c71066211c012842711762342482c05502720222477c4a71095)) (q (ReplayFast.packedGroup 6 0x15c44e8083112a00643df812d003a02341ca826301d5020e042886f00321efc08e8891035a1fd400e87e9007e04b4034888100ae22742a385650106093c42b4083886600ac22881cf010611ba02bc08510de047444880190f7e1fa401f87f5003a06b409680691102152c2c685470aca148442b8193112a00ec21f8057057a0964051818880af00643df87e90fea0474448808510de06b401f801d025a01a42a2849d124622042a385650a42215c0c98895087e00ec1438195043a086c10c854d0b8e00ac245878f0f261e442348425114e028c452818904ee09ac0b880a100ae207417283250a3e0b4c2c785330aee176c2f381f90a06144c25f86a082e3006406681708327021443780190f7e047444881ad0fea00743f4803f025a01a42a685c700f9012e2a2855d009505c644087f502e2064c19080190f7e0474448812d010a21bc0d6801d0fd200fc034854b0a9a16342e3824d10ae092c44a82bd04b2098c452843d0306073c44e844700f9092e01d824b0b1109362a5858d00321efc096825f0579092e12c82bc82e3064c3fa80190f7e0474448812d010a21bc0d6801d0fd200fc0f982f3110201a42a3856502e2215c102814683271fd400c87bf023a2244096808510de06b400e87e9007e064c20180690a8e15142b2849d032a220410c824b03e6028c0b88856814700643df87f5003a0214437811d112206b43f4803f025a01a42a3855303e608143e480938126028a0b8c25f02e1064e440811d1122021443780190f7e06b43fa801d0fd200fc09680690a8a12742a3856504fe2274126821903260a24406837d06ce2262126c24d0496073c0f9817310ad09fe00c87bf0fea0074042886f023a22440d687e9007e04b4034854d0b8e08262238468823b1fd408e889d11020214437844700321efc0d8801d0fd200fc036854d0b8e01f444a8469084210a42128857114a00ec1044085810a2202137c03703b1099e2568256849f075c046408386c6020a09dc421087e10f409d8894845700dc21e8279030d0676212801d025a23d2061c43f00760d52042c085005608bc22e8909005608bc22e81a5033e00140ce80190f7e1e4c115889d037206dc448885705320a5c061422b834a00643df802b0f26047444881b310ae06140c3820303fe094c172831b0935021601587e9010a22744808065010502163f4822b00321efc01f820b0f92021442b801f00d90216015822f08ba00643df87930376081401a819f030a0214030843f1122203444a8233824e08b6010806e845700ac117845d0f2608ac42b81bb033e0674002849b09320c6c2068479030a061c10188e6845700ac22e8429042e2264114c065117e0edc1ae42178a9a171c479420b803600fc0364209839609cc0c342018032062c3df402b9142016401541f18396068444841c9839222520ecc1d3086a09c40c341d784c210bc0ba41c9886223520e2c58b0575068600c87bf033704bc40e418b8252207209dc92511490486090889c824b00643df8127023e224413887f48243224408ec4ed114d030e0c3818504de07fc17240a580321efc047c123103902160428205030a1224205840d04ce0684114800d033a07c414c82e4810b09bc042408d89ce2292043c3ad06b5006600c8880810b082c0c04031887e061a015c4a51139006600c87e9005600c203ac205030900ae00c87e900560da4041402b80561fd404280c9103a01d444881d7027a016444e8087023a2034470802f10ae06ac34140878ca206ac0a3885705fe0bec03cc02f030101d601587f5010a2074064812b00ea073403f885704be051c17d865c80eb021440e802b0fea04ac064801900b222740d7860d0ca2182c03a8079027208aa042c18b11fe2244042808f0272203415382890c95021647f889100561fd40d281d9039a227442b84470a4210a4463404b8512012a02cc4eb114d00ae042889900b200b409d8369011a075c44881d9113a243440e84a511420d7c1d6880d024a00aa042c01906fa1fa2041c37d113100c643787fb06fe2282015c101038a075c03f808310de0a9c44882890cc1006600c81a5018e014c0188891005604f4043402b810a21bc0158019018e014c003802f10ae06ac44e836b11320dec0618231114102160188891003206940638053045a04f421b40318032069402987930062215c0178085113a06bc4378217045a102c0cd8185030e094c10181ff01130c64172408586e200aa018c1b5034e22740e3886e8057014c00c81a5018e022c0178857011e00c444e81c710de069c0154031836a00ae09e8890803300ac44a8233003100ae00c81cd10ae076444e842904fe075c44881c510de031c029802b010a0d9444c820100a2065c2e18289014a2034008856a805700640eb889103b2227402980c7038a21bc018808902360e64486813904110066063805300322254018836f011500660638121003200bc01688570fea10c40e48371005622720e4c08f11fe046c09c8891101a097c06b845702e904860638053024222740ec83710115048612781c9084e1f24012813d02722244406812110de01342d7856d05b316dc46a4121838a048213fc441088e085c437424f818e014c043823383b222740e487c9038a21bc223815b0b6e17141004209901a1fd42af88a48403073442b842908d1) (q (ReplayFast.packedGroup 6 0x147423b839701850216015803900be0522041c0db04ad01a644e80190f7e11140428021003a22543fa8069113a111400c87bf010a008444a801d0fea023c1ac803f0b86171c24e854d01060002047c89d088a16442e3806980fa215c44e803f034601a2046c08d10dd021644e844500fa215c042854511a60d6424e85490ac6020c0ae881c811b06ec4404083874201f442b800700321efc04680a5101a020c0de80a0810701f442b80190106001c01f886f03c216f41428133011d0296003803f00321efc0938103112216f40de886e811b00fc01c805d00b621bc40681030b79021601f80190f7e01bc440808383e2001a03ec89d007e00e405c802b091600643df878f0f22007c03e8899008a021402e886f0106023403740838852007c2a385450aca12740b08175020a0bb40f28082811b00e402d80a51019021600c87bf113a01f444c8045003e00fc06b87c901ca21bc04680850acd039600c87bf007e220400381c3112203940cd800081cb10a401f821681af00e40a4802a81ab00e402f802b08b622fc04a803f00321efc020806c812b0eb4406407d807200ac02f807c811b227400c87bf003e00fc0b081f503ee10a40ba802b007202e4245878f0f22010c0418571010b15340364083888e010c08280851245001e01f8039017200ac24580190f7e1e3c3c8804b10de010c0038857003e020c02f806d0a8e15142b2849d011a220422687c9012a2274223842902c20414491817503ee07d4042c251061a021204ac02b0072020c00c87bf009621bc021803f000e215c00f806d0a8e16dc02b836303910236015803904622202041c899010600ac01c804b10de113c00c87bf000e215c00f8043007e02e4245878f0f2201b42a385450aca12740b981750b7a06541768251061a0794042c5330af60892041c00710ae10a444e842f0119015e02f85c8800f015c0158007113201f622d85c9076e22fa003c07d000e020a03ec0190f7e02143fa801d000e227421a802b0072012c4378043007e2244096806f0a8e155c03e800901aa061c12c80e480fb00ac01c804b10de113c00c87bf008602143fa801d007e2244096806f0a8a234c1ac83a1093a16f414285470b6e01f4003889d00ae046404a8895013a023204ac4350076025204ec395064502561b680e6810b001c44e84350056114402b80190f7e00e4025886f008600fc01b81d9030e224403e826904ea036404285450342035c0374085805600e4025886f089e00643df8043007e1e4c24e81950432053c48b82e4800f00643df803f010a001c04e87f5006e08ac13888a5030e109404a409d800e02140158039009621bc00c87bf008600fc00e806f0a8e027413988a5084a23d204ec0190f7e00742db813b030e00ec01a889502b61f22003c085005600e4025886f089e015c00c87bf008600fc3c9807d01d21fd400e806f0a8e15342db85570b8e04ec0d188a5013a109c44a803b030e0964075814f000d03ae00c87bf003a232c06a80e4813b00fc00c87bf010a01f407487f5003a23d2003c007013a23240c340e980ae00fc01c80190f7e08ac06c88a5084a23d406bc021003622543e480971195021600c87bf010a02860cd8890810b00643df808504e2062c3fa4085823602944068085011f08043fa408580ae00643df802b0072012c4378043007e00dc06c8187084215aa02bc0190f7e00e402d880d011e00e402d805f113200643df807d0056012c437844f101a010c01f805704e21fd400e806f0a8a12740ca80d70b7a0c3400c87bf007e010c13887f5003a01bc1bc85470aae09cc452825901d20e3c042405780321efc01c805f1132015c44e8005007e061c2108095887e225401088f4810b00643df844f0682010c0b1803f007202e4015848b0f1e1e4412c827104e61fd4452801d00de151c2a285570a6e12740748195072607a41bb82250b020f4203ec02b0072012c437844f101a00643df80430b82224202bc02b0072012c437805f1132016c4068005007e10d40c38259024a13c4448855b051214e201fc03900560694025803f10dd012e02e8094807f00643df81ad0362048201cc0190f7e0214437804b007206a4050803710ad00e600c87bf0fd200fc01c8895004201b42a685c701d6015c03e889c80af13c402b40eb80ae02144378447010713c444e405780321efc3f4803f00722254010806d0a8a1274042886f00ae0a1415389230b7a020a02bc05701d6050c0ab804b01b200643df87e9007e00e444a802100da151424e808510de00ac1ff83fd0232018c44c844f02e3173c0ca4143809604d4075411d8066050c45a882081d7054402bc523005500e6025808510de00643df87e9007e1e3c3c8803900ae0284481889d01d6215c00f806d0852007c223803f0a8e15142b2849d02c205d4082892304a20bb410d821d0b1e15cc0fe40eb80960e6c06140a18096021443780190f7e06a40d681b110ae22440ec889c80af021443780190f7e015c44e87e90362082c2a685c70141028e20a891281430214437844700321efc0d8804b08d210a4212885700d322941cf80c280af240c025c08510de00643df87e9007e1fd400e811d112206b409680690096203402b844f0107111c44c83671139015e3f480190f7e00fc042886f0fea007408e8891035a04b403485470aae) (ReplayFast.packedGroup 6 0xaa4377837509c61c021bac36b00321bf4212805100e21bfc1bd84590df50b461b5801908ce078416886f503a3116c0e886fa85a30aa400c846703c20dac0e682d10e821de4021842309421dec22c80710ef90b461b5843f068613fc1f183df07b20594192845b05a21e5c250800685a30dac22d84a50f161d1c211804300e105c62e1849d02e10aa600c82a903c21d940e684a70ecd0aa60e7874e8403123435441cd89fe13e40e641d589f608020e8c4ff09f2128437c81cd840e0b4200cc1d5039a00643aa41bf87be0b840aa4019834a06fc0e681d100320dd205bc45f0762133a043c45b093d006624e873d0e9e02dc39380190ebe0a2c2de875306d2021a00cc49d0e9e02dc393849d09f60aa41d78753003216f410c828508760dde1bd875886eb07340df81d5034a170c3aa873d088e068c3ae8469084e0e643a8436f894a1d4c22d875886db13643c4436b89fe13f40b28343087e107a1b3c445088e1d021b2c427084a1dca131c42711e507e613181f881af0bf41f480d6850f0a1c0d681a70f510d8e0d3886286bf113c474435d86ba1e9c3db81a70f5d0d761ae81b3035a20a21aec8410352219a0b0c30b02c103a618880e8819f016c067409980b602621adc463083d0d562cd8326841f0594107427d87de1442107c169041d095617d825504fa09ec0b2826886a705940b381de869705941a5434f8822106c24340ef806603ba1a5c16703b5014e0178052857b0d2c1a9834f035606dc15e4353869606e40d782bc869f1e8c0d8882286970d2c1a781a703660af21a7c86503521ed21a5c83f104e06b43d2401185d20bac30d400d801a00420e1c07f03850d0605a80f5028d0a7e14f8340826f04dc0aa434181ba12c412b430f85d2058213bc277064d02962cf80a4807722a401d4253861e094a19bc2eb0a0d0c9622f84ae80930bd402443238936119212ec19b03d203fa0fdc5750a6609740fd4315879a141a132c2650dcd0c0618082e4862710e423f430d89961492073c41708361252071c4b907ce038c073425387e6094a17cc16502ce0772167c48d09221aba113c2c10549088e22a841e8077089c1678222806300ec018418b85fa0b0c0c542818616050a0fec1fd05010bce089815885a310e42404253898a146211bc113021e005a030c23700c208d211bc237046a11742e8421b80c60462044c2530111061613d8439030906461688506831f0c442bc821a82b706440c7815a83270c440c942d3862e055a168c3c90a2d0afe0da885c857b1eac3d081b50f590a3e228828e8577117424b4299867a136c126429782aa016c0ab429385f203e405a8146851f114c292428790d21ec40d9882c84ff13840ef405580aa046213bc599065a03a210fc21f05a20a4a02ec3ff063e017213ac3f3041903a61fa80e884ab05ac12a422185d60ca210dc21b0441022e084892880a7014c045426d88fa07940fd419f80c2067a135c3ff067509a607880f9002d017607d805d0739099e205890881df03bc00b40df82aa037c08c41f983f200a20c2c27b04fa00dc0c2426588fa1a6212ac255002d093e18483070d4900460088118849b0ffc18f852484570fb4115423989d6085a03ac31d047100d601a807481cb0bec072420d862203a20fac42503e9029618780a481630bf4106401980a2006204ec3e7016100a6014809c811b0bfc04640e587da039206dc26d01b500f60ea803c849700ec2c4422b8296053404b80f2814b0fcc052421d87ee0c6c286421b865a145c28983cf051e163a10bc3ff063e1432106c4bf0715056618f815881b7036c133410580860412105c05501b204c408c420188b612520fec1cb04f907e62d584ba83b300dc0ec41f788a212520fac44308d107c646a88df00d907be27f847707c907a62f08033033504560888115002d076613c818883930c641fe811702a9042e18c810b02a104361fe810d02a9071618c811302a1070e11f80d082e70fbc0b9419b87de066a0bac2e902e9062621e818881ef0fbc07b41bd89920fec286418785f6061a0d0c3eb115d03de07b819b8606052a0c9c4930449062e2968336830f03dc0a34181897e09ea048c2c70121035617b852d01a905d60f281fc82e70c0c28740d78a56035a0b0c3270b320cb40a1415b8a7610220a1c3f5028502c617784b90a0902ae05880ab002d053e19388b10a0d039e17780e70a0904ee17f813a82930e1c0704143891a145a09dc3eb0119049e05985e0824b02cc0a3412186260afc19a40fd87f20cea075c313057e0cda050c31d014103a6249851681cf160c13240e581fa052a06bc4bf0a1503561208315067102962628514814303044764091848e024204ac5b50bd9023e1ba83e4811b02cc0a64085841a07bc23f407d806e0602034c435030501660c18181081600140cf403f87d6053201ec435005e061201cc1d704c20712003c059000d00ae02d85e28033113c0ca4007807200ac00c87bf000e00f40208043008a2034437853d1131001e440807d10ae01a444c889d0056116c01c805f00321efc01f87f5003a03542a2849d117e001c0e581bb112221bc2d78094807f01a444c80190f7e02143e4801b007e153406a403f913a023c44a842700fa215c003803f0b8e11a4223808c811f01a444c807d10ae00ac22d80390f26220445382310932)))) (q (q (ReplayFast.packedGroup 6 0x60128035000200f40d881cd0e8a01942ef84a50f1500f60128019006a05943aa8757036210e402d873c804b009401e802500821ddc01a806706e6000427f84fb0d0606c43a9874100e612843bd4041804a065201ac025008200643a98041004a006427f84fb039a1de42518034808300940208777020a129c3bc404180820114252810509fe07543c5404580e201062518041094e1e0c1ef82e106d2015c0ab4041894e1bda01ec779039a1d4a01ac1f70ef500be0208728804b13fc27d802503ee0094017875509f605c401a402f804a00f40438105016e129c3a281b1035e1be43b3802f019d00f608284a70ead00d61be8712804b0dec02580b7025a1e0c3ac8435020a1e2c2158001006a1c1401281230b4e16b42aa854f007a1bec022806b06fa1c5c0e38747035a1da4137872302521cca01ec001086a00d438283e307be0f641f0803d03e6014c04988c480a70004063837100a504b61bd8105094e1e2a025c4ff09f2012c3b68435025a012c3b684ff09f6128c0fb8770805f00bc09e85b8809702dc00083df05c20dec1be87710e22012c39f81af03621d8c3798751005e04dc2dc412d88fe1dba091c02511a9041627f84f90625033e1be8714816f000434183c10d0d021e27f84fb00e708bc15d40718f0207343aa406f8ede07343a8401982ca10d403840018002006403781bb0ea50106020823280df0594000805b0872118c0dd81c10eaa1d5c27f84fb094212543ac405b89fe13f41a2835a8033006402d800103761bc200dc3af0035016e00081bb03821d54000805b09fe13f421f834311ca06ec1bb405b834a05f400081bb0ea1006e27e84fb08c20a8c26740018036072c39e80190036072c378806f00b6000424e85c30036072c0d284e912421d7202dc06f0036072c02d836f06d5016e00d84e9000212742e1806f088e0d940d28468805313fc27d80868003069400d81cb00de000422380430ea20084213805b0eba11a421385c50b8e16dc2a688cd005208b41c6871b023600dc13880ff01b21c9c091872a80b7109c27e84f904e610f4260838d069a22e4104400180de006c0e981cb034a13fc1f183df07b205941a1843f0002016c192875f03ea1d74272876080b700041b5810504321d4c490875d09aa01ca000c36b088e010c49182850b86171c2a684a50eb2116c22c87530ebe23dc393800106fa1c3a000c8d306be0e8402d81330e561c6c094800080e713ec191406f8036074c0e587548037006417082e3037e0aa400d80b7019e07843a1836d054a01bc3bb834506da1e1c14584ff09fa13ec0b2807302f208ec20f845b0d461e0c24786cc80e7018c3c384fd09f204b438f859700e61e14004817b02fe13041df83b3023104b606c83ad026a086a039c12d0b2e16ec3c28259031101be0d282a90036033c3a180b706da1e1c03985710a9a010c0cb876d004201ba0cbc0cf003602dc154801903c21d0c1b6835709f60dac23281970476126a0cbc787049609640cb85ba80df01bc0cbc12f0e61033e2358165086a073c15484ff09fa033c20f419589d61dfa067c2e105c61374152875f08da18ac14584eb0e9902de00d80190dee073c378407189fe13f41a2822280370aa40df801908ce078400d80b70dde1bcc03886f5075a018c00c81d1117d01c600c81a504c6109c02880710dfe111c27d85c3093a234c0ca892306b2086414283a108760dec37d40b78036006423381e10552069405b80cf02fb0084213826305b21712067c44502fa171c2a6872d025e000205bc01b0032119c0f082a9037e06940b280b70e7e010c0678073093a170c223817d91b607343b740cf8ed613f427d8775019e0ec422f8421074a133a05bc2a9037e069421381d903fa02dc2db85c508d208241b383610e9502de0d281bf055207640fe8427119a0e3405b854d0b8e11a410484070e9205f40fc8718816f06940df82a903b207f4102819d016e1d240148718816f109c27e84fb0086065c1168285025a02dc38e4205884e23341c681a5037e0aa40ec81fd01b205f40218197045a0a1408d812f0e5e0eb410d417d81b200dc27f83e307be0f640b287410e960d1448f8325078a05f407f41fd884e0b8417184c308860a9423485c50b8616dc24e80730e821d2403180290e320eb406c81350231076621381a509fa13e421e81d9088611a42e285c30b8e16dc24e854d119a01cc1c684c104f20e1c38c41d9887a109c27f83e309fa0f7c1ec84f902ca07641a2841f064a110423485c50b8e16dc2a688cd033a0e3413c84c083b3134c3be419d8e961c94021812d0459033e27f83e307be0f643ba876b068a0c9200dc2d10032119c0f0801b019e13ec1be870d02e308c424d40cf86f61d1a00dc37505a20dac00c846703c20aa40df817108b20ebc269836b0882069416d82e303b207f41258207040a090c0ce801b06f2046c0674379892215ba00dc01b003a1c0a0cec795033a1c8a067c38106f2068c2e185c7019e15343838387825a00021bcc4a10f1907661b5844101b204d40ec85c303460dec3ca41d9893a16f41be828506f6046402d871682e30b441ba804506ae0dac220801908ce078415481a509f611940ec83790f3205c40d1437989c61e6a0ecc04509f601c42118425039a126c3c6823b0496076412c8721025a16ea1bac2d10032) (q (ReplayFast.packedGroup 6 0x594047809d05f609ec27381dc8017002c31880010026003a005c13d000317d420d841100160914000802700520054240819502f500a6000841b082e17d400582410932091412384110c0a181c2488043090205e430940278002106c20b85f50016090424c82450822031c0218481004e228c1bf87ea804f17d4005824500860652000c41b082e17d4005824109320914123841106660cc419780430902009c45a8411083612040b381950001009e30986050c0e11f4248878b11690056021800b801604c4005804d05fe005402585f4802b002c20d84170932013400a841109020924008861f053205f424882fb02b604d44474015801617d401c85f50836105c014804b0932092412684d700e9004629483eb07ee1002005c0e30c0218bc01382810bde150c07380e3007a12342fa80390616106c208800b002a18dc06b808f07d6120400880e5115a0c9c064812f032a1ef201ec027091a18bc01380e7007a035c04782fb014e207a01ec281065217bc17582e70a860b34155863f007a189a071c0e30c6d00e601c816e80eb01fc0c040278bea039c03a862109221904047813b05f6092401f80c901ae009c321841b0822063c30e407582ce05a40608074831f12040bc418983ca064a0b7c16902ca02cc0b7418185920d4a013c16b02ca009c17d82c504f6059c0b284e504fd05fe1438869108a06a43dc417b82ce0594438885903521f02000c0010e8a069c3b3417988fa228a0b7c2ff0429058e0d188c303ad057e150829d05c9047620c848282330c0c13e400982a605441e9811c800b002400281188027004c0bd403d85fa00f20adc4cb038101be294806e8003000439c414185da07ea06fc29701bd04fe27b818e82730bc4136411591f6026420240e38342023a009c16902d6004c27c8300814f14c404784ef02ca05ac053409d858a023a01ec16b02ca0602009c043013a0454304803d05aa038c20d841107de049c24180130a2104c6293803c822b027430780e3024e003a04ec09d007903fe0b3817f10c606ac43e409d85aa038c20d8411013a0fbc093848309ca144204ec0e302ce059403284e107de049c04e40298836105c014403d81c6106c208803c81c717dc06bc0d7011d010e27c80fe8073106c208812708fd009e0478530801f003c16482f909ba003c16481790696059c0138131054e010c2f94027801e0b2417c834b034a00e408d8139004d00e627784eb05f1004e27084e505f1003e005800f002600e416282f909ce045201cc0e307da06fc04781bd013a18fc01c8626813b106c20883030906144201cc5f70a02027420d841102ca120409f85f902c600e209fc41b0822120415a817d10e9027627a816702be059415582c10c3217c4316830704a2062430f832703ca16642cd858f0bba04fc0a0875b0e761cd404e84b7096a05bc0ad40e3811e072c15582c1002a097430086270c7e18f4316825101c5072e04782f908da18d20e0c16702d60c6c11341bf802a06fc25e825c837f13a417c84e1011e0d3c13288828313059c0b4831d031106f617382e90c29067627b81e5091e063a0b8c4df042d013627d831f116900e643f883504c221d2013c87902ce0594405886310721fc4026828904be009c48a803911121344443413582e2188c31482b50bf9010e0ce81350086201a09ac291026a216a0cec877026a20220cbc16702ca20e41b18878827b0c5c09e82db067206f41638197011e04f4276819d0c2106f609e82db066906760b381650eaa1cdc0d5873c832b065430b4197827a0b6c1618334832b11f431d4189818208d20bfc165107105f631f847d0c3103fe18b82f71169023e1e1841b0016005420e801307d60eec1da80ff0692052c16d83f9011d05ee20d841105fe11fc107417980fe0d2a020c529008105de2cc88d882e305c415782ad0bfd05c62fd82b30c49058e23e8602827b0bd445a407b80f605dc0ed4137863a03040a84135851a0a24430404390120a2c40240218042010c0f8412d812e00cc015412382ae047616a814c80df132c10e402b80de00aa08ac06f04a903be03780ee821b01bc134410580de08da045c06f011503ce037822a81d701bc08a40cf80de03ca061c06f023902ae03780aa813301bc04c40b780de07b200bc06f002d029e271827a813b079c23d83150b1d024e2488200810f01bc057882080e70304085407187fa016a037c639078218ca036c52d016101960538065034e0afa033c52f07d60fe4200406590b606ac439405b8182169202bc52d01d5014e17a8334809703042024025804a0cf2022c4eb09ba085a020c31f037900f6093803c80531014014833c807b120c0b94035863e0432017c2ef11660272014c0c10931009626b824c8037225c1be87e680330c740864001800200641de80c280330d44000c0250002118c11440018002009400c801b094e1d5200dc001004a006401a816500361db43a180210856058c02188d50b4616b42a7806d035a1d942748785007a1e0c0178449005100f61a284ff09fa13ec22d88b7083d00be389837f0f0500a63b6842b067e00a43c184710a6a12ac26f8786805308c4014401b894e00060378025003201c401a802111a216b42db854f0b8a04142138001003608243a2401b8002009401a816500b610f43c681f5000e137c00d802f0ecd) (ReplayFast.packedGroup 6 0x3c121826500da08fc05b88fd004201740dd81990b42001c126805d021e045c1ff84fb002e126423c815f007201cc1a481ef028a008c00f812b025e1e72011c7b7102e04a43f940218016003c13281a507fe077c12580210046045c0898087008100863db888d10ce222c2138020804b02dc03a88fd001e0094122804b090a09942028687006201a40e3835c80630184032819f0816060a012c031004a23f403f823d07fe0c7c147819f0d0e08e403a80b711fa0c7c27d829f0a36039c0bf403180fe08f434380b711fa020c08980310b42177c126403191fa01d405b807f0d0e020c0898117063e13ec15e803101ce0a7c1268087808e0dcc36e4083847a01d447e831f09f6017415e80e701ba0a7c04c407f87fe016c1244075818e1012030c06100ea06bc0dc87ae80eb21ac0d687ba80cb019403a81b3036a1eea03ac7b7036e2232032c84110a606e43d3401f8f3e204c40c881b003e110c0864003818e000a030c88d0f6e06c4433404380ca010c340402380c2008c35a40738146099c260406d84861212032c2b705721ad2027c04f012a094a030c2b3056a1aca02bc03d07aa0f4c0aa815305ba02fc06b806501c1003e093800e809f0fcc04e4043856a19f2007c043001e013c16182f7031612fc0364043801e03540078057001e0c5c17b852d0085013e007852d0121003e00786d8808713e40cd85e10106013c0b9403b863203aa011c2af0d81006619388d906161aba00bc0a301dd003e34c808705d2005c18184f90dd20c2c0cd85e103d2003c36582b300c2023c372859900e20674355400f81520c64064804302a20fd40618137017212342b486ab03c6003a00bc3210017004436c807f0dce0bac00c80170d56002c3748531091e008c365849b050222142f782430a861a1c15888d88047005c35586e9091e0bac19d810b07e202e424d820d007622142f78243018e150c34387c3035a2362005c6d90032005c35586e705d6101447e826b001602e408086cb00461a1a00cc6d90dce0bac242826500ea012c00c80730dd214c437286cb1106018411f809e80eb1b6434c8265090a1b9c35580750dd214c424780a58936228a03ac1e50612101447e826b017e041c365808d0d7a01d40c3409f85621a1a046c2eb055a025c1aa407f8db20044093869905d201fc374808d003201cc06086e50d96018415881c30d0d0236185869905d21aac0f2848f011a1b2c09f8599064e0ab407b86bc811b0cec08583f101f101fe025840511fa09ac35580b90202093c36581e5092208942be85870a4e085c19e84c3098e0a5423980b10d7901ee04682ff01fe02cc1eb814701da02cc06b80090212027a030c30b0149008e07982b102ed005e0f5823d026e01cc18e80c1020e042403080170045002e164800a80830c6c186400b8486101447e826b00ba02fc05e810700f6002a011c07f047e032a008c01100ce19da008c677002204ec32340118c8e19a433b80a10082046417586530cb211f418481e5002219ec24781030116198c254813f0ae616642ed8175027202b42818023036a05740eb85650ac1046605386788207028432c81c9063219d447683f301f101be04683d300b5010633b80a70cee019c33b8103001b01bc294833d00820fac00641038cf619e41108668801b0ffc18f84fb001902d647e80c9080a043c03a80b501ad02ae2f485410705027608184c5070500e6064809d017a00e4055802705ae02bc03a8043029101b608c806c823b0bfc05988fd080a001400a8146816f13bc0b8408981660bfc149832b028e03241ec80f1016e022202bc2f700ad014e18b80b3011a091448383d300a60a5c099815480c30304030813680930c5c02484ef00a5046616e8184822b0ba4175869a813f02dc04f40f3856203ca086c1b502c503e605c800e81bf0c2418586ac815b0ba446c409b87da0ff404d80af024500a61fe80df015a02bc05480d70052054a056c3fd01be02d4004802901ae02b205ac2fb01f2051a056c15705be02d40914077881601da042c0850421027e00580ad013d04161098211006e02da06dc40b081e103412b85be816b0f5c04f40ad815a02d201dc493007603a2041c0db01060464207811c816b02d400540ff85fe0d0204cc09904ad039e0ff820305c9026620a841909320932019c2fb0065025e2ee84f5066e235c1e68140807f124c073403387d600fc0a580330632026404b88ec81e716142bc8307031a087a02fc45f117e0d8402f815881df0c6c266852481d7010c0a84001863e000204dc3fd070a0fb40a98157024600a4170809a81cf079400740e385fe049206fc389022203c412d40098012035e05f80bd0015033e01e88fc813b032418c83ed02a2055c08783dd00ea027405540c9817e071205dc0c5024102ae013890a810f23f42f0819b010e1012006c8fd01be00341a340a78a560fe41f48400813b01d405d809e81330fe40218154811f0ba4193408b8b96173419685dd032100060008114810f000409640758002021a015c0010055019600080ee809b000408640438002041201ec001011500e600080f28053000407540278002033a00bc0010155005600080988017005c000c01509de00040b3800b02ca019427580158016000407f84f1032d004e264824c801f0c442ea400b8c1e002c000816702d6))) (q (ReplayFast.packedGroup 5 0xa404280db0025002e010800b001223f407182ff0166043c082402f805e038a010c00f004201dc0188472804b126c0124031806201bc34c4031806200ce00286d88063012c37481370202016c1f8804b001a01c400a8005001e14c4185847d05e20a04246830f0bce17a404584a9055617742a0846711ae141c25983cb07ce13cc26183bd07521baa00ac00f0dcd002609d800300620a4c05980e301e200a40448009002a01540664031878a0032017c0370001009629888848037101405e80f5019d003601886dd0036046c006401b8dc21b74012848f0066006c080802f014e00e433083b5077619bc3368253098a0fcc0554039807a00e437086dd004a0c2434a8277007a00e434a86e10dba009401982b3056a1ac434686c908fa0eec36283e70a0e176c014832d04ea1b1a019c6dd004a00e418480a1063223b404980b9007600f434b88f10afe167407e8673015a0ad401986ba807b04ec36e403b8dba0c6447680b9004a0fd401f813b0d2500e600286d700721b7418c88ed017200140128311028617ac2bf818902761a3a01cc6dd004a001436b848f0d7e00bc33380390da6013c1dd86d080371b741fc815506320c14053801a80730ed436e4031802200be1e186dc805711f417883070566053a00dc0050d9e009437080e90bde150c36f86c305d60c9c159801a804b02841e086a680370f0c0084005800a019c00d80290006012200dc0670c9d0016033864f004a00140158910800b001405480af00a6019c01e802b05a610141e9828301b2082c10d800f01a2090424d82cf04ca121400d402b800a03140244005862e0bd40a3814d07a60b4c0aa80bd005603d40024025862e019c17a80c9004a051c0a683d305a6055405e8015009a00b400180d2804b0bd405780a9017600ea011c68b0d3e00bc34e402187fe010200fc07b02390066031805f008e0932005c0bf05e5001e4578187015e02a402b40038006001c1238686800f1af40018007047e1a1a003c0070016000c343824300320ad436c4019801e099434c86e70db2045435580df0032079400bc0970b35000e0018017048a1a6200bc6bd000e06940058043002e0bbc36c81610dd1005e00786db05ce06940058043001e05843764003800e003c0f9848504ca007c12080170d7a003c0f98265090a05b442c802106660adc00884eb00ca0ee40014017834a060c45582cf002d008642c83331081007e00781f304ca12140d2800b0a62046c02188930596007c42c816d0d79007e0d2807d00d201e43fb889f0f82047c0d8880f053621c200bc1a500d201e402c889b0f7a06c44364007808a01d401282470016) (q (ReplayFast.packedGroup 3 0x4c01380190fdd002e00286d90036005423e80310d7a0ad400586aa8037005423e8017000a0004018866b0cb6197c0e4830903ca023433240178002000c0188005001e00d4009400b8612079400b80ac8003000c0028009001e099424280010a62220a000c009001e0994242800b0006205400c87ef000200b43d9812f110613bc43a40198006205409580b710e9002e0078009090a09940018005006200440068081102a1ecc0ae85630a92004c18f83ff04d6006c47e8019052e03ec3f7887b10be0074028806a8013002c0048031000a003c009c2cf0049002e004800f09f60c7c00588fd003e0bfc059802f0222) (ReplayFast.packedGroup 2 0x3078200043274003801a1932000c03300020054072800307ce1b8a001c001000e004400a800900061a6401586ca800700040048031000a003c05a8265090a14c416780a4800300140188009001e000c00080170016195434486910d160c2415a8023013602f405f8265090a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14000 : (runProg 6 (evenMask 217) (s14000,get4 s14000 0) p14000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h64 h78 h79 h80 h102 h103 h108 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u56 (R u40 (R u39 Z2033 39) 40) 56)
  have u36 := (R u56 (R u40 (R u39 Z2036 39) 40) 56)
  have u48 := (R u56 (R u40 (R u39 Z2038 39) 40) 56)
  have u8 := (R u56 (R u40 (R u39 Z2040 39) 40) 56)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s14000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7314,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1131,(R (R Z2485 u80 80) u104 104),(R (R Z4086 u38 38) u102 102)⟩,⟨⟨Z185,(R Z7680 u24 24),Z185,Z185⟩,Z1358,(R Z2782 u120 120),(R Z5368 u48 48)⟩,⟨Z512,(R u93 Z1535 93),Z3158,(R Z6028 u64 64)⟩,⟨Z930,(R u39 Z1996 39),Z3543,Z6656⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7489 u24 24),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1170 u24 24),Z2522,Z4418⟩,⟨⟨Z247,Z7844,Z247,Z247⟩,Z1403,(R u56 Z2841 56),Z5508⟩,⟨Z568,Z1606,Z3260,Z6216⟩,⟨Z986,Z2189,Z3620,Z6793⟩⟩,⟨⟨⟨(R u1 Z90 1),Z7517,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1235,Z2575,(R Z4706 u48 48)⟩,⟨(R u79 Z334 79),(R u124 Z1448 124),Z2997,(R Z5658 u48 48)⟩,⟨(R u45 (R u29 Z638 29) 45),(R u49 (R u1 Z1675 1) 49),Z3333,Z6416⟩,⟨Z1019,(R u124 (R u108 Z2285 108) 124),Z3773,(R Z6877 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7576 u24 24),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1322,(R u113 Z2616 113),(R Z4992 u36 36)⟩,⟨(R Z455 u77 77),(R u93 Z1492 93),(R u124 Z3089 124),(R (R (R Z5760 u36 36) u38 38) u102 102)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z1817 u103 103),Z3470,(R (R Z6492 u24 24) u64 64)⟩,⟨Z1040,(R u109 Z2323 109),Z3876,Z7092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7341 u24 24),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1137,(R u49 Z2505 49),Z4270⟩,⟨⟨Z189,(R (R Z7687 u24 24) u64 64),Z189,Z189⟩,Z1368,(R (R Z2786 u102 102) u120 120),(R Z5426 u48 48)⟩,⟨(R u79 Z543 79),(R u29 Z1555 29),Z3195,Z6113⟩,⟨Z934,(R u109 Z2122 109),Z3581,(R Z6672 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7496,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1175,(R u49 Z2526 49),Z4470⟩,⟨(R u78 Z275 78),Z1411,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z5550 u36 36)⟩,⟨Z576,(R (R Z1630 u24 24) u64 64),(R u124 Z3296 124),Z6276⟩,⟨Z992,(R Z2212 u44 44),Z3637,(R Z6805 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7533,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1249 u120 120),(R u49 Z2588 49),(R (R (R Z4790 u8 8) u38 38) u102 102)⟩,⟨Z391,(R u124 Z1459 124),(R u124 Z3031 124),(R Z5670 u36 36)⟩,⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R u113 (R u65 Z1705 65) 113),Z3353,Z6440⟩,⟨Z1025,(R u45 Z2297 45),Z3823,Z7029⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z7587 u64 64),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1341,(R (R Z2652 u36 36) u60 60),(R (R Z5003 u38 38) u102 102)⟩,⟨Z483,(R u29 Z1502 29),(R u124 (R u108 Z3094 108) 124),(R (R (R Z5810 u38 38) u48 48) u102 102)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u108 Z1853 108),Z3496,Z6520⟩,⟨(R u29 Z1056 29),(R u109 Z2358 109),Z3883,Z7165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7402 u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1144,(R u113 Z2510 113),(R Z4294 u48 48)⟩,⟨⟨Z193,Z7725,Z193,Z193⟩,Z1380,(R u56 (R u39 Z2797 39) 56),(R Z5459 u48 48)⟩,⟨(R u79 Z551 79),(R u29 Z1568 29),Z3209,Z6132⟩,⟨Z954,Z2154,Z3591,Z6683⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7503 u24 24),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1184,(R u49 Z2532 49),(R Z4534 u48 48)⟩,⟨Z285,Z1418,(R u113 Z2934 113),(R Z5588 u36 36)⟩,⟨Z593,Z1647,(R Z3314 u120 120),(R Z6328 u80 80)⟩,⟨Z999,Z2235,Z3644,(R Z6817 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7538 u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1255 29),(R u113 Z2602 113),(R Z4942 u36 36)⟩,⟨(R (R Z404 u80 80) u104 104),(R u29 Z1477 29),(R u124 Z3080 124),(R Z5710 u36 36)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z1761 u102 102),Z3372,(R Z6456 u24 24)⟩,⟨Z1029,(R u45 Z2312 45),Z3848,Z7082⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z7626 u64 64),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,Z1347,(R u49 Z2682 49),(R (R Z5016 u36 36) u48 48)⟩,⟨(R u78 Z491 78),(R u29 Z1509 29),(R u124 (R u108 Z3098 108) 124),(R Z5984 u24 24)⟩,⟨Z904,(R u108 Z1864 108),Z3505,Z6556⟩,⟨Z1091,Z2382,(R Z3955 u48 48),(R (R Z7237 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7474 u80 80),Z35,Z35⟩,Z1148,(R u113 Z2515 113),(R Z4350 u48 48)⟩,⟨⟨(R u65 Z226 65),Z7789,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1391,(R (R Z2836 u103 103) u120 120),(R (R (R Z5476 u38 38) u48 48) u102 102)⟩,⟨Z562,(R u93 (R u79 Z1591 79) 93),Z3237,Z6184⟩,⟨Z971,(R u108 Z2176 108),Z3614,Z6704⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7511 u24 24) u64 64),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1200,(R u113 Z2555 113),(R (R (R Z4604 u38 38) u48 48) u102 102)⟩,⟨Z300,Z1430,Z2965,(R (R Z5612 u36 36) u48 48)⟩,⟨(R u108 Z600 108),(R Z1656 u80 80),Z3320,Z6384⟩,⟨Z1009,(R u124 (R u108 Z2278 108) 124),Z3741,(R Z6838 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7560 u64 64),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1307,(R u113 Z2612 113),(R (R Z4970 u38 38) u102 102)⟩,⟨(R u65 Z434 65),(R u93 Z1486 93),(R u124 (R u108 Z3084 108) 124),(R (R (R Z5720 u38 38) u48 48) u102 102)⟩,⟨(R u79 (R Z776 u77 77) 79),(R Z1789 u36 36),Z3417,(R Z6480 u24 24)⟩,⟨Z1034,(R u109 Z2316 109),Z3868,Z7086⟩⟩,⟨⟨⟨Z178,(R (R Z7642 u24 24) u64 64),Z178,Z178⟩,Z1353,(R u113 Z2720 113),(R (R Z5027 u38 38) u102 102)⟩,⟨(R u78 Z502 78),(R u93 Z1531 93),(R u109 (R u93 Z3141 93) 109),Z6012⟩,⟨Z922,(R u40 (R u39 Z1982 39) 40),Z3536,Z6584⟩,⟨(R Z1116 u24 24),(R u109 (R u79 Z2412 79) 109),Z4062,Z7307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7318,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1132,(R u49 Z2490 49),Z4114⟩,⟨⟨Z186,(R (R Z7681 u24 24) u64 64),Z186,Z186⟩,Z1359,(R (R Z2783 u102 102) u120 120),(R (R (R Z5373 u36 36) u38 38) u102 102)⟩,⟨Z522,(R u93 (R u78 Z1536 78) 93),(R Z3180 u64 64),Z6036⟩,⟨Z931,(R u45 Z2084 45),Z3566,Z6660⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7490,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1171 u24 24),(R u49 Z2523 49),Z4422⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z7845 u64 64),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,Z1406,(R u56 (R u40 Z2843 40) 56),(R (R Z5523 u38 38) u102 102)⟩,⟨Z570,Z1612,Z3261,Z6220⟩,⟨Z988,Z2204,Z3632,Z6795⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7520,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1239,(R u49 Z2577 49),Z4730⟩,⟨(R Z349 u103 103),(R u124 Z1452 124),Z2999,(R (R (R Z5663 u36 36) u38 38) u102 102)⟩,⟨(R u78 Z714 78),(R u113 (R u65 Z1695 65) 113),Z3339,Z6428⟩,⟨Z1020,(R u124 (R u108 Z2287 108) 124),Z3793,(R Z6880 u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7577 u24 24) u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1323,(R u113 Z2617 113),(R (R Z4993 u38 38) u102 102)⟩,⟨Z475,(R u93 Z1495 93),(R u124 (R u108 Z3090 108) 124),(R (R (R Z5797 u38 38) u48 48) u102 102)⟩,⟨(R u49 (R u1 Z846 1) 49),Z1847,Z3471,Z6496⟩,⟨Z1042,(R u109 Z2325 109),Z3880,Z7093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7342 u24 24) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1138,(R u113 Z2506 113),(R Z4274 u36 36)⟩,⟨⟨Z190,Z7692,Z190,Z190⟩,Z1369,Z2787,(R Z5438 u48 48)⟩,⟨(R u79 Z544 79),(R u29 Z1557 29),Z3206,Z6115⟩,⟨Z936,Z2133,Z3582,Z6676⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7497,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1179,(R u49 Z2528 49),(R Z4476 u36 36)⟩,⟨Z276,Z1413,(R u49 Z2895 49),(R (R (R Z5554 u38 38) u48 48) u102 102)⟩,⟨Z577,(R (R Z1631 u24 24) u64 64),(R u124 Z3302 124),(R (R Z6304 u24 24) u80 80)⟩,⟨Z993,(R u108 Z2223 108),Z3639,Z6807⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7534,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1251 u120 120),(R u49 Z2589 49),(R (R Z4839 u8 8) u36 36)⟩,⟨(R Z400 u80 80),Z1460,(R u124 Z3032 124),(R (R (R Z5675 u38 38) u48 48) u102 102)⟩,⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z1735 u36 36) u38 38),Z3355,Z6444⟩,⟨Z1026,(R u45 Z2298 45),Z3826,Z7039⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z7618,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1342,(R u124 Z2663 124),(R Z5007 u48 48)⟩,⟨(R Z485 u14 14),(R u29 Z1504 29),(R u124 (R u108 Z3095 108) 124),(R Z5838 u48 48)⟩,⟨(R u113 (R u65 Z876 65) 113),Z1854,Z3498,Z6536⟩,⟨(R u93 Z1070 93),(R u109 (R u78 Z2359 78) 109),Z3884,(R Z7166 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7406 u80 80),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1145,(R u113 Z2511 113),Z4306⟩,⟨⟨(R u1 Z195 1),(R Z7726 u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1381,(R u39 Z2807 39),(R (R (R Z5464 u36 36) u38 38) u102 102)⟩,⟨(R u79 Z555 79),(R u93 Z1580 93),(R Z3233 u64 64),Z6148⟩,⟨Z957,Z2155,Z3594,Z6684⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7506 u24 24),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1193,(R u113 Z2551 113),(R (R (R Z4556 u36 36) u38 38) u102 102)⟩,⟨(R u78 Z287 78),Z1419,Z2946,(R Z5593 u48 48)⟩,⟨Z594,Z1650,Z3317,(R Z6336 u80 80)⟩,⟨Z1003,(R u124 (R u108 Z2271 108) 124),Z3649,(R Z6824 u24 24)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7552,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u93 Z1281 93),(R u113 Z2603 113),(R (R Z4957 u38 38) u102 102)⟩,⟨(R (R Z405 u80 80) u104 104),(R u29 Z1483 29),(R u124 (R u108 Z3081 108) 124),(R Z5711 u36 36)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z1762,Z3373,(R Z6460 u24 24)⟩,⟨Z1030,(R u109 Z2313 109),Z3854,(R Z7083 u24 24)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z7637 u24 24),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,Z1348,(R u113 Z2708 113),(R Z5020 u36 36)⟩,⟨(R u78 Z492 78),(R u93 Z1528 93),(R u124 Z3100 124),Z5992⟩,⟨Z906,(R Z1867 u104 104),Z3527,Z6560⟩,⟨Z1095,(R u45 Z2394 45),(R Z4002 u8 8),Z7243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7480 u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1160,(R u113 Z2517 113),Z4362⟩,⟨⟨(R u65 Z227 65),Z7833,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1394,(R (R Z2837 u103 103) u120 120),(R (R Z5479 u38 38) u102 102)⟩,⟨Z565,(R u93 Z1592 93),Z3242,(R Z6188 u24 24)⟩,⟨Z983,(R u108 Z2177 108),Z3615,(R Z6712 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7512,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1228,(R u113 Z2556 113),(R (R Z4614 u38 38) u102 102)⟩,⟨(R u39 Z316 39),(R Z1437 u60 60),(R Z2970 u60 60),(R Z5616 u36 36)⟩,⟨(R u108 Z606 108),(R Z1657 u80 80),Z3325,(R Z6401 u24 24)⟩,⟨Z1016,(R u124 (R u108 Z2280 108) 124),Z3756,Z6869⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7567 u24 24),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1310,(R u113 Z2613 113),(R Z4974 u48 48)⟩,⟨(R u65 Z440 65),(R u93 Z1488 93),(R u124 Z3085 124),(R Z5745 u48 48)⟩,⟨(R (R (R Z798 u8 8) u14 14) u15 15),(R Z1813 u103 103),Z3418,(R Z6481 u24 24)⟩,⟨Z1036,(R u109 Z2318 109),Z3873,Z7089⟩⟩,⟨⟨⟨Z181,(R Z7655 u24 24),Z181,Z181⟩,Z1355,Z2743,(R (R Z5028 u38 38) u102 102)⟩,⟨(R u78 Z503 78),(R u93 (R u78 Z1532 78) 93),(R u109 (R u93 Z3147 93) 109),Z6016⟩,⟨Z923,(R u40 (R u39 Z1983 39) 40),Z3538,Z6588⟩,⟨(R Z1117 u24 24),(R u109 Z2420 109),Z4070,Z7309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7320 u24 24),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1133,(R u49 Z2494 49),Z4254⟩,⟨⟨Z187,(R (R Z7684 u24 24) u64 64),Z187,Z187⟩,Z1360,(R (R Z2784 u102 102) u120 120),(R Z5376 u36 36)⟩,⟨(R Z533 u15 15),Z1553,(R Z3181 u64 64),Z6088⟩,⟨Z932,(R u109 Z2110 109),Z3572,Z6664⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7492,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1172 u24 24),(R u49 Z2524 49),Z4426⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z7846,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,Z1408,(R u56 (R u40 Z2846 40) 56),(R Z5527 u48 48)⟩,⟨Z571,Z1618,Z3263,Z6228⟩,⟨Z989,Z2207,Z3633,Z6800⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7521 u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1241,(R u49 Z2578 49),(R (R Z4741 u8 8) u36 36)⟩,⟨Z382,(R u124 Z1454 124),Z3018,(R Z5665 u36 36)⟩,⟨(R u78 Z716 78),(R u113 (R u65 Z1701 65) 113),Z3351,Z6432⟩,⟨Z1021,(R u124 (R u108 Z2288 108) 124),Z3794,Z6887⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7582,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1330,Z2626,(R Z4997 u48 48)⟩,⟨(R Z480 u14 14),(R u93 (R Z1499 u77 77) 93),(R u124 Z3091 124),(R (R (R Z5802 u38 38) u48 48) u102 102)⟩,⟨(R u113 (R u65 Z866 65) 113),Z1848,Z3489,Z6512⟩,⟨(R u29 Z1044 29),(R u109 (R Z2328 u77 77) 109),Z3881,(R Z7094 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7390,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1142,(R u113 Z2507 113),(R Z4276 u36 36)⟩,⟨⟨Z191,Z7718,Z191,Z191⟩,Z1370,(R u56 (R u39 Z2795 39) 56),(R Z5444 u36 36)⟩,⟨(R u79 Z545 79),(R u29 Z1564 29),Z3207,Z6120⟩,⟨Z941,Z2136,Z3585,Z6680⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7500 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1180,(R u49 Z2530 49),(R Z4494 u48 48)⟩,⟨(R u78 Z281 78),Z1414,(R u113 Z2928 113),(R (R Z5558 u38 38) u102 102)⟩,⟨Z579,(R (R Z1632 u24 24) u64 64),(R u124 Z3303 124),(R Z6312 u80 80)⟩,⟨Z997,(R u108 Z2224 108),Z3641,Z6812⟩⟩,⟨⟨⟨(R u1 Z102 1),Z7535,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1252 u120 120),(R u49 Z2590 49),(R (R (R (R Z4859 u8 8) u36 36) u38 38) u102 102)⟩,⟨(R (R Z401 u80 80) u104 104),(R u29 Z1468 29),Z3038,(R (R Z5679 u38 38) u102 102)⟩,⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z1736 u36 36),Z3357,(R Z6448 u64 64)⟩,⟨Z1027,(R u45 Z2301 45),Z3827,Z7054⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z7623,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1343,(R u124 Z2674 124),(R Z5014 u36 36)⟩,⟨(R u78 Z486 78),(R u29 Z1505 29),(R u124 Z3096 124),(R Z5868 u48 48)⟩,⟨Z894,(R u108 Z1858 108),Z3500,Z6548⟩,⟨(R u93 Z1076 93),(R u109 (R u78 Z2362 78) 109),Z3885,Z7206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7429 u24 24) u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1146,(R u113 Z2512 113),Z4318⟩,⟨⟨(R u1 Z200 1),Z7761,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1383,(R (R Z2834 u103 103) u120 120),(R Z5471 u36 36)⟩,⟨(R u79 Z556 79),(R u93 Z1581 93),(R Z3234 u64 64),Z6152⟩,⟨Z959,Z2156,Z3596,Z6692⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7507 u24 24),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1195,(R u113 Z2552 113),(R (R Z4570 u36 36) u48 48)⟩,⟨(R u78 Z290 78),Z1425,Z2953,(R Z5603 u48 48)⟩,⟨(R u108 Z595 108),(R Z1653 u80 80),Z3318,(R Z6353 u24 24)⟩,⟨Z1004,(R u124 (R u108 Z2274 108) 124),Z3719,Z6833⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7553,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1286 93),(R u113 Z2604 113),(R Z4961 u48 48)⟩,⟨Z406,(R u93 Z1484 93),(R u124 Z3082 124),(R (R Z5712 u36 36) u48 48)⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z1763 u102 102),Z3375,(R Z6472 u24 24)⟩,⟨Z1031,(R u109 Z2314 109),Z3861,Z7084⟩⟩,⟨⟨⟨Z172,(R Z7638 u24 24),Z172,Z172⟩,Z1350,(R u113 Z2714 113),(R (R Z5023 u38 38) u102 102)⟩,⟨(R u78 Z496 78),(R u93 (R u78 Z1529 78) 93),(R u45 (R u29 Z3115 29) 45),Z5996⟩,⟨Z907,(R (R Z1920 u102 102) u103 103),Z3528,Z6564⟩,⟨Z1101,(R u45 (R u39 Z2396 39) 45),(R (R (R Z4014 u8 8) u38 38) u102 102),Z7285⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7481 u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1165,(R u113 Z2519 113),Z4366⟩,⟨⟨(R u65 Z232 65),Z7835,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1400,(R (R Z2838 u103 103) u120 120),(R Z5489 u48 48)⟩,⟨Z566,(R u93 (R u79 Z1593 79) 93),Z3245,Z6200⟩,⟨Z984,Z2180,Z3617,Z6759⟩⟩,⟨⟨⟨Z88,Z7513,Z88,Z88⟩,Z1230,(R u113 Z2557 113),(R Z4654 u48 48)⟩,⟨(R u79 Z328 79),(R Z1439 u60 60),(R u124 Z2984 124),(R (R (R Z5620 u38 38) u48 48) u102 102)⟩,⟨(R u108 Z611 108),(R Z1658 u80 80),Z3326,(R Z6404 u24 24)⟩,⟨Z1017,(R u124 (R u108 Z2282 108) 124),Z3763,Z6874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7572 u24 24),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1316,(R u113 Z2614 113),(R Z4981 u36 36)⟩,⟨(R u65 Z446 65),(R u93 Z1489 93),(R u124 (R u108 Z3086 108) 124),(R (R (R (R Z5756 u36 36) u38 38) u48 48) u102 102)⟩,⟨(R (R (R (R Z799 u8 8) u14 14) u15 15) u48 48),(R Z1814 u103 103),Z3422,(R Z6484 u24 24)⟩,⟨Z1037,(R u109 Z2319 109),Z3874,Z7090⟩⟩,⟨⟨⟨Z183,(R (R Z7677 u24 24) u64 64),Z183,Z183⟩,Z1356,(R u56 Z2749 56),(R Z5347 u48 48)⟩,⟨(R u78 Z504 78),(R u93 Z1533 93),(R u109 (R u93 Z3150 93) 109),Z6020⟩,⟨Z924,(R u40 (R u39 Z1984 39) 40),Z3539,Z6596⟩,⟨(R Z1119 u24 24),(R u109 (R u79 Z2421 79) 109),Z4074,Z7310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7332 u24 24),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1134,(R u49 Z2496 49),Z4258⟩,⟨⟨Z188,(R (R Z7686 u24 24) u64 64),Z188,Z188⟩,Z1362,(R Z2785 u102 102),(R (R (R Z5385 u38 38) u48 48) u102 102)⟩,⟨(R u79 Z539 79),(R u29 Z1554 29),(R Z3182 u64 64),Z6104⟩,⟨Z933,(R u109 Z2116 109),Z3575,Z6668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7495,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1173 u24 24),(R u49 Z2525 49),(R Z4450 u48 48)⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u38 38),(R Z7848 u64 64),(R (R (R Z273 u8 8) u14 14) u38 38),(R (R (R Z273 u8 8) u14 14) u38 38)⟩,Z1410,(R u56 (R u40 Z2852 40) 56),(R (R (R Z5542 u36 36) u38 38) u102 102)⟩,⟨Z573,(R (R Z1628 u24 24) u64 64),(R u124 Z3291 124),(R Z6248 u24 24)⟩,⟨Z991,Z2209,Z3635,Z6801⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7522,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1244,(R u49 Z2579 49),(R (R (R Z4742 u8 8) u38 38) u102 102)⟩,⟨Z385,(R u124 Z1457 124),(R u124 Z3030 124),(R Z5666 u36 36)⟩,⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R u113 (R u65 Z1704 65) 113),Z3352,Z6436⟩,⟨Z1022,(R u108 Z2290 108),Z3799,Z6950⟩⟩,⟨⟨⟨Z141,Z7583,Z141,Z141⟩,Z1335,Z2628,(R Z5002 u36 36)⟩,⟨(R Z481 u14 14),(R u29 Z1501 29),(R u124 (R u108 Z3092 108) 124),(R (R (R Z5809 u38 38) u48 48) u102 102)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u108 Z1852 108),Z3495,Z6516⟩,⟨(R u29 Z1051 29),(R u45 Z2335 45),Z3882,Z7163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7391 u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1143,(R u113 Z2508 113),(R (R Z4278 u38 38) u102 102)⟩,⟨⟨Z192,Z7723,Z192,Z192⟩,Z1375,(R u56 Z2796 56),(R Z5454 u36 36)⟩,⟨(R u79 Z550 79),(R u29 Z1566 29),Z3208,(R Z6124 u24 24)⟩,⟨Z953,Z2146,Z3589,Z6681⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7501 u24 24),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1181,(R u49 Z2531 49),(R (R Z4518 u38 38) u102 102)⟩,⟨(R u78 Z284 78),Z1416,(R u113 Z2933 113),(R Z5580 u48 48)⟩,⟨Z582,Z1641,(R u124 Z3309 124),(R Z6316 u80 80)⟩,⟨Z998,(R u108 Z2225 108),Z3642,Z6813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z7536,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1253 u120 120),(R u49 Z2591 49),(R (R (R (R Z4871 u8 8) u38 38) u48 48) u102 102)⟩,⟨(R (R Z403 u80 80) u104 104),(R u29 Z1474 29),Z3051,(R (R (R Z5708 u36 36) u38 38) u102 102)⟩,⟨(R u79 Z767 79),(R Z1760 u102 102),Z3359,(R Z6452 u24 24)⟩,⟨Z1028,(R u45 Z2305 45),Z3830,(R Z7068 u80 80)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z7625,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1344,(R Z2677 u120 120),(R Z5015 u36 36)⟩,⟨Z488,(R u29 Z1507 29),(R u124 (R u108 Z3097 108) 124),Z5980⟩,⟨Z900,(R u108 Z1859 108),Z3503,Z6552⟩,⟨(R u93 Z1077 93),(R u109 (R u78 Z2365 78) 109),Z3886,(R Z7233 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7439 u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1147,(R u113 Z2514 113),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨(R u65 Z221 65),Z7787,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1388,(R Z2835 u120 120),(R Z5472 u36 36)⟩,⟨(R u79 Z557 79),(R u93 (R u79 Z1582 79) 93),(R Z3235 u64 64),Z6156⟩,⟨Z960,Z2171,Z3613,Z6696⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7508 u24 24),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1198,(R u113 Z2554 113),(R (R (R Z4602 u38 38) u48 48) u102 102)⟩,⟨(R Z296 u102 102),Z1427,Z2964,(R Z5610 u36 36)⟩,⟨Z599,(R Z1655 u80 80),Z3319,(R Z6356 u24 24)⟩,⟨Z1005,(R u124 (R u108 Z2276 108) 124),Z3722,Z6834⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7559,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1304,(R u113 Z2605 113),(R Z4969 u36 36)⟩,⟨(R u1 Z408 1),(R u93 Z1485 93),(R u124 Z3083 124),(R Z5716 u36 36)⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z1765,Z3413,(R Z6476 u24 24)⟩,⟨Z1032,(R u109 Z2315 109),Z3866,Z7085⟩⟩,⟨⟨⟨Z177,(R Z7641 u24 24),Z177,Z177⟩,Z1351,(R u113 Z2719 113),(R (R (R Z5024 u38 38) u48 48) u102 102)⟩,⟨(R u78 Z497 78),(R u93 Z1530 93),(R u45 (R u29 Z3121 29) 45),Z6008⟩,⟨Z921,(R u40 (R u39 Z1978 39) 40),Z3531,Z6580⟩,⟨Z1112,(R u109 Z2411 109),(R (R Z4030 u8 8) u48 48),(R Z7286 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7485 u64 64) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1169 u24 24),(R u113 Z2521 113),(R Z4402 u48 48)⟩,⟨⟨(R Z244 u77 77),(R Z7836 u64 64),(R Z244 u77 77),(R Z244 u77 77)⟩,Z1402,(R Z2839 u103 103),(R Z5501 u48 48)⟩,⟨Z567,(R u93 (R u79 Z1595 79) 93),Z3246,Z6212⟩,⟨Z985,Z2182,Z3619,(R Z6788 u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7516,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1233,(R u113 Z2558 113),(R Z4702 u48 48)⟩,⟨(R u79 Z331 79),(R u124 Z1446 124),(R u124 Z2985 124),(R Z5653 u36 36)⟩,⟨(R u45 (R u29 Z637 29) 45),(R u49 (R u1 Z1669 1) 49),Z3328,Z6412⟩,⟨Z1018,(R u124 (R u108 Z2284 108) 124),Z3765,Z6876⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7573 u24 24),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1321,(R u113 Z2615 113),(R Z4986 u48 48)⟩,⟨(R u65 Z447 65),(R u93 Z1490 93),(R u124 (R u108 Z3088 108) 124),(R (R (R Z5759 u36 36) u38 38) u102 102)⟩,⟨Z830,Z1815,Z3427,(R Z6488 u24 24)⟩,⟨Z1039,(R u109 Z2320 109),Z3875,Z7091⟩⟩,⟨⟨⟨Z184,(R Z7679 u24 24),Z184,Z184⟩,Z1357,(R (R Z2781 u102 102) u120 120),(R Z5353 u36 36)⟩,⟨Z509,(R u93 (R u78 Z1534 78) 93),(R u109 (R u93 Z3151 93) 109),Z6024⟩,⟨Z925,(R u40 (R u39 Z1987 39) 40),Z3540,(R Z6600 u64 64)⟩,⟨Z1122,(R u109 (R u79 Z2424 79) 109),Z4078,Z7311⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14000 ok14000)
