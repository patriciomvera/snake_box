import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 11068532865973856059404) (lf 138555109113872) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 129757137731724) (lf 9298167937122211463254) (lf 129757137731724) (lf 129757137731724)) (node (lf 132507192074449) (lf 1071953478404653078) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9740061023700435124228) (lf 1080950779504255006) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1089971177462849682) (lf 8264952085320225423400) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 103366625961301253300994070) (lf 107763951951940) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130775) (lf 936857585956028486) (lf 16712130775) (lf 16712130775))) (node (node (lf 3556941843) (lf 954868679756505152) (lf 3556941843) (lf 3556941843)) (node (lf 8389140541) (lf 7084360467899201519662) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 1071953477465128968) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 9076861041537218084932) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414894044227608610) (lf 1080956277062172688) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670170696942895236) (lf 9298167918430513791028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803241) (lf 891809492772634638) (lf 136905372803241) (lf 136905372803241)) (lf 3408183))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 9297933719155262193694) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513271053890756680) (lf 85221278679048) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1990771) (lf 8781587010278994346006) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 954870334929666092) (lf 9597722763) (lf 9597722763)) (node (lf 846776247694688404) (lf 7084333445201925619756) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1549291054346977364) (lf 17181139000) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 140754200477940) (lf 130853695766616) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 30238650327047) (lf 136352865214536) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362592303) (lf 7822284274044454305838) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 1153030365385375752) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 9076870049835984470086) (lf 3260681) (lf 3260681))) (node (node (lf 12282355881) (lf 963865983540641808) (lf 12282355881) (lf 12282355881)) (node (lf 44535120453701) (lf 8265105215404137693238) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930605) (lf 8781532962685419290638) (lf 68727060930605) (lf 68727060930605)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 109955995164688) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221903) (lf 8264961087021922041886) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309215443) (lf 936833944174329870) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 7305793448880598712356) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 25839664226311) (lf 954858784151855150) (lf 25839664226311) (lf 25839664226311)) (node (lf 12819292311) (lf 7084369473998944649260) (lf 12819292311) (lf 12819292311)) (node (lf 8389369941) (lf 140750776918086) (lf 8389369941) (lf 8389369941)) (node (lf 1153060608667254972) (lf 140750642249784) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14429905047) (lf 1080981571400237142) (lf 14429905047) (lf 14429905047)) (node (lf 1441187619047702584) (lf 8855401021365870575662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 1044931879969292300) (lf 7449944167) (lf 7449944167)) (node (lf 3277079) (lf 1153056760375722092) (lf 3277079) (lf 3277079))) (node (node (lf 57728185999369) (lf 954863182198259728) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333810761) (lf 8855392024062220468288) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676909) (lf 792723704303091732) (lf 15906676909) (lf 15906676909)) (lf 3244363))) (node (node (node (lf 4764917767) (lf 138551552344080) (lf 4764917767) (lf 4764917767)) (node (lf 132504104607913) (lf 8855401012569777553438) (lf 132504104607913) (lf 132504104607913)) (node (lf 134705007206597) (lf 85222217941014) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 107763951239224) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44531361898505) (lf 1008905279020490804) (lf 44531361898505) (lf 44531361898505)) (node (lf 11585104751533025017898) (lf 7896161321232462676012) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1585320401457348688) (lf 630578720528236552) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249018081) (lf 140753863868472) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302559) (lf 783713199668314128) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 9298023803242437673012) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 7674521152677973508110) (lf 1908841) (lf 1908841)) (lf 3195173)) (node (node (lf 3154468875) (lf 136352864206864) (lf 3154468875) (lf 3154468875)) (node (lf 936859236700815496) (lf 9298167929425630068808) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943791) (lf 9076689878363098628116) (lf 16040943791) (lf 16040943791)) (lf 3490139)))) (node (node (node (node (lf 155655) (lf 3162479) (lf 155655) (lf 155655)) (node (lf 130304007577771) (lf 7084306415907579953182) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730767) (lf 1117024664016519264) (lf 16040730767) (lf 16040730767)) (node (lf 132507057856689) (lf 82469278122006) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9740205152083120300038) (lf 1134993975838007326) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 29140480991253) (lf 8855301938875533361192) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 127555161251944) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775308983) (lf 1071965574777389126) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5704687637) (lf 1008911876090257472) (lf 5704687637) (lf 5704687637)) (node (lf 499757) (lf 8264952088618760306734) (lf 499757) (lf 499757)) (node (lf 1990887) (lf 74772696727560) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 8781587036667273412678) (lf 3293443) (lf 3293443))) (node (node (lf 99517413531813) (lf 819749693805658128) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504451858498) (lf 7379562420672666271798) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9150666052579048063144) (lf 1062946278613024782) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227961))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 7895990176750040891422) (lf 1433647) (lf 1433647)) (node (lf 1974481) (lf 738675560435449868) (lf 1974481) (lf 1974481)) (node (lf 16443662515) (lf 882802294994272292) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 1008913530458210348) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 8264925065921484406828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 1044942876092203076) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 1062977067220303976) (lf 1024123) (lf 1024123))) (node (node (lf 10256777031044682629126) (lf 963886874261880899) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228243487) (lf 1116998272381616174) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 1044909887320686600) (lf 6778560549) (lf 6778560549)) (node (lf 3162383) (lf 140751447720016) (lf 3162383) (lf 3162383))) (node (node (lf 15503646889) (lf 1135002771930857488) (lf 15503646889) (lf 15503646889)) (node (lf 48933703852103) (lf 1117015865104793654) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507057873069) (lf 8560181040999756775438) (lf 132507057873069) (lf 132507057873069)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 116561319460880) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 7896071241543333707806) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 140747891392526) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 8781541981979301953572) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9961376916589078724614) (lf 1008913530592428078) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737953558581) (lf 9297978762848117375020) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843421) (lf 127553751547992) (lf 1843421) (lf 1843421)) (node (lf 17248936127) (lf 1071965570347876408) (lf 17248936127) (lf 17248936127))) (node (node (lf 7896026205551422750854) (lf 1135024766928781398) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926223028280) (lf 1117015864567922734) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449927751) (lf 9076861010750892507148) (lf 7449927751) (lf 7449927751)) (lf 3391773)) (node (node (lf 11342749833) (lf 136351656099856) (lf 11342749833) (lf 11342749833)) (node (lf 99135754527527676485861384) (lf 8855401031261475225664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856897071) (lf 891809493175287828) (lf 62129856897071) (lf 62129856897071)) (lf 3391829))) (node (node (node (lf 1122439) (lf 878297595452440606) (lf 1122439) (lf 1122439)) (node (lf 1080969475564880040) (lf 1117015863494180894) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 990909030104334484) (lf 1062934734277804054) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298262528114529304756) (lf 127555160834104) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1225023080250851336) (lf 1135006070465912884) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1548443) (lf 9298113870836938735660) (lf 1548443) (lf 1548443)) (node (lf 17248821469) (lf 666607517547266056) (lf 17248821469) (lf 17248821469)) (node (lf 17248821441) (lf 8707755023276515573828) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671546511) (lf 900806791724777488) (lf 10671546511) (lf 10671546511)) (node (lf 11953940565910847266882) (lf 1117002670830846004) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 108807456308923179341512744) (lf 8781325797102559870990) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457321)) (node (node (lf 11611234443) (lf 1080980466318344208) (lf 11611234443) (lf 11611234443)) (node (lf 1486246156182241290) (lf 8265105231896812109908) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1958063) (lf 1153035863748902932) (lf 1958063) (lf 1958063)) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 6420241643651337650206) (lf 130304007577765) (lf 130304007577765)) (node (lf 130855843971214) (lf 698139315229851656) (lf 130855843971214) (lf 130855843971214)) (node (lf 141303419314353) (lf 7674728322658879438870) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11342520453) (lf 954870334661230632) (lf 11342520453) (lf 11342520453)) (node (lf 64325255864341) (lf 8265096200508301541416) (lf 64325255864341) (lf 64325255864341)) (node (lf 135254360342678) (lf 135251742646390) (lf 135254360342678) (lf 135254360342678)) (node (lf 16577781975) (lf 1044949474571255888) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925125) (lf 1135012667535679552) (lf 12147925125) (lf 12147925125)) (node (lf 12953559213) (lf 7084369475098456277038) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 882780299661443080) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 1062958370959065158) (lf 3482023) (lf 3482023))) (node (node (lf 125906229469349) (lf 963864884028997648) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504384708614) (lf 7896107283534492270646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052578913616040) (lf 140749300678670) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 9297942726354516951070) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101206729) (lf 1062934733606715404) (lf 15101206729) (lf 15101206729)) (node (lf 1108019665060905138) (lf 1044931881579905060) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 3020038157) (lf 1135001672419401772) (lf 3020038157) (lf 3020038157)) (node (lf 65424767508503) (lf 6715425585324827770924) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 140750642962500) (lf 1810643) (lf 1810643)) (node (lf 14020088513050138345532) (lf 1071986465498316908) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10671546515) (lf 1080980466318344259) (lf 10671546515) (lf 10671546515)) (node (lf 1581247) (lf 8855337970971087274030) (lf 1581247) (lf 1581247)) (node (lf 15638241445) (lf 140746615881736) (lf 15638241445) (lf 15638241445)) (node (lf 3457297) (lf 9076861048134287851600) (lf 3457297) (lf 3457297))) (node (node (lf 126456052433064) (lf 954862082686615568) (lf 126456052433064) (lf 126456052433064)) (node (lf 48933166964745) (lf 1135043457754038326) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091621) (lf 936826793724870670) (lf 139104396091621) (lf 139104396091621)) (lf 3162439))) (node (node (node (lf 13221798021) (lf 123151745310736) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 9298023791147809767454) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327403610133) (lf 96766956363796) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028021) (lf 8560226089090658467876) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745222795) (lf 1135002771931029550) (lf 11745222795) (lf 11745222795)) (node (lf 1405154423445291048) (lf 8265006130714777223212) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 2072797) (lf 1062977065811017832) (lf 2072797) (lf 2072797)) (node (lf 17181884606) (lf 1071971067906097208) (lf 17181884606) (lf 17181884606))) (node (node (lf 1220745) (lf 1135030264486920288) (lf 1220745) (lf 1220745)) (node (lf 12953559217) (lf 1135043457217167406) (lf 12953559217) (lf 12953559217)) (node (lf 15638257863) (lf 7231790287708884205582) (lf 15638257863) (lf 15638257863)) (lf 3522845)) (node (node (lf 15637749897) (lf 1008911876090232848) (lf 15637749897) (lf 15637749897)) (node (lf 128107132035271) (lf 1117015865775882304) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507192090799) (lf 1098975076034707476) (lf 132507192090799) (lf 132507192090799)) (lf 3408215))) (node (node (node (lf 1237127) (lf 864777994370547742) (lf 1237127) (lf 1237127)) (node (lf 3691405331) (lf 1135043456143425566) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269653250196) (lf 891802896575283236) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1684411689229664342) (lf 135251742343224) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 3422740499) (lf 954870335600754742) (lf 3422740499) (lf 3422740499)) (node (lf 1466539) (lf 9298122878036193493036) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 738665111585325064) (lf 942181) (lf 942181)) (node (lf 141304224686273) (lf 936856480538820676) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1843393) (lf 1080950779503951888) (lf 1843393) (lf 1843393)) (node (lf 11953940565910645915652) (lf 8855392017465150701620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404841) (lf 7305649321597894688782) (lf 132506789404841) (lf 132506789404841)) (lf 3457325)) (node (node (lf 15771984011) (lf 1080981565829988368) (lf 15771984011) (lf 15771984011)) (node (lf 15906611409) (lf 8855446078252865290324) (lf 15906611409) (lf 15906611409)) (node (lf 62129856913489) (lf 7674584207470803320854) (lf 62129856913489) (lf 62129856913489)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 7822194193255813709854) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192777) (lf 85221278416904) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818464107210014896) (lf 8781541974282720559126) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 900812293645844612) (lf 1135014319756378152) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322573477) (lf 1117015864165269544) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106603593) (lf 10402594872) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956300021) (lf 1107999869354557520) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 954862087049461892) (lf 963880284506996808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 8855256906177794457646) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 7674737322161552801800) (lf 7852597349) (lf 7852597349)) (node (lf 3490055) (lf 8781695123058330501190) (lf 3490055) (lf 3490055))) (node (node (lf 1026919682631073957) (lf 810743593928343568) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15503909063) (lf 7896161326730020814902) (lf 15503909063) (lf 15503909063)) (node (lf 130857723322538) (lf 140747018272782) (lf 130857723322538) (lf 130857723322538)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 107214463729680) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221931) (lf 8855247890182446678046) (lf 131403519221931) (lf 131403519221931)) (node (lf 5839151123) (lf 96767426281486) (lf 5839151123) (lf 5839151123)) (node (lf 68727329300565) (lf 1107982276363206692) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11610988677) (lf 819750794189783086) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578646) (lf 8264952087519248678956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810525) (lf 1044943975603830854) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 1108019660563857524) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282224791) (lf 1135023662652096579) (lf 12282224791) (lf 12282224791)) (node (lf 12819226783) (lf 8855392014166615818286) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 792723703766220812) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 140753863868504) (lf 3195157) (lf 3195157))) (node (node (lf 1384489) (lf 136351521865744) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 1117002671636152384) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091565) (lf 1153049057485979662) (lf 139104396091565) (lf 139104396091565)) (lf 3293511))) (node (node (node (lf 1543577607) (lf 16643547152) (lf 1543577607) (lf 1543577607)) (node (lf 132504104607919) (lf 7896161313535881281566) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974726248130400632852) (lf 1062934734143586324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 9076734923155465437220) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745353871) (lf 900827139937992756) (lf 11745353871) (lf 11745353871)) (node (lf 1007677) (lf 8265042159511796252716) (lf 1007677) (lf 1007677)) (node (lf 1843297) (lf 1108015261108060268) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 140753058463800) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269899) (lf 1135039060579942512) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 7896071253637961613364) (lf 565315) (lf 565315)) (node (lf 1958119) (lf 792716007318929422) (lf 1958119) (lf 1958119)) (lf 3473695)) (node (node (lf 128104984289417) (lf 954873077803057168) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455598217) (lf 1135043458425126976) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974511) (lf 7674737328758622568468) (lf 1974511) (lf 1974511)) (lf 3293529))) (node (node (node (lf 22541129293831) (lf 954870333990141982) (lf 22541129293831) (lf 22541129293831)) (node (lf 16308936883) (lf 1116988376374165544) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 1062939682415673380) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130803) (lf 107763951403076) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 1135007169977540662) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 1117024660526858284) (lf 1548349) (lf 1548349)) (node (lf 843811) (lf 936845488643768328) (lf 843811) (lf 843811)) (node (lf 9482761497348356702400) (lf 1044942872669519940) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 417827) (lf 819747494782369808) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 8855401024664405458996) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899593) (lf 9076536752677232869390) (lf 136904835899593) (lf 136904835899593)) (lf 3457327)) (node (node (lf 59926403915789) (lf 136354475016208) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906414733) (lf 9298239993616737894484) (lf 15906414733) (lf 15906414733)) (node (lf 1657386792662138960) (lf 936845489583292438) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3178857))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 11068532865973856010252) (lf 6346436652957855711262) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 129757137633420) (lf 1117024663345430614) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507192074417) (lf 1107982275423682582) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9740205138888510980100) (lf 1080971123556745246) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1482805) (lf 8264961092519480180776) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 108863463579718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 108863463030854) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704425491) (lf 954870336271843392) (lf 5704425491) (lf 5704425491)) (node (lf 4094074925) (lf 7379508373079091216430) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 1098975075229401096) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 1153055658179723332) (lf 3227907) (lf 3227907))) (node (node (lf 88255274378863047984037892) (lf 136350716461072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1117024661063729204) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 936845489046421518) (lf 132506789159081) (lf 132506789159081)) (lf 3424567))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 6641611579735509680158) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1513262256791027728) (lf 1044920334828765192) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7986913395) (lf 9002947939163911618582) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476770955) (lf 963864884029186092) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675319574692) (lf 7379481350381815316524) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549287205854937160) (lf 891820488761327684) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 136905708437736) (lf 134152230699096) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 47832447049751) (lf 1135017065582231619) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592287) (lf 7896071250339426730030) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 936823495189987336) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 1153055658313941062) (lf 3293449) (lf 3293449))) (node (node (lf 11745435783) (lf 1008901980485435408) (lf 11745435783) (lf 11745435783)) (node (lf 48933166964805) (lf 8855401025763917086774) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429734148749317144620) (lf 1153029266276384782) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 109964249595920) (lf 11074084997) (lf 11074084997)) (node (lf 11745452175) (lf 1116992773749653534) (lf 11745452175) (lf 11745452175)) (node (lf 14430134419) (lf 1044920335231418382) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320661) (lf 7674728330355460833316) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 25840603766799) (lf 963865983540813870) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577454263) (lf 7379517379178834346028) (lf 16577454263) (lf 16577454263)) (node (lf 761941) (lf 114359611883600) (lf 761941) (lf 761941)) (node (lf 1139544861982818492) (lf 936857579513495608) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 100615985488019) (lf 136353803845699) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047702584) (lf 1117010367009701934) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986815079) (lf 1071953477733564428) (lf 7986815079) (lf 7986815079)) (lf 3293463)) (node (node (lf 1333122668064743460) (lf 963870381587218448) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 48933703852041) (lf 1117009268706017344) (lf 48933703852041) (lf 48933703852041)) (node (lf 16980484269) (lf 7674584206371291693076) (lf 16980484269) (lf 16980484269)) (lf 3293515))) (node (node (node (lf 9666409158693288476679) (lf 878294296917508126) (lf 9666409158693288476679) (lf 9666409158693288476679)) (node (lf 864788446912544936) (lf 1117010365935960094) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510330671253) (lf 882790749182656534) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513076) (lf 108863462883384) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 44531361882121) (lf 1008913530995081268) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564861) (lf 8265096202707324796972) (lf 1564861) (lf 1564861)) (node (lf 1585320401457315920) (lf 9076428662987640897544) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249018049) (lf 7674737355146901635140) (lf 17249018049) (lf 17249018049))) (node (node (lf 1288063580368977934) (lf 810734797835190288) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1630403) (lf 7822320306140008218676) (lf 1630403) (lf 1630403)) (node (lf 62129454243881) (lf 675618015336906766) (lf 62129454243881) (lf 62129454243881)) (lf 3260709)) (node (node (lf 7181033515) (lf 1135017065582231568) (lf 7181033515) (lf 7181033515)) (node (lf 1044945627757707400) (lf 1117024662405906504) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 8560226080294565445652) (lf 16040943791) (lf 16040943791)) (lf 3539291)))) (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 95119232770189) (lf 8264898036627138740254) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040648847) (lf 9298240000213807661152) (lf 16040648847) (lf 16040648847)) (node (lf 141303419347121) (lf 1107967979624529942) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9740205152083120300036) (lf 1135014319085289502) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64324987412501) (lf 1116998271978962984) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 129754184507500) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 1107994371796418630) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981059645083369476) (lf 1008913531800387648) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107757) (lf 8855247898978539700270) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 140746615619592) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 9076734941847163109446) (lf 3318163) (lf 3318163))) (node (node (lf 95119098552453) (lf 864785690750451728) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027664485213765386246) (lf 7822284278442500816950) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8855486620552901755048) (lf 1071953477867782158) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277113))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 1360121175480811534) (lf 8264925058224903012382) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 15101206729) (lf 96767426265100) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 891809494249029668) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140957195) (lf 136350985117740) (lf 1140957195) (lf 1140957195)) (node (lf 1098981675319459988) (lf 8855220876281263800364) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1007709) (lf 1062957274601717828) (lf 1007709) (lf 1007709)) (node (lf 2072701) (lf 1071984266475061352) (lf 2072701) (lf 2072701))) (node (node (lf 10256777044238822162438) (lf 963886881576763476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953575607) (lf 9298023799943902789678) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 1062924286098604040) (lf 15906709733) (lf 15906709733)) (node (lf 3244303) (lf 8707908152260916215888) (lf 3244303) (lf 3244303))) (node (node (lf 12282355847) (lf 819754091852234768) (lf 12282355847) (lf 12282355847)) (node (lf 57729796874311) (lf 9298167919530025418806) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980484331) (lf 8707754993589701623822) (lf 16980484331) (lf 16980484331)) (lf 3260741))) (node (node (node (lf 13221601413) (lf 117653515821072) (lf 13221601413) (lf 13221601413)) (node (lf 16040452239) (lf 8265006123018195828766) (lf 16040452239) (lf 16040452239)) (node (lf 64327672078421) (lf 698140415546802196) (lf 64327672078421) (lf 64327672078421)) (node (lf 134706483601589) (lf 9076689887159191650340) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9961448974183116652550) (lf 136351119163427) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772813353) (lf 7379562415175108132908) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 129752774836312) (lf 16980386013) (lf 16980386013)) (node (lf 16577847487) (lf 1107994367903711288) (lf 16577847487) (lf 16577847487))) (node (node (lf 1237141) (lf 136354475016259) (lf 1237141) (lf 1237141)) (node (lf 175926223011896) (lf 9298167915131978907694) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986798663) (lf 5534689832924518449166) (lf 7986798663) (lf 7986798663)) (lf 3440925)) (node (node (lf 15637749925) (lf 1135007169977434128) (lf 15637749925) (lf 15637749925)) (node (lf 114912455614661) (lf 1117010368217661504) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503521126143666995246) (lf 936845489449074708) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 810734798842003486) (lf 13355786375) (lf 13355786375)) (node (lf 1080969475564863656) (lf 9298167906335885885470) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1098999269653364884) (lf 96768030367780) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040562678857908) (lf 129754184122424) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1225023080250834952) (lf 1135014320561684532) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 17248821457) (lf 675614716802023432) (lf 17248821457) (lf 17248821457)) (node (lf 141304224751857) (lf 8781541999571487998020) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 855771350710796430) (lf 954849988058529808) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953868501719538221060) (lf 9298059832039456702516) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282128667113555558440) (lf 9002686725987477143566) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3162411)) (node (node (lf 15772000427) (lf 136353669611536) (lf 15772000427) (lf 15772000427)) (node (lf 14832771269) (lf 8855401042256591503444) (lf 14832771269) (lf 14832771269)) (node (lf 1974385) (lf 9076861015148939018260) (lf 1974385) (lf 1974385)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3195253) (lf 1106053) (lf 1106053)) (node (lf 103915728511117) (lf 6641602572536254922782) (lf 103915728511117) (lf 103915728511117)) (node (lf 15973613710) (lf 698140414741495816) (lf 15973613710) (lf 15973613710)) (node (lf 132506789224625) (lf 7674737329858134196246) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13490004101) (lf 963862685005709347) (lf 13490004101) (lf 13490004101)) (node (lf 64324987297813) (lf 1117009267095404584) (lf 64324987297813) (lf 64324987297813)) (node (lf 135254360244374) (lf 17181311131) (lf 135254360244374) (lf 135254360244374)) (node (lf 16577781943) (lf 1062963873080770640) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 1135014321366990912) (lf 14295408773) (lf 14295408773)) (node (lf 16980123837) (lf 7822239238048180518958) (lf 16980123837) (lf 16980123837)) (node (lf 1089999768121016514) (lf 8560172030501967134728) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3514795) (lf 1071965570348023878) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 1008900880973791248) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052551) (lf 8265042165009354391606) (lf 14430052551) (lf 14430052551)) (node (lf 7449976939) (lf 882783596854050830) (lf 7449976939) (lf 7449976939)) (lf 3473723))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 1360147564766552078) (lf 6715425577628246376478) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 16174948553) (lf 1071941932861472780) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 1062946280089419812) (lf 2007157) (lf 2007157))) (node (node (lf 3020005381) (lf 1135014320024813612) (lf 3020005381) (lf 3020005381)) (node (lf 11437260579666835947542) (lf 7084360466799689891884) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1810587) (lf 140750642700356) (lf 1810587) (lf 1810587)) (node (lf 114852565098911132447113276) (lf 1099008063262589036) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282159251) (lf 1080980471888609364) (lf 12282159251) (lf 12282159251)) (node (lf 12819292335) (lf 1117002670428192814) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 1153049057083326472) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 9076870055333542608976) (lf 3490065) (lf 3490065))) (node (node (lf 126455515512966) (lf 963869282075574288) (lf 126455515512966) (lf 126455515512966)) (node (lf 57729259986953) (lf 7822320312737077985344) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177957) (lf 8560226076996030562318) (lf 16175177957) (lf 16175177957)) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 123158389325840) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132503030849709) (lf 8265042151815214858270) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327135043605) (lf 85222083723284) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 8707800041680603316260) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 96217938911367) (lf 1135014320159031342) (lf 96217938911367) (lf 96217938911367)) (node (lf 1405158271937331240) (lf 1116998272247398444) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 6510338135) (lf 1071984265065775208) (lf 6510338135) (lf 6510338135)) (node (lf 17181819070) (lf 140751447654456) (lf 17181819070) (lf 17181819070))) (node (node (lf 10067542152) (lf 136355548889155) (lf 10067542152) (lf 10067542152)) (node (lf 17248559293) (lf 8264961099116549947444) (lf 17248559293) (lf 17248559293)) (node (lf 1908967) (lf 7305577264003856629774) (lf 1908967) (lf 1908967)) (lf 3359007)) (node (node (lf 97318121808009) (lf 1080969471201902608) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 9298167925027583557696) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175194343) (lf 936830091722686484) (lf 16175194343) (lf 16175194343)) (lf 3178841))) (node (node (node (lf 13355901063) (lf 900806791725080606) (lf 13355901063) (lf 13355901063)) (node (lf 7717969971) (lf 8264916056523206393896) (lf 7717969971) (lf 7717969971)) (node (lf 1761367) (lf 936838892849070116) (lf 1761367) (lf 1761367)) (node (lf 1684411689229664310) (lf 17181311032) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 10134659219) (lf 963870381587324982) (lf 10134659219) (lf 10134659219)) (node (lf 1466523) (lf 8855446056262632734764) (lf 1466523) (lf 1466523)) (node (lf 827459) (lf 96766150508552) (lf 827459) (lf 827459)) (node (lf 141303956250849) (lf 8560226106682844512324) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15033958558) (lf 136350045290512) (lf 15033958558) (lf 15033958558)) (node (lf 14295834821) (lf 1117009267900710964) (lf 14295834821) (lf 14295834821)) (node (lf 136905372803301) (lf 7674584203072756809742) (lf 136905372803301) (lf 136905372803301)) (lf 3506477)) (node (node (lf 1053937981860438154) (lf 136353803845648) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15906513037) (lf 1117015867118059604) (lf 15906513037) (lf 15906513037)) (node (lf 62129722695761) (lf 96767090032662) (lf 62129722695761) (lf 62129722695761)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3309943) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 7895981169550786134046) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 882790748243132424) (lf 53331750363153) (lf 53331750363153)) (node (lf 8892402629997261095088) (lf 1153030366324899862) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1138699) (lf 878300894926897196) (lf 1138699) (lf 1138699)) (node (lf 134702322573461) (lf 9298167911833444024360) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348809) (lf 127553751547960) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775554793) (lf 140751448440912) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 1135012671898681516) (lf 1116992774823395374) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7047258181) (lf 891787498916200456) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 9076843028238220197958) (lf 3178761) (lf 3178761))) (node (node (lf 1026915284316102788) (lf 819750793317302288) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14430036103) (lf 8265096208204882935862) (lf 14430036103) (lf 14430036103)) (node (lf 1941613) (lf 7305793436785970806798) (lf 1941613) (lf 1941613)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 100059182293008) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 1116991674238009374) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 85221681070094) (lf 14430150867) (lf 14430150867)) (node (lf 68727329300533) (lf 140749300858916) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 94567463469188) (lf 878301994572759086) (lf 94567463469188) (lf 94567463469188)) (node (lf 12282388631) (lf 8855247897879028072492) (lf 12282388631) (lf 12282388631)) (node (lf 6510321749) (lf 1062958374113345606) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609204256988) (lf 140753864360052) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14429708439) (lf 1135023667417153620) (lf 14429708439) (lf 14429708439)) (node (lf 1564847) (lf 1117009267498057774) (lf 1564847) (lf 1564847)) (node (lf 16443547813) (lf 7674584201973245181964) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 9076861061328427384936) (lf 3277077) (lf 3277077))) (node (node (lf 31338833158153) (lf 1135006070465789968) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 9298059838636526469184) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177901) (lf 9076861011850404134926) (lf 16175177901) (lf 16175177901)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 16644595728) (lf 4764803079) (lf 4764803079)) (node (lf 106114751766697) (lf 8855392005370522796062) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726246480931749908) (lf 1071941933398343700) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461493) (lf 1153035864822644772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 783713206178758790) (lf 954870335466537012) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516139) (lf 8855337969871575646252) (lf 516139) (lf 516139)) (node (lf 12986944728738600517712) (lf 1108016360619688046) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249050849) (lf 1108015258624950328) (lf 17249050849) (lf 17249050849))) (node (node (lf 156134677839884) (lf 138555109113923) (lf 156134677839884) (lf 156134677839884)) (node (lf 581699) (lf 8265006135112823734324) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 675618013189423118) (lf 16577781959) (lf 16577781959)) (lf 3490079)) (node (node (lf 1044931881915941000) (lf 963880277192015888) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128106595131529) (lf 8265096218100487585864) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194287) (lf 8560181044298291658772) (lf 16175194287) (lf 16175194287)) (lf 3342681))) (node (node (node (lf 40133315338247) (lf 963857187447791646) (lf 40133315338247) (lf 40133315338247)) (node (lf 12282388627) (lf 7084360464600666636328) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 1071946881670430756) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775538391) (lf 1044942877501489220) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161436819) (lf 1135014320695902262) (lf 14161436819) (lf 14161436819)) (node (lf 4362575925) (lf 9298239971626505338924) (lf 4362575925) (lf 4362575925)) (node (lf 942147) (lf 96766150770696) (lf 942147) (lf 942147)) (node (lf 3162371) (lf 1062957271447437380) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 900812289282998288) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 9298122882434240004148) (lf 15369674949) (lf 15369674949)) (node (lf 136904835899561) (lf 1153011674090078222) (lf 136904835899561) (lf 136904835899561)) (lf 3506479)) (node (node (lf 11068316684945203691532) (lf 1135030259721961488) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 129757137731780) (lf 1135043459767304276) (lf 129757137731780) (lf 129757137731780)) (node (lf 132507192107241) (lf 96767090294806) (lf 132507192107241) (lf 132507192107241)) (lf 3211625))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 6420223629252828135454) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730823) (lf 9298239994716249522262) (lf 16040730823) (lf 16040730823)) (node (lf 141303419347177) (lf 891795194289520662) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79791760605864921497911300) (lf 136350045593630) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638579237) (lf 1116992774420742184) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 114361021718608) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775440087) (lf 1044943977013116998) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3556941829) (lf 963875879145463872) (lf 3556941829) (lf 3556941829)) (node (lf 499765) (lf 7822230230848925761582) (lf 499765) (lf 499765)) (node (lf 1876163) (lf 140749300629512) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 936857580050448454) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414891845003001860) (lf 783720896249823248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687899719) (lf 9298239976024551850036) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835670185) (lf 96766553423886) (lf 136904835670185) (lf 136904835670185)) (lf 3473719))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 7084333437505344225310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712329) (lf 1062934733338279944) (lf 1712329) (lf 1712329)) (node (lf 16577896691) (lf 9076861016248450646038) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 1008900880973791267) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319574676) (lf 7822203208151649861676) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1549291054346977352) (lf 936856485035114564) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140754200477928) (lf 135251742343256) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 47832446984199) (lf 1135017070347386952) (lf 47832446984199) (lf 47832446984199)) (node (lf 4228309039) (lf 8265006131814288850990) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 8560226073697495678984) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 1044949469739286608) (lf 3326217) (lf 3326217))) (node (node (lf 15503581353) (lf 1080959575597105168) (lf 15503581353) (lf 15503581353)) (node (lf 57729259987013) (lf 9298122883533751631926) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091627) (lf 7674737325460087685134) (lf 139104396091627) (lf 139104396091627)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 116553869975568) (lf 13221568645) (lf 13221568645)) (node (lf 16040452267) (lf 7379562407478526738462) (lf 16040452267) (lf 16040452267)) (node (lf 16309182611) (lf 1062934733740933134) (lf 16309182611) (lf 16309182611)) (node (lf 136905641320629) (lf 7674737337554715590692) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 25840603750411) (lf 963877534318641198) (lf 25840603750411) (lf 25840603750411)) (node (lf 16577388695) (lf 8264961094718503436332) (lf 16577388695) (lf 16577388695)) (node (lf 1024093) (lf 1044949473161969744) (lf 1024093) (lf 1024093)) (node (lf 17249001711) (lf 108857557303352) (lf 17249001711) (lf 17249001711))) (node (node (lf 100615985488007) (lf 136353804738646) (lf 100615985488007) (lf 100615985488007)) (node (lf 1441187619047702584) (lf 9298122879135705120814) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274567) (lf 140749300662284) (lf 7047274567) (lf 7047274567)) (lf 3326231)) (node (node (lf 10920940896786378424328) (lf 1008906378532012048) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874249) (lf 9298113881832055013440) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298240007368016167084) (lf 96766955814932) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3244369))) (node (node (node (lf 9597689991) (lf 878296495940796446) (lf 9597689991) (lf 9597689991)) (node (lf 1080961229026328744) (lf 9298122870339612098590) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 134704470204565) (lf 85222218203158) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618382004) (lf 114361021104184) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1224988445433233416) (lf 1080971125033140276) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1548467) (lf 8855392013067104190508) (lf 1548467) (lf 1548467)) (node (lf 1585320401323098192) (lf 792711608869699592) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17248952545) (lf 891820484265033796) (lf 17248952545) (lf 17248952545))) (node (node (lf 1288081174635470870) (lf 819741997224149008) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1728707) (lf 8265042163909842763828) (lf 1728707) (lf 1728707)) (node (lf 62129453998121) (lf 8559964868217642598414) (lf 62129453998121) (lf 62129453998121)) (lf 3309861)) (node (node (lf 90068884478223274941366282) (lf 963886874261880848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747592) (lf 9298239987019668127816) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1958119) (lf 8707800032884510294036) (lf 1958119) (lf 1958119)) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 3408241) (lf 548871) (lf 548871)) (node (lf 103915728511141) (lf 8855193846986918133790) (lf 103915728511141) (lf 103915728511141)) (node (lf 15973613766) (lf 1135043460572610656) (lf 15973613766) (lf 15973613766)) (node (lf 132507057660081) (lf 140747555143702) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11342520455) (lf 900827139132686376) (lf 11342520455) (lf 11342520455)) (node (lf 31339638464533) (lf 7822320299542938452008) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254360342726) (lf 130853696135278) (lf 135254360342726) (lf 135254360342726)) (node (lf 16577880247) (lf 140750777352262) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147925139) (lf 136352327295040) (lf 12147925139) (lf 12147925139)) (node (lf 1024061) (lf 1116991675311751214) (lf 1024061) (lf 1024061)) (node (lf 1990891) (lf 7305793433487435923464) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 1153035867104346182) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 900814488306286608) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736542807803314182) (lf 8265006136212335362102) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9150634525732254580904) (lf 1098975075632054286) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309881))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 1360147564766552106) (lf 8855220868584682405918) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 16174948553) (lf 85221546852364) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 936845490522816548) (lf 16577880243) (lf 16577880243))) (node (node (lf 3020005387) (lf 136352529481772) (lf 3020005387) (lf 3020005387)) (node (lf 1499191) (lf 1116988376642601004) (lf 1499191) (lf 1499191)) (node (lf 1007711) (lf 1071964473856475204) (lf 1007711) (lf 1007711)) (node (lf 14020088513050675347516) (lf 1099005864239333480) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10256777044239291965446) (lf 1008922871206674499) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953575599) (lf 7896107279136445759534) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 1098953083654438920) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 8781695128555888640080) (lf 3375377) (lf 3375377))) (node (node (lf 15503646895) (lf 864790088797028368) (lf 15503646895) (lf 15503646895)) (node (lf 44535120453641) (lf 1117024661197946934) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639725) (lf 8781541969884674048014) (lf 139104127639725) (lf 139104127639725)) (lf 3293509))) (node (node (node (lf 11074183301) (lf 117653516083216) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651726) (lf 8855301933377975222302) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610181) (lf 738675560972320788) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028069) (lf 1153030367264423972) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 96217938911371) (lf 136351119335470) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737953558569) (lf 7822284272944942678060) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810645) (lf 130852286480472) (lf 1810645) (lf 1810645)) (node (lf 17181884654) (lf 140750776483896) (lf 17181884654) (lf 17181884654))) (node (node (lf 10134659209) (lf 136354475827296) (lf 10134659209) (lf 10134659209)) (node (lf 12953575601) (lf 1117024660661076014) (lf 12953575601) (lf 12953575601)) (node (lf 16040927463) (lf 6051198666989325418510) (lf 16040927463) (lf 16040927463)) (lf 3473693)) (node (node (lf 11879653513) (lf 954868679756480528) (lf 11879653513) (lf 11879653513)) (node (lf 128106595147973) (lf 9298122889031309770816) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194347) (lf 96766956077076) (lf 16175194347) (lf 16175194347)) (lf 3539285))) (node (node (node (lf 1171591) (lf 878300893987373086) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 1117024659587334174) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 90170355810340) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 130853695766584) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 900827140072210486) (lf 1204243) (lf 1204243)) (node (lf 1564843) (lf 8855401020266358947884) (lf 1564843) (lf 1564843)) (node (lf 140752589652176) (lf 792723703497785352) (lf 140752589652176) (lf 140752589652176)) (node (lf 141304224751841) (lf 9076689904751377694788) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1581215) (lf 963857187447488528) (lf 1581215) (lf 1581215)) (node (lf 11953940559313576148996) (lf 7896161325630509187124) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960348811304) (lf 792723703900438542) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375405)) (node (node (lf 11745452171) (lf 1135023662652096528) (lf 11745452171) (lf 11745452171)) (node (lf 15906513093) (lf 1117010369559838804) (lf 15906513093) (lf 15906513093)) (node (lf 62129856946281) (lf 792723704437309462) (lf 62129856946281) (lf 62129856946281)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 1138821) (lf 1138821)) (node (lf 130304812916909) (lf 7084324430306089467934) (lf 130304812916909) (lf 130304812916909)) (node (lf 15973531790) (lf 738675560167014408) (lf 15973531790) (lf 15973531790)) (node (lf 141303419117745) (lf 8560181045397803286550) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 110512261111941) (lf 963877533915988008) (lf 110512261111941) (lf 110512261111941)) (node (lf 93091568025198314593337364) (lf 8265105207707556298792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 107762541953080) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577650871) (lf 1071971072335528016) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295670933) (lf 954873077803057219) (lf 14295670933) (lf 14295670933)) (node (lf 12685058221) (lf 7896026214343152943150) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 8707745983091911983112) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 1107994367903858758) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 136350984929296) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 1117002670965063734) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 891790796243009550) (lf 16040960235) (lf 16040960235)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 107212987154448) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 7084360459103108497438) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353737) (lf 140747891376140) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727329415253) (lf 1071953479344177188) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9887652990688889487364) (lf 810743594935025710) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544570728498) (lf 7379508371979579588652) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1728667) (lf 936857584546742342) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 1108015262517346412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642899) (lf 136353669611587) (lf 14429642899) (lf 14429642899)) (node (lf 12819292319) (lf 7896161322331974303790) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 9076861008551869251592) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 140753058463832) (lf 3522833) (lf 3522833))) (node (node (lf 126456052383878) (lf 1008905279020367888) (lf 126456052383878) (lf 126456052383878)) (node (lf 48933703852101) (lf 7896107289032050409536) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057823917) (lf 8781587005880947834894) (lf 132507057823917) (lf 132507057823917)) (lf 3227975))) (node (node (node (lf 1105927) (lf 131954482479120) (lf 1105927) (lf 1105927)) (node (lf 106114751783081) (lf 8855337962174994251806) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762974726248130400632900) (lf 891797948303196180) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641205941) (lf 8781587017975575740452) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671480967) (lf 864790088797028387) (lf 10671480967) (lf 10671480967)) (node (lf 516157) (lf 9298023798844391161900) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 1071986464089030764) (lf 6510338079) (lf 6510338079)) (node (lf 16510730430) (lf 135247849783352) (lf 16510730430) (lf 16510730430))) (node (node (lf 1302683) (lf 136355549569136) (lf 1302683) (lf 1302683)) (node (lf 17248559281) (lf 7379562419573154644020) (lf 17248559281) (lf 17248559281)) (node (lf 16577847527) (lf 7674512145478718750734) (lf 16577847527) (lf 16577847527)) (lf 3408159)) (node (node (lf 128104984289445) (lf 136352327270416) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 1117024661869035584) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194343) (lf 140747420925972) (lf 16175194343) (lf 16175194343)) (lf 3211609))) (node (node (node (lf 1630343) (lf 900827138461597726) (lf 1630343) (lf 1630343)) (node (lf 12282405043) (lf 7822203205952626606120) (lf 12282405043) (lf 12282405043)) (node (lf 48934106587159) (lf 90170356072484) (lf 48934106587159) (lf 48934106587159)) (node (lf 1684411689229533238) (lf 891820490170613828) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 14161191059) (lf 963877534855512118) (lf 14161191059) (lf 14161191059)) (node (lf 1400987) (lf 1117015864433705004) (lf 1400987) (lf 1400987)) (node (lf 942183) (lf 882802293115224072) (lf 942183) (lf 942183)) (node (lf 141303956250817) (lf 9076734940747651481668) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 303139) (lf 1134993975837704208) (lf 303139) (lf 303139)) (node (lf 15369576645) (lf 9298113875234985246772) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388489) (lf 738668410120208398) (lf 132506789388489) (lf 132506789388489)) (lf 3359023)) (node (node (lf 1417261) (lf 1135024762163740688) (lf 1417261) (lf 1417261)) (node (lf 15906611397) (lf 9298167936022699835476) (lf 15906611397) (lf 15906611397)) (node (lf 1657386792662171752) (lf 882802294054748182) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195235)))) (node (node (node (node (lf 1204359) (lf 3342711) (lf 1204359) (lf 1204359)) (node (lf 6936768500368374268044) (lf 8264916051025648255006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843385361) (lf 891797947497889800) (lf 62127843385361) (lf 62127843385361)) (node (lf 9445818464107209818288) (lf 8560226081394077073430) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1006739467) (lf 900827139401121836) (lf 1006739467) (lf 1006739467)) (node (lf 103915996881045) (lf 6641611587432091074604) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287332425) (lf 129752774836280) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956300009) (lf 127555160834136) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 30238650327059) (lf 1080973874818842696) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564735) (lf 9297978763947629002798) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 8560181037701221892104) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 1153049061244076102) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682362613892) (lf 864786790262095888) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466154191170060422) (lf 8855392018564662329398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930667) (lf 7674728318260832927758) (lf 68727060930667) (lf 68727060930667)) (lf 3408193))) (node (node (node (lf 4630814725) (lf 107214597963792) (lf 4630814725) (lf 4630814725)) (node (lf 11879702671) (lf 9297969747952281223198) (lf 11879702671) (lf 11879702671)) (node (lf 16309199059) (lf 882790748645785614) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 936838887815708708) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171471) (lf 900827139535339566) (lf 1171471) (lf 1171471)) (node (lf 16577388723) (lf 1116991675177533484) (lf 16577388723) (lf 16577388723)) (node (lf 8389402717) (lf 1071965573368102982) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609204256956) (lf 891820483057057848) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12282159239) (lf 1008923977362178134) (lf 12282159239) (lf 12282159239)) (node (lf 1564831) (lf 9298113871936450363438) (lf 1564831) (lf 1564831)) (node (lf 15369543845) (lf 96766418944012) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 9076870070726705397868) (lf 3293461) (lf 3293461))) (node (node (lf 57728185999397) (lf 864791188308672528) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 7896161332227578953792) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980484325) (lf 792716007721582612) (lf 16980484325) (lf 16980484325)) (lf 3457353))) (node (node (node (lf 1543626759) (lf 138546786885648) (lf 1543626759) (lf 1543626759)) (node (lf 132503030833321) (lf 1117009266424315934) (lf 132503030833321) (lf 132503030833321)) (node (lf 134704470319301) (lf 738675561106538518) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 140748494929956) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9346855575561) (lf 963869282075697204) (lf 9346855575561) (lf 9346855575561)) (node (lf 1007679) (lf 1117002670293975084) (lf 1007679) (lf 1007679)) (node (lf 12986944728738600517712) (lf 5534653800828964536328) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249050817) (lf 140753326932024) (lf 17249050817) (lf 17249050817))) (node (node (lf 156136825651220) (lf 138555109695612) (lf 156136825651220) (lf 156136825651220)) (node (lf 614467) (lf 8855301945472603127860) (lf 614467) (lf 614467)) (node (lf 2023655) (lf 7231799294908138962958) (lf 2023655) (lf 2023655)) (lf 3522847)) (node (node (lf 1400875) (lf 1008916274136809488) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 8855392028460266979400) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194287) (lf 8781541973183208931348) (lf 16175194287) (lf 16175194287)) (lf 3359067))) (node (node (node (lf 40133315338245) (lf 963877533244899358) (lf 40133315338245) (lf 40133315338245)) (node (lf 16308953267) (lf 7379508369780556333096) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 11812429880) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538359) (lf 1098986073030033476) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7748434236364146507923) (lf 900827140743299136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 1135043457082949676) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 1044931879700856840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 1071964470836396100) (lf 3187075) (lf 3187075))) (node (node (lf 29140078370853) (lf 954855485616750608) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295801989) (lf 8855446060660679245876) (lf 14295801989) (lf 14295801989)) (node (lf 128108474212521) (lf 96766553161742) (lf 128108474212521) (lf 128108474212521)) (lf 3424565)) (node (node (lf 11068532865973856059428) (lf 136355548889104) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 120960239304844) (lf 8855446079352376918102) (lf 120960239304844) (lf 120960239304844)) (node (lf 141303419363565) (lf 1044931880640380950) (lf 141303419363565) (lf 141303419363565)) (lf 3228009))))) (node (node (node (node (node (lf 548869) (lf 3260781) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 6641584558137745408030) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027382927) (lf 1135043459901522006) (lf 14027382927) (lf 14027382927)) (node (lf 132507057856721) (lf 936831191234314262) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9740205152082650513412) (lf 136352529367070) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579221) (lf 8265006128515753967656) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 11812429912) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775440055) (lf 1062958375522631750) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5704425477) (lf 963877535526600768) (lf 5704425477) (lf 5704425477)) (node (lf 8389107765) (lf 7896017207143898185774) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 936823494652919816) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 8560226107782356140102) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414894044026257412) (lf 810742494416699408) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687883271) (lf 1135043457619820596) (lf 56630687883271) (lf 56630687883271)) (node (lf 9150666052579048063176) (lf 1044931880103510030) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211577))) (node (node (node (lf 873778601320824964) (lf 3391869) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 8707709976289488437388) (lf 7379481342685233922078) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843409) (lf 140747891343368) (lf 1843409) (lf 1843409)) (node (lf 16443662547) (lf 96768029556772) (lf 16443662547) (lf 16443662547))) (node (node (lf 765696608578928779) (lf 1008900880973979692) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1098977826827436180) (lf 7895990184446622285868) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549291054346960968) (lf 107762542116932) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140754200461544) (lf 17181311064) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10256632915856606773254) (lf 963886874261880867) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309023) (lf 8855301942174068244526) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 1153035862943596552) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 1098992666073038928) (lf 3178765) (lf 3178765))) (node (node (lf 12282306695) (lf 136351119163408) (lf 12282306695) (lf 12282306695)) (node (lf 40136939708425) (lf 8855446061760190873654) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177963) (lf 891790797451083790) (lf 16175177963) (lf 16175177963)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 116553870237712) (lf 10000375941) (lf 10000375941)) (node (lf 12819226767) (lf 7822284265248361283614) (lf 12819226767) (lf 12819226767)) (node (lf 8929188018558074372242) (lf 1071941932995690510) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 8560181053094384680996) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 25840603750407) (lf 1008901980485607470) (lf 25840603750407) (lf 25840603750407)) (node (lf 1107989974220161174) (lf 1116992774689177644) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305045) (lf 1062963871671484496) (lf 15101305045) (lf 15101305045)) (node (lf 17249001663) (lf 1044943972181000248) (lf 17249001663) (lf 17249001663))) (node (node (lf 118209782210711) (lf 1135024762163740739) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926223028284) (lf 8855446057362144362542) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986864231) (lf 140746884055052) (lf 7986864231) (lf 7986864231)) (lf 3375389)) (node (node (lf 11879653541) (lf 1080963973643681808) (lf 11879653541) (lf 11879653541)) (node (lf 57730333745161) (lf 8265105220901695832128) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 882802293920530452) (lf 1957999) (lf 1957999)) (lf 3293521))) (node (node (node (lf 10134560903) (lf 783713201077731358) (lf 10134560903) (lf 10134560903)) (node (lf 1080969475564880044) (lf 8855446048566051340318) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1098999269653364932) (lf 1044920335768289302) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150688575524852891828) (lf 11811881016) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1225023080250851340) (lf 136351521988660) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1548459) (lf 1117009267363840044) (lf 1548459) (lf 1548459)) (node (lf 15101305041) (lf 1152999579059339272) (lf 15101305041) (lf 15101305041)) (node (lf 17248952513) (lf 8560181070686570725444) (lf 17248952513) (lf 17248952513))) (node (node (lf 1288081174635470862) (lf 864777994168942608) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1613893) (lf 8855337974269622157364) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 8707538820807587446798) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3326245)) (node (node (lf 11745468587) (lf 1008922871206674448) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 1135043458961997896) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911023) (lf 8781587009179482718228) (lf 16040911023) (lf 16040911023)) (lf 3375457)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 1116985077168144414) (lf 97318390243469) (lf 97318390243469)) (node (lf 13960265870) (lf 1135043461646352496) (lf 13960265870) (lf 13960265870)) (node (lf 141303419314385) (lf 7305793441184017317910) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13490004103) (lf 954855485616971816) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864357) (lf 7896107275837910876200) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211594469526) (lf 134152231018612) (lf 118211594469526) (lf 118211594469526)) (node (lf 135805995245751) (lf 114361021169744) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14295408787) (lf 1135012667535654947) (lf 14295408787) (lf 14295408787)) (node (lf 12953559221) (lf 9297969756748374245422) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 7674728314962298044424) (lf 1925315) (lf 1925315)) (node (lf 3416479) (lf 1044943972181147718) (lf 3416479) (lf 3416479))) (node (node (lf 99517145063557) (lf 954857684640038928) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821732469624815622) (lf 1116998272918487094) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579047833768) (lf 1107982274886811662) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359035))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 1360147563759878158) (lf 1116988375703076894) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16175079633) (lf 1044920335097200652) (lf 16175079633) (lf 16175079633)) (node (lf 16309182643) (lf 96768029818916) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957189) (lf 1135001672419213347) (lf 1140957189) (lf 1140957189)) (node (lf 65425170178103) (lf 9297942734051098345516) (lf 65425170178103) (lf 65425170178103)) (node (lf 12765696389844770111562) (lf 1107993268728021060) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 14020088513050675216444) (lf 140753059053672) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 84023517546408279781031942) (lf 1008922877850550356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953575583) (lf 8265042160611307880494) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 1107960283043397640) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 9076843033735778336848) (lf 3408145) (lf 3408145))) (node (node (lf 100067236446342) (lf 900818886352863248) (lf 100067236446342) (lf 100067236446342)) (node (lf 57730333745223) (lf 9298239977124063477814) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726061) (lf 9076689875064563744782) (lf 15906726061) (lf 15906726061)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 117660831105040) (lf 13221666949) (lf 13221666949)) (node (lf 97318524526761) (lf 1116998271307874334) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972254741) (lf 96767426330644) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028053) (lf 936838888352776228) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10671480971) (lf 136352529498158) (lf 10671480971) (lf 10671480971)) (node (lf 35737953542185) (lf 7896071249239915102252) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353237) (lf 17181139032) (lf 16980353237) (lf 16980353237)) (node (lf 140753999085758) (lf 1044949469739221048) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1237129) (lf 1135030259721961539) (lf 1237129) (lf 1237129)) (node (lf 17248559295) (lf 9298239972726016966702) (lf 17248559295) (lf 17248559295)) (node (lf 16577798375) (lf 792714907807285262) (lf 16577798375) (lf 16577798375)) (lf 3490077)) (node (node (lf 15637815465) (lf 963875879145439248) (lf 15637815465) (lf 15637815465)) (node (lf 110514274869385) (lf 8855446067257749012544) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194347) (lf 1044931880506163220) (lf 16175194347) (lf 16175194347)) (lf 3359063))) (node (node (node (lf 13355835527) (lf 819741998096760862) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 9298239963929923944478) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 882795697320525860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 65427854778423) (lf 134152230699064) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1543675923) (lf 954863182198366262) (lf 1543675923) (lf 1543675923)) (node (lf 1564827) (lf 1117010366875484204) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 7674584199774221926408) (lf 843877) (lf 843877)) (node (lf 141304224751809) (lf 1153030369411907652) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1843359) (lf 1008893184392282128) (lf 1843359) (lf 1843359)) (node (lf 97926681115941660810297348) (lf 8265096207105371308084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960214593576) (lf 7231862345302922264590) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391789)) (node (node (lf 15772016811) (lf 1008923970718318608) (lf 15772016811) (lf 15772016811)) (node (lf 14027366541) (lf 9298122900026426048596) (lf 14027366541) (lf 14027366541)) (node (lf 62129856946257) (lf 7305649325995941199894) (lf 62129856946257) (lf 62129856946257)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3211639) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 7379472335485979164702) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 96767426232328) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014928) (lf 8707754997987748134934) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13490266249) (lf 1008913530189774888) (lf 13490266249) (lf 13490266249)) (node (lf 99517816152213) (lf 8855446054063609479208) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 108862053597240) (lf 53332287348821) (lf 53332287348821)) (node (lf 9150697582724241866934) (lf 1098992670099800144) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117110136283269) (lf 954873085252239432) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091061) (lf 8264961095818015064110) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 1153029265873731592) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 140750776631366) (lf 3383707) (lf 3383707))) (node (node (lf 810742502202318980) (lf 1135001672419213328) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13490512007) (lf 9298059833138968330294) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 936826793187803150) (lf 15906726059) (lf 15906726059)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 94560953065488) (lf 4630618117) (lf 4630618117)) (node (lf 97318524510351) (lf 8264952079822667284510) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 698140415144149006) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 1098975077108449316) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11610988683) (lf 878300895061114926) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407855638) (lf 7896017206044386557996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14765670554) (lf 108862053744710) (lf 14765670554) (lf 14765670554)) (node (lf 141304224719069) (lf 140753327489132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10671546503) (lf 136353670520916) (lf 10671546503) (lf 10671546503)) (node (lf 1564855) (lf 8265096203806836424750) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 792711609138135052) (lf 15906676901) (lf 15906676901)) (node (lf 3178773) (lf 1108015258624950360) (lf 3178773) (lf 3178773))) (node (node (lf 126456052433030) (lf 1080962874132037648) (lf 126456052433030) (lf 126456052433030)) (node (lf 57729796874309) (lf 8265042170506912530496) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980517101) (lf 9076734911060837531662) (lf 16980517101) (lf 16980517101)) (lf 3260743))) (node (node (node (lf 1006706695) (lf 16643285008) (lf 1006706695) (lf 1006706695)) (node (lf 132503030849705) (lf 1117002669354450974) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762089264516544363790356) (lf 1044920335634071572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641074869) (lf 9002947946860493013028) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11745222791) (lf 878307492533633076) (lf 11745222791) (lf 11745222791)) (node (lf 499755) (lf 7822320301741961707564) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 1099008061853302892) (lf 6376054815) (lf 6376054815)) (node (lf 17249050873) (lf 17180590136) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269907) (lf 1135039055815114819) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151792) (lf 7822284277342989189172) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040911047) (lf 6051207674188580175886) (lf 16040911047) (lf 16040911047)) (lf 3440927)) (node (node (lf 128104447385737) (lf 1135012667535654928) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 9298239982621621616704) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507192058031) (lf 7305793440084505690132) (lf 132507192058031) (lf 132507192058031)) (lf 3277145))) (node (node (node (lf 1122313) (lf 954849988058832926) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 8264925063722461151272) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 1044925283906158628) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798700558169410289718) (lf 936856486444400708) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 12013723795) (lf 12013723795)) (node (lf 855787295240175770) (lf 9298167914032467279916) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 843843) (lf 891809492369981448) (lf 843843) (lf 843843)) (node (lf 141303419248833) (lf 1153035866970128452) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 352291) (lf 810740295393411088) (lf 352291) (lf 352291)) (node (lf 13490495621) (lf 8265105214304626065460) (lf 13490495621) (lf 13490495621)) (node (lf 132506789388457) (lf 8560027918612425900046) (lf 132506789388457) (lf 132506789388457)) (lf 3408175)) (node (node (lf 59926403964941) (lf 1080987063388209168) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832672909) (lf 1117024663211212884) (lf 14832672909) (lf 14832672909)) (node (lf 1657386792662171728) (lf 891809493309505558) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486564) (lf 1116987276191432734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192721) (lf 936833943771676680) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818463007429755056) (lf 8707800033984021921814) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2885787659) (lf 954857684640227372) (lf 2885787659) (lf 2885787659)) (node (lf 134702322458773) (lf 6715398563727063498796) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792317210438565960) (lf 130852286480440) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141303956283625) (lf 129754184122456) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 47830836371475) (lf 136352864206915) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592311) (lf 7379562416274619760686) (lf 4362592311) (lf 4362592311)) (node (lf 7852630117) (lf 8707754990291166740488) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 9076861042636729712710) (lf 3227913) (lf 3227913))) (node (node (lf 1026919682631049348) (lf 954858784151683088) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 1117009268034928694) (lf 1646665) (lf 1646665)) (node (lf 68727060930661) (lf 8560172033800502018062) (lf 68727060930661) (lf 68727060930661)) (lf 3473729))) (node (node (node (lf 9463472261) (lf 109955994902544) (lf 9463472261) (lf 9463472261)) (node (lf 16040468655) (lf 7379517371482252951582) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 891797947900542990) (lf 14295916691) (lf 14295916691)) (node (lf 13724904574675183108148) (lf 140748494667812) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 17043571204107) (lf 954858784151683107) (lf 17043571204107) (lf 17043571204107)) (node (lf 135801968418967) (lf 9297969755648862617644) (lf 135801968418967) (lf 135801968418967)) (node (lf 794717) (lf 140750777180230) (lf 794717) (lf 794717)) (node (lf 1153060609204125884) (lf 107758045659192) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14429642887) (lf 1080981565829988419) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 8265105211006091182126) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 936845488912203788) (lf 1892455) (lf 1892455)) (node (lf 3162391) (lf 9076897092324469669996) (lf 3162391) (lf 3162391))) (node (node (lf 57727112224777) (lf 900819985864507408) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 8265096213702441074752) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 7674521155976508391444) (lf 139104127590573) (lf 139104127590573)) (lf 3162443))) (node (node (node (lf 4764852231) (lf 138546787147792) (lf 4764852231) (lf 4764852231)) (node (lf 132504104607917) (lf 9298113863140357341214) (lf 132504104607917) (lf 132504104607917)) (node (lf 117112149942421) (lf 96767426347030) (lf 117112149942421) (lf 117112149942421)) (node (lf 134705544077493) (lf 9076861023945032040484) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 44531361898509) (lf 963877534721294388) (lf 44531361898509) (lf 44531361898509)) (node (lf 417835) (lf 9298059827641410191404) (lf 417835) (lf 417835)) (node (lf 1585320401457348696) (lf 792710509358055432) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249018097) (lf 140753461166136) (lf 17249018097) (lf 17249018097))) (node (node (lf 156136825651212) (lf 774706000279355408) (lf 156136825651212) (lf 156136825651212)) (node (lf 680003) (lf 1116998272784269364) (lf 680003) (lf 680003)) (node (lf 1892551) (lf 7305586271203111387150) (lf 1892551) (lf 1892551)) (lf 3178789)) (node (node (lf 3154485291) (lf 1080973869248479248) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747652) (lf 1117015866312753224) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1958123) (lf 9002902902068126203924) (lf 1958123) (lf 1958123)) (lf 3391835))) (node (node (node (lf 40134926016521) (lf 1008913529518686238) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308920467) (lf 7822230227550390878248) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 11812167736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 140750643134532) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 954868679756480547) (lf 1220629) (lf 1220629)) (node (lf 532541) (lf 6715425586424339398702) (lf 532541) (lf 532541)) (node (lf 1892581) (lf 1062946278210371592) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 140750642413636) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 1008898681950502928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543813) (lf 1117015864970575924) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803273) (lf 882802293517877262) (lf 136905372803273) (lf 136905372803273)) (lf 3359031)) (node (node (lf 11068532857727317475340) (lf 1135039055815114768) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 129756332327052) (lf 1117015867252277334) (lf 129756332327052) (lf 129756332327052)) (node (lf 141303419363561) (lf 1062946279149895702) (lf 141303419363561) (lf 141303419363561)) (lf 3260777))))))
set_option maxRecDepth 524288 in
private def p34752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36a2513c0551f8d282602d805700aa3f1c6c08dc91d0610240db844f1d12154c7ef8e84855f0abc15680e300f201ec02c805b00ae01545048a271f9e3f6420384051ad2157c7f7c1b5039e3e646b24fed8e1a1d9a513ca090296289c7f680e300f201ec02b8055047e08f42af8db51aaa36c40da844f039e3f7c6d94a27829628240548a2700a63fb603c807b00b6015c02a823f047a36b46a98da7089e3f7c6d48553039e06d2029c14b06ce01dc02a840706c608d42af81b5073a071c09a80531fd7009c7f4c159014d289e0a58a0906ce02a403b80551fc6055406c81311fd2289c1f14fe986ce01dc02a8363163f08d458f80a7038e014c0134fe7889e3f7a7f2c23b046a0bda504c0e300b2016c02b8a0901c601e403d805b00ae052c7df8fe501b236047f08d4e9f7f016c02b8055001a00240008d831d02372c7328e8f0816157c2278e95036a3f7c74881cb1f7e38b27f2c14b00f201ec02d805700aa003400480011fc6353c6c08e631b923a0c204844f1d123f7c7428553036a072c7158fbf8a520a347df836e9fbf00340008fde9a9f01ec02b805506c6101c6c28d4f0abe113c1ce84731f413f8e21581729fc300340008407080a0f446c28d4f1b0e362c2278fdf8a3615042b58f9706dd3f6611e8d5e9f57202c3eb47539f561d4a7e7c23d1ac1289e0e78b1e855f0abc071807900f602a40b680b1144d2916264842707f9289e02b805b00b205c452282ad00aa0cb4513831103ce08747e78c851b063a046fc82f701a20d8c2af80f7036a3f460c580269f9f079c10e8f89104e0fc43878d811906034417b8f7f1fa203dc0c980268e1f101c3874a2782e20cb45138425190a360c7408df904860e4c0a480f705ee0d4c7e44a2795b2289c50b4b1f836a154c2af83e2948f3f643a94a4584a23f3c12a8a73144f058c25f84d50e2d28960e58e2c8e2f1d4c38b87e709c128266fc88279bee101c6ac470f880a0932157c0e300f201ec02c805b00ae01dc02a870f055e0c9c192831f063a0ab40548827148a282451280b1142a079c1278f81144e2c7c51a814b02e610c41b98dcb0212291a7ebc23d1ab9209e0588827140b06dc2ac855d0da9209e50288271fae2b2a502c0d90bd23f7c36a824f140715740da42af81620c9c192831d02da0abc5088a050622096c1ab86e3145d0abe058816d01520c9c7e78a2714060c440f38f890a6a0d8418e85af07da321474082f70abe144c732862d055e3a62501c3271f9e0c7450b8a0306ea0dcc1bb8b1f1432052c7f1830f1fc20d5a7f1ca13033e04240ed83d71b953f863718a1e944f39dc73a84071afd209e5138b1f02d2209a58fcdf9079637da513cd7f02d237d2413cd8307963602387c327063e01ec1b38a270e1e02a40b78fc314891c3e513870f02e51c4e0f38fe08e1f01ec18f832506ce289c05882dd05aa038c0548fe3164a2c7c55084bf084a0ffc1fe859b0b8613345958b210d62209c417870f0e261fa43a784e3089e05727f1c07b063e289c058831d055a01542f480d90daa3f7c0f3855d036a3f86127824c9fbf3f2c5654fdd8bd23f6e06c824c9fb320cc3f34fcd821e044c0134a2780aa016c03d807901c602c41938325055a05b47ec8a11144e281412d84251f993f66193831d055a02a47e78fc90bd21b8c1a986d51fb2079c126855d036a3e047ed8c85080e320a7edcf890b5e079c10e85370aba0bdc7e8862d081a0d8c2894fd9942e1094209840d190a0e4c1ca824305ee18b434b4fd78bd203647eac1e704993f4e26684689f5b3eb42704fd183ce3e2417b83f1096e03ee31780fb05013f3e128825514053f367408395036d3f2e21284129f9317a43694fc78abe06da7e2c7a910461e1a7e1c4c908620ff27e0c6e10dc61b5c5e94f998a823e627dfc10b1f7b1eac39dc80b0e753eee31286609f733e7424f4f9b9f361ce27dbc00d0002129c7ce836a9f6b208c3d44fb38abe06d27d8c7e70f9f20cc3e74faf8e921fa23b7c8290edd3eb67af87e89f5720cc4124fa98b7a144a7d3c25506ad3e963d687e50ec93e8e26884029f430034000836b1f3f128c7cec7a91f37208c3ea477d8efa207c3a54f99801a000428d836d0ad63e5e3d488230ff53e562ca85c49f271df440f882a9f23153c2c3459183ce17040c6821e8b1f163c27f85909f1f3d2c4174f8d8152166c7c44f8b822e0df4238480f9eee168441685f70e231c444074f7786123dda7c4c1e704453e1e18c85c30d853d963548f649f0b1e743a4c8290e913e0e7b783428e671c4c399476b862a079c12781891f020fcc10f41e58dfa1dac0f24f8183120c5410e4f7f86ca12da7bec843004d120e21b84829ef703fc319846a9ef316841004f77898a16843584f7584ea3dce0f3831505ed3dc6262815c9edf3d7c3ce4f6d862a08947b5c2231ed306241344f6784de0ada7b2c4c50d5d3d8e29c83808f470d0c38ac7150f451fce37e87f309f91de640887788eeb20cc3ba4f61887611aa406c5f70d6220347afc829104d3d7619183471eb7059c7acc79b1eaf20cc3a9475b8fde1d6a7aac315043d3d4e3fc88210fe53d461908f4f85fe0d1c0588f4d8f42057c7a5c7130e9d3d26058815f1e8f039c7a2c74910521cba1a5c1390d2d0d261a582d506913d0e25f82ff02b9139626a832302c9138e27284a909c5) (ReplayFast.packedGroup 6 0x18862af836300aa002c000823d081606cc06d81cf038e056405283e70c423ccc72a8de71da23cb4561c5431f4118860058001158617ac3108e3d1d9e14742a0856d0ff61c043b080b10305188600580010c42378c728828d05a21e1c3808761016205fa310c5eb0a8215b43ff87070f160b442a085eb0ada1fec380876100160004310851d1ffa060c0fc8de50c1637a2310cdc30522395c29c8e5b0c16166472985130c422c7a561c00b00022b0c71e8ecf0a3a0bdc2a0856b06a21fec133870103ea30f2561c00b00020bdc1a8826703ea08542cc8ac31bc63944795828d0a460b440c28b959fbe1e1a561c5411586144c3108b1f1bca3ff47294b1f8a82003400585930bda145c27e8f530ad92b0e00580010a2a14e42b587fb0ffe1c0438387610f16060c1688dc30522395a512c5cb00a6157c071807900f6015c02a8fc7036a08f411f81cf038e365c6da8db31ae61ce60a58ffd1aa9172e02980e300ae360c2e582c50582102c36a45cb80a6038c39c8e7700ae360c2af8363055e01e403d807700aa3f1c0da824b0296372c7328e8f0b960f340e5839d1c5a11cc1468b951f36114474d869f1d2d172e74a8229190a0d8c2e58e9090131c1c3eb84a28e73038c029855f055e01e403d807700aa1ce47e381b31cca0d9c2af836300aa052c0a08dcb1d1e0e741f38d4b14491ce6071805700a6360c0b48c850abe0abc03c807b00ee090c123880903420aec73282f706ce0d8c02a814b0282372c747839d089e0f9c6a58e2d0a6200241418199062205cc26c8fb680130024000873905a1202602980e300f201ec0a58fbe80a7157c03c807b00ae0154404840700a62b0c7e381b3039e071c58f4c3d8ec2060a58fc36300aa052c0a0839d080a0f2c6d08d931b3e35bc7fe8d509587014c404805700aa2b0c15d84070abe0d8c0a08139073a10ac1e58c3d1fca0d440b94ac39012157c02a81b5049e014c157807b0152015c03b8b1f01622b0a029c55f06c6015402984250739352e294800d0002113c146836f1f8a0b42029c8090152015402981411f8d014e1c9814100a520262af836300ae01542038c391a9620246bf4d4b80ae01ec03c855f06c601546a5839d02963f826a5c3930296353a37ec80b0f150abe15680e300f201ec054805900b6015c02a800b00020abc37e8d4b1c26357c7078df7047a06dc0d7853f0aa6071c70a8def0a3a15ac3fd87010ec2060c0fc83ed1c2d352e156805900ae01546a58df91f9e3f1a6a5c2ad00f201ec504c36300b2016c02b80550abe3f1c0da8a0907960e742038405104e30dc6b48235039e071c0538d651aae356c1f584b70886009c0278f13051a352a504cfd71be91bf615680e300f201ec02d805700aa282437e8da51d0208f40db81af0ab2154c0e3814b1e123c1c7228ec31ffa37627fdc3611ff5401625b83512003139c0b94eeb86c201440134ebd887612da37eca09055e0ab403c807b00b6015c02a800b00021bf40db81af0a7e154c7208d9b1b0236a40e38d710a3a15ac3fd87010ec2060c0fc90009c8301540db85530ab215740d7816901b6052c00a80210292123421d90051dd639d47738dd71d7a071c7fe8e40a00b142c27f8ffb884a0e0237eca09055e016c02b82291ff6366c6c0823f0dfa36b2801c07900f6016c02b8051009e35c47fe8d528dfb0ab403c807b00b6015c02a814b1aa636547ff81b50aba154c6d78da90dfa40061f68daa9fff01e403d805b00ae073c0e38da91ae23ff61468f129ff7016c504823d19060abc73a824b048e090c0b482ad00f201ec02a80d11fea052407b80f91ff30bdc25b84e702e63fde1a98e8c8e73042c39c87869feb398c0a58dc906c23a246418055026a009c0288e2b051a3c4c742852f0aa60fac25b84410a260fb42cc4f13801600042a0851d1e252826156805514123f1a7f9c4cd096d282615680550abe06d415780e300f201ec02b8077001600040a58a091fe6360c6aa8d97047e073c0e38db51b6635cc2a08fa09fe70ab402a855f036a0d8c054823d0486092c73b8dcb1cca3a3c6428ff31d220f3429781cb073a38b42398489051a12dc7cd84511d2e0fd47498599044207e42898add0c8a2ad27cdc00900023e6a39cc8230e713fce11e824b1d2a321415680550abe06d411483630ac2172e2a081db00a2034401380f9096e0fd42e58e929fe30c3c0b94a0980ae02a41578a090abe0ab402a8077163e0d8c7f8839c988f311c25b4b1f8abe06d412a823d02960d8c21583cb187a2c7c09881729fe3157c0da825502763f6621381729f4314741468f138ad60614513cfdf0ff5282602a855f06c6015c2038d7f187220261e5839d09120fac25b46fd8a8e172e28b85ed0b2615ac3fc86fd1012172a3d6c7e50f590abe15782ad1412038c03c807b00b6015451381b70ab2154c7848f991e0d282615782ad00f201ec02c805b00aa282478981b70ab2154c70c8f991c293c4e15682af144d282603c807b00b601540a58a09144e3f640b480db004210240a484731bb53b1e27581729c8f113c7d04ddb80aa002400081b7035e154c0e38f131e1e3b1c6ed8e47089e0a347cdc10b1f36128a789c00b0002146c7cc8e491e263774764828d089e128c0c287d51fbf208c3b04fd980f201ec02d805700aa369c6a981b7089e15642a98dad1fbe)) (q (ReplayFast.packedGroup 6 0x1354504466b9a8234fc2f88d428ccb19ac28186649bc320b43b8c8110ee1377e2a2856a9bbb1a6472d4ddb83be08c26ecc53d033d117e22f84b69baf028405d4dbf8c4a198a6dbc799100536d629a8f9483f320843d8838c830705d401a81f9030536ce05080da9b633a4c74a85ed1d21207e2ae81b68ec30cb43b0479785c21e943cb4783903e1e0a6d7c43d0c6136b641188129b5707a40134d9f80b6367a1c6c35b071936a612082689b4f09d417b4da58ab2144a6d0c8230e391f1e3f287c69b3f0d6c1c68d9d810a366e3d888210e3520ae22a882b0f97207c3e5480d8d5220326cbc04507013656289862b096d364e02783809ae315342c4434386420d0a6b5c2ff068935a61ac836c87130d6c1c44d6790421ec23b3c4b307f91c363b38d630e1a1eba6b2c17503051ab635486ac9ac70d6428d83b706d9358631384b69abf0a3428e80390309357628d83bb0ad5356e0f380a501b5355632e86be9aa704ec0b54d51867a1b4a504ca0909bd352e266837307f930fe34a86d0986f0cc433c8b1f8dc61b422e5c3210b952a3632c86470a252a1618084bd09a629f62708a09868e209e3f687ef0f411d860f3825104991cf619886d28e17137c228815c8e0f134436047018bbe1bfe36982ed0b31188635f86c10c4a14cc28942bb80221c0437f42af8cf21b42053c33b0da901ee29881cb0b15014e28e81828017038c02c805b00ae014c0538e131abe002c2048e188017014c02c80a700b601546fb80571abe08f45618e150a82038c709800b00f6386a11ac3370d9d01ee1aa861504d1002e0298059014e016c02a8df700ae357c11e8ac31c2a038c70982af00f201ec0058001038e37bc702851d0ad61fec3ff87010e0e1d843c5818305a607d40fc833f04ce183470b40a780a60abc071807900f6016402b8055014e37e46b08fcf0abe3f1c56181b3038e37c411a840b1c4108ee385873c846b38742a0851d1c0e002c0008f990ad638443fd87ff0e021c1c3b0878b030a060c1698283051a0a3c0fa81f9067e36fc7118e1f04ce119429c860b0b6e19ac334867d0d49029e053805300b2015c20384051ad1029e15d80550abe029c0d981c71586014c157807900f6016402b800b0002101c6b28d571ab6150428e856b0ff61ffc38087070ec21e2c0c182d303ea07e419f82670c1a359a053c2bb047a18840d0805300ae016461b82350476157c1b1807900f602a403b8055014e05ac6b18153104e28240138d65009e044c30983d11aba2a342c5844d0a5a35aa504c05300ae016411e8c37047605ac0548235014e01e403d8055104e009c0278f991ab9209e13d80f5200a3f92310c2bb0abe014c03c807b0152016402b80551fde282215dc05300b2016c02b882680a7038c03c807b00b6015c02a800b0002014c15d8da51d0208f45618f070c423c242ac81b703660b140e38ec31e1639142a1851d0ad61fec3808761030a0a340a58dd88c43171c206446188ba118425b454789b205ca15dc05300b6015c02a86211b020aec6d6823f0ab22b0c0db81b31b520b146d785431a950aee029862100b6015c54282c51b5e151c6ca82bb05823604157805514fa2b0c6a58da9036613fc6a84a7d80ae016c6ca82bb058230fc0d08a7d1fc92a16310805300aa2a140db81af0a7e352a542c05300b6015c3108d81055e365402b805b0296354c02a8a851b523ffc2a981b4950b158402d8057187e01e403d80550296354c6d38fff163e3ff40da8a851fca35c4284855d0d4603dc14c82809aa3016c02b8c3f00f201ec0a58d531b4e3f9c58f8ffd1b360bdc6b89003040a066a6a5c05b00ae01546c08ac31b520abc03c807b001600040e38d711b2a14742b587fb0ffe1c0438387610f16060c16981f503f20cfc133860d1b5529f61a8805b00ae30fc03c807b0296354c6d38b1f1b52184c1358f75041a35c46a5828d14fa366a58fc07900f6016c02b8fe71ffa366c6b890030a7a2c7a310c05300f201ec02d805502d235fc6a88d55047a036c2048015004205640a58149058a0b0415d86209587154c0e781b28c43002c00082f706a218846cb8d9d1b42364c7908f191c9237745618ec89b27364c78e8d9f1d9936860e3820d04c5367e2a386a5001600047cc8e4d0a3a15ac3fd87010ec20614141828f051a377c6eb85390c4e11743334d9d86a23b1a6c9cecb1e2a37846c98f1a9b2f184c0e782689b273f9c7fe8eed1c9614f40e38b1e9aab016c0298c831aa201540b48d7f1b260b0415d8d5505ed364e641805502d235fc0a4802101ee03e406d82471ff135567fb8d5502e529f61eb8a7c9aa3014c03c807b00b6354411e840908e6052c0a08ddb1c8135fe052824301b535562758e8c9aa311cc029807900f6016c0a581411b923a0c7238e751c82092c12180d11fe919de33b84f10ad5353e2968588988309f417b4c3d899a1002512c6570d451ce61b183d10aa20e72310d001096d172e180834680a7289415d82c1058a172c029855f06c60abc071807900f6015c03b8055001600040a5814102720e743108d971b6e355439c81b3039e071c6d98ac31ae51ce602b8d971b62052c6aa8c410abe01541b18141073a0aec11f81a11fca36d439c83cd1b3a352c2278d73001214c4106828303311ce602b80771b660f9c39c8d730a7a014458fc20d0335) (ReplayFast.packedGroup 6 0x34ec3f2800b0e460002004c207165a157c0398e2d19de1d1402b8d73047a06dc15683630112118c72c85430ac20e741f38e3d18e6002470987ff1002202c3f2878b0e460b4400082910016395c69d83f71c2d384e0448c730ad63b0c28c8e531cae0fd470b400998e61124004829108c2395a3a2c20719de384c04484631cb2150c596820700e6157c71687250f32200c40e856b09e21d1470cc23f036e0ab43394745811239642a188030ad613c440e87449c2f358425b80f9088d1d1633980a71f9d118e0448b2d040e157c6778e3d1c5a3bb47fa823d1caa35cc2a080571c2e384a103ce4f19de38f40448df1057a081c72c42bd88f61d12103c0890ac22cb403a83630abe0e741f38cef1be201647168c7308c639440438dc31c32081c72d8ddd09de15042b78e550bd608fc40f82c3057a3f24768835104cd396e3ff880b0f1633bc71e84631be201640438e19005239446e180890ac22cb403a83630abe0e741f38e2d18e63b1c1b98e5b103e3c5611e84129d8f01d411f881f08be396e15682c3057a0b4476882830176008408c4e4781ea12da70bc7230fca1e343928799100602242b58ec30a2a14647298e570c4a396c34c86b50d2e3c6433144638e4a1e6440180890ac22cb403a83630abe0e741f381531bba15047238e5488bf118c22f4ddd811215ac76185150a32394c72b862508ca388c2d58ddd0cc12cb66778e4500b62cb46f88f151c252cb672280890ac20f947278e2d08f2385c596823d20051d1615887450cef150c33b436f86b20dba70bc229011215141ad8cef00b60e3c3d888210e36000404380051c32385c763816101864022801c23f08213ffe18b82f69feb08fc7764f9b81ba0212776c071058a207a763c0891d8e3bb278cc2ad1e313cae2998f9a9e2b1c943cc87bb01123a562a2838c8cef200c40e86768e8b1e6439287451c3d394601680869c9703440134e139d2a021a6dbc479071d364e3928db70ad12e462f480a690473684043481386c601cc245839c8f1f133423540898112394403a878f1e4238b23c7c4131ca2022403a8ffe8e530cac16340898e523c5472280890762393a394ce4501120e7c7288e4f07620e8c6778e43008a38b40ec80988ceb032c2c6c8210e51152e419878f05c1022680180752006022472844f581de11c6227803b021508e611c82f6811301a404442138522114c085408b8e4a1e643dd838a811301c46778e3d1c8a004c00e801b18e637c40448e4b0116393c0a983e108f214bc03684711ae603747168d3b040e02ec109821706e6046427a8e591fae0ac43dc87e5103619d227ac553003e1a6c7e482a3036218b411f8fbe88e3154c0368ff51c5a180c208412d88fa0ac4709408b9c8a392c6f88cef00aa004c00d85531c9e11e4716838b0f621edc410880b0e361f4c3a08083094a001470c84d9025204ac0b082ad017605cc12881b0811333bc71e8e451c9602247228df11c9e11e402a806d1ae638b46c98f2b1cb2124c7eb82b10f6e2e4440581ab0e822cb4061812c811337c402a801f0aa6393c238858d0112395c34d8e590562022a044c47906b6022425187d50fae1f4c411880b1042204c3db87210e7e0e3c000808309de13d4002863f059604aa238c52f0a5a390c2a58e5688db11b42588470a01f1d143cc87daa01b1a24249500b86c20e02804cdb31ae5401e01d844f01de0dbc09587a7200b208439f50039ca238b47908ff908251ea63d4844f10461f54253500181de04aa6c9cd930b1d3ffe7fc8e2c9ffb10fc25b4ec986b23b2438e4ff9847a2b0a7fbc50b004d3fd62c4858f0a5e0f827f7c3f7096d3f9e24384b69fcb15241c64fe18cf2144a7ebc05b1e593f3e15681b69f930af416182f69f670f342c5454b80b23eca045c54b01153f161fc8e189f7f16642894fb78aa20f34297858c9f6700c47268fa19b42020a045c05b06b611e4045838e9b27184472d4207808e028c10380ba81171ec43db882110161c6c3a08083000a04aa044c4491b250006044800101153e6e31286b50cc1364e22684511c86364c6e14f998e921d527b1c1ef05ed36866d087a88ceb396c34f8e570c4619d27a9c0311c993cce2a58d9e9e5b0d6c2a58477071d3cae34e8e5a9e4308fc5614f1b809e054a78cc28305a13bb67768f1580d233ba776ceed1e27070471e4eed9dda3c2e1e38e4e9ddb01d47768e450a8a0154784ce49010d3bb6722802d1b86393c2a2835b00aa377c3fc88210f620e3c23c814b1be13b46109820705ed3b3e7da87b29d93208c3d4836c9d8f145c729851b07f2390a761c5170ad53a56016814b1b853a4e2e2850d0cc139361ac8525089a0dba725c1cf1c59392639287990f760e32723c6c51cb50e2e1ad838a9b2f0d8c1e78d969c8310ec2484e238c4a14e42894e15889e0dba709ce131c2a04aa710c3611ec5387e02c812b000a021a70dc031010d3866017802b1a75385e1ad838f0252385615587b69c27152c23e838e9c2320040438e0f8fca1c8a703c55b00d60e726afc1751abd37be33082790cc91cae40c872a8557202c3a04117831e045c153c2ab05ca0a9a6f4c39309191fd603a8fb28ce313f433887f51046205a6f3c5d90d99379619d8fc89bc7378c5b0830b1565378e18082fb05fa2afa6a1c3370da108d63418234832f01240cb4d418646))) (q (q (ReplayFast.packedGroup 6 0x74e7e28f371af635246d48f31106638647cb81d29b5336a478f806507a63de26d4c5451b5135ee0e68f871d8e3cc46bd80a1007e019404c839f1f16397c28e8f0b1e020d841e78f371e3e15142b487f91ace081c712823d1ade06ba785cf8b1cbe019401f8099073e3e1c7638f311af63c2c7e2c53f044d3e2e01f820f033613fc1134f87814200fc7c38e5f041e02ea763c03f00ca3b1c0dc842501313e1e0de8eda9d8f019401f8ec71ef3073404c4f0b807a14742b487fb1f6a35a2763c4091e7a15041cf83d307b23c7c7808f371b5336a46b382071bbb053c7124da98a361fe46ef4d7b8be23cf46f88eb483a7074c72f851d0ad520ce6a488330bd617c479e8f411d6a0d546d44d7993e627e424b89ea9aef16ec30d4d75849615640db4811849620426b7c0270286036a097c1af01b60ab40b0812e906720cc70c4d5781de049a6a6c35502e5081e03082068c83190428947458e8a35342088df11ad935363a28ddd079e35bc1ea8d771aea0e7c0a8814f1a9a355c3a087ab1f563b1c6bd847b1af21b1420947459bba3c2c3a24f7786560d5a7bac7710e313d9626f87950fd11d163a28383081d3d262f88e349e5709d41504e458aba06ca6d7c27d1b5d1d167958e2b1e5638bc72287f5055a37741e78f2b0e8a38c271ec1ef0a251d160a88ddd073e00240a78e291bda370428d805d0e821d147da847b1c2e1fec71d8e3d0d8a159c2a08e349e5701a40e6881908253c6634e8e3a9e27153429585fb0b113c2e1ea840e9d8f0544251844f1a993b0e7da803b089e0daa749c52d0a9e1a6c2c44e5b866e0bda72ccfab0f6d394e79684771ca5395e3a48f429cab1b842764e538f6e3eac2524e4f8f821d1a3d4c7a90e81391604b8ddc9c871b1471a4e3d8be238d471c86c51c7538b608f82ba86d33e741b44e2389920fea70fcecf1c3300dc6b14e179c5e11ec71c4e119c22032a70ac5ff0b0d1d3e0e8874e9c27271c09189f09c231cac3814e07899a0ff26eecddd081d37c60e680691031377603587f68adf07442c544ef8ade13bc2b64dc38a6a1002232c4651c4136de41084129aff01ac3f74d7384fe03f26afcc71096d354e155801090673e5c414c51b0ad120862ab839c903308fc408c5590365203e39d80108fef157c1ce47ef8aa20e72385c4bf0e151fb67bf8e168fcb1aa440747e386123d22096c35902591f861858f788fbf0d84711405382ea014a3eec4cd1f151ace35486b2830305d40c0418782ea061a0bfc17502fd06160ba818486d30d641b4436b86b20daa1b8c35906e10e3e1ad838e8b23093c2c847d98d523dda357c6a90d5d0e461ad83908d631aa4358474187761d023d2c6991e551d763d2875c8ea31e943a847358f4a1cd23dfc7ef0f7d018e3f780628f331fbc3f647258f321c923c8c7e50f211c263f287088f8b1f943ec47b98fca1ee23a1c7e50e851ef640887bc8ed320443b4473190221cc23cac8290f291c1641487048f8320cc3e0477f90661dfa1f4c81907d11f0e40c87c48f2720843c946fb90421bea27ec7f709f912be3f184ae8f831f7425747bf8fc212ba3cac7df095d0fa63e083e88f271efc1f447918f860fa2170c79505c11c663c982e08e0b1e4417040638e32018a008c70500211c0e38180108df71bec00847098e12004269dc6b50a663a4a677c50d0b8931ce02f8fe4987f0d8c703452387623f5a0c1c52303052cb60aa8d52903b06f46af407b8aa601ea409c06d1afd03f60ab80fc873b0d8c1ce444786ca111a0b5c15502d5202e1868f6489e301c427848038ab6204a3ebc06d1ff11f2619b8c3e8f6301d47e3478b89a23e1a33bc131004d02261dd8676801300240a780091be20224030805d1c8a35cc2af8e2d044f01a40e6823d0365088611082e7044d1d3e034809881e70eec079474586b2146c1dd900681130024044806b0abe38b40e681b3047e3c523a0c03b01e50e061998f7486db1d3c17087ef0f2902260048151011104b601b836c811339140448e3d1c9e0ebc6e1854506b6002403487451be203bc23c812d071e39643d887b70aba208440587d30e82128c800844908a2113c1568e571c8606d429c8361008a025c1c04745829e002239fc5550e4716542894677807635747cb80f289e30b14501412d86b604b2004c08919de3c4c004448ba01e04aa15ec2290195002667780891e160022094c8290f9103ce1ac851b1c29002600484731c5a33bc044874501e6015402c80571be235cc2af848b047a39640db82ad028e19dc3cc87250002002c6d98d3a81e713c40a5874500ea00240448e4f1c7a1d146778df1057a39642ad84f106c638b409480f30a82395411f8695036d03ce04480f31bba390a094c745011233bc7278df1057a39642ad800908e638b43fc87ff1002208440587e50e7e1f5c39184a5010e387c26c8005055a1fd40db812904aa05840b944f18e8a33bc044800908e638b46e18e510e4a1e64401881d02a6122c0398e590a8619dc2b582ad09e2157c0db8e19014d1d167278cef011200242398e4506b6151402d838f01e61ee43d88e430fca2084400871b1d86021c7e28e5288c73e141a0420786b636da079c0311c223572004cb2d040e01cc1b18cef01121584639855f073a0f9c2318e590a861d1402b8d730012370c079804f08be009c70980a11002) (ReplayFast.packedGroup 6 0x3fd46dd8057010e3fe475a4ff580923fd27fcc0491c1e2004801483380be34d401780311cbe3c0429e8eb5041e071c7fc47b981ea3fba3b1c763009601240238f011cbe37ac79e812d1e76017c69a805b0a821ee40968f3b0a3619d43b28f8b1db51d8e02f8d3500b63cf433a88331b7631cc3dd87250ec6021a801cf3d025a3cec2a08675041e071c0cd85150ad51d8e1c1841100be34d401887629067017c69a8833005e397c7facdd7041e3ad2419c12d1e76017c69a805b1e7a1504419412d825a3ad2419c6751e1111960278464844f072c1134527851e149a0fcc52d0d3e161a096c1cf1066352402f8d35025a3cc40fc8f3707860ffc2978f3d20123c7c2a88ff50b15149e2938184825b04b479b4f41874e0e32096c05f1a6a3d0402f8d351066352401590030cea04b4780852f203214fc2a88f091e3d04b602f8d351066352401590030cea208c096500f8e4a021a096d00f1cbe14a4419812d1a9107e68078e5f203607e4798501b873e017c69a88331a9200ac80186751e7a038c042871d1f6a407480d8f00a03b14a46b441f9873e403c72f88331a92400c79e83d707a23c0478f85290a9207e43d3812ca01f017c69a88331a9200ac33a900f203a14fc2a88f1f2006017c7848d34a03b14c480e8f310c26162c80e8f31201e017c69a88331a9200ac80186751e7a0f4478f85491e11407680e8833082e0ffa80ed00f0a6220cc6a486751e7a017c69a855320323cc4071897b20370f3478f90178a92405a80cc61307ae162a80bc02b01c6367a809c1150549403e29890169f9f09d41634ac3a0263c7a419c05f1a6a073c4198029005e3f3c72f48339db62b0c0e78613200619d479e805f1a6a154c3eb8dbb1066021c38d87211ace1bf46398f1f07a21fd403d858b055a397c29682d1051e3cfa419c553073e20cc03d858b1e3e397c28a852d0fea3cfc156828f030a2e565ca82d0a007017c69a80570fae36ea7a0d017077a3f92561c1cf1e6219d479e805f1a6a154c3eb8dbb00ae03848018f3700021c7438d8fb51ace16346398f1f00ea2b0c11480cb00063d0479f8e4d1e020f344bd4f419fea14b42c4869f1e81400e02f8d3507863cda7fcc05f1a6a00a4017819b1cbd3f962978f008ceb017c69a8fe5201e3cec7fc86751a92012480146759d6a403c79d8029002619d23dcc7b90719404e2038dba8ceb017c69a87d7158636ec1148057013a037404186750e35403e02f90131a693f9679e805f1a6a3f946a4900f202a3fe67fc8e5f0a6206e475a90179e6e0e7c02f8d3507620f0c78f8f310aa2354a7fcc05f1ff234d2807c05f1a6a00ac8078f1f202e36ec02b80dd01061c6c2c6901500be34d406e809d00ae3ad403a82bd1585405e03781b91d6a08f4808c55f0365403e02f8d35201e36ec80890159e76404e0e08edaa0231f5c75a500f805603747e350098a92016c01580e3200f366c1c64fe580be34d47f290039cbe3fe60dd8eda9067017c69a83ad074e20ca7e3c0571f8d3fd63088f409fcb3b6c7ebc1b900be34d40e08eb51e763f3e1078ddc9f8f31cc6cdcd9b01053f1637d872701693b3e1c68ecf1ad13e2e01d828d03093e1e29d819c9e1700f41d28185144e377a763c27506660b1a70fc3151f11386608a8f609c2b04d407e4ddd8a62066a6d4c03d0a52224c1468d7b8f5e3fb40c24893889e0dba02fc05f1d6920ce798876387de3c02160c54d1c29089e2a98531025f06d40d9819d0702066a04dc53d0339017e04d8dbb02a237ac03481cd00be0e7c113889301323c04021803f1cbe35240ba809d1e6e0e8c78f87f50fee05047128edb00ba0a34097405f9be23cf40e68069013636ec1608f1f00be31cc3da872b1066352404e8d7b1e62037c0658229035e0ab40a787631c4935ee79b8069039a224c78081511bd620cc6a48033013636ec6f88f3d05823c7c63987b31f6a113c079836f1e7614542a983dd1aa7184c2c54893808a0f6404c4833813636ec6f88f3d05823c7c63987b31f6a073403481511bd600fc04c883307ba0f6479d8f370e823c02419c09b1be20b0420848098a7a066a3b1c09b1b7637c479e82c11e3e31cc3db82ab02a237ac077805f025613d623c8f36858337c479e81cd00d205446f582c11a9200fc04c83cf07aa0f4c7808f371e763cc42a085f10a361d047da87fb0acd0b060e687f5055a01a40a88deb013636ec04e8033044e0f4c3fb809908e6011402181411e02397c712835902ea01740778d530255089e6f8809b08250836103847903a720243db412f80760d64077880f09e9026e3b18065013606e40978f01008a02641e78f1f1e6e3f141cf814f1c4a018423c82070f6e0aac80082ad047a06ba097cedb03a60e7c04d81b900ca33640978e5f00861f5c79d8d7b1f8a3524113823d09fe157c0d7819b033a3c7c13a820d040a0bdc160832b1c4a09a4030842d071a387c798476382a237aa0e9c09b0372019404c80431cbe3b6c097c1bd1065026e0e680651e6e05446f5809b1e7604bc780803b03a6010c72f85291db60a340c287630e7613d46ee41d380ca02641cf81d2825f01141ed80988137053c7e28f3702a237ac0448f0100ca011404c83cf1e3e0d6c1cf8d7b1a9200cc712849301de081c03084790f661edc44982bb055608f404d812e83a7074c419c7d71e75)) (q (ReplayFast.packedGroup 6 0x32040228c1700a231ac01482f505de321c83d83b107860f1c6418c851912101c2a8870f1872015c06e84f9037206ca83dc045182e01446358029210e41ec0c15087837631f2842c4b306ce100a841c3bd190d42061d18ccaa0ff101c622507d873e000227cc18309f21d9283dc7651c1e364a83cd079196a0f0c65b5079875a0ec46615077a0ee01440228c14a0ef306c0218c6ea0eb1354825507386c61052838c157096605642018361004d41be0ab815903361414013506d86460d126aac4cf062e35520e9c47703a63cb22b6c55f00ea15b2835c11502a541a624e89e0a0cf169c2d98512a0cb0d941b1848ea0c710cc1bb83e6a08b0dcc1fd429f853e4112830c1ed0499417e1b083faa0bb16c42d28512a0b7192432d8512a0b3142427f8666a0af16dc2015055897e411a829c4bf208e3ebc26f5051897e411c827cfaf09c1413627180e70e6b1cd43f8504b82ce080e52384de83ff080c16b81fea09310a42095047861202c40af50458a76067a821c6810da1410636f86811bcd40fe3408b90a07b1b9481dc5db207140ce34a9032a0730cec36950378aba06c281ac06d035d40ce0a082c6a0630a142a54e6b9cd61ad4737502f8a6e066a74ac0ff1d2940b607a902b8c56111a814c54b0eda07f2813ce3b1d6e066629b8198a04b1a0c3684de18b420c2c3ec80b11bc140860ef82009bc337841014dbb8c7a36ea80fc1a3004d406e36f85db0469405632886bea0131c2427e50038d1a1a4c7ffc5b50b52144a7fcc63310153fd6183863d0d5d3f960ee8fc89faf09d41524fb39ede1aba7cfc53520153e6e7b786b09b770c1c6dd86ae9f271e0c3ab4f3f83621ec42f284109e7b15640d84f3b887e03f279bc7510f993cc618684c50b361ac278fc1891db63c0635a821e9db706241514eb58876123a74ac6330549397e03680269c5b0e6c712c13f0925386e2dc86c089b720bc3cc84da9bd7166c1114dbb9f260a526cfc0a9044135fe196824c9a9314c40cc4d35889e129c7d5803b0f56224a513c44f00763e7c1b748218086066a3dcc3d51afd04b62978fb28193199c33082751ffd017e75a805f0fae032202fc0c9025a017c69a87b900b6289a3dcc0c9025a289c02f8d35104200a40188f01005a37ac0158d490192336403680a106c21ee4013482180be34d479d83b30a8a39244104d7580da35d2410c82100be021c69a4d93a03e021a561c7770461289e2058f1e9047208c7264833805a39446d080f29043032409681b9102301b44084763805a0ef44494629851a05fa301c53d200515b629e8051025d15a60d98381036913e6707808089eb013429d829f033903260648eb4830b00ac6cf40c9825a36ec02f8d35030a03243019014819304b411f8559037206cc03880750026017c69a90151e3e0d6c71281b900be34d402b856d1db606ec72f8fd71a9200ac04e80dd01061c7438d8d670b1a0e341c580c909f238b20c2c12d0ab236ec0c28f3b1e42073c301807500e23c7c712856d0ad21c6c6b38f1f00be34d46dd805709ea0e2a2b6c05f1a6a0e7c1d38fe50b1506160968dbb00be34d40c28569078a0ecc79884051e3d15a602f8d3500ae31cc6a485691cbe00bc043456980be34d40e3820f0092066c29e8e1b1e010616096823f0ab2017c69a8dbb00ae1c6c6b381851cbe071c2b64185825a08fc02f8d351b76015c28e802f0e3a3f7c0c282831db6149c79f881d1bd615a478f87b100ea0d8c2b0840510660cdc3b1882107ce14e46d2862902960b1a419c5010a1a04b4202856100be33643b1882107ce117c33484d1096e03d42234763825a1014798871d1f6a0e4c6b184651e0115a638d8d6700be15a469a46758a1a1404333456d836601d478f856987663a52096c12d1e6e36ea096ca27025a3cec79e8675106615b472f851d0a821d8c2b485f11e623fd480d4a279e7a19d40968f3b106615b472f87630a3a15042b485f11e62017c69a805700b62b0a3b1c8330ec6352433a805f1a6a2004707901f00be34d433a87631a9220cc4008e0f18e636ec3fc8f3d025a3cec2b68e5f0a3a289c6c98f309e6f04b479d856d1cbe147441987631a923cf42a0867500be34d47fc8c729adf08f41324c738056015c7cd456d9e6e408438d8d67106604b479d8f3d204a15b42f88f311ade40246dd8c731e3d15b68108e0f100220cc79e812d1e76150433a856c9adf408438d8d67025a3cec79e85f11ade3cc2812d0211c1e2004419812d1e7619d479e805f1a6a016c78f84ef0be24024798502386aa09a2810c8330ec6352433a805f1a6a406c80fc00b0001406e419805f1a6a1d8c6a4802b0cea021a804d01b1e020f2c804501b9c1e200479e812d1e76150433a8d5ca01304b479d8f3d1c1e200441985410cea14f402883eb201615ac0968f3b19b2146479f845d096d400e028900a9feb1c6c6c9cd671adf20cc79e812d1e761504203838d1e3d289e015854101c617c46c980849067017c69a812d10663cea3b1c12d1e76017c69a876310670f1c79b47639db63ad402f8d351066015c6dd80a100b2389402a812d1e763fd472f851d0ec63c7c1b18f3d0a8219d411e87b11ade101c02580471e623c046f585f11052289c7c54833825a3cec7fa8e5f0a3a20cc79e85410cea017c69a80871ff3383c400856a9feb20cc33a805f1a6a) (q (ReplayFast.packedGroup 6 0x6e423b847919b213e62788c6888df025c27a42bb8ec605d403b8561006a0e0c1f14175a16a331c0ba90b5198e00d41ec8c2507ae33443d690b5198e00d41ec8c2500560f2c65d805b07ae33442a2839f1e1105d61f78c30806b0aec0ba8cab006a42d4663807500d232ec61283b319a214bc2a9846f2032322a237c1cf19150aee01a807519760d6c0388c6900da311427c8c2508de05d46558055216a331c0aa83ef186200ac06e8c73013a25a441f897b0e3a069c15d811d137d13e6034803488df00d423787ad09f233423d6c1c1193913e60dc8175195642d4663852f2182322a0bacc8b006a05d4237c069184905d664e90b5198e05d40e081bb19a231e4309807a82eb00d4018817500aa021c38d8d67199600d40388c6900ea32ec25a8479040e123c2a28a8f039e33420bac175219230920ebc5310c2607542c54175806a01ac8408cba806b11bc01a84b3080500d60ab815906c2009c2378c3102b2055c7758c7903ae334485a8cc7008a013c6128c59037e0df427c8cbb080e31143d6805701ba027401a817518e621047a044f983ae33440df846f186200d40ba84f906b60ecc02d8b63188a027406e8c731e83276438e810305752d8e0ac8155047a036a3d6c3c7199511be0eb8cd1216a331c1f78cab08de00a401f8049008e309463c8c59037e1eb40798cca8f5b42d466383ef19561ebc7f68f8b193911be237876399761c3e1b190c288df075c66890b5198e0fbc655851b02b211bc3878763017607d41078c79007a40743d78fed1aca06e40df90bd18491d8e38790b5198e0fbc655851b005200fc0248d69184a31e43d7805b037e403a387d0b5198e0e941f78caa88df075c66890b5198e0fbc65583a5216a331c1f78cab0706075c66882f505d212d40ac846f184a00fc05d8ccb029e087c634848f210a4232237c51b0a8a00c46b4805b0f4e359c7a041d7a18e11bc61281d7217911be3b190b5198e431c1f78cab05ea0ba417784b305e612d42a981b30f5a0d8c38790c30c260124023858b18f231642968cd7055211bc149845316c626c403f8a7e8f5b43146454763a18e322c0dc90b5198e0fbc655803102aa075463c8c9d1f161d943d6876304b63f623b1d0b5198e0fbc655852902b21d8c05d4f8b8a5205646b28f8b03ea316402380baa18f13e48638cbb039e42d4663855109f2184c259812d080543261de8ccaa18f13e41c190c58fae3c8420a50c18aa6406285ec03f0131075e17a82e902b2075c0ec8037043e00fc05d50bb843e42ea85ad0b5186243040258361217a430e0ab815900ea009a85ed0bd082e103a860c41709660fea3b1c04718b21d8c66550bd882e12cc86090bd07f54306645841700da42fe0ac815501b6090420650bda16a30c4025836102ae05640378026a17712cc0ac90b98176012c1fd50b783820002858c23d00da2064858508d82ae056484650b5882e12cc0548400a1670e7c04150b1a1521032857c4c5061a1ac2856cf59068942ae1df83c7194d42a603a9010a14f1dc43cf50a582aa05ca851c33f02e5203e407810a9e27165417782f30a563c4c6d2867d058d4286295858aa13f1a04246509d806e30ac0368c3901ba01a460b5097a13a425c1d283bb196d42766518ca9075e329a84bd0971971426e1b184b3096a05440a7846918a6123c6308c95192e3264227909988f224aa84bc3a3199142561b1840ca127050434482c6a123055c0ac8361008a009a847c6d70d7d42360218026a11713b41ab8172a0df200c0a94d4985d20bcc6a4906f009a0a9283dd07b07620e9c653507b99460ef465b4c29805e00ac614429f809a0a7a6cec05b1b3a148a7bec84f092e2122761c69d184d393634586d09b2700ac6c947238b2a369201bc4f9185600dc6448c8718fa41ec60b802b03820f1c6c9871d1c1e3ed47ef88010e460d841b18c81190615146ae47239d86320428d8e4d1aba3df4647853f0a82324429986250e463232761c15702b23b0c013507b806e32246438c7d09f241ec845815702b2009c1b083631902320c28d8151029e313c62f8479144d422e0228043008232046358c4f037a36a2844c36106c60f8a842c479123141ee1dd83c120e332041f68c849fef0df42344f7d8a8615aa28ec51b0a3a32040288c6a9d8701440278c6b103a313a293c15702b21444013403782ae12cc0ac8527004e0d841fe8c2b02b2055c293802706c2320401b836319061d9c27c852b05ea0ba43038c8707463b0c10e8c6b0a5235a43d787251efa305c7f18c7c9efb055c0ac83dd113a02c47be4fe380b606ec0434ec386c6320c1b08c81190e0e8c03d83dd182e016c7f18ec30d3e1a746478c91089a074a7f1c1cb0b113b0e17482ef02aa0d5c7f1476782ae05647fb452789f2149c0dc8ec30ecd366e6cd85229e5b0ef438e871b1f6a359c7a98523191e1a6c6484ec38c0e14ac2a984250b1515be02d83bd0e3a1c6c7da8d671ea63cb464786251921149e2938c81190e15bc60b83bd005230ac761804d18d614a47648d929d87149c6408c870ade305c1de80291856313c6c98ec30e3915be27c852b0ece181c1ee85530add1d9e3b3852789f230ac028804518d6305c84383770aa6011460b805118d60fb46438029190a038c1e180010e3a3f7c649860503f2323c2938c7c89f341c46458c2b210a) (ReplayFast.packedGroup 6 0x14c635447180b600d415e80f3006a056423883f301760fe464281f5043632046b18c6b0f5e3fb402944718096320428e85451d9d0af601883f91901061615e8c83006e015484e80f319120ecc2a281850a8a0ecc72490b7185911be64483bf19010af603a803684231b1464941d39f5a1ac2079c03503a608440798c16842301ec103cc89038231f203dc1b9040e061c01b82110a9e01d4036807b0bf6428415dc425081d01ee64680f30372081c0c38c17006e01d464182bb073e01ec30390788577152407981b9040e061c60b8c2b005600dc02a909d200d084610881b9040e061c03880368423154c0dc852b040e061c01b8013033a007c17a82ef05e612d4163821100da06c412685950a261914318421185e612d410381b9030e00dc0098ddd0a56007c07985890b52144c31884f502a5061e0248186840f03cc60b908718d5074e01a82bd037211bc15d8763040e18340e9420783721d8c2c6852b0c12154c2c484f90d36143c02f8211002635220e9c58d03721d8c65e80f30576081c666846f096612d4623839f09f2074c61484708ec7154c40c823f003e01c478981b088e3015c6198cdb01ba366a0e9c2bb073e11bc25984b500be013423880131e42311c6668cbd19b6316c6568057089e074a2c6c5c703720aec237858d0c1b0f44209458d88de171c20a4207840e012c1f983e08a1f31ec0dd8c9e89f306e415d80f308de12d427c8c1300e213c46f48f21218a1ce420944f98372154c23784f90fea06c411f841489f303cc0dc811b0a5618242a9858905de0bcc76182c688e3014402f42bd857a00d2237c06d16c50af607982bd06df11bc1b7847088df30642378c22857b03cc0dc815502f6017c108804d0092004c0148051103213e43068d6f057a41dc6088c231842146c1dd8d3509b2353461342bd8372143c3b180570eca33246178ca9077a027406e80831f8e1c6c65c858d057a42a23b2c057215607046298c2d192a32643a080dd1f4113e60dc8013103213e23b1cc9f0382334a287cc43038230ea103c159040d13e6858841288e3326c0df8c6c86df07041b7446f837a070460a436f984606ec63b42bb8c12154c8504207842e02ea0c3c5370436066a079c14f02a203cc0c38157096a0564103836f07ba0f6c1ea848f00d2009c2378471096a12cc23481b918963194631844f18be0ba417982ba88df12d4259846903720ba41798c55196e328c2278c8305770aec23782a1051a236a238c4b5096611a42388c8700d24312238c15902ae01a4013847912564314627844f190111be15d87d70e890dbe0c3874e840f1d3c64c8c5318c2055c25984b502b20f6c1ea8469192a123c64b844f08f224ac0478026830f06e4009803f006e182429585530126162a079c46f007e010c02280290372061c2388c6118a63264009803f006e37c464f8541008a325401480f307761e9c6b39005040e325c80887f506de08f41568473187601748004471802600fc01b804300ee06e40de8c5d189a41dc28d8c750776289c239847906de31c20c3c2e905e60a846338c57193631dc61780ef051a32a42948c57096612d42348cc908e2113c11d89b10eca02c40c3446f8372055c17484b305e612d40ac846f18ae326c64482bb054231dc14680692122009c65484691992113c46d446f837211bc0ab815900d24244013803706c60fcc1ef809888df06e40ab8159057611bc0de80692122426c013446f82ae12cc25a815918ba31340349091004e11a4637836320ca31d422790991abd0dbe6f890110fee08f41e984128577010c02f417582ae05642878026811316ec05d405f842240ba01ad0b5198e00d402f8c79011230941ee8cd102ea06f464e4175806a42d46638089184a0f4c65d83dd19a205d4655805f18f214a41cf82bb1f6a1fec6ef42bb806a42d46638089184a0f4c65d83dd19a2332c0ba8cab00be31e4294803d073e055c1b7889308923164020811905063c2a044cccb011232ec0ba8cab00be31e401e8035073e0aec634846f1fc63272237c03500ee02240ba83e3197632ac02f8c790a5200f41cf82e909661c7438d8fb51ace3d4c1b78523040e335c2248cd90a9214b4312869b19aa198436286c085770aec02f8c790376327215dc0891976016c0ba8cab00be31e4294803d006a0e7c0a58c5911263684728408982ea32ac02f8c79007a00d41cf90b5198e0f4466881bf0112021c02f8c79006a05d46558529007a0e7c7644089a16a331c02b907e80bf017c02484b302ea100a02fc08919a20aec02f81cb09e9017e0448cd1039600d41cf808919a242d46638ccb07a232ec1ee8c2500b60aec62c81751956113c02f84b5096611a429882e903a633642a786250b12198430786c080bf1a6c0e9805e857702246688035216a331c66583d119760f74612839f02ea32ac66b8f530f4e359c2918cd90f5e1c943d58fab089a016c0188087094606e423c84f8811305d46558035216a331c0ab84b3096a056415d8c2507a6332c65d846f19ae119c2268089011e05340138c6920ca4262044d0b5198e00d415d8c25199611bc0ba8cab07a632ec2a2851b073e055c17482f302b2316401d889301121e9c0dc8d67040e31a403380270a0a0a940ce446f806a42d466382bb184a0f4c65d8545199605d4655851b073e11bc62c8089144e))))) (q (q (q (ReplayFast.packedGroup 6 0x35440b94da18d2636827d6c7330f413e96054874918293e862ec904901b205ca7c5cf1304993de62ad86969ea7048c0b24f41814e12dc2ad862b090e1a5a799c33b0d261a3471ece3d05ed3cb6191831f14813c860248dd69dfb0c8477e4f1380da06d2785cf8506913c266ad8db31f013bf618f8b169dd70cec7ea4edb84f20bda767c12302c53b265a480c314d13b0e28184ff0d2d3a5664a82a89cbf01a40d74e49814a07ca6f8c33d0da9377e0538ddd8bce144a64ccc9916fd368634685129b2f13348224c999702365c6d08b090b362d6c1808c990b9536866e18b8116fa368447185af0b821d945c84d979b2e15fc36f84330bb2185a6ecc09707cd370e36f8de49b2f2df46d08b5b0602365c58485cb0f3a3d7c3a488e3098a057c40580a90c66370c35386a30d8a36a41ba8ccd0ec9370e2c2857904d208840ce83771b5310941ff4d9796b62df46cb8da1993a2ae26cbc3011b2e1e747af83011b2e1e743a481e719ae238c262815d10161ac407f86331b3a2e4434e87650d8a0dd42368b6f08a6114477c85ed1df9367635386a10af21d926cdc633193d365e1a38323063e28dc5a98d6f8d0606846194d658172009a6b1c6831721357e18f8f829a9302a460a4d3589ae059a66dc4251a953366212840099af17842cc4cd58bb6094c30c4cd38e2a0d1a668c33505ed33360f585989997160c6424cc78866411265ec1231977135c0b24cb9862a062412e8c19055132de1b98cb5822a11b2656c31f068e1e743a48caa8ba319f42e84cab898a411a654c139058d328e404819b00860f9a64fc37308d932763ec8c9b898a3e3c8234c998f3a3d7c64bc4c50d6132561788224992703fc7b84c9182f607fa343c67d0d0e144a646c7750f35322e2e785d50a25321612e8097190706240ed45d7862a094c0ca81e7043d17462e885d70a2532061ee874e8f530eec3d4448389a6120a15ec70f057931ee19b903298f3134482b4c77862a3b6a314c0390c5131d6297901883cb05dc0f243e986ba0fa23c8c35d0f211e4e1ae879298530c5c6144c15861a3052608c4c9182131ce2608ff4825b15440964c71877a3d4a404c05110111fde03a87f698df01446ec473f86621cf439f86d098db0c3426287491ebe057474a880a98d30c5c08a865d0549319e213841298cb13242174c6385fa0d02630c4c3208d317e19c80d902d5317620684b718b7156c243839c98b3370c1fe4c57834a315628982791ee5314e13b8c16989f1b9c39e4c4da07e312e37c8de4988f134c25f84de988b176c36f8d5096c713245b14c4384ea0c541c08f69054130ee166834898670cf436a813918632044306480f813a00cc4074c2f817a059a616c4d10f16170c7d18401044214e40288ffb0cba0672241c497090530ae19e86d09853194435e4c258bb2354260cc2f105ca062410f4c17849a028472f4c15898a057a609c5e50cfe1b32608c42708012d8e21384ec951f057c513c75110621ac24bdc6810d4110be21784ec912701b440f47b38f66104a420c5990ec920fe2e187069067177c28948298e2e059a3fdc42908011ece6d9806f08191eb619d85db0d9d1d9633f8fe08ec70cf46a886d10ba63f82306c33d02d516360348f788adf12dc1f584128a530fd425b451d8a661c8a287c7b90a5e13d60c28d96857b14bc1e6807520161fbc0c2c4cd1d7902260ab815909e9021632786be806b021401a8c1680cf019c65b8cb5076a328a033c067194e0ea4652406787460e8466140358b1a00d4033839f01121d9401b4089811e019e01a84b5011200dc84e806b00ce123c0c28c891906317c64382bd08f2276a15ed09707da32141d583c1196d06160448037006a061403582bc8113163401a83f901121d9c03580650a1e425c2a684148a1f1d8c01a4089806a16341fc80890e1e00d42b790970a1d0fce294851c811300d42c683f30112056405d85c10b0e183437181550c1a1b840b9476587f21d8e2b7850e8c1b0ba417784b302aa422a303c14f09211636009803f006d15be0ac821b0175147601e851c8a1f31ac640803d0b1913e601e901c88e300f42948d64857b019420a408982b20222108c06d01b5061600f852b0b2a17ec2a685130b0e0bbc17984b50cf21b440fc8630810b03cc01a84f91906143c0428c85057a15bc6468471006e08440c24471806a0af423884f91906143c1fc8c810b1b03cc01a8159017607d410d8c6b0a5214722b7c035057a0214642847109f2320c287805b01e605642a49017071a30ac3d983f901763ed4640821b203a31aa15ec02b057a30aa28ecd691f4a35920c2c18501c201b461c41859e663242042c03509f2320c28781850a5603cc30383ed19020fcc64380311906016c25a8037213a02146ce8f2d0ade32442a78589034e01c424786968a1f0e9c1d6907089f30d8c8618471802600dc0258c812106004c01b8047189e0124635804b190203cc63e8da9190d11be05c85c4830b00d40c2847107f211ba238c471191113d6024802688e311c40c28c8507e600d2238c18508e2147427a804b008e03cc6408c4f09f230e402b8833190d13e60798035081632342a085f11052143c3fd44f5830a147401a8159017613d47d284f88a3b061415e803488e306142388c828a1f3ed427cc3f307f232146b18c8089eb03cc01a81f50436) (ReplayFast.packedGroup 6 0x60480e50ed866e09d418a86ab02aa04e487682f70ab218342e381e91e7e02f406a8189054243dc08681111192009a7b5c59b1ed543fe8638172a1fb1f547b850fba15639ca87cc151054d32e62ec8cb8a1ef0c841198c8d0b9543d618a82f70542064c6d550f38caa15cc35350f1832a19541534cb98d560a0c01e8cb921e209d463d909903020c041a3879d21d61d2487350eb8f361e747ab874921d5426613a8c7b1be204e4349868d0fee183479f80bd21322aa426287e3082e103284cc3010642172c3cd879d098a1dd43a48f5f18da08ac0ae86af0d620b9c07f86330b3616641538191213143c665c86ab21da05ca877c6df046943b618a82751be204e434186930d1a183479f818918ee0a840868111022a42342828660a1c716041314cb99972438c0b950eba1d2421c6558aeaa1d332ac50e50e799562aa2872ccab1589438e6a886df1d75423606a908ca1c332ac56c4f598246135c1a08f5902c9437e5059087152932e60b98df11aa21b7c77e8301068e1e747af866d098a1ac465c8ba898bb412406a8c5c99730c041a390df05be166c3ce8f5f0e921e6c3bf8301098a202c0ae863301fe32e485582b4a1bf0c041a383150f3a1e6c3548c6d21bb09b42a550db9ac6312a86cc60d017a08ba86bc32902cd435656890d3993a2f3a725c0d71c9543460ab82771ee5433e31980ff219b13141868c8502b9432e3bd875b02c5432611582df0571431e19e8a059aea281283bc0d320ed43160c98111054d281619e8a051be1430681a8d7ca16f05ec150508781860ca469a4f3f8272421c0d94c99a06a3cfa642cf8f101508263b8874c807b082464c803d190a05cc61286df216e309436f83150bb243046f850c3817a1832860cefd06020d1c3ce842d081a156c1c9869704f231b285bcefd06020d1c85ac79d21631d246558af4a1572a641668ba8a1370b7c1154d77886635da84cc4f90a26077c4644ccb844a182c10e4c85999632140c08ebb04ea407618090989f9731b43aa4fb580e206ca642cccb066e09d409c860d058e01b434981b30b06321475dcb4915ea13147a84cd98cc20a92665c57f0dbe1a0c3524209807a32641048a2b02e6176c19d8df119962bd41808cad1751332e12981e70aba332c7c54a2b8d9605ca3eacf85068d1b2e09c8c5e8d5b3d641a345758f3a0d2228ac5750c350a6e153880908d908266e1803c82eb41fc66b403d860232647e581750df200f46a88181068e1b4c3ce82eb05c631b20c0c321064628aa01ec6f921361454604803d0d9630241808efd068e1e747af90a5062a0604134829b1da20bdc63b820919b10a6e13481890aaa0c0477e83470f3a1d2413c8697012e0a6c64982a685370a6c0a98639827605ca0c0d0a5062a0c0477e83470f3a3d7c6368e7303ea0c042aa839f04f21a5c2398ea70d5a3aec5d484a5059a32dc3ea8a9917e63f7c0c48639030238ea356c27905e20c542aa86ad0532165410f4d71862a0bc414b821c8a2b426c36586f904ea1a347da8d71007b099c80e839f1f2a145429b83750a5600f26b8c275214a0c0418a82f703d635c41348c431da2082463b8cd910621c542e588c9021a04440d38daa99b318cc35784b919b135c62aa90a506020e7c6b886ad10621c54844c5cb169135c618a8c7705460a940ca81510a2635c484446ad8c661f7c35686af0b3e12e47bf8513032a14b401e4fb5968e172c3ce87491f6a405a84dc6f9185605ca84cc3470f3a3ed618a8c6c82eb3f2c0ba8fb520021a0c3638a0502e5425e2668f7ea11b033c0134a059dda2814843c06d0c19405e6558af2a00337c40b94d9d866e1b520bacfcb1932367436281750af315e432a86a282eb32647e58d9d0d921b142e38175210e147480083011dfa0d1c3ce8f5f202e1a8a6bacd7521173f8c50250878b8e09d4163855900e206cc2c2851d0d460c0480b88310e2a172c7f6cc9d155114765798b470642077c2e58c8d045905d636486c50b8e0c0418a8fed02ea3bf41a3879d0f3e1d24388851d0ac216142fa82690b36420e841908585e231b2841cd49044514761808efd068e1e747af8ff90d4505d618a8275058e156403881b3031231dc2c282a10c8a05d40a6908882eb156428e851303d60bdc112804702e93fb618a8301168e172c3ce8f5f1f663fb435190018b0a3cf27f6c6330cae1abc2608bf09f6709d46364d9d9b3a141428090009b3b3ecc2c2826902e6161461586830d3639cc2ef8fed1b393ece35386450d4a42947d94f6b9ed60a9a7d9c555060218cc2ef851311923dfc2e584b91f6542066048c9d15e93d4e5628aeb1ea628727e5c5e91f9605ca83fc2f105ce0bd471e507985e20b9c1515077819a009a838c50505e20b9c0f682a5054601340868026a0af034c82b816a9f9703647e55057849a0bc4173814b054940ce1f283ed07c540be7c582f105ce404280bc6330cae405a80eceb70b422bd280cc2790c61405e35686af0b421304571501185460a94026819a9af70c7c1a344f99152144a01ece3b1ce639fc75784f9007a06f46bd500f8d62334e66988308e270cec6f880d918be1c4c27850078d02029a800c6551b393fd613b80269fdb23dc16688969fc704dc0b54fe18bc2179c19d81551efe31527ecc14b02d53f562ec8fb49f8f02f40724a27861613145138caa9f6b)) (q (ReplayFast.packedGroup 6 0x3bf4005803d16961f5465c4f538caa06441534cb995ee077c05882ff068e3d443ce84c30e921dbc5fa8f1f03f6195c88547d5807a0bfc5d58efd19721f54878817312a2354461585df0ec939b687987628fab1f5479647639aa217343b14cb9807a0bfc36f834718161e743cf87490e223cb473680a902be130c5fa8657054e327c236818917c20fbc65c8a9a9e5b03fc08a815d09862fd2736c17321e2302c4a88e6d0b3616bc3b28df10b8e17d42b085e50a2619143514e6da1e20c544a88f6d05e207ac15287650c8a36946f84e6b95d6135c7a94c9183de166263ec66d0da930b62ef859891ef0e4c1f04597818635d2139c201046f166c383400b801609d4889823718960c5c0b9833302aa04e417b82430c1908de005823704e6165a35bc755210d09ce005823704e60c5c41f467789ae3d72139c2730b2f05cc19b827518d20c5c0aa813905ee18340ee80a5017a07cc2cb82ff0cee0d1c1908b371552130c3f1841709a242e4200467785fe1e6c3ce87750e921dbc2688c910b270c84115427384e605ca29fcb4914d2421c5ff4521a1be29da139c337062e09d40aa813905ee0b1c2ae81eb1e7e31dc35b8f7f20b508de0058275007a2d2c19b8c7b05fe0c8460090a522360d1c18a879b05ee3d5c3ba81dd2231017e7bf8620805343ec5c8400ba22630b402f8de50df2002c18b802918d2429417f833b05ee077411b879d068e0c7c79688f7158a449c058874d0ee207ec0bd82a1021a044483b8fd8846f0bfc3a4876f1e3e0a840bd8af5016207ea014d0ab09a200a42d585bd046d09c60c782a6846f09e41798f7f034a144a014c4d104ee09e417982f1062e1b0c66b865d17223dfc25b905b0d22111a005c3490f3a1d2437c83170676429417f84d11e3e08dc0b9800b00520bdc15081ed031e090c33b40299efe09e47f080290b563ea2014c2f1062e31f4361400b9efe31fc1a4879d0e920bfc78f879b062e0cec8908c6905ee0a94150912703ba07bc319865b1012066c18f905b1cd6398401480490086152c29f85e706b2148469e8cf302f209c41398e6d0156002c2c99008a2430c5c19d82f104f23f847c585e10a26416c2de86c29fc3179c2ae8df0846f1be413583490f3a1d2417f8f1f046e1ad40e382a69e3f03fc08a9120846f134417f831706764294361865d1e3e0bdc0f682371fc20a8407f912182ba056c26180b115c53f86852818f02e619de7f1860d1efe19da78fc3170d8642941788c7d99ae3dfc0d2905a80bf0c548898c2d22421be40f3831500be31f4855912b1e3d31f619d86f918fa05cc7b98fe1225144ae2e18c189fc30cec868865d022a133c86282a71efe41dc0ca8fe11dd5017e19d86f9062a093c85590a51ee644a432e8115099e4314153805f0d8544a61a4879d0e920bfc0f3831517e61e2c2e184c30532057c0548224a24702a40af4c2da22630b401e91231dfa303417f87d51aaa2bd46308bf2a24f2b146308b9aa2471be477e82ff068e1e743a4876f2246134464851239dfa0bfc1a3879d0e921e6c37c8af518c2411c0ef8bf30956448a648c317155202c4630815b166e03fc32e86c3054e166c6485123a246152a892c65d193d448e1368c68985b444c6168315224300f441f8c0c985b05cc37c8c2d03120c5419e815509a2170c7bf912105ee089413b80b70172009c8468fe2a2430cf417882a1021a044488fd08d1fb130b617f8efd068e1e743a486f905fe1e2c32e8c2d0152057c2618bf2985b09a4616511d8bb21b4a889d1131fa9446e5a58af718f60c840ef8c01068e1e6c7ab87752233421c53581390c1a445e05e822aa22b1b646f25113807a1b64606511182220a82884c5b70e0d41c6261815ea05f29dc0618a0aa03b19b43504175a02e287201ec175145600f280bcc9d14cd32b62c286a682eb407480b9109007a0c040ba8cad20ad05d618086ab11522b1419d8de517220c7c26286f90cf21a6433f83470f3a1d247af815d0d6203fc2cd82a7032205d43b2501d807a405c884826b0d5640746f285e917221a648178172a0af32745d3502f867637c482b867f205e41c47c54cb9883a32e2629c2eb05e2314a683c5dd1a0d443e25884028c33160430c510d83f6442e0bd82a6a2133e8401e51078f3a0d1a683c0d9209132e603f831f059a32e468380bd220b053c3068172a207094c0f3833b2203176c3d690fb8aba3e2a875c5db1aa1438609d8c5ea13302a4547508b9ebe1d242628c150d6202a42cd8e1ea03b1be487d501782e600f4389c5e90e253fb67f68b469ed73d7c3a48315098a31b47b88c1510161ac417880ff015218cc7b54ff983d60bda7d6c315032a19541514d758eea08aa65cc2cd00fe0d047d680e899270c043564841826e19da0c0d08d082500f63558283007a32e480e884104ea31ec1808c93030235d41a34feb94ce1f8450e4d758f3a1d248758fed202d324e09c90990c1a171c05e851d8a3a43dc7f6484182e60cf442080bd2115210677e8cb906020d1c3ce8749203a405c7f68c9306023bf465c83470f3a3d7c80e87491d763fe4153817b0f3e1cc43558283007a438480b841d01ce02a4074807f0ede0cf487688a914e63fac2628191054a1ac4173859b1aea21046f850ed8b42077c0fe4feb84ee0bc419e88a914e6063c8468fe31fd5407687f90ed04ea) (q (ReplayFast.packedGroup 6 0x3dc211ec4410cf6191480c42079ffe3efa017c23d227e081c485836f1aca0dbc2f4913f005e0dbc103823d047e08f41b781e7040e44fc48585a9005108fe0f3824d0ad2292c5c68327047e2f1c26b8ca88ad33eb42b44ca9949602f46548166847f401c37c9038847b081c0b9836f047a08fc127860d187313c46f8420786de00bc10382511f5916a60f383150312087c2cd80350b51081e1b7831504a20d5c373836f211606b40d58f1304a200bc2f4838118721d8484e8505112e02f40548589040e3d12845c36f04a240d60f38028995332a43aa40298bd200a2789c315206a0dba2b4c1551fc20e042b48f1300e2183281ac2511fc71b8c1ab4fcb8816124a654c30d211531de6ad82f6951f0c342628a8e983320c4359436f86de44fc8a58ca91fc606a40b9831504ea05547fc8c77031244fc4858c190272076c7e582c69fc7452c0b9913f22960dbc654818918324552654d0f5206a05cc7f18275036615746545035964a2a1c0d881af206a154c0389099018605ac5254c19831200bc18a815118320a828acd08d02d5452e1b7802f1f5a452a8aac1db0aa63f8c0db514b86de452a69bcce51a6e038c6c1514b862a0d5c8a5827522aa0b1c2ae81b300da42a43628414a133339484c8d7c8a4309d434a8520a2ab09d418a8071029604cc0d982a10a16064c6d59158a29742a479e9035082943d672f806904ea43d27f1c06d1fc5337e6728cdf01be33e284cc1c11b0d3f2e312852d0a253eb60c48315061a306463b82a10c6603fc4058f8f1ee13066262830d05e230647c0859b213114867e585209b0336041ab4f6b9ab636cc1114e6d82363eb26c0c6e31691339e1c982ba988710347bc8c35872610321b7cc431cda097c6c0827522aa452c1aa915b058e15740d9801f00da01a413a831506de30d42c481950a5a0a8a61ac36f04ea0c547b5869b1ff20a8c1078c3518910dbe13a831506de3fe47b58ec919cd3dae13a8f6a86df0dbc1078ce7186b309c06e8c34a2b7310c6c0827500e206cc18a814b0542064c10291598ece0bda8abc55d00da06ca8aaca7722aa40bc505832906aa1f2429087590ef2453c119515586aa36e66158d5109e230c26c0cc431b0239b2673cce71b7207046cc42d785ae351a8a9c0650132005406d4c7d864e058c3ac87570ef21e0c11990c90b8e31f28a8c447096d453e2e3873c9e8b30547a280e4a29b11444074833982620cc369514b82da39b214bc29705ed43d60d9855d029e0b1a736c173188639b41344fad81fe054a736d13f12162f4436f8e6c9ed73eb43434c4384b605cc89f825b1216055412e825b218e310c13a81a7021a43d26c5c30d1ed5315e0618327181a1dec3ac877922911dee8439043180100be62b8951227e2f4c18a8d8b04ea0cac017877b1acb06ac61cc38121a205646b2909c8ef70cac5358b4b0186084419482f703ba08ac63d877b18021d6c843421182b2084461c402fa27e2f4c6c5832b04ea00bc60686e30d0608d41638071103143d618a82f721ea04446d551498466451e2e386d29b17315c535802f227e2f4c18a8d8b1eda0cb47848356a19717741264f6d9696030c6c78f098dc630326c7d0351b21362e017913f17a609441988d8186aa356679e90370d9d0e461268559057301a40da40559cbe342a017c02f034200bc13a8c77031244fc5e9825b12a2315c195831500aa076c29681a714d62d2c19480c31e1230e47fc82f71b420774163822b0236432a02ac189062a09d40a882a0805f315c5358bab064e451c0c4913f17a6096c0dc8951062a07d414183310dce302c8a481db0aa600bc0f390d1043e3e042cd852b006a1f547b98c170ec209b408880bd172219b40a9811b02c63e4c15c402f97562d2c3d881b71eda030c02a806d00e235b46c08d5919ca0ac4091802f1b1e05fc362875f1b16359c2e483909edb2d2c0db80c31ed945260c48951062a0544048808d05420bc413b8f81016e009a8a3d13f17a6096c18a914586620d5a62bd13f02da2f4a2dacea11d3a17b474f456b873e15aa2d4c5b50b52315a8a1c1db228301a440f513f867e002a3eac33b0fa944f63418c2a9fb7113476045d784a6079c7ed45b58b6a175a7edc3391fb5051e0a382c6a27717648775139866e1a548935137866e447289ac26d054144ce81b87b11c4a06ba898c33d0dbe44727b0c4cd1ec144be3ce85caa25b35447ec85c7017a08c2895c3010d5d44a634a86d4a24f176436a5121838e09327edc5dd1fb5446e3a4815c8b4f169c2cc4fc780ee3f1a88cc6570535444e32b90fb822a0a9a85ccc6117e942de85b81fa992b0c5464a82a0a15701dc0a942d781ba342a01ec18904ba0882005c00b05ae315401e4ddf85fa35ea62ac6d71bc900f616b800b067600f413a8683058e04e40b9403d807a2eac18f82d700160bfc62a910715ee02c44a887490ede3c7c630904717ea12e432b846d08d60a9c29e843d02f607fc0fd859b03ba335c3b28dde98ab00f45d5831f05ae079c17f803d12a2002c1a3879d0e923cb48788b910eca16bc66b47d58bce178462a42d7801600f43ea827505ae402636b8fa98d06350a16bcb4b066e31ec341832118020b1c09c8a6b0186421c3ac8f570ef21e6c11582d7068d3db60368d7c9ebb19443c547d58faa0c5c00586510dae32e626886be8fab) (ReplayFast.packedGroup 6 0x29aa7c3c223043e02e47c3517d86ca0d84233517b8092011c15051798db243aa7eecfe91efe009a0fec2fd03f905fe19c8fdc8017002c0bf917798be05ca38cc3170e321b0a026c2a5009a0a8a005c17f001645d636e8de4a223008c00c80ba831f063c8885173862e197426786c2a2e305448a34cb9862e19443778cb8a2df13342015147a28e010c150516d8f3631347ab8e6aa2d73e146315169993a2a5a11cc1550472354262fc0d918be17a45c88145882610542128802805f0c7c1a0400b805e002c0a2817f22cf0d546f251638726103a283c50d0a0e1a5a8aec3731fa5455e0f68fe8a11f392c84751499f260aca8a3c2a10a76066a80fce4b1fd2407a89fc5370b8905160a2802f0017002c5688bd302fe05cc64e8d07179d37762f18ddca02340446eb50dd887613341b98466828b44fc606802f21ba44fc8404143828a050c013407181b2317c03881b4a27f05fc196910d861e3f8a86ec30f1cbd423e83081ab004d422e19390dca023011c02482a6836b06d41264d3f9bae02ec00d9061036b15640da4d37862e19448474cdf99be34dc06e80e11a7d017e26887070b56017a62ecc5d1be13cb63a490469e3f110c25b4def85fa0d1a2cbca690652165a29dc2a10a760a92668c5d908521eca39bc27519a11c661518537202114860ed8069036d05fe39b831702fe44347968def061202c40ef908b0a4209b426886c30b3608043b987711e96411c2558f1f06421c626f7d10d1bdd3cb6796910d8e6e1b74886511f89a21b0a886c737062e05fc65c420984120802138c11104e11cde89f8736a21710a461e508b86121d1c3b6815b211607ea290c30905460a940bd80ff0a4143d605890e983be07ea873c6e322791486290815aa11703fc885473782fe00bc39b8bd3164a2b44354830b195602c40ef87470e9a1dc40fd817b054e04440868f1f05460b8c84550e38272405a845c90b2115405e34182c69e3f09b413a854b064a2e3239bc02f22c23fb40bf816d02ea0ca439b81df0b2e3c7a39bc02f0e6e2bd23bdc1f3202d13e636985df0bca13e239bd161061e05fc01783310dc60abc1ab816d04ca438c87390e90612077c39b8f1f04da09d43bd8325065229023bdcf570a961aa43bd8a6aa1d322a441950e7855e232441950e38af61a9a7f6cfed169542e62bf86a69e3f02c4184802f0e8e1db478f910c8e6f02c4184802f05460a940bd85211e3d05fe0bf8737217237bc05883090cba002c5928bcf177e077c2618c610e8e1d343ba87712042438c52580c306521f8c2f78230a1c7002c18480b1164a19745df8c610e9a1dc481084d10e8e1dd426181df21c61f8c2f7822ea1c70cf40aa80bd0c1a2cb43f650b98e6e42de18b90458db24422796c00b164937be017800b15a11cde0bf873699cb36cc0098dd697fb17642148df110061032453ccab21711cfe7b7880a8e6f18cc017800b17a63214568461d8c3a438c30b414784ea051a14cc4cd07f509ce645904882ff05b40bf82990e7e09cc43f873684e71b7419881df061e030c452876d061202c413948a586521dd48a382308e7f232439bc6dd19521cf2394c2750e510a6632d8649061e00bc45486dd0e7e1c1a0bfc16d02fd078639b810a82ff18cc01790e719ca05fc0f081df053229ac8ae90e904123faa14cc02f0c6633940ef80c306520a64605915f0e5b165c39647e184ea31ea396c3090e5a1d1c3b680e718c2411c8108417083a2fd425c859b208a2f8235bc1df016232ac3a3874d1eae1dc484387e117f90a663198c8483e70ca406190f483c300bc57b802f143a0ca406183310c66202c412877506aa45220bfc02f21ce18cc67281f3061e0cc41ab86e302ea05fc13a8c7b03c2077c642915f18020c2484387550e921dbc79690b683c300bc57b8aeb18da1ada0bfc02f0c6633940ba8329018605fc0ef8c851816457c2cb872d0e8e03940738c6100ee105c20e8bf517c20dcc3d883e082ff0ca406181b90c6600bc1418af7114e2294562830d101620944178f571aea3d2c735816303ba07847b88c15024203bc05480af0df642743af82f7030a05fc14c8def1c4e14b415881db228238e2873c1f31edb0c3c1308e5e990b32146554e5f86621b9c1ab461f8b02187a290c20903f507ce0b6802f22c209940f9830f0a42397c19883570dc605d48408f6ca0af415c5624e5f861e09d4195915702960a82672cb4b15522d1c87384c5061a168460cc75118311486017916104ca07cc18786330662458c0ba80c30652397c13a82a102a2052c6728521058d397e88f8e5f19c905d60ba8a6aa2cb02c47a2516396963214873515784ea455c163515b8656456a672cce51afa06ec6b651618662456a724ce4905ed457e0588af6a2bb02c450e511f953629cc87ac1df223e32aa2d3c5cd0b4d07ce017853b03360054009804921ea0a64187915b04ca427417b81f30a0e06ca290c5211535456e373911ca2ab2d2c55490e7229702c40ffc74d0ee207fa88fcd750e8d43d619581ae9953177c654508ba23e05ca838c2ff20e140e63fa84149f5b0e4c247405f985635442aa805e805f3eb4017800b1eba2f427dfc6dd06ad3eb601783151e271b7441f4d658da61b442ef8da09953179482d4a038aa616222d4c6f1221115a62498069140500be017833106df0cf40b9423f861a)))) (q (q (ReplayFast.packedGroup 6 0x318a28ec33502721a0c30686d5034202f486a85c70a390a163a3874d0a961dc416f828503f537ae0ea86a69b031b8c6f24d458dce4202619c683186534fe69f8c1902e534fe02a8a9b098a29cc82387490f3a1d343b8874701621aa40058a81060a05b454386cb14ee0c840ef8341206207ea60cc0f300aa2a6c11c8a73229629cc65587471bca282c5398a77205e0ca40ef8d7484730cac11c8355204a2a6211cc311065645141ab40f3847203cc78441ff809214c40ce4175817202dc0138fcd04f604cc79d40f3847207fc7c6823906aa0d4c0ff817500aa1b8c6048c1903ce03cc7e48b9098332e8439781e70016166c7c4821f015201240ce85310a7a30647a280e700ee01fc20b85f30bde42645ef83df08163aaa60cc0bd152f17a4775475b82ca03fc08d90aa86db35140cb8e3a847337940ba423381624072117c2f3030906fe0df8e6883ff05d40d7c6e71bc905d60b681ff02ea09941aa80550656002c0d78b8112a22d2c6058a6b01861f2460090870eaa1d643a4873121be2fd4266822f00fe2f841b98d65084a17041fd422f899a039407480a9082e10741fe837317c106be02a832b03fe05d41aa81af04ca1f241178233182a437c054835506561cf436885e50bbe1a344a68bf30a2613341bd85c1080508ce3a38f570a7d08be1aa832b204907ce11982db045d06ce34481412152124a0d7c00b204a2dfa0bac16d03fe0154005823902ea2e045a58af714d60c140f981df01860ca46ba876c82eb3e340d7832b06ae0b943e481b302ea1adc57a41b38d0606cc11a41af955206bc2d08b4684730154195833f06220d5c11c83519f82303211cc05506560c441ab81ff04722a5c3718a690652030c18684c518120d44054909d06da3dc486f82e10b2f2fcc0c2853e86db1d1c3a88597106207741b642e1861a131435487550eb63d7c358880b0b360a2c11181dd05c12a5e02a832b062236021b6cdeb0d6108e6195831104720d5a1a8c30d098a30543a3874d0ea21dd439888310466039c2f786b0842b166c1ff41ffa2b601520d9c2c70ab204f40d941f382fa43d2038c1411c810156005805505ca0b8c17c82e903e62a0454181ff02e62a1c18d82c9063e01c4768821506821e743a490df15221c4c26687fb04d101c60ff805502e60b9c1718071218d07fe0f98a9b00162a0402a82e705c60c441a9835114e60db40589101152e168460c81ff05260a3c6e28d3d008e34fa0f9c05503e643040b9800b0e260c6a8aac37b22dd43fe2968668a18301540f983531bc932f621d84cd1ee23dec40541f383e643fa197cf711c7e0ade149880a8483194c35341f380aa002c188835103e62e045d582cb218107ce02a831106a20d4c1718e73001644740b6832f05962c2455c81f3146d01560058055197a2a0454d8a83060e09bc35484c50482455454382c9063e00bc6dd879b0f3a2a442a587491ebe07746558c150d620adc5395155865a0d548a5903514e5452e54d91690dea2a6215bc0a9056d45163718a98a1cb1c4c0b950df860a130c084815c856f166c15b50b5a16a00ba453cae3177e45ac4534dbb898a04246dd4cbd997a45dc1204ba1861a13143a48f5f174132f6120805500160cb41aa8cbd17022eac165903521832e0457b915f203b05f469e81971c4d32f602a835504821b9c65e8f8d8dc6420265ec32d206931f61938cbc98af0c342628747104a2e8660a8f8d0d61090612090fe94831b7c5bf434d851602a42cd854b03ba088a120c055069e40dc79e86d48473002c3718b7e80ab002c02a8a9b04820d340b982390016461a1a6c32d231a0d5c128916914e5090602a800b15022a0c1378a9b0d520c1c1b68a77064a090454382c906821e6c3ce854b0e9207747b88c15021202a45488e7304d216ec15bd16f044a0df41bd819c848305b4120805514ee2a0c8c49145069a2a64505832500162a041379043152a437c09187570f06407415b424180aa29dc1b68a9b098a002c540830723122a640b69145069a097c82190df0eaa1d247af8f71182a03fc148810901521acc548859b193e45bc35086a706f619fc2c54239867208e46a88c2b048218b43068131050101566f2805483ff02c40ff8caa8363002c0d8432f80162d4c5d38ac521ca16840be914a83632ae464e8b7c835f002c5d08b0880ab0cbc0059185036206bc2a984ff0026067471f8055037e3b6204dc05101350cbe5208bab00162e04165832f069a05b462b432f96960d5c860832f22fd2906520918a97432aa40be91549483462463e914504be0d340b6800b16a60c1c58b8a41231e3b8431e8b9b1752410c35086a7174219fc84387550e923dc407f8c9f08da0dec2c5518f80162d4c1838ba920862e8484387551f271d247af8f710522202a63ecc7d1ce60d346ac4d8f8246135c15b8f9302c931f600582cb02da2c2451b8b7f018631f40058b090186363a63ec34d20862ddc0918c7ca31b09641968356a31337948c4436d80162a045398a7715362a0c13781df061632ac19286a906d9462e8a2834d223a09928c4c00b206e06c42a9850909fe1a94331473f86021cfc1a0518795022a1c54182c91ce546168c28b53059e2e328c2c2cb059a2d6a3bec2cf1ce50a563be829498af2d2c5d58c5714d5460e3298512a30302a460cc4c5061a306460a517f8186) (ReplayFast.packedGroup 6 0x394108853f047200960d0831104a2002c0128b8111c628dc5a98c571eae31f42c88b77172217a43458e4d0ec100960d08331062209447b38c0d0b2206940f3800b18ae3d5c2cb882f1e963054054909d1f12087417b85af0316009473585128b2f0c1464b859b14d225345d48cd718fa144c5ff868b172114fe072821103ce09440bf421181ca0c44789821085c30c4412d8356842305b460c80e50622096c7b38c0d0622096c7b3800b16fe05b4188825b1ece2d241868311042230547b880a9213a31e453482e10b2d084663c87471eae3b2429f821117e53e9e2cd82209e8b3d1425b413d827a0b1a7c9cf8f212e24ba7c7c5131b42179436a42e186520b827c6c5c703e53e1634a8e409eeb02e410e4f6786623f8a775c62f08860a0265ec7491ebe32f23e4cbd10f922ea275dcc15170139ae13f901e9c9b079c0d2824b0a2616bc2cc427f84fe0bda012c511004a0a02108c211030935ae16381a705e205d41114d4585fe0d1a69fc39307c932364538c0c98f3437c7c78c7298a30d1c7c290de971b32340f948a5914a089258bc319107d2bae0c5809103b52b1605e81f28f47229c3d14ac3881205aa554c8a7225d0216267808494970b7c11642398472039250ec6ef06ad0a5608482949153055426884b71efe1e2c2e1843f08ba3e8c452c0b9016e050c8ac435184f60b1a072c35101ca45d40b98c5f01c921fe2db86ba8f930b245bf4781812e054a3b9c13921851db638387648e670d848888c788e0f134439944f9827218320fdc32d1f4d03961a880e503f61b740b941fb86a207ec55480e5143a05cc198831300162ae426887070d7e16f43b687550e92437c571864709f11db68438aeb1c9a13e20fdc0e503f605ca399c5bd0c9a1aea320c33722510fce26887070d7e16ac2de864083f702c418483510626039400581fb146e2c2406181df0dba0cc445282370eda40820fdc1fb06a20c4c36e833111921b4c36885e50bbe09ca0fdc0e506a20c4c36e83310da61b442e385e50bbe1ccc0fd832907e51cce06183f390fe09ce268862081cb0d440b680e515520fcc568832100162ae4182834700162ae4454879d0e92437c2688ae30b6e055413943f381ca05b40058ab906a20fcc7c6828515e90fce1a8816d01ca2aa4568832100162ae44548d6b0f3a1d2486f84d115c60fcc05490c7067a055425b843f027205ac8ac837d1f460ff42d585bd081236846f843f381ca0d440aa8aa902da2b4457983211ad6002c55c879d0e92437c57184d1096e10fc3cf873104ce22a48638335027234f40b59159017a012402580e71c4e398420e83f28e5b13442db87fa8b27193c35d427388521fec1fd84b706fa0dec21e8dd704e50396072835104631b6461241fb83be07ec56140e582da03940058b0916b6431c19083090272183405e83470f361dd42c940e582da099c1a880e5164a08c4235c2c916922c5c142c6d7227908c673986d71691080601f815283f702c43a4846b0956411a072c1df01620c240b6826706a208c436b828506420c945e78b8d0e5a04e430680bd0402056c07f828d03f61dcc39990ab01c908060ef80b106121d1c3a687750e621dc407382010bde07ca396cd3d027218346eb8287807e011c0a9428583be02c4184833d0e5a0a1c3a6877103f60a3414287811fb10a1e0588309208e056c25582868f03077c3a38775222d1cb60ef830918fe11ac3ce834717a108c60ef80b1061235442e3823106420c945c6872d02b604e430680bd03e61ddc3b781fb051a39ca396c23106420c945c68d510b8e077c3a3877502724362118cc2b0cda35442e381df01620c24396904702b612ac23587770f021e7411880bd0c1a046c09c828706823d9c5c6472d83be0cf43a3874d0eea1dc489681fb050a0a341448c7f0a950a1e14682871eea07ea142cdc518a20c0c142446b86121d243b7872d0e090d4623583510ef745840b9472d82b615d614481fa86a311ac0b9857515ee302c2358a6b22be1cb45a5833f06a23792396c1df01860ca4396457580160c342ba8ab90ef62b143e48a4b035e2b447c68dc32169292e3e4846b0aea28743bd8ac5064e0c345258ad122da0d1a525c57515ea36043e4c46b0aea1dec554817315ea0cc450e80c3158a0c9c371914f208639ac3ac877903e51dee23590a30aea2b442ba86b715e915d623590a319561d1c7ab846b0aea1dec8b08a4b171a31f45e3904117a11dee869877b1b0235146f2477b8ef63fb22bac46b0aea456c89d8bd08aeb435435b8d450f9215d46f28fec8d6f0cdc3418b1e8aeb32ac3a687710162077c35b8fea88d711ac57b816d17a6457c69f830900162e042ba8bab04de0b2418f8eeb0f361e743a490470956152c0ef8c5f169515d61848575068e0c840d08b4a8aeb0c243ce879f0e921cc40ad80ff0272054c7e3860c88d705b469f857508d5164e0ef85928aeb002c8988b7f0aea44c475d8bd105922ea275dd13117a2068475d4575a2623e4c56890b10ae93e4e65587490f3a0d245e84f8d958a0b245684f098dbe44f2453c30d1f2514767af880b0c661a9a235c16d1a7e42040d8851d1e120c34354800b0636055419e90d520ae0c7c1a4826f0f361e746dd854b0e923d7c45381dd1ee2202c26682f701fe18cc2358f45887e10f41404f09a1aa0b2482b4eeb863e)) (q (ReplayFast.packedGroup 6 0x5fc2d5870082ff0fcc3b682e30da103de6f2817f004a25fc4d189b506621b44336873d0b8e30644e282cb04de0c9415a87850ef208b40f981dd03be02f44c9831101ee25bc1378a8713de410c4fc40f782aa03dc0b54c19804a306263fc4cf151a1afa139c30d0e923d7c60a8c9701523e9a0bfc73d0bca177c6f2802513ee268c60c89c5136a0cc4368885305c2264c0bf827313f505fe0ef8305064a09bc35484c50b42152c8148747104a05fc1498f7098333ea44fc4273862609ca409c52b1f290b5e4098fc8833f31bc0cf853707f503de07b82f6857f17cc74d40f7857e03da02ac2d71b31009602a8173004a06e46dc48c98042007406d477d9efe3652326c42507f60ffc2598ed085030b3c5e8419d85020bda02ac19d00a90db62df81b18c9a1af2079c28f051a374202ac02500aa002c0799185037209ac73940f380aa05cc61586931aa200940dc81391e7e092c306405f82aa017a02ac33100aa0c4c1ab80f3004903de07b8a9481e706e46f2826480ab03cc0b980f3183209ac005802500aa302c57b836d17010156079800b004a3064135805515a21df455c405598320154012913d036223246044c198372009254ac62d05012a1e1938d8e81e700940dc80f2950705f45434a77899e119a520c5330cd1287632b9012919305f46f0419d962e067214ac399092506663198294832f06640cb8c6f22dd0db60be902706da16848af419d804a0674079483f86260cac50e4723862602120cec1b90339085e10b82668d67110425b45218cf61104246446b99f633f41d78cf6869b077c181870482ff0c1c359417589fe14dc29040e58eb21de4115402582fe067401286df153100960ce802502fe2a1c1a68a0b06460bfc44b800b150205d419d80e5068e1e6c3ce8f570e92437c5488b910bd211ac2e1878b1c9a324432c8647152a3e3c63e8a8288d7436c6268a8318fa2a521a6c1750e2603920bfc02502e603940ba81e7049e05fa11cc18b1ee9088618c82f6833b37940bac02502e600940ba8a8714ee0c840058a81060a039411c83470f3a1d247af819d15361b5c54c419d9502437c5488305182a325c054859b153245bc36f837b06fa09a40ce8220847305d4072834d06322a6c1738d51067a05540058a81060a00945438a770b9631e43ce8a910e923d7c60a8c970152166c11c434d984a00940ba8a8714ee002c54080e504d20d3441f8a9a869b0c84182834d0b950ade2048400847313343918403026e05a4098837d1fb905d6012817502e5084607c84b6831b0adc7b841758422039411c8025001605d452088c882eb009410880e504720c6417c82e305ca306412e86df02ea11ac2dd800b0f923bf41a2879d0e92437c0c68bf288d700940728239063209745e98c79177e16ec0c6c4cd08d505d609c81a7058e31fc36f825d191a25445a5900306420d1c3ce8c570e92063486f822102ea2fd2646cc8d0f3a4222646c7491ebe305464b80a9129a166c110818d18ad31fe12e890b17a6400c63c8c57177e06340ba82209833009410880e50472232618c86f9218e0b8c17290e28e472b0c200453fa27a431a108c23901ca0c6410890c688d7055421485d90c36160c62e4239804a05cc60c823901ca11ac863800b16120c84471833d05fe14fc41f85c3068e1e6c3ce87750e9204e46b58e6b16de315c261818d1b3e057a29fc3210016238c17f8b810a7e0d1c3cd879d0eea1d247af8ebb192e02a42cd8223044207a40c6818b18ae050c735453f801614fa235c46b218d0d36354879d1ebe1d243cd8c151ee2202c1a68c9688d70cf460c823901ca31fc464872308d60d243ce81390e9235ac86f8b368e4731fc4648b4b18f22cdc391868316911c8e09c833d1be20b1c0d382f104fa05d411185c10e4531fe0aa833d05fe0c841a3879d0e92437c63f84d1050a3dfc09c8d6b17e531fe17f8321068e1e6c3ba879d02aa04e43068e6b017a1a0c84d8c8d18fe3f942a54c19804a05cc012823918310a5618282949833431c60c87731be535ae3c585c3107e196462b8d6a9be7002c5ad8b2517a631e45df8bd10d0637cc45387771ce304e47354df38d0635f473881691be63904733847b178d08e6012823902e50a5614a90de9c9b1e2c2e186c50d2233345464cd7866e3e3c2ef86d4847308e4072800b19ae20fc36b8b7e99af039411c8cd71c9a3bf4182883f0dae0d1c3ce874921be2fcc66b80e504723934005815509a21e2c2e1833d1e8a3b4426884b708ba3e8a726ce4d08d60d243ce874921be22a459b4ec98b5a16fc6d04e6b8c1a02f45624e4d86420a14182834711521e743a490df17e5335e11c80e5004a20fc36b8bd091530cf44544c578d8a33346d04c19850a2f42562cf8d1be1292e3408e408473009411c8172914b1a0c36a4239a18e039412e8025001608e45c08b0916b61aa41868321068e1e6c3ce87750e923d7c75d8c970152166c29f86f90d0637c42e38a4b0a9607742cbc1c7044914fe89e8b7e8473039412e8025060a084437c86831be2171c11c8b4b17a60c841a3879b0eea04e4562860c8473039412e8025067a084437c86831be231e409c82c7038e0bc413d827d0bbe0cf40aa8f930a0a17044524211804a354489e81390c1a02f460685c7169243dc5e84025842245d4072821104a20cc429f8025206a) (q (ReplayFast.packedGroup 6 0xec47698ecd07de0fb42038d4700aa3b746cc802b00ae020438e8fdf0306075a041c1d91ce5000e34e80031a16020c0a78e0c81071a741b48ca10006342c2878ecd216a3b5c34d8ee107b637541b0854f03a2162c034820d0a923b7c15c85d11c89000e1b4869d0a9e128c70680590006351c015808b0106364c07181b901973b4c63a8e7281171a7476b84a31c1a3c6c766847900b2022a001c69d1dae128c7068f1b1d9a11e402c8e3f0fae36641c587b50f6e1eec39582ab0e4a020c0008003000a06e4065812b04520ab481b47d78d3a1f5c7394e3f8d3a0da41f78ed301c243d4739405580ee351c02a80e3080e3b4a0ebce3f03ae39ca78dc69d216a0da425183cd00ee3c6c855900b1942117a6eac44908a2402c0278dd489471a7427881cf1ce50da634e8e730d3a3b0476b869b1dc20da46858c710f5e1c9401890d909463b4c8718e0d00b2020c07090f58fae3662871c1cf09e1128e85a854f0c26128c7edc1cf0b15128e34e8ec11dae1a6c77083691a1631c43d58fab21b23f6c1e885851d9a438c2514369a1b21a7434d8ed71fb63b0477083691ce5354e1ee8d5286d307641b484730f72438c7664369894614941b450e388f213c470650d98d3a3b0476b90b50a9e0e7c1de83b51a163b4c7398d5383b2354a86bcef707463c326e9c2931ba543566f28268a1a70c0487e50c3892e311a860c7f51e2d3f6e7ed8ee0a17b1d2411f50b58d3a15ec3418de5206d42c600d90bca13b1334233509b8fee1a243fa50999f5e137274ac31503123a5284bc6f52171422611f8f9902c9404e13a901298a709e46ee8c529f370c042d08f9b1bdd41ae2db906a87e705541f98d51185616f42d590858bca1df23b6c6d7045a30ac2d5876c82ff1b5c0bf45a9862616a2840cc970f411c8e3778722a0d71bac11650698bca1032831c5ab0b31415e2de86590d85412e182815ca06b04548924ad585fe2b521b6c31906d93b3e1938ece9923178c648503185ea00d42cd82e90445074e25e81d288c70bfc231427f82ae09fa817cd11076e34a2814c30b0d5d409e184815ea01b05048065025822a4462810c2e3058d2b561848ad4a03f407448c8497122d407624d849d1255118e231815e9c2b043470a40f581ea054a7bac52f1ee936560618d94a0231d2460a80a9062a400e84282229b3b36744b050018186435a7f6c7e909c1006e00d801301753fae50284e09fcb2cf424b8b449fbb2f1424b8bcc9fb30c8c6f74fc783e21662103c51303d6081a7a6cd111e9a34a27e0c5b722e53e9e184815c9f2712fc6684f8d862e1b0a7c4c2ff1caf0d1c72b879c95ab0c3456a43bf877e3bc239bc1550e6d3de625f87e29eeb012c8054f459e8a3be41d38f0e9ee33d146888f4d874a346a7a2c3b3077e3b9270ac4431c293cfe1908dee9baf14bc8054cd185fe2822651ca5d092e298a621c31720b61b0a3d9c4d107f5185613b827922a102562ec8095209116ce17f906c812b310c04a85b30c16185412e84cd053210041be8dd68b6710a462180950dbe176484a8f45099a103403785b31e7e3d3466887b317220bd401a8ca30b36186a7a6c5d902aa317279fc5d9081a3d1404a84cd0dce136479f90009947176430285770b32328a7a2cc43012a1b9c26c817302d2025c8354e5b8bb24122726c5371041385613b8e149bb30bfc6cfc323068d310e37384d9188605ca6cec99b18fa268264cc65f0545005600a801301b5310e21485d90826176406a80d9188532367a6834698af3c1479283b31a45310e64c8e451b39291e5278d9f141d025621485d9012a4122502ca4702c9080e26a820302c9025637384d9012a05ca326cda10da9169e13a8e5a8a2b2b0482989bc812b176404a840c855305a40a9420582220434846409581aa036419e85150c22182c36c86df040a02542d98a04812b09742ec8df10ab602541ba8fbb0bb237c406c833d212a281434681c720f2169c289409587fe375c04a9062840b17646f8855b01b20cf430590950dce098c18a820505520ffc301822505e207ac3ef82a28553055405c8c8d1da108160aa833d062a17646f8860b212a1b7c61a864d06ea0ddc62b908d1886393413b8625040a0aa2326c3ff0c9a02e464645158dce14542a34ca380de156c289868b073916ce2ec9139066e0e7434986d48a2b0cf428a80d9227228122c1c2ff02bd14562ec840d1be2156c19e815500de425436f839d0a2a16cc18a85bb0b06315c05c86971c9a423413c862504160aa608682a88b671764206806f1be2156c1ce851502aa425436c86df0b661a5c31586251e8a18142948dd90ab61a5c312806f073a0f9c65190f89e8b40442c14d6b9ad62f2a2d9c5151be2156c3468f448a2b16cc28a4f458cc2404483385838c360ffc2c18fb69e830e7428484469e7f01bc2ad80371fce0e72789c10d0222392a75dc13b091d39ae25e912a8f673d043d94e4d8daa3b6c7bc4df3a0d227aa6f0c50909fe1982669c30119a644aa6dccbc3093a2ee26cfc2cd148536561949074988710b46214d8f8e2a0d226b5c497178533de26a83232095336615286250a76336264bc79909c5323613b908c98330bf4180899688ff134c23f4a878a22142c34b4785a1be1c067cc8c7c8b27190c8c143f3899e1c0435d86c1151a0b8c2f286d2845b133c2c9417f9826) (ReplayFast.packedGroup 6 0xf449b850b003e1b7c7d49103036d00f6857859b10160d8c1b0803d11b60a4449b86df0b023b3476083a51db103a642490af0b36202c31980ff082e10c449980e911223a5446d8291126e20d41a48902906b0c4412d8f6681d3159403f85f901d2171c05e90728ed710c4271849b105224dc40f892a855705dc0bc87048337105c218876b093a138c3f48f5f101618cc3a4823f01fe1fac38887e71eae227463c842911ae20d4155819b19561c7442a419b8a0a006444d88ad061e0a9c0cd82551ecd20d641c830f1ebe202c3198749047e03fc1b1801f004605b406d82a718da105417582750b8e2194431885b107a20d43718c7d2086213a431c4311956218a432c8cf117621a43718c7d20862312431c36110c6255444186e30186368a431c5f90aca0da4432818910c520e641c88e5116e05b4436836986520da246bc4310852105c3b5849d09c61fa47af880b0e9208fc3f88715113a31e40b98c5f184e22dc2e588d6984f05cc62f83610c6603fc61382a5062a099c73c4c278a16007c13a81b691c70c3c2e8489d98f2105c44e8c270fd2138c4714431842a20a4218892f0ed731e4471443188621daa653ccc309d6333a414c36106ca3f4c8678ca4903f0d8c1b2909e842b085440f876b098a329c27184e1184e13542698cb1084a20a2658c36306ca21e475d892a994f1dac1b087e90e923d7c60a90af0152166c6d4442d86c610b4653487d86c60d9443e42158ed6109410a4ca5899a45f258fc36306c2161404b83e2842b2c7c40f89410ed60d8c1b083651dee3b8c10a8ef107be1a7477a84771bd224f210ac81f06c23bdc58f876b098a329410a84e0994b0d8c1b284d509a6329443ed09f10f932961b1840f01b20d8c1b083df0b0a15fc8118e76963f207c4a084c5129a2c7c6528c150e921fa427084d509a60d8c4438945081e05a48324ca586c6207c1b08b1f1dee0c3426280a907fe10342cd85c70bfa20344aa4b1f884a1daa4a0c94109d6139c58f494186c23bdc652888c886310c44a0481f903e1daa650c0970b1125062648ca0903f105c40f8ca10992238c63c8829125d238e429800b11c522362748f7e903f105c1b0888d103e085610a87e8911b105c1b0836307c222340a79064911b134c20b8363081a17644a0841f109d207e20b836106c60f7c26284df103e22342bf8829123732c448d89409963125c499891b883e3df2446c81f082e22344148936911b430c4a2481f882e0d841b183df07c2142c2828365091a1a0404b85890bb230d23b5c363111a246c421876b082e107c653891c8ed7223448d84c506c61dac27184e119621354269891710ea246409d8eb48ed722341b087e90fe21d247af881f0e2a08fc40580ff0c6611b448b889d1de21dac4904d0b86c208563a48f5f182a42bc0548214994f1764206489d8e923d7c11f8453101522361b0836509923284275888d122e119c8678fd2911b132458f8c27199e3dfa3b5cc7911b2246c1b08eff194e3afc446876b09a6246409d9064911b1b8c0b9476b82da23f442185cb20a622f444e876b0702223416688ec9963112425e881f203e1fa427084d520ca04ec43a4ca186c2417c1fe859b18eb02a45474c27889a113c8664b1f86c232c47bf482986c20d94266846705320ff4319859b2301207e7af874906c2202c11f863301fe114423689168faf0d8c1b083c307623b8a3ddc45306e11ed6752847d1bf51cae32e90128e3b0c2c2d084bd0d610aae12882aa8cf71a6429986b51b7d193654c8c090aca2f7a309c55b0fbd1826028870f0ad907261868f83215d01a60348043039202622e8c6f523190da620f80c306d1128e19184d514f90fc618585a103a50da626a84bd10510af626a81d285570c445d0420d866619320ebc58f216a153c2c541838f3a1e843a48f5f0f32020e385880a81030cc458f405580aa074434e8081011601540e780828117022c1068d208107015434e839f0102075c04190b50a9e0d8c1558c270fee01d433d8689090e207c28984b707e23242041c1cf1cfd0206040839f10060af4027c04f008a054a040c69d00aa07440e7818280ab1a7402a8081009e01142a7839f010631d483781839a0a3a341d88ea681070e7c837808303063c5c1d68f2883070ec41e18f0c810734c469383a91a41020602a8019216a153c1cf858b0d3a020c0eb80cb0f7219ec3448c8b040e104c28980810c12324400a816d04c502060408e9b1cfe0ed486040cb81023c3477783b51e2d020e85a854f073e162c34e861321363a9c0418e8c80ab42d42a7839f0b161a7402a80cb03ae184c0c18e7f05570ef4753420d9dde0ef478b4183a16a153c2c586130305075e0eb8d171a620ed469341d783ae0f0c1de8ef683af3bfc1dc8f2881971a742a790b500aa032c0eb82bd1e2d075e1cf90b50d3a153c02a80cb03ae0f0c10690b50a9e162c34e84291d3508362a7869d18ea0af478641d78d3a0af469041838d3a3412065c39f0b16022c06583a90762349c63a8d04819734c41d684291e51022e0458d31074e3bfa045c3a30762345a041c3a31cfd02060408eff07423ca2040c3830752435a02ac39f0e9d000e85a854f0d3a3b5c6508369000601540408d0b0a1e3b341d48ed31aa639ca040c54f0786032a02ac00306d21a7476b81b9073e153c0418d0b0786)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1094492481f8ed6006426886dd111a10242f484251efe22f44218875018631223dac3131f7d1dae00c876b1242142e1b183610a151dae045801f0335142e1f0850b0a0a0d8c1b08ca107bd10b6187835681d312fc42a40cb89a2223200fc019103e032c3b580e902da007c80f842c803f2c7c00f4453a132437a00fc89901d20cc4065831306ae007c40c873c81d3032c3b584bf1132006440f84531256245c48182ff09a62c7c07488910fe21c5461d834711e20c8c89e887888a7032c3b584bf1132006440f83610f6a246480f88fd09a603a477f87e90e92437c7a1845311b11ed6065876b097e226440f8b1f1116241c44a8861113a1d243ce87e9187603a447a913d0f6922761b090df1e86237c228844f0ca23c0a445c49710c1114e22986511e71218644c8b1f0046435475340cb913200f440f8949115a125c06588a11225032e198881f007a252424b84d3097e008c065886109ba1f9c3f48f570e92227482a816d061e22cc4458357210e094446948ad807a207c4a484bf11320d841b2893b0b1623ac2668fd3111a03fc445904b0e8e3d5c63e8fa911f5226601e8019103e0d9437186d71292244c4928b1f1132228424b8623127623ac16783490f3a1d247a180ff22b9228600c803d124a2c7c40f894909a60bfc25f8a091a820c7c4458c3311f5227686f88ea90ab0bfc251442d804610b448c8875122e210c26984bb09ba1f9c7ab8c7d210e23b46b188bc885b10b442a841b123910b620f84191085008e21686df0045225e19d90ca804740ec1b1801f0046225a413c8270689226e04a911c885b220c36c842d067e13647ea48978bb2105461280da911b05547bf4883807a2572429c33d208510b62ec842d189e006447e47338632386a0cdc19b10a61ccc36c8b1690fb0b8c88e4459a1be3cdc22c4853929a00f44a886d7004a214a436c30f1fad21a62688d3690cb1944431c3170549216e13a8337202d213e3a49122909311b4331883d86c20d9426784689073062415348299f5e138a40bc41f09c11f5e3f48f5f18e503a626f84e1203e0d8c1b0841701d2246a3dac4d509a621f2311c6231276257424b881f1291188e1b0895d0b17195c65a42158116242c00c821509a2244a24cc16f01b50e1626586db09d9073621583de8117109c1b1840f212a007c011816f0bd2036a033c7b51d0500660338019039a1264045836106ca05447e941cd86c60d942c5848e833700f44a840198336022c0e881cd01160e7c00c858d1d3907361c283a50116066c1b081cd1cf1162e0a7808a870b022c0cd8363039a3a0a0cdc019003e0e7c04c808b873e142c282836306c2066c1c2862301161f5c2c5408b86c20d8c1c28623039e022a273cc97105d022e045838506c60d8473c83a71d05022e1b08363070a188c273839f0a16141440b8587011601540fc883910c5205e1b08363070a066c31187d78c1e022a311cf4507620f1c1de8ee6870b066c1c288170c1e1f5c311481786c20d8c04547d786c60d8441e83a3075e344a3b5c64f10b5066e0cd876a8c470d8c1b08f4c870b0e7c285836306c20e143118f71109234a2311c36306c20e14285839f10520e8c1dd88491a390e1627387d708e6218c1cf850b0a0a0d8c00f83611ee234a42c38385055a01545c881b6870b1414285839f06c20d8c7b88d290b0e0154282850b073e0d841b18f711a52162c684884f105234b429287d71a360e1469786230ce6205c6d6863f051e072c678485b86c20d9453b484f86c20d8c0458d2d1052114c674839f0a0a142c1b083631ee234a42c387d70d3a0d8c68d8d2f08fa052c67547d790b61f5c4278f7f09a200f44a4484f90b60d841b18f711a521414285839f0b0e0d8c427485b89ce216c431cca50931216e282850b073e0d8c41483a3077634742c3884f86ca01542464499a03a24f424c892e909307e4045483986c60d94246482986c233d41cf85050a160d8468883631a1a0ebc7ed8d1289cf0d84414819b10720e8c1d88c1b09cd20f668683bb1a3920e6414819b06c620e460e84e6907320a40cd836106c641ec27348298fae1dac273c36509cd1dae1b183610ed6344468d83a11a451dae1b183610ed60d8c1b08ef1074e3c123ebc36306c241ec610443189aa0c9c7f540e98afe0f7a065c959083e218201ec431007a019e074836306c2032c033841709d6329c1d18cbe81970d8c1b08365111a032c273c4e7096d03a61b1836106ca250420b80cb09d2019c25b403d86c20d8c01e80e90fae20a42188839076a066c1e08ee703b239d241cc19b06c60d8477183bb1e0e076474048298862066c1b083a907460ebc77981d91ced066e0cd836306c220a23ebc7d7086220e41db83a1077203a41b18d1b1e1e076474148398fae03a401e843106c63c141d383a51a463c940ec8e8e8faf0d8401e8ef106c60d8477280e908620eac1d683611a223be40ec8e7881d310c41cf801f0032026401e843106c60d8407487d7105320a468683a91a1d20a61da83a31a311f5e69183630fae0e8468d47d786c23442074c03d08620d8c1b080e91a161fa40cd84e30ed70ee41d68ee483370ef43eb40e98862225c03f8852807b066c01e8829125d00f620b819b0ed61fa43a48c1501523d7c857859b047e0d848b78849195622843f887150fd61c44398843101d2) (ReplayFast.packedGroup 6 0x386e13a853b0d0e3f3a450c8a102d5386600589fa90c709d44314e1186ba0d7c3ca4e0d884e103a705c30d03a538262d584f480df01bc3f74e0596fe2fcc31e8c0c9bbb01141ed852f030a402a646c2db03ee3232430c331062613444304dd588f611dc7024b1f963e2d926e4c427081936fe20f90509b7b381470584771c1136b625884009b571654842487f89a221fa6d4c6811be1369604a8c248da70c5c33342ef85de1b4a6d1c4d50d59368620f83f09b3312f449b43c99e7a40dc366407f8aca01fc1e44d7181de017437d4d6580ba0274708422780ea089a6afc1850fed19f633e827d058d354e21e8ff2848342d412040558d420154353482380620ef44114d4781de0ac40954cd186463342697c2ff1a5b12fc6a04d0b8d1201c22c9c6df21de1a0c2e685d30b261a82469c33311a5032e0aa80ca998f133466347bb80761eea684c1411f090e0636c8380902717ec40940d186760342395c3170e552266176889899e31b847d44ccd8b5e3332675c32521910636182818c819710a40654029867600a2103c8bd040d1856179861491b30cdc46c41758a5605d2674c30b21d922de19b88b68ec71b7c3b140a7814e07bc4a04cd784fa18c2430c6dd0a162182042c6d70109333e19886e3208532fe21f8468904f209c26f4cb585fe0c8c26a80e9068e037c7ad4cb185fe042472b4ca9897e3d42653c6db16c532961868ca1859a0d1264bc49b188d322e02e914c98ff0cf462ec68102762cb4629cfcb1be1313e0c18346925f131417f8347125e334a624c3211f35116621b845898870c8c7a7492f8c661e7449782a6987702a46084c278602357c35746e58dca319260ec4bd09bd306e6738446982f12f46694b958616168420c81d2951b0b241a44a87a17a1e7247ec34711d71e74443c7491ebe23f2197cf5f0e920c1c453832e885f1bcc21747d5880a124a3b0c28d172a207237fc69d0b110e062d286fe84371a4436640d18bb61b52024c65d1c31006600c9031065a43440f3830f05e645ec543401981a20cb47b981e704363d540ca80490031086e068832d03ce2a34868821b054e14cc05c87d5110d03461c0832d1ee6079c1878f81043a064c3b088eb01a206d258fc00b13b91d8618781e7043a0cb470f85371db6233c0368760951b079c187832d151a35c481882f6951b0cb40f3804721a22a1e2f4888694ef33b4512c1c11c4d281627a85570a9a0f7a4aec6a909821e52356c3230d5a40024acc6e116c525566e68dbd08f237220f7c1ef20c5254624d841b09c525362968fba929317a43b0450b8a161b424a2c4d3120d2506348868b09e924f625884ec9277135480042098162082482a49378602403a499c4d120ae05547f9843d0826103c499855708ba1b0a499c413081e155c14c492f81fe42f2495c5851449249621584ec89871d247af823f1ef61aba22cc4c302121162490c5e50bbe13d248ed0bf081d246e049808f004d24663b286d0922f0a9c404916e92273c2c823450b8aaa1b042ca850a8aaf16542ab84f48cd33584230866892170c046cf49078976137a407c23f101e3052481c747104a23f660a90af0152166c60848fb89aa281426e48f58c4a1a6434b48f18bbe104a2d3c5a70d2d006600c8c528edb00643b6420d803208321f9c01907e5081e00c820691db006462148eb80323fd2102c0190409239600c8f1291bf006463f417f803205fa2c9c0190b25236e00c8ec8828700640a148418032210246cc0191f1d235e00c8cd691a7006484748cf80323772462c0191951060600c8180917b00646454833803220ca45dc01922b122de00c8d649167006472548ad80324232450c01920ed1f5600c87d4913b006471e4899803241fa3b1c0190ec5225600c8da09117006479948878032305a3b2c0190ec921e600c8ffe8d0f0064343484980323f3241ec01920b91dae00c90668c47006482d4621803236aa2b6c0191b49144e00c8a8c8a17006431044f58032144a013c019004d104603583cf09ea0e721b2c1c70ad90d8e20383fa86c3154c0e882b8843f016c1d88e52842b0d343ce419b86460bfc25f8c8c8197176462e408b883e29f2044c0190446087c0508fd0807b007c10f402385e20b9c150401f8032022401b401980460064045819b003e251401e87a10f32311a01ec08b0336007c06588871bb20852011c08b0336007c065836306ca123c08d8849110e0064045819b042a0c8c10140198116066c00f80cb110e022c0cd801f0032222c26a821506461dac1b184bf007a008c07f8f430e8e1d247ab87e902ce138405e84108047022c0cd801f06c220f431140198116066c26a8023003e08541b18365091e046c2728f570fce006428584171092138200cc0190116066c00f89208823105c20840cb8ed605bc43c819b003e008c6a880cb0df1085643c808b02e6055410a8f7e9123107c8404883883e138a43cc08b0336007c43c8882911b0cc436a47b586621ed2424c08b097e066a288c35503b5141679687e886c3141428883611091222e49b8497128921e63b5886090eb0cc436748618dba1cf23b5c76b0116066a3b5c0230ed52156190834690870cc4170481f862e40523b5c08b0336007c421881f0df21dac204819b003e05cc19e84f918562cb454348438116207c0658172903f1dac00c803d103e)) (q (ReplayFast.packedGroup 6 0xb24799886a82530b54428800d001e21ec24d8873110a134c785800310e212fc1af835d0d0604a43e08747010a2e444338888801f0b54442800f05aa000c43882ff207e3a941a3412985aa0d641ad86a911121b5c6608cb3079a1a92007c2d50f3a221416a800310e221443a48f43001a0d6c340800f1112021436b8f1b10ee1b346098393021211442ef886b0c463c8a007c2d5000621c442887491e863d7c00682ff1016114465e8876801b0b54001887105fe214425f800d10f6003c44481290f3a1e843a48f5f0f32160c35884e30152166c20b84010962221434090411bd2220420c887282530b5444282d5001a21ec0078889000621c481f8866801b0b54001887110a212fc27d800d06be13dc1ad84d3188e3b4c3f387e90f9e1d24240847f1e860ac46ab8743103619ca007cea705aa003c36b8884801f0b5443b845710d60c5c428800f09c608ec43984191db9003e16a800310e2115c4358851097e0d641af87e90e9204a47a1845501fe18cc44282a505d6410a001c2d5000605b44308888800705b442884bf06be0d7435480031eca134c16a800f10f508ee1ad8e4480070b54001816d001f333c44240078d8a3d12001c00305aa1f2a001c6a910a212fc27d800f000e0d7c279835d09a6125c24d892d095e1efc7088751105e1fa460a880b09c202a4319841705f21b8c35386a100060a44085863f0476205217cc9351a96247a16ec42518e90b5642884bf05aa3b8435482f910be0be442884bf05aa3b84354864f12220b7483a80bd09aa137c3f38f5720a624ec458894911a10de616e8a0885ab214426a84bf06be0d7416a83790d520c3425787bf1c221d4441787e910161384385884f12021b44428841f108d0de616a82f910a2135425f8939092e256c4a388c305fe0c8c38342d98a5e248216ac2f905aa1aa416e82d906f2256c17c894710a2135425f88c30e0f1c1c321c08b10bd0de616a82d90d520be442884d5097e126c49183790eaa3d5c3a487e702be1384054880886f30b5435482f910a2126c491895b05ba13541ac816518fa046c23d88f9066e1a0c33e8caf06f2235a16ac2f910a2135425f835f06ba12bc3df875d105e23a416a86331016246463e895b11f21a0c329864311ad24661ae835f10a212fc26a87bf105e23a416a8633101612bc3ae82f9128e2464272811b1496256a48cc2f906ba0d7c42884bf09aa1efc41788e905aa18cc40588c312b523a642884d5097e0d741af84af0ea20be407f892d2096045447442d590a212fc26a835d06be12bc3ae82f908da246416a82ff060a0c3473f891111d2046c43688f918fa251c21d8e4102a643ec247806b212214f470f491988da0d741af8851097e13543df882f05f224642cd90af06e61e3c491843b0936251a48cc851097e13541ae835f095e1d440af80a91c221fa427084171879213e1ae835f10a212fc26a84af0e2a367a327c161109e428a17cc161109e08b64308172810b193c42884bf0dae021411682e305f2057407f891908d924c63918f4c923314d4157c2af1065202620b8d4a8f9705b443d474b8b3630f2368d1611261116e42884bf0c66188c22d88e68ba70cc461b883304821b422d2cd371852194425885b10b4a24643b282eb0c621b342e9883c88af214486f81090e961f2c22b45cd8b16444c32b853d0d421a9c3b285810b9a33344044707a082255a2dbc1550e0e10a439684d10b6e12dc1fd84410886012c45e8180929702a4396492d86be0d747274851909e252c427885102fe253a3e6c2ff1eb11b5619b868d0da9116e22d87cd0ea2437a484c441203123862e68380918f04ec5254851909e214400588e11eaa317c4638ebf12120c8419e8155098a172c49b8c790f3a166c4968749099a354c7f98583087e02a42018ecd86f60df44908ecd117605146f84f559d7e3d3642781729d7f213c4a586e322c23afa22dc35906be042422d4ea7899a3a9a7a2c393084a103279ec6f900493ce62128d969e6f1a04629cc530c193cce32b8cb69e3721dc24e88729e270e6c24748678b96219a786c943092e24d2785c87b092e21da781c905092e2402290c52107be0dd445e445786b20d7c25d84568437174c10d4147867a1a540a34ef58da21b542ec86f8983b034437c48c3928e333c48848a3983a21ec44187e90fe23d7c38a871d0b96228c38988c29ddf172c4614ee186be0d7426a8f64983b135460e4edf867a2cb260ec35d06be1aa425e87950fd23072415c4c110553b7682288809da70d7c1ae84df1da61f9c16c87c09d9b3b347f94ed98642317c4684ed386be0d7441382dd1ec93b3621f88ac913f37bc44f4ec9808a3e7a4a2c35f06b611fc7d889449d7f00944284ebd8db63792427c171109e13242138e551219393e11f84c51c9d3a9e75e843b02b2055c45c813f07363ad245cc8491fee009a45ac8b911861f8445a4e738cba1e2a427c16f12b2221442c842709920c8c7398ea709520e144ad8301126e37642cd879d109e1002753d00102ce38fc466482b86b20d7c639863d10553a96190832310cd237646e8d37128531d66cb859b18ea352a73fc35f06ba12bc3ae8164950f0c04669834708a22a1a739cf570f363762729c6950925249626486e11249392e4758dd89c8b0e4c78b4e3f817a17a46334e3d861e369a70fc55b0821) (q (ReplayFast.packedGroup 6 0xa244fa89f301e225b409489ef18be268424289cf08fe264425785cb0f3a1d2460a80a909520c8449b859b1f1203fc60b86330f360bfc256815509e613dc4d98c79051627942a58d5303ba24842cc87651be113de3a48c1501520c5474a8269200513ce87889b318f245544f244af81e225b489889f288ff12144e7832105fe04a44f780f112da0cf425684a91f36077c6f789f1182e3e243cd889b09ee152a1bcc65d062e1f744568932825304a44f780f102de25b21adc32114f904a61bc835b025111562dc81550f16134439684290f66358429c8461017222f4103900b072a10321bcc9f5061a11544f8847f132212fc078896d0e2626841bc89cf0b960c8427d818319a63e2420c89e50c6603fc64f89da86f30de4094447f93ea04a4078896d08aa27c438e88310e2a317c4d085cb06f2273a22ac47f025313cc0948b1713e904a622a8485139e13ec20b830d095e27c42e58419030604a227dc321061a12fc53e44f7851626ca279c0f112da30ac24289cf09e60c7c4e1868313e513ce24289cf132203c44b684f313ea017c18b89b309a23e2408483f313c913ce078896d095e27c438e88310e2a317c4d085cb02da273a257c0f1184a25b2242c0f102da25b2170c6db162d03c617080f106b71b5c4f940f181e22c5c170c2e109aa27bc4fa835b1c96273a240c79d1215116e6f385d90cf2304c43c82070ae6185a1adc2e109aa0d6a170c9f505c227bc0b889cf0646116c4d08c931c7e059a22dc8eb0b950b8607889f50902268426c845b139e0c8c1708c9302ce02f454b90db0bd2093c81c4481865203c40fa884b08b6273c64985cb09ca059c3ce805d018a0d72170c2e108ff1b7c4f9445b86f20b821aec74906b90b8622a830d0652116c4f882e1139e03a47c485cb182e106407f81830c66276c64f89e485c303c419882e1066208a46ac8fa913e5116e26c81610ef511566f289a081e303c4144c17f13e503c64c889f5098a0a244e783231f3627c407884d513de40f4443912f134103c600184c506463e6c4f886a90612212c22a89a1207a27bc6f78cd3126e28247c4879b0f3a32347ab87490e0a059c0b28c1501e20a2c64544558646172c1afc79b1eae30bc72d4289932227d4184835f136645844f887d9105a20bc41887711e9608fc22a86a90652077c67482890f2d0d7e184916113e21f64412882d105e1dc47a5823f01fe0d7c22ac9a11bca0de637189f286bf0c3c354832903be33a42a5817b22690d76001830d098a08fc0af80ef00663f121adc17113dd0d66378918c85f3238c0b9412993b631d44f2401984a20062042c6f51eed003e36c8732801b109447b4003810a003c006800310a212fc486812905f224d409d90e1093a2164466891f06423d441c98a871156124c4ad8f450f161a442ef845a85f304a400682d582aa0612094c00f10a202144a184d31e1a003442c82d512a608c4094895a85ab003c001890d05fe003442884bf01160c8462f88cc810b003c0018851121a0b54042894285ab003c16a89530006243417f800d10a2317c4668321068e224442c42d5801e003419e815510a208c444d895b11ce20ac0c28934810b134c042423b85f237c2042c2ff10a212fc1af835d06f23d92007c00d18fe003a017c2ad218d003e042800310a20d6416a866d005e003c4808455120900be42888ef08aa23ca007c35b010a214416a866d05fe003c01782c90476115449c831f113e115e36b8b1688ab125c4a2423b86b608ec4a3435b85aa19b41ac8085001e000c428830d06b6134c4828d7b11e50d6e18686a90006214425f835f06b60d744968f650f821e5407f8f030e8e1f9c41287d110161c2c49488ef0936121418f8ca5122a046c3c0888e85ab0d64042800f001a000c42884bf06be0d746158df10dae0b54354830d08aa3d943e08f030e8e1f9c412880b0e1635ec47744558006214426989050bd23bba1acc085001e00340018851055a0a143418df105aa0d642698929120a17a463c85cb11690d66007800d050a1a0c6f882d5061a1aa4042800310a212fc1af835d1eca1f0478187470fce2094619880b03421c2c2e588c085ab000c48882ff0bd221544684085801a231c042800d0006214416a84d306b2244422a86df12ae3b64001891105fe214425f864288ab000c48882ff001e3ea46bd88f886b31db400642d5801a1db44a34085810a003c006800310a204a4269890518be3bba094c30d0d52214425f835f06ba1f043a387e7104a305427086b10152105c3a54085918e0032007c7a10f321e743a4879b0f9e003442884bf06be0d6c1ae800f010a04a436b8d51185619b416a84d3090a1f0408d8cc105f3102c30642d5801a1b5c429892921be08ee26888dc8253003419e88511272430c62e8946810b003c3ce8f5f0e921e6c006833d10a212fc1af835d0d52202c11f87c109a644c462e800310a224a4482893f08a2228c426400f8f3a3d7c3a4800d067a05544638085001e202c11f863301fe11b47f98c9f06f60df46a9843f115a248445d8415100637c2007c7a10f321e743a4800310a212fc48889470b06134c64b80a909c22024491400d85aa214425f835f06ba0034007887b1e16134c44281290f361f043548931111104a616a8851001a003c43d849b10e62214785800310e20bfc094886f005e) (ReplayFast.packedGroup 6 0xc847a88a61068e2bb40aa8484840f1b3c1b786d101e205cc25f872d154e3de41038f4e8e5b12fc7a88aee8da305fc1af436f8d9e03c41af836f01d2055414480a9016e02e4420860d017a039c3978749097e160a103c773040d0dbe1af836f06d91b3e1af817f179519c62df85ad09e903a60748a6289f706942ed833b0b021b7c66a86cf0cf221e21e4c301114e41b21afc35f02d619c21afc35f22c205ac60080f106be0f2427d816d14c90d7e0b58c01179a1b440b583c915e21cb4683835e8e5b05ac1e48af101e232a45a2435f86be2992368c16b079203c46008bcd180a107c57884fb097e1f8c5328f4f017a0c7c27c8ba4879305ac1e486718992109c72a8c068c5b0c140af43c9879245841e4816b180203c45e6862d0bae066c532462d82d630040788bcd168a18b453284d505fe1ab2316c16b05fe300425f83c90b762d14190833d068e1e743a4815f0152442c44d8bef21be2dea1e4c16b07920c44316832d04a23f8c603462d82d6300407884bf180a107c5a2862d0de62992316c16d079305ac60080f1180a107c5e683c918be18b21e4c16b180230145e680f1083e0f24316c0e914c90f260b58c0702d62f345a2832105fe0d1c25f879d0e92057c054833d1f1203fc0aa83c916f604245f784cd101e20546a984030ca620cc490867b1be10f2619a90c682d705ac0b883c88a7f140c67741d78d42075c35344f78b36443a1e4c16b079218b40b78bcb110e1e746ec8a62879305ac1e4830102de1d2c47e43c982d625645e5416b82d60cfc1e4416b82e6317c0b9816b098a03c40058b77214a0f2459f83210b96334c63c879d0c662fa43a4823f01fe2052279c42908b5081e19086d082d70f240b5817301e2081c27984bd1e9e44c45774207840e13ce190831f162a3c245a14207860236641a3859b0f3a1d2472b8c1501fe02a419e85d91cb61fec2149127081a05a406a84b107fe156c1ce837706ea06046b9820682d742941e480f1060205ac27b874b068e1e747af84f31682368c53044f38e3a13cc50d44f789ee0c845a08c9d154d13de25e8301182e0d1c31987a10f323d3c72b8aed01fe220c228881515c105ae0b983c901e205ac37c8c0316860c846158d51097a0c0420f85c7101a166c60b8e57068e1e843cc88830a7e11445f6416b879213dc19e90a5079203c425e83010ce20c8418f8b41160e2c5420f8c7902721a0c59a816b1be2133405e85c70e5a2034054859b056d19c60788301182e395c1a3863301fe1e843cc881b110611444158671102a1f745cc482b902a2cd240dcb7918f220545f5467181e20c041a387a10f321e7c388879b0efe395c07f8d99182e147c319841f0b3a220c2288815124e2db431b828b052219c415a4815901e11b23eec139186644f4341867d0fba1a8a338c6710b92150c2fc44f7902a13dc18f8717162913de1808c171b32395c1a386330b3603fc27b879c902b0c042e583210f3a305c6cc8e570c66166c07f84f6901f3fcc21f8d53067a3b32327c14b117511ae2e0866087930f2423581af1b022ffc6c0880f0c9e03c2407cd8101e20c44128816d101e107c601480f897a2e843f484e109aa298a384c70909f9202619d889a9007135462f8a4888d745dc1e4c3c922c211aa399c4291a9230f2385c749210512b6188873288d703c45918bc708d6292449d87550e9212b482a8ace895b03c45918bc708d6292449d8f570fce1d547af874909aa0f242dd830d182a202c38580a922162ef2235c3c901e244c42568acf144e166c23544af88364142256c5bb08d710a45e3833d1cb6176444d8ef501aa10345ac855b073a31e46cb8bbc866b0c540aa827502720cd427c8ff9040a386a1e4c46b02da0f245ff80f1095e298a1e4c16d01e21b8c01283c909591fce0f98ceb0b8e19b443a44ad895a13cc26a8b4115da185e80085559f3241521e4c6e31f5220d41e4446b88d62f2a29fc4cd0aaa055419e85df1aa61df434b837b02722b0c1fd446b97922f1c0788617149214fc19e80f1178e107c3f98e9b1856354415784251586101485a8bb5029e3a3475783b308d51fce0788c9d159e1fcc61990c68fe70cf486381390d0613e433e82c701aa033c3ee827b15d6009a29fcbc701e2185c524853f178e09a40788617149205543e58b5918f22ef46a987dd218e1a0c46b86530d451f7634e857b0fa324846f847cba18e1c5e09c885a8de7135438b893a8c3f1bcc30f479586ea0fea001c0031ae11e060018d648ee3000c407470380061c0a008c00300211bee00186fa89fb000c27e475d80061fca384c0030e1119c600186708e970c8c1908a288e8730447cf8a448e0f30443838a448e67097c72f472d9e8e3052383c0151f3d18b63708de481a3079c19c8155188a03447f082f70c5a3f2434b46d1863e2c52366c7e90fe2229c6c746738cca3a8a327caef193a300a2d3cedb0b4d190e20b8c748c7f1bd412f842c86bf0c8c26a835f1bdd116e36f845a8c2f2c8c1b48bc88ae70c046d1419b996a066a27dc4d5180a36fc57844f389aa0da46d08aa6895f300c1b48b42895b298420f84bd14360c2c2d0873d0b8e2032094c7d91ede318a078c0f112da05bc09444858f3a11fe3a4858308c302a4144436d8dae0db4157428989a21e2c2e184b70c4e443c20084610a723fec00b84468253)))) (q (q (ReplayFast.packedGroup 6 0x21362d585bd11291afe35f86c10a6622da1a1c5bd0d8d07f60ef8f3f214e07f210dc6d904360d0a0dbc8e10db2350c34981b68b7f133c36185bf108707ac616483d866e2292140c281153120ce0868111004d1eb6137829105651d4e3a98c7c8ee313147cd418f928224220bcc18f004d0046008810a82ef05dc0bc854a8e6f176c3d6867f1f151a3634188d689870c846504215861a130a0b4c321059209bc10a81688cb33bcc79283bd1a4908860f383330441191e07787708b7f191c32c88d8836f1a3444a883d036d15660f6802689f708d42ac885a83d329bc3898b4e83271b7c2ed84fb21de440a0a1c189062a1cdc0f4833704ea05547fc8195032622540a18c311be116b62df86b50b5a236c6d788d8904f1b8c7bb476783da1d9a407c6331cd51f3617882e705491eee20c84e28a0b1414271461984ae18623becc9109e91d9e1998da68ec33ebc24644e7883e139c38e470b986a295a2acc5591f691b3e19387cc80ff107403f42138076084a14bc29d052d1af60aa880e8b9b1b7c2e64669865638f20d8c6d9036105ae355816a8b63035436745a58dae169229cc69b1299089e38782268a4b14943dd45098a7219a224ac5951409060e1868182892306f43b0420986120822246c4bf09b90fce26783f2882b0c841918a2e86871b6447083170686188c25886bd0b6220f44a09018869f12fc17f882686870c5c31186be80231cec008427f862a062a0dbc3170cb61af20b4c2fd0685035606a816912920cb412883110bd209fa0c5cf5f031506ce2a8848c833b06cc899416982d221320c5cf310e1505a606a8843082a03540b4816d04b60c442844169882a05a403280d504b60c441a7814f02da23246ad8db320623e042484169882a035412d8311069e1ec40c5806d112606dc3b38553033a320c0b4877d0929105606a841504b60c4441948599b0a038467d4853827e3c4a428c57709e9213e36086bd099e41622c8c28f1ba509fe66681e704721904014423983ce164411c81a504fe22ca426d0a922660504729463999b21ca2288c4411059124631c84908a1301b46d98510833b23240db8db31ab614247c0819c8a23190463d85df05e209f410e88d8892312447898a9518ed11a632086951f950106022804108d1062e009818b036e154c288483398f620cc17882388fab050432086950fa910563d884150d8a156471281b68f2b11043ca483398f609ec0d3874a8f2b1a3c66b477d8886188431c4773884a16bc6cb427f84fe13d2041c7551eae1d247af87e701050876111853704391cb66b090fe8c733bac17b455b878e0eec687446b82761dba024c4cf00910dfe25883fa85430c7c190899a840b19541bf40fd8ab6153c1f240d589b218e426c817318fe03f476f80cf01aa0c5470a8205004e064c05c90c50542325413c85c308d51b1e26888ec8ceb233c05345cf81721d2a22ac37d01720ffa176c6eb162d0b5636b885281fb136407e8172844b10a420641819d3636440708d0481fb0b542a38225085216ec0aa80fd07263d142e785d502763aec24984b10f2a1df207ec22508aa1b1c31386c7044a115433285d7085230942ec80cb1dbe2ff42068df109620e6434582ed030203f44158db90cea106c79340fd897e1cb407e87490ea21e743f4883109c61dcc20d883281fb16ec17f80fc8e5b1cb43a487510f3a20c43b9849d106720cc5f3472d897e16ec39682fb01fb03f40af472d8b761cb460a80fd9e8602a407f83ff01fa180c17282f11995212e86f89ea9067172c6398b0c8ee72fec2e58b3a87931fa43f887150791148621483930afe14847a246c7a082089233acbb316aa31e45dd4225844a136431cc2d502e5189e4f58613937231e45004363a1be26b2171cd51067a2b0a15bc18b0011089626c81730c720adc24784b509623b7c3b98639056e123c22084930d22089215bc4d902e60d8c76f840b1aa1089625885af0172089488782b705c50dfe85a86a6844b43841128b2c85db16bc05c840708160ffc171cccd06fe13d2112c2e305da088c112818b04d10d8e26c863910661be42e1878b09a219d442383630c4e124c36388bb02e50d8e1c9839b0c2638841b1874a908f055c78f46138172100c309823b02e520ce79b81728c4f1e2c33a90590b8602e47d1837f0fbe199c313848c905b103462c89208c73136431c474b8e9602dc01342d9872630d447b82d907c9083e10780088da31b4452e482b96be2f6431e8bc2903725a424e896a900712c424847dd8b3213d22d7c5c10b5e13d23a5c74b004d1dce78f88ac8d0b0e6434284928edf0ce4450473589c61cd4075474b8c423fa2318c4410c61088613d82208e5b2dd424e839316d51b4631e8a3a8d9f121458b835e8aeb05b4074448586be1b74074402380463c041534395872a41a2074c35f194e03a21c0c01d073906c62ec911d1bce304c1c082e30cf21d9441e81b086df333427a40e981d20d7c36c887d208903a607480f106de0d7a1a6c76f05f60c840ef857506990dbe01286d717fd081e19e815505123fcc05c80b7087e210445d40e981e2081c0748bc9097e0dbc3898aed1e9e0c7c06c84f917450dbe0cd8a6081d3081c1af80f1083e0dbc62f817f01d10dbe078841f040e0dbc567880320a10dbe872820786be03c4103841f17922d0417f84bf0336) (ReplayFast.packedGroup 6 0x43a2003c007005e008c58640958d7a45ba011c007005e269c003802f012a008c556833f097e41547a7874905b60c7c6d287e904122c6c5a6859b028e220c8b980e9092e2cea04ac007005e0cfc0aa84d916a212f4180833d1b4a3bd437c8b4d1aa2107c2e385e5101a168455680d5062a16c42d384d3150a138418f87e916363d7c0a18e6b0c6641e2003c095005e001c0aa89b9097e0bfc7a88855157a1e7406a847e812b001c04a802f13710256003802f012a16c42698321170e172c6cc8a850306166c20b841b16e6365c5b44095800e0cfc6f188550f3a1d240178abd19562e1a003c095031600bc003420b86423e4a02fd03513c1001e19f8321000e3e4c26980e9027612fc0aa84d1096e110402f82ff068e1e743d087490f32160c27180a9082e20b202fc1551fce08ea003c32109b23e2407f80071af2197435e846c800f0c5c02f8049027637cc0038c52812b02540c5802381aa008a086d0c50c9e0a9a011c31702aa13442e1878b162e0a248b98649067a12dc30a844705ee3b44086820b00450256017818b05fe21543d08799062e0c8419f82a1097e0254163808b1106134c02f80e90276314c3628f451ea20b56573849d15b90b1e7a88af8812b0c5c04a91088543055432e8806831700bc0c58a0106420a842d880d509a60c0425f84d9182e2824319849b1af232dc4f042a194020c8425f89951f3636944fe418b805e062c2d882a1064212f42698301011628242e5879d0e92125c54284171b32166c2c180a9187a36945fb42a186420a84269887317f50a862698321097e0bfc7c9871714fa126c60784170b76365c5f3418b86420bfc017818b097a0a841af84d301163d446d28af885430c8417f83470f361dd419f813b09b23b7c6d280bd0df2099c6a882e30b8e3a6c6ed841f15f1062e19082ff068e1e743a4810ba0aa2bf2021c6990fa100be0218457005d010e0178043021621a44cc410b867e042c4c38f3f0f421e6416a80e921861db44d8410b8ca20c5c1908f8901fe0a9c15282790dae35446158c290cfe165429b84f480870cfc021802f083e062c0858a9d05aa03a4269905083170c8419f871709a60b540744043805e010c0c589a50b4a26620c5c043005e042c4db89870dd60c8419f8def0f4216dc3cc906b01d2430c4d8410b862e1b5c02f4043805e010c261833f05aa03a42d28aab20aa1d243f490c30eda2ce2021c02f008612fc17f8f5110aa2aec3ce87491296160a036c1df0411010e190833f097e0bfc7c48f5110aa03fc3d088650f3209dc02180e909a6430c53e84170b4a0de4572404390ca09dc1758651054e04ec0a98043117500be085802f031616c4269806d1376266425e8301064228241ad849b092e105c4d78c75136101b6269841f0a3e2c3c25e8301150a074c270831d063e166c3f48aff0e921a0c09c8c33066e0b1c30682e505e2160c03680a90b2e02220c5c10b005e062c4c389bb13321c747b78f3e8317042c017818b161e327454e418b883e0cfc190818b150a31fc074418b867e378c42a879d0e92415455f402f8bd600bc19a84390f7e0a8418083470f3a0c5419f892f1ed2062a3dfc301097a16c426985eb067e107c0e984e10b361fa43a48f5f20223d0c735826901fe18cc41c4439805e16c419a84d302aa1efc1508f891f2603fc24b84388f7f0cd4269851f163a1cee18f87168a3f134c28f4717897e0bfc045402f8f7e1cec25e8717005e26141508f9a805f1c5c3df873b083e00bc1af84d3150a368418f8a9e805f1f846d4802f0b8e1f9454f473b93522abc20f873b20a11efe17f815506420d1c3d087990f7e12f47cd8c170c6631fc1af84d32186022c4c78807822a20523dfc32105fe0d1c3d0879902aa1efc7c480ff18fe0d7c8618439887227b23dfc51f0e7731fc269835e8a3f107c17f84bf06b510e632b88148217042c21c84c3a2622c2a21cc439066a16c44388b4f16320c7c18084bd09a6282453e8d990936125c20b859b1662365c59c4439a26226945a78aab097a3d3c18f87171631042e43785b1021621d4269832122622e1425e8301150a366450484170836166c24b8b671b2e2dc2085c86f0642042c43889ff066a271c21c8189831224ba21cc301062a0cfc134898103161e74261410b90de0c542d881f5064221c408584d31f26125c4358bf88217172c3ce8749097a0c8426983011412125c6698d990a3e1e843cd86a91f1231b42c1826d015e02ac2a581e30b46201440387930e761efc21c810a90e7125c7c9486f90de21cc43ad131136d21ce4378c19064221c41a387a10f3231fc1af90c310d627a2438c7630dbe43ca437d1310642055417f88550f3a1e843a4879920aa2bec25e8cd31f1218cc07f8c7f06be430c40a8ae490d71af42c5481f89a2207a433c4cd1171217e29f84468e67048c8a48ece866f0cdc341835182660d4238cc26f18fa048c8a4467586461dc22d5cf310e650bbe28582ee8ab70c6c17b450b8a16156c32c450b876a0f041e18d128967349462b83af1a310bbe8178d2284f712cc28582ee821f09ec0878f3a83df134413a81ef03421c620f7c65b03dd041e07781070f010d363a4902702b612ac1a640a7814e16ac2de86751282192448440a789a23e3464886c70cb6179c05341ef8c92233c0f781ad0c450a0619f828116fd)) (q (ReplayFast.packedGroup 6 0x13761d68f0e89b7216474744818caa191434c848089870644467404d836a130c178804c898715640da42a185e20a8444c44b5861212fc0ae448d867205547b186230549120e60a9027132d12064678df083f70c3c0fd446189b2312a21ccbaf083e272a21bc71d195625c211bc6dd1aa9075e38e8a6c812b16140ed406d886e16c4003810d06da0254036835f197208dc0eb80f0846f12fc14480f080db0c3c078835f090a16c450d823700d9025604a8437a2c20db204ac36d012a10da0ebc4d520021d543a4905515f1025606a84d5021a001c66788611d4e12fc23080950872075c4f4861715c9075e75384bf199e035419484d5051226546f9871d03ae3eb40a782a2812b035419484d5010624ec0b389fd132a02f404a8ce713c111866078289140110e61948d95108a086a21bc36d000e333c8b080d510c229c44b98a1f193a29b2216c4e714d9051e5378975028e28821f4cfad1bd2053c34582d883af109425884b503ad086e186821a86f31d247af85aa81070c34041435d8142009a151c825105e3d5c7a581651cda08fa144c41f0de509ee63a8288841312fc19484d5040641d426f805d018a1fa47af820884371354101907509be086c3f442098fb20d720ebcce7072612dc6728510821b00cc104810d160212b40038033144613544cc8b0b083e043458084bf09c2075c13d87e71eae31f435b8afe84f716c4104421b8e92050a104c033133200cc10d8b0f04122c1c0868b01153a075c0038a2309aa36845859053190a126c31990971605086e0198209160e04345808a9d03ae001c51184d50e462c1424b905313310826019810d1602333c0ebc033161904360198999000e066c5114095893a06da024c49d041100ce1b68033000e0cc437180490c7e20d4086809509f616c410d827b1626162c32b837303ad086e2d8821b218509ee2698327024604860909088812b12f42d884d3012a138410dc7e90e9208fc090c0ff024104361b68033009216c47ae83310c7e1b8c6678007169e043451889a9083e0c9c09184bf11f63f9408a8121a1e20aba024c36d0066001c3718331085a333c024816b09a6048444d8265043609ec0e7c683039e1a9213dca9f1336327458c421b89a60c9c091908901fe3d4c157412194222584828889b01290126667812109aa4584024821b04f60a8c4d48aaf1b7e2d3a151c72320122c4a13dc4bf18fa1d543a48cb91352411c557404989760484667821b092e430c02487e913523cb4557421b99722d12090ccb91461027619384d5097a137c10190750fd204843a4835d013a3052088c11102a507c6269823a820f12fc19184d50fce1fa47ab87491f1213940b381070b0506de25e871d0832136a019c1b70066001c517830f03e22cec13d8aad0b62135425e821b192e13843218b3284f7269c26a9051082e106c63a8b3283e30c3c0f885b1092e1354483821b8fce1fa47ab8c6d18fa09d458d41f1934e13545568da122c22d320dbc033097a001c51784d511962ca41918301192613940b381b702861d2424041b78602313a0a1c05d0c8e0572019c03310c22d42024c4d5097e137c3f38f57061e1ed413280490286052c0e38f2a82870c3c36e833104f619a413a87b50e521a4c0d381c71e560a8c41981f10c45012626a8d9d20a62a9c63e8a9e806701240198b5104362d0c24b8fc1167500ce024800702860de40db8b50802300cc00841b79a5e2c8c0db87e721863f0459041b79eae31f40db8b1086f342dc51841438092001c1bc84d50436050a1bcc21b14610126024837916a22d0c24d8497166640d459d4379800e0de4517414382862caa1bccd2f16510db600385468093001c517804916a1050e1918f9280932d3402480d516522cec4d38aad0976107c17e84a2821b1adc58e409592c2107c5164007812a001c086816d160104360b68b29133a12fc4348b2b021a16c443884d309862c9a086c99d154232746d28b26818341545564095821a001c21c8379021a001c2d8814302da2d745af84bf09a6107c27087e91ebe1d243f3877511aa0cf41b68b611c1608fc60a880b0b3a166c2cf8033015202ac04a8b57086e257408186350f220fa427e87030b9203040f94379821a001c1bc843982da26b21bcc10d000e050c0b68ab316ba12fc20f87e320a202f42698edf16b1050e086800702da44c45af410d82da10e40038da5021a39cc086811502860de4435846082870c540a1446189b21be46a8833d1dea05547618d53124104361bc87cb1ad62f0c4ea8bd5083e03a4269848d0fce1f3c3f4815509ba043405e84612099043618a833d0c1a046c098814b090619b46f888c5021a0a940ca8279124113766c58bd88987107c6c58fec88ff1fa4861443982da001c6d2843906f21f2c07484d313aa2b4c5ea806d1b42166c8b98bd88873001c1bc87cb1ad603a44ea84d30867414c569437981aa05b46d28c7f1dbe02f419ac9d515a60b1c5ea42db897a107c70584e10b361fa47d2910e858f107c7bc42a18322326214ccc15215e02a427b42899796126c5dc423b892e414a112cf5f0e920c3460a823f0d6202a407f859b122d082620d84dc831710cc63a4147883e20a482a406f8852051c6639049044a01bc30d4183892e2dca0a3c5d51aa622f43b5837b0531050e0a18f2a805f12743dd402385fa) (q (ReplayFast.packedGroup 6 0x68c088804d12d625cc24b881b02f203c20d1c809034506d618781ca834704440d184d91b0206d462680f1092e27b20dacd8109b206d433a89cd092e313407841b593d2125c24e80f102f2277a066c1fb0199068e24087e109aa37cc4e480cd012e0c9c50082a3028f1f644fe4111809a13640d1814705f204440cd81e109aa12fc0d184df0fce3d5c0a384d9036a0d7c63e8d8121b62b020f0c11109aa068c82941d789b206be66781728347068c0eb81af05aa0d7c2f48f4483af068c112811109aa066c0eb8d6b1eda068421641d7a0a2107c1128e151012303c20b8c850c6609c42f488b30825068e08881a3033606d41af84971b022b320dacccf04ad068e0888d8109aa41440cd833b1136107c0d18bc0835b333c50d41a3892e40fc1af4179847a1a040d19006822305e46c08110834715e44674179809a051c6518a71143e327452e8a6d093a10a42ee870a828f051c26a9053049a051c25f84d509be1f9c7ab81b506be385408e8255065a0c3c0d6832720ea02f42f481a31afe41841788178836b047463e81ad83422b1a08ec1b5019a047408a91730cba3934153411d836a1364085811d1be607846bc411d821606d40668317035a013425f811d12e6135426f87e71eae075c05380f083af31f44bc83430dba20841b0411d821606d40668317035a075c05384bf09aa137c3f887150fce3d5c078811d18fa3f644de41d7836a033418b81ad009a291c19c80a701d1042e08581b5019a0c5c0d6822f09aa0d3c1ac84311c2a1184828841b083e075c5f1446183ae0b52218c391085b135482a90510e8e107c7ab8c0318fa2eb21c8c1af15dd0d3e085822f053638540da834f03ae36e21a7c19b045d0a6e0cd8d6a845f042c0668317036a01dc0268ca3143e12fc70a834f01624154527874d06b21cc411780ea8217042c05380cc845f106c20f81d714a9042e08584d520a6042c0da80cd062e06b48ba811d81d2311c3f38f5718fa2b1a085c0cd062e06d403b804d057204741ac810b14c202c420f8734823b03a4085c4d320a503360da810b022a11ac066811d06be2754187822f228d047608580cd097e02b4235804d093628044b989d513c204744e48c750246105c218410b819a02b40da8df303c21202066c225022a0e440668111023a0a6c3198433190a042c3808bb08723089408a81b505720444187811d0536451c31982f3057606141af42bb95fa2b1c3a9880a8573013450f4225815a06d41128bfb092e12741af81e117cd08960da80ad019a044408e822509aa368415c8e1503ae42c451390510b36105c1ff80450bd222cc81c42b986be125c8b08bf6844b06bc1af82d503c338540ebc093072622cc15d41af892e2b9a08ec30f091a06d2066c46b036a01dc02684d9149e29c450f830f065a4154642875122ca18cc41880bd03ae09640a78151019a1f341c840ad835e11ac0da804d050612fc2308449022a0ae426a84df0fd21d24112830f228e09d4216885d132e272c24184b5064e02b4059820320ea047400181e0885b0a0c08a830f228e09d425f84d509be1fa47af8449085a12fc4c48837064e086a112c4bf09aa137c3f48f5f044a275a15cc4bf12ea0ae43f48c47086511860d784bf08d606d411489d5061e118426a84df0fd21fc43a48483098621744cb89ed096a02cc08180ff228e09d428fc9cb064e080c3c09074898712fc3a484831ebe1aa41868c6d215e09b413a899503ee1e5c19389c888c301340d7897288673a9c1af442d88c240a215ccf5f044b202c3198224835f051c26a84bf09be1f9c7ab846b036a10cc0d78c7d06be06bc15684e7057106be18784d520a62b1c0d6c275035a451a0a3c46b009a10b40a381af14a110b6235804d085a293a246c27522e110b650f81af0859120626c8d7888d70cfc088434f867e0d3c3f08a4688c318cc14d434f949e287c48989728673134c19c834f097e137c3f38f5718fa2e3a1a7c4d306460d3a19cc4bf09be1fc438a8349142a414c4b342578676136444d8c4c835b06ac0d68832836b06d412b85e911ca40e212bc15309e22e42126c80908c1072e373918c836b1364026827503563fc40d688330a763cac6f28b911a9a007c44541ad82b21d9a088c4d9009a05ca066c33304ea3b1c0d581ad1fae3cac29d8625113a429412c801e809b01340b680d9019a35bc62283390c1a04dc0a582a70f9a04447a981c7049a17840e581318eca1a8a088c26b036903363228480809b01340b684d901b24412026c25702da0c5c28f8111019a18340988137029601342358df10bce1784311848d054e09e4261446b8c1a0c5c283846b04e20694311446b86720554420855d03da169a026c60d22f20c5c19c826b009a196c32488cf1871095e26c816d08d6147c0888ec3019a18340a585250ab2095c37c8d51119e192c315878e84af0694875825711ea1f322acc0cd0c1a052c26c846b0a3e04447618fbb0f9a312c12bc257112d1496066860d02da1364278846a819b033406988330551147e09c81ab0c1a0aa4066883288d7307461541118276044423542138a4a3ef410945118122054a1b0ced71cba06f41b08f3488d738542354501939610e48288ac889fb134c07444f78fea15a2273c5e70d2222321a1c4ff0a020d0a272d11b0fd1120632a8481119e3542271c6e303f5) (ReplayFast.packedGroup 6 0xcc41ab80ad0936125c06240cd8cae444c6f59024818b0444141802f00660ca4008806d09a6042c18480c50286202c3ec86330d4e033488981d5204903364ec909713d103164f6805f13c502b61418011009a04440178033065201b4269820309be046c09187e910b645840eb404d850600bc0198329002201b42698473009a216c341811b0406059424d8f570f3603146a280ad159624ac81240c5861e1b8c41381cf09f5017e32b8cad204901360888283005e00cc194801100da134c239804d0b9a1b7c8b081670936125c0568ad715d20bfc85c8143101d0136141802f000e13640b98283002200bc0368033067e0c3c371833106ae0994026849700be195c6f5911280bf068c1448ae4809b0ca40264011818a00440668283005e01b4003810700bd0456504818b14d9041e269817912e6062c82940c5897e033432e801105060454017806d000e031424d846d06e6295a062c05f05060044017806d09a6001c01984df0fe21c5408e8f3f149d017e1418107002312fc141802f00da004402f8033019a031424d81b4818b0a0c017806d0022126c02f80330652033408a844909a606440e54011897e0a0c017806d09a6137c3f887150fd21d2401983290406047c3f39075018e03140b5805f019a11240ae8f3f15aa045c7d39027121e00420aec32905062b5408b815d02be22bc008416b80be0334141802f00da05ac25f849b061e00cc19481150892134c0d590130c6606d40e5cafd061a050c40541ab897e126c0d581b586521124269810b061228044f081430d621f642cd8cc713f906ae24d82bb0323366c56e416b897e0a0c017806d09a6137c3f48f5f00660ca46ca830f019a017c224816b202618cc0c89029140106464cb8837043505ae1948203024636544e5883b0435017e08e8283019a1cac017806d006612fc0b3849b02d6042c02f416b932a066c56941678652134c6ca84df04061fc409187150a2a3cfc4c4411d846e0332011cf3f214e008a066c283005e01b42698473000e0334651811d20a625ca08ec283020f00bc0038a1e819b044425f8283005e01b423980330652033413a81070216120462382030fd21fc408d87490e2a3e9c79f80ff13aa0c3c31c410b8aaa421a083c4bf08e60e446ca8994819b0ca425f8473019a041c08584810406048c4e4410b88e6458408e410788e6041c085411d897e0a6c6ca4111850600bc00384d90459042e21689c8820f12fc23984d90246080c2168d78819b0ca42398391009b36541018123131100be02684d92146013426c811105f21364026802f022205ac81280cd0216041a088c46b023a0334017804d02220d7c269816702f2062c82981b512cd062e24d8a710316295a0bcc4d312e636fc5364167819a0ae20a1c825105e3d5c7a58142828f105c13d414382ca045e7ab86a902ce05dc0a140cd89b2013401780cd204a05cc085d1130322045432b87cd022e0c3c1968a1d04f209dc08540cd809a13640b981b501990476753802e819b072c08e8179005e13640f080cd0df206ac1af81a1097e135427081ef18fa1d543a48f5f20aa051c50041ef88722eb464e89c8819b013426c80cc83c3072c26a84bf09c22be420f8994839704740d081cb0fce3d5c3f4817909aa00bc0eb8c7d0865075e7af87490a0241543ec89c6819b03340b941cb823a06840bc811d005e09343f48f5f0fce3d5c18781ab06be31f4564880b18da42bc31982790b3643ec6488191034a13d20d5c255022a10ec0d58fd30b3600d429441ab822a0c3c27381ab039643ec152819104f2233c3ee41cb8cbe192c3be41ab8542192c3e64179805e013426c811102d71c8c0b94111805e197408a811d022e31a487d87cd05d609e413b81910217233c4599120820f28545288967149a3684269825702d5029e17e8f9b011627b204ec4bd09762ba2017c0a7009a02740178c55143d029e0178c55014d02b65668497159d029e056809d005e029c1c840ad805e315426a84bf19a2027401780ad15a502760178c55009a02740178107014e328a083c107009a027425f802f021607bc19f80a709fa414c4b2410b809a0c7c7a78972820f013404e802f015a293a04ec02f216e0272056c6dd03f6047204ec02f18aa02740cd80ad014e1202056c3091a59027626a802f015a414420f8c55021602745ea40ad805e315408e89d5013b1b740fd402f822200bc04e804d12bd0276056802f022212fc1148283013a041c4c78995092e127407881791319041e191830d0d52135426f8cf704061fa43a482ab020e050a04ec02f022202740d1c98f132a262c24b8103999e03c204ec0ad061a13540178111097e137c3f487491ebe057435780ff0c6620dc4c5809d10da2622056c02f0222265a017c809009a068c0568103022225c44b5871d105e1e64623802f0bd203c47a28968820702b4088804d12e902ce19d85db0dbe406c30c8736815b12fc0d183091a8202b4088804d09b20be40da89d4815b072c0d184bf09aa137c3f887150fd21d243f38f57022208a48138fa7016627b442e81031fb2275c0d580ad0342147a0d5c32d061e135402681d70dc63f8c27180f118fa14040d588190469072e0d184bf02220c2c26a84df0fd21d247af86b11a823e9c07f902703ee40a4319871d0fce1aa44e9830f10da31b484589c68347))))) (q (q (q (ReplayFast.packedGroup 6 0x287c3f487490092106463e84cd132a2bf45639087061a0af460a80c10b3602a42f4840319221b541bd88d880ab04748b08054813b327c8ae843d0cc5015604e81130092015426a818b084a31d46078dbf1401044e08e80b30091040e14c821481671b8c2e94055813a1354024811d00aa02cc4f08dbf20a6458475381128167015404e811d0166458482a87471eae24ec26a8dbf1b022cc2059c09d023a012402a8723016612fc00889af099a040c37a8593199e26fc1af8c7d0eaa1d247af832f042a31bc14c41038092027408e80550e4602cc26684d513be3a9c2d0871d07e20d7c5478825082e02a47ab8c3d18b231f429f868d137d02ce26a89e31b7e45845f24055813a135408e80b300aa45845ca84af13f9015608e80b30d56027425f80490022040c37a80550c6640a44178799192e059a081c4d50d5612bc0bc8ea706be126c64b87e90dc6229c76b40b3813a135425780b303162802059c049023a0cc437180550ca60aba04ec11d22c20124026809d031602cc4b88a6f144e166c79c40b3809201340c5809d0166134c21940b39b7e25d432183f0813b0124026818b097e02744b88a550836141424d8432813b062c08e804d01660d7c667809c8167134c6df8969093605aa04ec973193a29c2024c11d22c2040c02680491432263c08e8ae5031602741448ae71b022a92024c103032205140ae81a3023a06ac0db84d5097604740088987157e0c34041893b021a174412c82e7016601248618ab50a422ada059c7e91ebe1ac42cd80b282bb05740a241a380222af463c8afc828b05140c8810303462be426a84bb132a06d486f41a3820605140088abc828b0644081811d028a068c667835f092e06da0d1c11d00222afc55d898706d2360408641458322135425d8103023a0cfc0d68ccf03460c1486f81450e92125c3f4881715d9068e0d181b7860a05120dac41f209d06b60088abb130e0a2462a810c8323013408180111426047486f8749143e1fa486181ac820704748b0804d0206064452e81b509aa36fc5fb41b5820627ac0c8c103023a01340c581b50322458426a90551b7e1d1c7ab893b1b022ce20c8d161032106d64b581b522c227a20dac9ed0e3a20940b38f5718fa1adc4e0419194b636fc2698ccf14b1040e08191610239040e0c5819109aa040c0da81b718f236fc60741b7802236fc5c141b58316004430981038322062c08e810309aa414c0d5c49702cd040e0c8818b023a00440818303199e0d7c24b8144820726ec4db871d105e1e64081419183160134008819112e606ac63c8a70835728f464e8a388323062c08e804d0022064466781f106bd06464ba8c7912c5040e8618102828b12ec08481448317218408e4179937626dc5ca89ae82d725c40db897482cf333c1af415d8b5204720a2c4d509ca137a099c1331781050e24b8bf6826f29bc52d811f147104ce5eb811f8fae430a08ec04d0a8d043e099810e823331d44f0411782b23fca089c05f1805042e1908cb0820f04640ab8e46818b1b7c0858c2a809b05b40268155030a0134266833d02aa004426c8c5f0d7a12dc6a9843f02260c6c0218ef5020e1be408b8d51082e179434b81390189041e72d8429020e0fec349876a822f0cf477a82670df2354474d85e506960b8a021c1551aa60cf408b865300860aba08bc155099a12dc21f833d102a01b43274113809a00441f98155099a12dc21f86bd067a045c6f8811d0c1a22ec089846d0cf63e8c01f82a8823b045c6f883f302fe055426684b7087e317c19e8139026e051408380cf0d72212440a411782aa354c35e85e50bbe045c289860d0296205208bc409124216f43d94111a21e3f4a085c7630dbe0902083c507152a3922066c37d0edd031645d811306fa080470340ad89362782053cdf91d1e11e4740406d82260df4236405f89362f8a026c04d014e017c0b68bc280bf017c2698c7f0ae9017e02680a700be0134053806d1b7e05b48988bc0814f317c02680a713d62b9c25f8f511675029e63f8c5f000e0bec026857509a6029c4c78aa5097e0c84045913115c9029e26980a7097e36fc7a891311671029e26984bf133e0c840bf9131014e27a202fc16d15990136026816d1dbe02f4056805f18f231fc5ec8231066902b60268edf017a0bfc056800718fe437c63c87490f3a031442a8b51155a0b1c1188b4c818b269c79f8994815b4384026c0ad0aea134c86187e90e92437c02640ad815a12ec008833f01d2134c24b90c30fd21d2486f82ff20a62af400380111ade31145588abb063e022a056c01101e2430c3f48749015a05b41b140ad81e2430c3f48749015a437c00340ad81e2430c3f887150fd21d2400890df130e377c4d58d6f137101b60b689cc80bf4384003404d82da004407489ad04762aca017c1571ff9004625f8283005e001c2a3830f00be01341418011005e01b426980070dc60cc47f18cb9015a125c066896b14be36848b08a5a815b0a0c017806d0022001c65c805f009a134c26f80ad0fd21d247af9161086d02b6829897480bf0a0c017800709b205cc0268283005e001c008806d061e1b8c1988fe319722884056849b092e285c02f8a18815b0a0c017806d09a6137c3f487491ebe202c7d9823f0c6603fc15381c71ab1013625f8283005e0db40268283002200bc036830f0dc6) (ReplayFast.packedGroup 6 0x15619280550f5a19bc092870881030064024802f08ae16c426980d517ae275c20f8043035901fe25e841f0d9a138203cc4f30dbe370c0e7406393ae047c4e6402f809201340318079005d018e02680190102012401784d10b621e2c007863300c62fdc0a1845880c716c403f84d305f612fc01782830116107c190831f09c21fa43f887490e2a0d2416790df16762e7c549824f00c501fe4f5807f109502065e1804921be16c403fc74908fd018e0f38fe106320cf40aa84f902223104069806280f3035410340638ce21b0c0448f86809b00642a3402f80fe018c02680790032012406a80e9023e066c017871314b900be024804d00321364017407f80c6013403c801900920354074811f060e12f44f5807f12e602043f4815d0e923d7c18f815f0d622724054859b0272043c066916e8103134c25e80ac80ff047c03f4063809a01e400c804901aa03a408f84d9178600be0f3802f1bca1be412985bb112e10a422a88b2809b020c19e8155009a01e400c804901aa03a408f84d303ea13640578063167602cc18f8b1b0d7a3fcc77a82db01022d32059c11f1676134c18384bd011605745a689510b763ce4599406389a60c1c25e86a90642172c045879b0f3a1e8449b8cd3150a28243a4863b0c6e3e240af8177020a040414580ab01c6037c38281e30b4620143c9875d0df61f041c3847500c502be08f84d3097a269c4f5832102ba02b626f84e10c8602b2041c04d00f2006402480d501d2105408f8307010602cc2b980af14b902ce0cd8a2e815f134c25e808b0ae60452041c11f12e601fe42b89eb027e062c20b8118809b0064594801900f2012406a80e913aa047c5e184d3099a01fc52781550d7a3fcc16d8bd50b760132040c1551aa61af419e84cd0272043c45d80b908061a4c43c407f897a36540a386f280f3012400c80d501d201e403f8a0101021c4c5a8408185f621543d08799218625445fd8be705f621543ce8749050612fc04e407f80f228040cd8a7080f300645ec404d9e72032a00cc04900321c4c00c8049007b079c1288311066225245c885e901ae33340268029041a0b5c2e0803c80bf1d2404e401980321b740a240339aa610941ca8772803305b402481d5003203541af805f021a047c01984bd09a601fc37188350102107c2708e0b0fd21fac2ce859f0e923d7c453832f0ed2305411f880b031a026c05780ab01fe040431986371d8211b41b88a75117e1e9c3ae86fb0ac601e40e2408180fe4584059817880ff03541af84d3097a043408f830700660c448b08331145e2d3459d84cd083e138415e87e70fd21fac2cd8f570e921ef463e8c15013a2c6c0548b330806043c24d836706fa0dec03f8a7904b6088c17881eb0c42225409e405f821a047c4d380b3133d006600c81d5097a012406a835f09a64584198805f0dc63ea415780b30102072c85a8083026e107c270851d0fd1020e269916106d2030c49d87590eae020c3bc87830241017e26984bd0622458402f8a6d083e138470587e90b361d247af8c15047e202c05480ff0c6606dc51d827f192a0a9474a819504f22484811873c836f134c25e841f09c21fa43a48c1501521fac3de8e0b0b36047c4538a5d1e7245bc52b8367093601fc507825b1ccd017e25e83690de6365420b805f18ea050a00cc1d5009203541af8019036e075c4b181e112e5075e08f8973016625aa0dbc04901aa0d7c26981b703ae1b8c7d480b3039626ac4d8808318f9075e1af8857041202b416e8480836f047c0eb86e31f5220d405981b683af047c42b89eb04120b74056401981aa0d7c269916112e2075c4db89fd0dc600620ebd161023e27f405989e883ab012406a835f09a645840ea89a9169e28c420f84bf09c21f9c7ab8c7d163a1adc5a841d5809203541af81d503ae12fc0f78289147a078406a835f03aa12fc1448a7083df107c06a835f09a612fc14484e10fd21d2486f8a5f016629c20ebc04912ea075c4dd8a0103c31b8c0e541d781aa0d7c50086b7106a02cc4e58785036d07568b08a6f13fe12fc6ca8497181e02cc5fc41cf885217646f38c130c3a19e43b541cb86620abc10280808243072c5ce401986520cc400c883509f627fc70981208397048c3f941c78ec2437a0e1c6a70d4a450c8a08eed053e054a0d6c4bf035906de4cf89c1034625f20dac31104be0d5a0d6cbc51fba114a0d5c2e52041068e16583290e3106466a8883d0df1063e0868c791641062e19184bf0936325c1e4821a82f3043463c8b3882d72fe40848b8482cf229c14981c282bb0c143f487a30fe1051658b8048823b09bc165811c827f12f417d84a2826b0c6426786bf0b5a0c642df41178876292c09a813f022e219a08ec3270e65044e281818e805f1334017411182ae0882081c10d161100ce1418032818301141e78e2108ba01ac8488ff280ab0c9415a404d849e08e2024c103009a13540c580c1097e04740248055002245840888cdb084a02a463a8abf15f606d43164111a2c22b7c56d836915ba3604551409d86e6412c31680ff0152027464f85330221040e02684d50316030425f8049099a01544cb898d18ea0dcc20b84e10fd21d247af8102809b062c0608049009a015451082dd142d030602480c1031610ca060c113023a0154060916115f1030664b87e71eae015402681130316)) (q (ReplayFast.packedGroup 6 0x1d2486f811f02f2010c03141798512034c365813101e205b40e382fb10aa1e7414081790e92437c454811e85030bec1404289801603c2140c0b1069909ee09d817283f7002c0fd427984f20a0413d82891a350abe7a48e3085570a8c0e242a982ce168408a42a59d5217bc75542a3831a168406942a1899212da14fc57110a1095608d82548537437c0f8413ba1c204ec3068469218d0a4e2de8e0883f7066c0fd8c7903950a2e753820085130a041d58d28850309e413d83c10752347213dc3c50786137213cc4b318ae0f1c1d88f0684e3375476542359f3e388488f40f181e225c40b7823481e308d40b889d301e2329c11a40f193fe0c8c18683470f363d5c138823504f203c463e89c719e227f213cc4c519a618cc4bd89fc84e308d437089fc84cb3adc15f8eae84bf059c0be818e849f459c127425585be0aca127c255049e4584132425586aa097c012823a849f09541308171045608ea01bcf391835007e01b801f05ea0ba401a859b217508ae1aa802483bf096c1888f6703a9001e13881df049e015400381a102420bfc42a879d04561b640c788a7045908ae127913703bf05cc02a82ff049e13e405e81df1be2171c1258121171a21520efc24f00aa1a4c115884d03be324436381a1000d077e02a82ff049e13e405e81df04eb0bfc04181f10242002c1908c51031d077e0ef822b80c6020a0efc24f0d2601543958083000e009436282750a261e2c0d08121064221543cd87750456077c0b34275821e04e44268fc7034e009c4248510849f093c138c00b0105041617f831f1eb20442057c10d015e041211bc39920d10006000871f0f8608da0cac3db008a402a069c0d316c60652003c0070501095e0038e0484a7001c58f421f800e087a128c0070c9903de00380f6804b001c012424f800e1f22126c0071df9090600387a8847b001c4e2423b800e268a11cc007169508de0038422846b001c4fb422f800e302a116c007181908a600389d0844b001c24f4221800e128210dc0070949083600384a68417001c5a94209800e2e4a103c007175108160038baa8407001c4f34201800e2e6a0fdc007177d07de0038b3683e3001c5f941ef800e2fd20f5c007178d07a60038bfe83cb001c60041e3800e294a0ebc007146d07560038a6883a7001c53341cf800e25ba0e5c00717a507260038bb6838f001c5e741c5800e2ae20dbc007136906b60038b6e8337001c5ad4195800e2df20c7c00716fd06360038b808317001c4c94183800e2bda0bcc00715e505ae0038ae282cf001c57a4161800e2a020aec00714e5051e0038a0a828b001c54d4143800e2a4209fc00712fd04f60038a98826f001c2104133800e27ea098c007168d04960038b248243001c5a4411f800e2fc208cc007174d04560038c088223001c535410d800e2f82085c00713b904160038b648203001c59740d5800e2b62069c00716fa1b845c140d18cca18c2066c4cb0dda13b2063c00713a2271416489b4816b01ac1ce40b39abe180a04fc4c506021aa42d984630e7e07243cd879d0c6e18ec2ce877502ee1d2411f8101020a0a2c2a5809f016a1c9c37d81e50eba031c2e481f2815f001c63c8bda815b0de488340ab85de142c055865907723be2055c3c5077d022e6798e6501c634f2044c00715a22a0c5ad40879cce39a473083bb000e399c7348e611b8a1d042278fb88107001c4fc4081800e2f7a024c007136a01244fd407f8da229c2031c0071e7901560038bd0809b001c70c400b800e002a024cc7313cd00be1cf808680330c8485690868023135c356400f85f62152003c055005e003c008831501aa01340688006801f00bc007807f000d003e02a802f0092003c0c980191476066c4dc4019801e012402a8193005e00645af400f80aa006403c802f021a01240078063137228ec2b9808280c7012402a802f003226b425f8a350de6105c22d8b5e801f16c42698055005e1b6447082ed001e16e418c884f11be44540c184b9021a137c3f38f57041600bc00c89ad127628d202ac06300aa0044389804c80c7012402a802f010226dc031819b0e2628e2040c049010216c4269805500c60224017801909b21c4c86d89630e7628ca044c5b109a600bc04084bf00c6015400c84d90646020c1808c93011631f486d89aa8107066c4dd40818092015462a8063005e26e40cd87131475018e017801900c628d402a807f8e260122031c01902c2151a02ac02f000e0132017c04d005e44c40268055005e010c03f80490b62018c08f84bf0e260bec269802f13d205e42e583210f361e740ae8a7d1b321dd43a48951082e166c3168bdd108602a406f83ff06ea1d94562407f80c612fc0248713005e010c02485b109a601fc08f82fb005e267c19085cb06b6305c6cc8f890f3a1e7c20b84190c660a442cd85f30ed22764231884302ce02a44be83ff0b0a0dd40984063809200bc22b81610506018c0f483211f12010c0b54063809216c4269802f08ae1c4c25f80d50086018c20f89a9021627b2031c2fb06b62cf47f281c680ab013400c80490b62134c01784d908ae1c4c25f83050102047c021813300c6063c47f841f09c2074c3f387e90b3e16743bf87491ebe229c825862d031a1abc0828101051602ac31b808300aa2e2a041c457067a30cc0c8813909f20cdc56182b71159) (q (ReplayFast.packedGroup 6 0x18240dc853d0abe10441b2822701ee0354028870f01660dcc028870f01660f2c1b28d8301b237e402e853d0abe104467c860909b6089c07b839f03723fbc06b84ef0ffe20047d58e0f04363944239847b1b9640b474c40d780a21c3c05983cb06ca182429e855f082203641fc822701ee03ec0c080d719061c3c05d80a302a61b2414b40d780a21c3c29e855f0822036407240d581aa038406b40fb9b6217c42f98eb081ef361c67e80e11d2103961fb810702a5036630480510e1e0d9429e855f082202cc1e5839f0372089c06c8cf919fa03561fc80d519fd036630480510e1e0d9429e855f082202cc1e584db073e06e406c8d8300ae052c6e58e510e423eac106821b089211442398e9707ee1fb206cc60900a21c3c1b280b3073e06e411380e11b0e035e1fc8d8901ab17cc27787fd0f8604da055c0ab07ce017a037c155027601ba062c32101b2040a057c6b30ed5027e1f2827900bd02060058029013e071436e818d01023274072409f813e0a0c0be828d051e00a412f86ef219a060a04fc09f0052057204fc09f0dce045204fc6e30dba32741164081845a04f464d817d215e1b9c151405f80be02040e484270992395404f408182e202040859161004a045464e86dd0219020e21385e91722372420980d718b5020601480d480bf027c4ac805f021a02040d8809e8103042c012805f021a1b5c040405f80be0c7c19083230106040436581e280bf094c04f84c50d560bec085800b067e02bc1a38117099a1e6c3ce821501d23d5c3a48f5f087a0a641bd80430d1a017c04140c38d421cb4352409f813e02040b88bb90102109c52b8dd90f3a221c1c28be6813f05bc040409d99c611ec66e409b81f6156a041c083171205c4104408381362e5c04e8083147d02760b78208813708245b186db0411020e6ec88eb0411017e63e81e2807b0c4c7bb4029807a05b406280c70092020c37186dd1a9a017c014812103aa08b40618c7901ee027a014c1b903ce00a202fc6e3031d00f60b680c5018e020c37186e70dba00f407f8641090a353402481b9045a017c0c7812103aa421c2628c790eaa07c43a488a7013a0944734405f8372163c02f81d70206421c3aa8f5f04e642bc405809b03fe166c8b7825680bf04840ea9087098a31e43aa805f03e103fe01e80c501061b74371816d018e04142e38049037204840ea80c3102203fa082c08302da353207fcd7d0242063c11681f3114e1dda01ec16d0079039637a8114818b05b401e80830dba1b8c116816d018a077c0a340c58106041463c80490dc60c440628485024204f412d83290186039484340c581fe05b404186dd0dc6031c02483111a120314332814303ee095c0d381a904b6030c2d78f6b1b19041607f816d01061b7437180c700920c440eb8161031a040c061825b0652039469a84851a1219040628c7b0cca095c0d385df0ada0bc46c68db304390396262830d0eaa1d247af815f0d6202a42cd822303ba039207fc16d01061b7419886e3018e0c4409e825b01fe1214103818f045a075463e832709ae048c3aa875721123d7c3c187ad101503fe07f820b040a31e414540ff809203fc0eb818d0206030c1938ea70cca095c647880b1cde363441288c91eae35d40b181dd05620bdc54a8eb881ff08b463c80f79d4e07c2063c00b0091027e10381d5031e04740f440838092458401240498106027c0b6810501ee027c0248193218d012611e8229063e0bfc22b81330d52031c39f83450c661e6c3ce877f0e923d7c11f80ff0086012418a90c5107231b413f826d04ee09a438282550edd031e099823d04520c7c06382cd031204fa082c09f050a04cc0828229013e35bc78484f9032208ec05e85c721ed04160b6809e81ef027c08280f7050a04ca07bc10501ee062c04f81190476439c08a84c5189208a208cc1050d96027a082c09f02da041411e80f7022a062c11480c7063e04a40bf8132820b08f4082831d063e0c94114824f2219041607b81150316027c0b682290ee221a409940f78bd6062c04f8c450ec61b7c784823b047a0464354816d045205a487981b6813f1dec0e7817f020a08ec04f81e104760ca409984c5022a08a433a85cb0316434c669879d01fe18cc13f883904d1027e0e781b7013e1b8c07b409f865204cc08a82290cea2aa404f41059b0205ca069c6e504ad01fe03f817104ad01fe12b80d302de01fa069cb8716e61304415830104ae0c8c1a389370f3a166c3a48c3b02bd03460698c0f0c7a2fda062c1410d1e09f472080d0809b045402682310b5205ca026c115020a08b408f816d023e01340c6820503962a343ce874921be03140f7411f82e6047c37a82610b0212b40e1411f8dea3792082c205023204540a2822d009a0634165811f020a1bd41968259036a08cc0c14105840a3114026818d0596072c082903f03c9047e08a822d00f2047c0b68110823f051411c8205009a06340d1819d03c9046609981150b520454041823d0dd6046440f80c6823316940db826f0dd641ac43f81990405045614480f1022a002c15981d3004a1b5c11781310232071c069826f059236ec021811e8567009436b822f026204640e3800b01a609bc1648dbb0d9e047c08b80e882630a240988172851303c408a81798dc60092098c6cb02620a24069816d01e2071c17d88550f3a) (ReplayFast.packedGroup 6 0x38bc0a882411b8104de0b08f9d02d103f603084730e8a00240a480fd1c560f541e7840b1c6238a471a82af0a3615040c087fd0f8604da07ec0fd1c5d01860a48e2f07ba0f4c1ec8e311c5638a41208dc1029638bc0a483dd1c620f6471483d31c5615141208dc1029a37b40be806102b9052e7178479029a37b20a4ce2f029238ac08b8e3101f638a40858009008a32020a4c1490012109c0a48009080a01ac7178c6b0abe0e74203814b1c62143c7149049030a38ec0fc8e37089a02cc0f8414b829200242028e351c5e04cc71483ed1c6617b42148114829338bc63580d501e238a42878e30828b0024157813681fb11e40a78dec80bb38bc08c8e2f029201740dc81b103690176717805d1bda11e40da405d838e052c02d8e2f1b8200b401787211f5603f402e8e3708a2058207ec05b1b8200b4017871b1ace0514717405d829201dc07e805d1c521f7c1c1809f0d360b14283847303690726312869b02c211241c28660838f017471483d7038d05166f684790289071e71781b508f237b40a480770387076c27841b7829637020dac05b033a38ba0d7c7b71f5605f20aece5902b906760be87d31ace05120bfc625035d05260ce8e2e80bb38bc0ce838300ee0d9c1f18e2f00ba1a6c0da405d870601dc1b383e30a9e0f840a484350062016c71781b7037215f4411802f1c6e1c6c39086251ace3eac27a81c302ba05fc2a484491c6a14e42ca84cb0d8a01720e1ce2f08e611e434b82c51bd906de1c1807706ce0f8c7178e93036b38dc0d4c44d18e21eac7d5816082930e0c03b836707c600c402d8e2f02921e9c3d587af1ace3eac3928523005e42cc71c81b90a9e06a40da8d4f1c6e11340b041b5870601dc1b383e31c5e359c2918e3903720f8402d86011c6a15240ae81b188f213c46f641a98afe1a740124149870601dc1b383e31c5e31c471b81490d36067610f8e3882930e0c03b836707c638bc6388e3707c205240dc819d035106be0638666835314b471785891d2638e423b85230f6e3eac0bf8449018e41620a4ce2f0062016c017871b1ace148c71c8e3b0292152472141a78a92204471a41a3880a38d20cec60f1c7506666de81991d8a11f476a419988f209c200ac01508250656672870683271e54149419182b2055c48d413f827e260a0c5ce7b1d0a03ec74e41899cf2045c73a4183945608e2084c109031d06061cf856682ff0e7c112417d873e086a0b4c39f06d5058e1cf8d6882c30e7c106415d873e0e3a0a4c39f0719051e1cf8388828b0e7c1c54143873e13ba09bc39f026d017e1de805e827f159402f41338776017a03ec07d00bd04c620e805e82530ee402f4123876e017a08fc3c300bd04761d9805e82330ec402f4117875e017a089c3ad00bd04361d5805e82170ea402f4101874e017a07fc3a500bd03ee1d1805e81f30e8402f40f7878e017a07ac3c500bd03c61e0805e803f247400f40e5a17e007a06cc50d0225035e297819481ab0ed402f40b392b204ec0d7408b83621b5c012405d8d821b4c35d4051804a012201bc06708f211dc70140238a9e1bfa010cdf700ce11ec7454001800201740248c6700ba012429e805109921c3c05983cb09da0084000855f00ea05ec01b84f5004603c449286e90db612dc222874b134e28044ea89950b4207f2011c55f0a7a00dc27a805d00920144264870f01660f2c2768021000218241b2807502f61bdc2fe861f0ff60a8405484450e96269c4ea8023132900de02e80490a7a0144264870f016600042af84110a1a165425b808b006d0086000805d00a214f4010870f00ea0fe48ab8049004e14a4222855718cd008629e80510e1e157c208802101ae132406a8153020e1c3c2af841108be054a06ac0510e1e02cc30481a101ae13240b7807501a9035e02e8048804314f4028870f0abe104430480b300ba089c1b281a100420924122829702a61c3c03a8049099205bc06ac39304220522052c445119d00861e5861b01aa03c2000c0010a7a0144387805d0496008412185990abe029427a40d59b6203ec15240a591661114150804880430004028870f0a7a157c20883f5096e022c459400180a21c3c059839300a21c3c29e822706ca1824059805d014a000425b840b0f6201d406a80210daa111a06ac499009100061e5839f0372157c20884c907ea102c30d81151b62000407240cf891214a2052c0510e1e0dcc059405d80a21c3c06a8c6f00160a84028870f0a7a157c208805d011703e407a405d8a7a0144387855f082202cc1e5836500ba337c03a8027019e14f4028870f0abe104405983cb06ca017466f8075004e02946d680d518de002c26484ed05060dcc304808b073e06e411380d702960a7414b82470f620ab416b8d3f0816121416887890f1a1bf43e18e0f0ffe03643358d9301cb33e467e85f11a01036609b84ef1d1e387423d8f2e81af0a0c04581530912111c0a487ed0a1a0ab443182d1227e1e2437e85eb0f861ffc09b84ef1d210356028870f016614f42af841107960d9402e8cdf044e035405280d71b5a16bc10c862f05ee102c12386d50f610356387855f08220f2c66f8075004e035406bc3cb19be102c6bb82a10a52045407d8db10cd6038c67e405d80a21c3c2af80750a7a0174050802707ee3c8425b80d5888a102c1b7405d80a21c3c05983cb073e)))) (q (q (ReplayFast.packedGroup 6 0x30c0428115026201cc35185091482021c1fd84030102101405481b90b6a03ac169872f0f1a1d243e2804721be0882039cddd0e9e074401f90a1221d014601b81510092017c0638029007a3a9c33282571ba20424028405f809201cc13d403d827605cc082813b02e613447538049018e00dc03b883f00520c4c01e805f1eee02ec08a813100de0e640648403015203ac39787490536011a064cd3b032501460b58c8503dd00de01b813b0ef6014201bc0b30faa04ec0a08d0902a601240b98d4d018e0d4c0048465009e08d412b80371d2e047c68140bb8b1e006c2a98586814b047c08580d51a19025600886051f8e0a7a045c58f00363e42031c0630116331407b8c1e8117047c0788c2280c70254610405f808a08d2007c16d001d011e0d68c61038900ae8b0802a806f002c12b8672805705cc8b080c70bd6003c0269131098a1aac003825700aa309c01540118022006c1604021806e008200dc0470aee006c2138050808f006c05d8e9b03b214bc00d857d0065006e00d84eb014a006e024852d0aee15ec00d878b0052018a00dc577009214ac296857b0036134426680470016095c0658eb2808f15dc024857b003613441aa8062803715dc2be85310a5e14ac296857b0806011c003800f003609ec2978ec30fde2e4413380c8808f100c36e804708ce11b421d83550092002c00d81510fde022c064805f0555011e201804901ba011c005810681bb1b74153825706aa0a9c0028eb31cde03cc155405f800a0a3c7518d0300be39f2065c2a9045903267308e6301f6399a062c0c51de2343c08c8ee2818b031402f81011e09031668c80fb1a4502ee295852f082e15dc05d8e23022902ee2be8131082e14bc2958e2300910296297852b1c45025666180f51991022e0458d1f1a5603ec68a408b81163bec08c8ee88117017c0808f10806700cc77f8f29025234c2019c0331dee047c68b403381aa017c69340199bfa37e40788dfa802317fc2c74009801239e4747812919f5003e00780110092031c003808b1a1203a451582ff031e04841908019068207543ce81550502059c09a8033099a032c031408b9456003c13a801180aa003e045800f039602cc0f58683018e066c0b98d6f09f237c409c8125017a102c2e381f30eee229c0cc400f85fe022c34180b30092031c07480950306063400780110f3604443ba8e70812b02cc07480c71ac61a0c0b984f91be204e405e840b0b8e025419080c518f2010c0fb4095898a0bfc1a38cd30f361e743ba874903e608fc08182910331022e045804880e745841154057813e13ac02b80730232047479a40739a423c7407b8f1680df062c0c480ff02663a0a02ec065013d016e45982a1014a372202cc3f90c0a02aa02bcd311a66045c690403d8de200f2018cdb7081d00be0f681e7017500b62dd806e8057082c63c82008013002408f80d519e9002667c805f1ced00160308ced00b6076c00282ad0fea015a002c06119da389c02d8e31038238bc07b802d1bda0164002802f084a00b46f6805b1c62389c0308ced1c5e03dc3908fab02fa11e471581db21521fd40e08e0f1002050c02e8009015617cc1578e330816178c29a83f90d0e337c4c1400580c233b4713805b1c62070471780f7005a37b402c8005005600c469c8e2900e611e471583cb00120fe471985f302861fe43ff8801200a1bf4707812705a60b4483e82fb01c219da039c48b02f901760308ced1c4e016c71881c11c5e03dc0168ded00b238e470b82b102fa1f4c3ed90050e4a04ac002802e80b7389c0308ced005a37b402c8e2f00b638e470b821f056238ac02e817d079a0f443e987db1c52002480287250062351c09590b31b8203b407180e100ea34e46b6804706b90176717806119da016c71c821f1c56047c02f80091c520fbc2038d391ada03741f783ed1822012202dc06119da38bc02d81b900ba0184676805b0372153c7178c6b1e3201cc1e687f5215238a41618031035238dc296862511320324224813680b701846768057005a37b402d809500c233b402c8e2f079a0f447148031035200bc71b87210a5a1a6c7d581c902790256717806119da017608c805f1c5638a484d8fb680b7016c0308ced012a15f402e83d100ad01760308ced005a37b402c8e2f00ba38ac1e68e29006206a40178e370e423eac0b081c9089205fa039ce2f00c233b40168ded00b238ac23c819c80b701846768e2f18d6047c08c805f001238ac71483eb1fce1fda016ce2f00c233b40168e2900be00c409b814b1c5d00b60168e3100c233b47178c6b00b6047c08c80091c56101c03984050e7212242b7405b805a38c40308ced079a015e02e8e2a805b01846768a2500b62004016805680b7051c02d806119da38bc07b83730ac231ac2b585190a2e38dc7199033019e0fd43f6405b80c215842a181c31c7100b60308ced005a06da02bc7c71c1e051c0308ced1c5e03dc2b0802f00ae35b40a2805b1c5505161e5840b0289051e0308ced1c5e03dc7148147029200c428d8d5d1f2e058a0a4c06114ed051e2b08061015633b471780f707c615040d14061829201841e78e2b07b638c42a280fd028e38ba0a5c44f036d018671480fd029238bc0a58e2b00c2051e0d780fd028e0522030c14900c238a40a583df1c5607440d391630e89052e0a483d51c62) (ReplayFast.packedGroup 6 0x3a742f985f11d3e00ec7504047807200640a78057001203a401080670be617c402384791c0200ec6ff40479d0e3a2401dc5351b5500be17f8a0d0cee02f404440078032105c01c802f0126001a017c039013201ac037400780720544003809b1ccd001e0038061004f022c0c3801a800f054400c8417011e00e4003802f1b9a3a7473c803b0e1a2072003c02d22ba11b465f843d06fe009c2998007092a104a017c17b005a00e400c841707be0644004814f02a2015c3fa90a9055a010c045801b066600bc02787a501e6011c03982a7140e29ec4bb8a7f0896310a027c1ab06a231048a8401980720544027809d004a0062033ce8508f237f2027c01900ae0f641e7814f0012029c0744019809a015c00480e900723a3c74881171d0230fc0a78e9908f6006201cc057016600e403380af009d019e23987b9029e0134053403988e61ee41ee8039029e029a01cc14f07b6028c03383dd012e11cc3dc80b7089e00b403c83fd030e001401c8136816f39d423c8df4815f105c02b808707b6035c297808d1d4e3e4400580e9029e0082033c41700ae021c64380af07b6035c297850f011a3a9c7c880e9029e019a057c057015e02ce00480e8815f013c1ea80971cf2399c043814f1bf600840778e9304263a8a027c417009e029600487b8814705446e681511b8e015c06a83d502a20024074814f12a9024e0dc80ab07be0644047809302a2028c0578dc51b9e06f405280048147015c00480e90372399c74e81bd0abe028c07e40af8156054404d80ab011e0f7c0498191015e39ec01d844f026d02be0dc8241037a38a4052c55f014704bc29b808a813b3a3c73b8e910482372a04dce611cd209046e2401d98b60074815400b8aa2002a048c09d19c1023601680ac811700b402683fa80b701a4063804b2016140c27f8381088d01462a6800a806f015406d4033806600da027c0d301a100460088055007e00b404483fb00ca36cc29580e500b5004606280a5018a004468880f91a350046062811302523b92004c14f0012004402284930d2a13da022c04500d60f3c04c4033809e03c4019404f809e042c06a8ee6809f013c779400980120046026808a801301340468091029e0034004848f002236b401380a10111002604b802d00860234848800d001202440a880571d4e014403480c10c06110c15380270142028c05b841300fe1b2404d408b801a01e2039c2d10f0e3f7c23886291b8d01460398051096d013e07d8f06806700dc08b81331dc500a64b98a01019a2752006c00d016600cc00f843b21ba42747b0804f0a520544031401f80fe00b40068057011614ac29a85c10156007c62c80290106085c858800902e9022e045801f088208dc2d7408b801a17147ca8055003e23c461a8083019501ce0168159096d013e005808b0365007e01680b3001a214c1f484b7108e056400f80270732002c0319091006b00fc00d40338a6602cc006802d00e21ad47538de11f7619842208d611bd2181c0058062801b00343058072801b01cc2cd8035008202bc006814f0d220a52006c00d0066037404f8063009e10ec294404f9f3e033c0274033801a34fc2fd83cd081900360558605001a00ca06ec60500e5034e069810b01aa39d2069ce8101f639da068ce831d1e03e473c4037806e3bc4772810d1df100de01b8f0501fe3c9201bc0f902463c3a003c037000d005600a8006819b392c00340cb832a001a02dc05b000d032617080068107020c00340c78542001a061c0cd000d02ee75e8006815b395400340959b92001a044ce0d000d021e3728006810b10bc00340819206001a03fc385000d01e6711800680ef319c003407398ca001a038cb63000d01a6608800680bb1b6c003405782e2001a02ac16f000d0136213800680931b84003404389da001a020c4e9000d00b626480068057221c0034029800e0e4c0e640258856001a00dca45000d003e02b8007800e0122005c58f0036161a003c02522c2002c02a80290082001c012802b0bd605cc007804d06921e743a4805d04ba00b2014c05502e6010c01285eb001e01342eb824d00510156020805480bb32ac0b340438082001c01285eb008605cc007804d098a244c0b34043804a00ac0448197000a3e84131404180f20092014c301004a02b401540258082009436e80410052010c08a822d193a059a021c179008305cc02e80250dae010402181fa80bb0154020c33f02e6003c62f90c6806f02847e14015982212dc2138a450e86020c6da80148023110c2474009806e109c0a08009050e00dc0a08009009e2912004c037008224f40048e2d07361a24206840f00220172004c7e10011017e07b80f119f100f667e8e91023e3a72004c041001200dc36d893c801300dc67880410886009c01b893d088200f409d805f002202ec6eb86110826234c04a91530011017e01e80410962041c2218027006e05043a180b7033e017c31381530b1a034c03f80d100c204c42c8405f8cca0ab40a9858d008f01847568dd1092239ba020c1411e26011c020815900a3055c013404796c600da020c03709d212da01ec071028200dc21d8f13098e3ad40878fe702b2009c424804102a500de13d805f00520cac19f803d006e01dc0a08473055a0124063815100a2342c8068689212619f434280691006181c0d582f300c2)) (q (ReplayFast.packedGroup 5 0x9401180a9002a02f403b85c70bf2013400b8089001600d400c8021003e1e743a4879b1eae0004191801d03ea057c0ad84a9095605940bb80030ebe014c10740259b3e1e7c388804d067e166c00685f701d2171c33b80bd00ed007600880050012367c3ce802b0f3e1cc43a4879b009a0c8c00b8025003a01fc57e40259eae003c0af815b003212a43ad4011802e0004507800505fe009405d8a7100561e741a381a100210096002801700e20bfc20a83470f3a00ac02e8a708017021c005400f8262003a010c07d001d007e05f800e803b02c4007401b81be003a00cc0eb001d0056073800e802703840074009802e003c043800514da0c8c0048af91e9e0134262807f181d002604380090192303a004c087000a0334536400580ae001402e8070800b001400b8a4e800b001400b8bd8800b004c004802d009a3a9c00f8069015230543a88831101602b4319882b000a03640124013801e00b407484d70002013403880811eae400463e801300922a2c0d08b28802702b45c74011863e290a003c0970032001a007c055009a00bc01680ad067e01fc0144005809a00140078ec9003600fc008806b00aa007c01880991b6606941ce40118022009a007c087005a0134056800f012a014404f400f810e013403f802d015a002c055806307f23e7c063801309120074220839918a616bc00a4005810e013404580691eea012c80584ff006e018c00780c700b6020c221839b00421d2c1338004806f00dc00480b4806f01a40448095014201942f48036806b001c0024033810e336c0268413081e23c4490839708de149c6a9402f80ae013401680ad13a9009601282d880270ddc009401d890e007200cc0870031009e1ef8032804701342004017809a0232009c01700260df47a0402180960d7200cc35504d5001600c803c800306e4017802d0002001409680851f6d00160dc8001000a00d401787f521520ccc03a804d005a022c1fe852b00f6031c02180590046280c006835101861a7c01088d300da02e442f40219026102c2e74005814a00ba000c1b9000200d40038004800300bc0008026800b008400281bb037a33f201ac02f215201d402688191e2900860108004805f02244088094804306fc679401980be33ec07a8e8e800f00bc04b8057001203a40038019082e00e40498045029e008403886c5012900be00c8039001200bc08580f10fee3a12017c0190072002474e810d0fee3a0a003c055005e00d4003402f80ae021c022800901d200ec0178a888077011400c84170072010401d819119120234098813e808301041fa8264807700e400c814f00ae00240748021008e) (q (ReplayFast.packedGroup 2 0x2a4838805d17f5001e00880050012000c6cf879d00561e7c38887490f363d5c000833f002e01c402683230b36003401280e90cee32ec05e80130036046c03b90710b8e17d42b0800b000e02ac1fc86c50121002e2e185c100662fea001c2ff0009000600282ff0012003c00880051b3e1e7c3888731005a) (ReplayFast.packedGroup 0 0x2a8011000a00b400b80710002000c6cf879d0e9200ac0038f390046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34752 : (runProg 6 (evenMask 217) (s34752,get4 s34752 0) p34752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h72 h76 h80 h83 h92 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s34752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1119 u24 24),(R (R Z4901 u60 60) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5855,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z2872,(R Z7339 u24 24),Z2872,Z2872⟩⟩,⟨⟨(R Z162 u12 12),Z4239,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1304 u81 81),Z5347,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2211,(R Z6454 u24 24),Z2211,Z2211⟩,⟨(R u127 Z3031 127),(R Z7652 u24 24),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u14 Z465 14),Z4527,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1504 29),Z5510,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2507 113),(R Z6825 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3320,Z7761,Z3320,Z3320⟩⟩,⟨⟨Z905,(R Z4795 u72 72),Z905,Z905⟩,⟨Z1762,Z5645,Z1762,Z1762⟩,⟨Z2672,(R Z7109 u24 24),Z2672,Z2672⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1144,Z5220,Z1144,Z1144⟩,⟨(R (R Z2051 u38 38) u39 39),(R Z6002 u108 108),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2893,Z7373,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z221 65),Z4344,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1354 u92 92),Z5420,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z6530 u64 64) u92 92),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z7669 u24 24) u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z529,(R Z4580 u60 60),Z529,Z529⟩,⟨(R u29 Z1555 29),Z5535,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),(R Z6855 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3355,Z7792,Z3355,Z3355⟩⟩,⟨⟨(R u83 Z967 83),(R Z4820 u72 72),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1819,Z5693,Z1819,Z1819⟩,⟨Z2749,Z7133,Z2749,Z2749⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4011 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1184,Z5253,Z1184,Z1184⟩,⟨(R u109 Z2121 109),Z6138,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2973,Z7522,Z2973,Z2973⟩⟩,⟨⟨Z306,Z4395,Z306,Z306⟩,⟨(R u83 Z1403 83),Z5443,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u45 Z2335 45),(R Z6599 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3208 u125 125),(R (R Z7696 u64 64) u92 92),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u76 Z548 76),Z4680,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5573,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2576 49),(R Z6976 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3427,(R Z7848 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z1009,(R Z4842 u72 72),Z1009,Z1009⟩,⟨Z1835,Z5734,Z1835,Z1835⟩,⟨(R u102 Z2779 102),(R Z7203 u24 24),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4044 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1245,Z5299,Z1245,Z1245⟩,⟨Z2179,(R Z6250 u92 92),Z2179,Z2179⟩,⟨Z2993,(R (R Z7633 u24 24) u92 92),Z2993,Z2993⟩⟩,⟨⟨Z360,Z4451,Z360,Z360⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5488,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6724 u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u127 Z3296 127),(R (R Z7731 u64 64) u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z724,(R Z4770 u72 72),Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5606,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,Z7060,Z2628,Z2628⟩,Z3489⟩,⟨⟨(R u29 Z1056 29),(R (R Z4865 u60 60) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1866 u108 108),Z5781,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2828 127),Z7263,(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3818,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1125,Z5197,Z1125,Z1125⟩,⟨(R u103 Z2013 103),(R Z5863 u60 60),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2879,(R (R Z7346 u92 92) u108 108),Z2879,Z2879⟩⟩,⟨⟨(R Z166 u12 12),Z4247,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1315,Z5369,Z1315,Z1315⟩,⟨Z2230,(R Z6470 u24 24),Z2230,Z2230⟩,⟨Z3035,(R Z7656 u24 24),Z3035,Z3035⟩⟩,⟨⟨(R u14 Z478 14),Z4535,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5516,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2512 113),(R (R Z6832 u92 92) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,Z7772,Z3325,Z3325⟩⟩,⟨⟨Z920,(R Z4801 u72 72),Z920,Z920⟩,⟨(R Z1786 u39 39),Z5653,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2676,(R Z7113 u24 24),Z2676,Z2676⟩,Z3583⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z1148,Z5229,Z1148,Z1148⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6046,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u113 Z2928 113),(R Z7502 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z247,Z4352,Z247,Z247⟩,⟨Z1358,Z5426,Z1358,Z1358⟩,⟨(R u45 Z2297 45),Z6546,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7673 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z534 u12 12),Z4651,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1567 29),(R Z5539 u60 60),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),(R Z6863 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3382,(R (R Z7802 u64 64) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u83 Z971 83),(R Z4824 u72 72),(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1823,(R Z5699 u60 60),Z1823,Z1823⟩,⟨Z2764,Z7139,Z2764,Z2764⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4024 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u83 Z1192 83),Z5262,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2136,(R Z6166 u64 64),Z2136,Z2136⟩,⟨Z2979,Z7535,Z2979,Z2979⟩⟩,⟨⟨(R Z322 u39 39),Z4404,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1414,Z5452,Z1414,Z1414⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6630 u108 108),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u127 Z3246 127),(R Z7701 u92 92),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z564,Z4688,Z564,Z564⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5578 u60 60),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2587 49),Z7029,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3452⟩,⟨⟨(R u83 Z1018 83),(R (R Z4846 u60 60) u72 72),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1844,Z5739,Z1844,Z1844⟩,⟨Z2794,(R Z7229 u24 24),Z2794,Z2794⟩,Z3708⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4200,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R Z1252 u72 72),(R Z5304 u60 60),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2184 u108 108),Z6274,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2997,(R (R Z7637 u24 24) u92 92),Z2997,Z2997⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4463,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1487 93),Z5492,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2477 80),(R Z6757 u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u127 Z3300 127),Z7736,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4774 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1733 u38 38),(R Z5614 u60 60),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2651,Z7064,Z2651,Z2651⟩,Z3512⟩,⟨⟨(R u93 Z1076 93),(R Z4885 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5838,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7271 u64 64),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,Z5208,Z1134,Z1134⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5962,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2884,Z7354,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z181 76),Z4288,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1323,Z5398,Z1323,Z1323⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6486 u24 24),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3042 127),(R Z7661 u24 24),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4547,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1528 93),Z5521,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),(R Z6841 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3335,(R Z7777 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z924,(R Z4807 u72 72),Z924,Z924⟩,⟨(R Z1791 u39 39),Z5666,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2680,(R (R Z7117 u24 24) u64 64),Z2680,Z2680⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1172 u24 24),Z5233,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z2067 102),Z6082,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2942 u125 125),(R Z7506 u24 24),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u14 Z261 14),Z4363,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1370,Z5431,Z1370,Z1370⟩,⟨(R u109 Z2314 109),(R Z6566 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3182 u64 64),(R Z7678 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z539 76),Z4659,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5547,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2552 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3395,Z7810,Z3395,Z3395⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R Z4831 u72 72),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1827,(R Z5705 u60 60),Z1827,Z1827⟩,⟨Z2771,(R Z7145 u108 108),Z2771,Z2771⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4031 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1229,Z5266,Z1229,Z1229⟩,⟨Z2152,(R Z6187 u24 24),Z2152,Z2152⟩,⟨Z2985,Z7540,Z2985,Z2985⟩⟩,⟨⟨(R u103 Z342 103),Z4415,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5459,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6654,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7708 u92 92),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4704,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u80 Z1646 80),(R Z5584 u60 60),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2604 113),Z7043,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3458⟩,⟨⟨(R u83 Z1025 83),(R Z4854 u72 72),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1850,(R Z5744 u60 60),Z1850,Z1850⟩,⟨Z2817,(R Z7235 u24 24),Z2817,Z2817⟩,Z3718⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4211,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u29 Z1266 29),(R Z5310 u60 60),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2188 u108 108),Z6366,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R Z7641 u24 24) u92 92),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4488,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1493 93),Z5497,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),(R Z6799 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3305,(R Z7741 u108 108),Z3305,Z3305⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4780 u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1737 u38 38),Z5634,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2661,Z7086,Z2661,Z2661⟩,Z3531⟩,⟨⟨(R u93 Z1088 93),(R Z4890 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1964 102),Z5843,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2846,Z7312,Z2846,Z2846⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,Z5215,Z1139,Z1139⟩,⟨Z2047,(R Z5986 u92 92),Z2047,Z2047⟩,⟨Z2888,Z7366,Z2888,Z2888⟩⟩,⟨⟨(R Z190 u72 72),Z4308,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1342,(R Z5409 u60 60),Z1342,Z1342⟩,⟨Z2244,(R (R Z6506 u92 92) u108 108),Z2244,Z2244⟩,⟨Z3079,(R Z7665 u24 24),Z3079,Z3079⟩⟩,⟨⟨(R Z510 u78 78),Z4568,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1535 93),Z5528,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2524 49),Z6848,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3347,Z7783,Z3347,Z3347⟩⟩,⟨⟨(R Z931 u81 81),(R Z4813 u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u103 Z1808 103),Z5687,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R Z7127 u64 64) u92 92),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4000 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1178,Z5243,Z1178,Z1178⟩,⟨(R u45 Z2096 45),(R Z6122 u24 24),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2963,(R Z7510 u24 24),Z2963,Z2963⟩⟩,⟨⟨(R u102 Z292 102),Z4375,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1386 u19 19),Z5438,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨Z2329,Z6578,Z2329,Z2329⟩,⟨Z3197,(R Z7685 u24 24),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z544 76),Z4667,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1593 93),Z5568,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),(R Z6947 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3413,(R (R Z7831 u64 64) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z989,(R (R Z4835 u60 60) u72 72),Z989,Z989⟩,⟨Z1831,(R Z5714 u60 60),Z1831,Z1831⟩,⟨Z2775,(R Z7162 u64 64),Z2775,Z2775⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4039 u60 60) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1236,Z5292,Z1236,Z1236⟩,⟨Z2159,Z6214,Z2159,Z2159⟩,⟨Z2989,Z7544,Z2989,Z2989⟩⟩,⟨⟨(R u103 Z346 103),Z4432,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1472 29),Z5468,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2435,Z6682,Z2435,Z2435⟩,⟨(R u127 Z3292 127),(R (R Z7722 u64 64) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4716,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5602,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z7056 u24 24),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z3464⟩,⟨⟨Z1034,(R Z4861 u72 72),Z1034,Z1034⟩,⟨Z1857,(R Z5750 u60 60),Z1857,Z1857⟩,⟨(R u127 (R u103 Z2821 103) 127),Z7257,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩,Z3730⟩⟩,⟨⟨⟨Z147,Z4228,Z147,Z147⟩,⟨(R u93 Z1287 93),(R Z5337 u60 60),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,Z6382,Z2198,Z2198⟩,⟨(R u127 Z3026 127),(R (R Z7645 u24 24) u108 108),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4507,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,(R Z5503 u60 60),Z1500,Z1500⟩,⟨(R u49 Z2498 49),(R Z6821 u24 24),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3316,(R Z7748 u108 108),Z3316,Z3316⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4787 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1752,Z5639,Z1752,Z1752⟩,⟨Z2668,Z7093,Z2668,Z2668⟩,Z3540⟩,⟨⟨Z1114,(R (R Z4895 u60 60) u72 72),Z1114,Z1114⟩,⟨(R u102 Z1969 102),Z5848,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7335 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1121 u24 24),Z5193,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z5857 u60 60),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2873,(R Z7341 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R Z163 u12 12),Z4240,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1307,Z5358,Z1307,Z1307⟩,⟨Z2212,(R Z6458 u24 24),Z2212,Z2212⟩,⟨(R u127 Z3032 127),(R (R Z7653 u24 24) u108 108),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R u14 Z466 14),Z4528,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1505 29),Z5511,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),(R Z6826 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3321,(R Z7767 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z906,(R (R Z4796 u60 60) u72 72),Z906,Z906⟩,⟨Z1765,(R Z5647 u60 60),Z1765,Z1765⟩,⟨Z2673,(R Z7110 u24 24),Z2673,Z2673⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1145,Z5222,Z1145,Z1145⟩,⟨(R (R Z2052 u38 38) u39 39),Z6006,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u49 Z2895 49),Z7374,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4347,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1355 u92 92),Z5421,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6534,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7670 u24 24) u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z531,Z4583,Z531,Z531⟩,⟨(R u29 Z1556 29),Z5536,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2529 49),(R Z6856 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,(R Z7795 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u83 Z968 83),(R Z4821 u72 72),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1820,Z5694,Z1820,Z1820⟩,⟨(R Z2757 u38 38),(R Z7136 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4012 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u83 Z1186 83),(R Z5255 u60 60),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u109 Z2122 109),Z6146,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2975,Z7523,Z2975,Z2975⟩⟩,⟨⟨Z308,Z4399,Z308,Z308⟩,⟨(R u83 Z1404 83),Z5444,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6602 u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3209 u125 125),(R Z7697 u92 92),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z550,(R Z4683 u60 60),Z550,Z550⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5574 u60 60),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2577 49),(R Z6978 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3428⟩,⟨⟨(R (R Z1011 u19 19) u24 24),(R Z4843 u72 72),(R (R Z1011 u19 19) u24 24),(R (R Z1011 u19 19) u24 24)⟩,⟨Z1836,(R Z5735 u60 60),Z1836,Z1836⟩,⟨(R u102 Z2780 102),Z7207,(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3668⟩⟩,⟨⟨⟨(R Z113 u19 19),Z4192,(R Z113 u19 19),(R Z113 u19 19)⟩,⟨(R Z1248 u72 72),(R Z5300 u60 60),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2180,Z6254,Z2180,Z2180⟩,⟨Z2994,(R (R Z7634 u24 24) u92 92),Z2994,Z2994⟩⟩,⟨⟨Z366,Z4452,Z366,Z366⟩,⟨(R u93 Z1484 93),Z5489,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6729,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u127 Z3297 127),Z7733,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4771 u72 72),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5610,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2635,(R Z7061 u108 108),Z2635,Z2635⟩,Z3493⟩,⟨⟨(R u29 Z1057 29),(R Z4866 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1868 u108 108),(R Z5783 u60 60),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2829 103),Z7266,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1127,Z5203,Z1127,Z1127⟩,⟨(R u103 Z2022 103),Z5864,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2881,(R Z7351 u92 92),Z2881,Z2881⟩⟩,⟨⟨(R Z167 u12 12),Z4248,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1317,(R Z5370 u60 60),Z1317,Z1317⟩,⟨Z2235,(R Z6474 u24 24),Z2235,Z2235⟩,⟨(R u127 Z3037 127),(R Z7658 u24 24),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4536,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1509 29),Z5517,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),(R (R Z6838 u64 64) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3326,Z7774,Z3326,Z3326⟩⟩,⟨⟨Z921,(R Z4802 u72 72),Z921,Z921⟩,⟨(R Z1787 u39 39),Z5656,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2677,(R Z7114 u24 24),Z2677,Z2677⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1169 u19 19) u24 24),Z5230,(R (R Z1169 u19 19) u24 24),(R (R Z1169 u19 19) u24 24)⟩,⟨(R u103 Z2061 103),(R Z6054 u24 24),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2933 113),(R Z7503 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z249 14),(R Z4359 u60 60),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1359 u92 92),Z5427,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2300 45),Z6550,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3158,(R Z7674 u24 24),Z3158,Z3158⟩⟩,⟨⟨(R Z536 u12 12),Z4652,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1580 93),Z5540,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),(R Z6864 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3385,Z7803,Z3385,Z3385⟩⟩,⟨⟨(R u83 Z979 83),(R Z4826 u72 72),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1824,Z5700,Z1824,Z1824⟩,⟨(R u102 Z2768 102),Z7140,(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4025 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u83 Z1193 83),Z5263,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2148,Z6170,Z2148,Z2148⟩,⟨Z2982,Z7537,Z2982,Z2982⟩⟩,⟨⟨(R Z323 u39 39),(R Z4409 u60 60),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1415,Z5454,Z1415,Z1415⟩,⟨(R u109 Z2358 109),(R Z6634 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u127 Z3255 127),(R Z7703 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4699 u60 60),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5579,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2589 49),Z7037,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3454⟩,⟨⟨(R u83 Z1019 83),(R Z4847 u72 72),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1845,(R Z5740 u60 60),Z1845,Z1845⟩,⟨(R Z2809 u63 63),(R Z7230 u24 24),(R Z2809 u63 63),(R Z2809 u63 63)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4203,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1253 u72 72),Z5305,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2185 u108 108),(R Z6354 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2998,(R (R Z7638 u24 24) u92 92),Z2998,Z2998⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4464,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1489 93),Z5494,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2481 80),(R Z6772 u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3301,Z7737,Z3301,Z3301⟩⟩,⟨⟨(R Z776 u111 111),(R Z4777 u72 72),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1734 u38 38),Z5615,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2652 u60 60),Z7065,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3517⟩,⟨⟨(R u93 Z1077 93),(R (R Z4886 u60 60) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1961 102),Z5839,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2840,Z7285,Z2840,Z2840⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3843,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1135,Z5209,Z1135,Z1135⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),Z5966,(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,⟨Z2885,Z7362,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z182 76),Z4289,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1327,(R Z5400 u60 60),Z1327,Z1327⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6490 u24 24) u64 64),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3043 127),(R Z7662 u24 24),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4548,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1530 93),Z5525,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6842,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3337,(R Z7778 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z926,(R Z4808 u72 72),Z926,Z926⟩,⟨(R u103 Z1796 103),Z5667,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2682 49),(R Z7118 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1173 u19 19) u24 24),Z5235,(R (R Z1173 u19 19) u24 24),(R (R Z1173 u19 19) u24 24)⟩,⟨(R u102 Z2068 102),Z6086,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2946,(R Z7507 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z264 14),Z4364,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1381 u19 19),Z5432,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u109 Z2317 109),(R Z6567 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3183,(R Z7679 u24 24),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z541 76),Z4660,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1590 93),(R Z5548 u60 60),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),(R Z6873 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3397,Z7813,Z3397,Z3397⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R Z4832 u72 72),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1828,Z5710,Z1828,Z1828⟩,⟨(R u102 Z2772 102),Z7146,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3644⟩⟩,⟨⟨⟨Z87,(R Z4032 u72 72),Z87,Z87⟩,⟨Z1231,Z5272,Z1231,Z1231⟩,⟨Z2156,(R Z6190 u92 92),Z2156,Z2156⟩,⟨Z2986,Z7541,Z2986,Z2986⟩⟩,⟨⟨Z343,Z4416,Z343,Z343⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5461 u60 60),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2383 45),Z6658,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7711 u64 64) u92 92),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4711 u60 60),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u80 Z1648 80),Z5593,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z7044,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3460⟩,⟨⟨Z1027,(R Z4855 u72 72),Z1027,Z1027⟩,⟨Z1851,Z5745,Z1851,Z1851⟩,⟨(R u127 Z2818 127),(R Z7240 u92 92),(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4215,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1267 29),Z5322,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2189,Z6370,Z2189,Z2189⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R (R Z7642 u24 24) u64 64) u92 92),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4491,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1494 93),Z5499,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2493 49),(R (R Z6818 u24 24) u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3307,Z7742,Z3307,Z3307⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4781 u60 60) u72 72),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u102 Z1749 102),(R Z5635 u60 60),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2665,Z7087,Z2665,Z2665⟩,Z3533⟩,⟨⟨(R Z1091 u81 81),(R (R Z4891 u60 60) u72 72),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u102 Z1966 102),(R Z5844 u60 60),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2852,(R (R Z7332 u24 24) u92 92),Z2852,Z2852⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3856,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,Z5216,Z1140,Z1140⟩,⟨Z2048,Z5990,Z2048,Z2048⟩,⟨Z2889,(R Z7369 u64 64),Z2889,Z2889⟩⟩,⟨⟨Z194,Z4320,Z194,Z194⟩,⟨Z1343,Z5410,Z1343,Z1343⟩,⟨Z2247,(R Z6510 u92 92),Z2247,Z2247⟩,⟨Z3080,(R (R Z7666 u24 24) u64 64),Z3080,Z3080⟩⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨(R Z1552 u78 78),(R Z5529 u60 60),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2525 49),(R Z6849 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3351,Z7785,Z3351,Z3351⟩⟩,⟨⟨(R Z932 u81 81),(R Z4814 u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u103 Z1809 103),Z5688,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2734,Z7128,Z2734,Z2734⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4001 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u83 Z1179 83),(R Z5244 u60 60),(R u83 Z1179 83),(R u83 Z1179 83)⟩,⟨(R u109 Z2110 109),(R Z6126 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2964,(R (R Z7511 u24 24) u64 64),Z2964,Z2964⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4376,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u83 Z1400 83),Z5439,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u45 Z2330 45),Z6582,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3205 u125 125),(R (R Z7686 u24 24) u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u76 Z545 76),Z4668,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5569 u60 60),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2557 113),Z6951,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3417,Z7835,Z3417,Z3417⟩⟩,⟨⟨Z1003,(R Z4836 u72 72),Z1003,Z1003⟩,⟨Z1832,Z5715,Z1832,Z1832⟩,⟨(R u102 Z2776 102),Z7165,(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4040 u60 60) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1238,Z5294,Z1238,Z1238⟩,⟨Z2161,Z6218,Z2161,Z2161⟩,⟨Z2990,(R Z7545 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z347 u72 72),Z4444,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1474 29),Z5469,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2456 u64 64),Z6694,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u127 Z3293 127),(R Z7725 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4723 u60 60),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5603,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),(R Z7057 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3465⟩,⟨⟨(R Z1041 u92 92),(R Z4862 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1860,Z5769,Z1860,Z1860⟩,⟨(R u127 Z2822 127),Z7259,(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z3732⟩⟩,⟨⟨⟨Z148,Z4231,Z148,Z148⟩,⟨(R u93 Z1292 93),Z5341,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z6386,Z2199,Z2199⟩,⟨Z3028,(R Z7646 u24 24),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z452 65),Z4508,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1501 29),Z5504,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2502 49),(R (R Z6822 u24 24) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3317,(R Z7749 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z883,(R Z4789 u72 72),Z883,Z883⟩,⟨(R u102 Z1755 102),Z5641,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2669,(R Z7094 u64 64),Z2669,Z2669⟩,Z3542⟩,⟨⟨(R Z1116 u24 24),(R Z4896 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z5850 u60 60),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2867,(R (R Z7336 u24 24) u108 108),Z2867,Z2867⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1122,Z5194,Z1122,Z1122⟩,⟨(R u103 Z2009 103),Z5858,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2877,(R Z7344 u92 92),Z2877,Z2877⟩⟩,⟨⟨Z164,(R Z4243 u60 60),Z164,Z164⟩,⟨Z1309,(R Z5360 u60 60),Z1309,Z1309⟩,⟨Z2215,(R Z6462 u24 24),Z2215,Z2215⟩,⟨Z3033,(R Z7654 u24 24),Z3033,Z3033⟩⟩,⟨⟨(R u14 Z476 14),Z4531,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5514,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2509 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3323,(R Z7769 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z907,(R Z4799 u72 72),Z907,Z907⟩,⟨Z1773,Z5648,Z1773,Z1773⟩,⟨Z2674,(R (R Z7111 u24 24) u108 108),Z2674,Z2674⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,Z5224,Z1146,Z1146⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6010,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u113 Z2921 113),Z7390,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4349,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1356 u92 92),Z5424,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6538,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z7671 u24 24) u108 108),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z532,Z4584,Z532,Z532⟩,⟨(R u29 Z1564 29),Z5537,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),Z6857,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3359,(R Z7797 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u83 Z969 83),(R Z4822 u72 72),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1821,Z5696,Z1821,Z1821⟩,⟨Z2762,Z7137,Z2762,Z2762⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4021 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u83 Z1187 83),Z5258,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u109 Z2128 109),Z6150,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2976,Z7531,Z2976,Z2976⟩⟩,⟨⟨Z314,Z4400,Z314,Z314⟩,⟨(R u83 Z1406 83),Z5449,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6606,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u127 Z3242 127),(R (R Z7698 u92 92) u108 108),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z555,(R Z4684 u60 60),Z555,Z555⟩,⟨(R (R Z1629 u16 16) u64 64),Z5575,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2578 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3430⟩,⟨⟨(R Z1015 u24 24),(R Z4844 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1837,Z5736,Z1837,Z1837⟩,⟨Z2782,(R (R Z7227 u24 24) u92 92),Z2782,Z2782⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4196,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1250 u72 72),Z5301,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2182,(R Z6266 u108 108),Z2182,Z2182⟩,⟨Z2995,(R (R Z7635 u24 24) u92 92),Z2995,Z2995⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4456,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1485 93),Z5490,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6736 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u127 Z3298 127),(R Z7734 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4772 u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5612,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z7062,Z2647,Z2647⟩,Z3495⟩,⟨⟨Z1065,(R Z4883 u72 72),Z1065,Z1065⟩,⟨(R Z1869 u108 108),Z5784,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7267,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1132,Z5204,Z1132,Z1132⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),(R Z5866 u60 60),(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,⟨Z2882,(R (R Z7352 u64 64) u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u76 Z175 76),Z4276,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1321,Z5375,Z1321,Z1321⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6478 u24 24),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3038 127),(R (R Z7659 u24 24) u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4543 u60 60),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5518 u60 60),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2515 113),Z6839,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,(R Z7775 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z922,(R Z4803 u72 72),Z922,Z922⟩,⟨(R Z1788 u39 39),Z5658,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2678,(R Z7115 u24 24),Z2678,Z2678⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1170 u19 19) u24 24),Z5231,(R (R Z1170 u19 19) u24 24),(R (R Z1170 u19 19) u24 24)⟩,⟨(R u103 Z2062 103),(R Z6058 u92 92),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u113 Z2934 113),(R Z7504 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4360 u60 60),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1360,(R Z5428 u60 60),Z1360,Z1360⟩,⟨(R u45 Z2304 45),Z6554,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3180 u64 64),(R Z7675 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4655,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1581 93),Z5545,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),(R Z6866 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3392,Z7804,Z3392,Z3392⟩⟩,⟨⟨(R u83 Z980 83),(R Z4827 u72 72),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1825,(R Z5702 u60 60),Z1825,Z1825⟩,⟨Z2769,Z7141,Z2769,Z2769⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4027 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1198,Z5264,Z1198,Z1198⟩,⟨Z2150,Z6178,Z2150,Z2150⟩,⟨Z2983,(R Z7538 u64 64),Z2983,Z2983⟩⟩,⟨⟨Z340,(R Z4411 u60 60),Z340,Z340⟩,⟨Z1418,Z5457,Z1418,Z1418⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6638 u108 108),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7704 u64 64) u92 92),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4700 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u80 Z1640 80),(R Z5581 u60 60),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2602 113),Z7039,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3455⟩,⟨⟨(R u83 Z1021 83),(R Z4852 u72 72),(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1847,Z5741,Z1847,Z1847⟩,⟨(R u127 Z2815 127),(R (R Z7231 u24 24) u108 108),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3715⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4204,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1254,(R Z5307 u60 60),Z1254,Z1254⟩,⟨(R Z2186 u108 108),(R Z6358 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2999,(R (R Z7639 u24 24) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z406,Z4476,Z406,Z406⟩,⟨(R u93 Z1490 93),Z5495,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2482 u108 108) u111 111),(R Z6794 u24 24),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,⟨Z3302,Z7739,Z3302,Z3302⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4778 u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1735 u38 38),Z5632,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2653 u60 60),(R Z7083 u24 24),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3527⟩,⟨⟨(R u93 Z1082 93),(R Z4887 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1962 102),(R Z5840 u60 60),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2841,(R Z7308 u24 24),Z2841,Z2841⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1136,Z5211,Z1136,Z1136⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),Z5974,(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨Z2886,Z7364,Z2886,Z2886⟩⟩,⟨⟨Z183,Z4292,Z183,Z183⟩,⟨Z1330,Z5403,Z1330,Z1330⟩,⟨(R Z2241 u111 111),(R Z6494 u92 92),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3044 127),(R Z7663 u24 24),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u76 Z501 76),Z4563,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1531 93),Z5526,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,Z6843,Z2522,Z2522⟩,⟨Z3339,(R Z7780 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z927,(R (R Z4810 u60 60) u72 72),Z927,Z927⟩,⟨(R u103 Z1797 103),(R Z5669 u60 60),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2708 113),(R Z7119 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3984 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u83 Z1175 83),Z5236,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z2073,(R Z6098 u64 64),Z2073,Z2073⟩,⟨Z2952,(R Z7508 u24 24),Z2952,Z2952⟩⟩,⟨⟨(R Z270 u38 38),Z4371,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1382 u19 19),Z5433,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨(R u109 Z2324 109),Z6570,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,(R Z7680 u24 24),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z542 76),(R Z4663 u60 60),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1591 93),Z5566,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),Z6876,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3399,(R (R Z7822 u64 64) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R Z4833 u72 72),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1829,Z5711,Z1829,Z1829⟩,⟨Z2773,Z7148,Z2773,Z2773⟩,Z3645⟩⟩,⟨⟨⟨Z88,(R Z4036 u72 72),Z88,Z88⟩,⟨Z1232,Z5273,Z1232,Z1232⟩,⟨Z2157,Z6198,Z2157,Z2157⟩,⟨Z2987,Z7542,Z2987,Z2987⟩⟩,⟨⟨(R u103 Z344 103),Z4425,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1468 29),Z5462,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),Z6674,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7716 u92 92) u108 108),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4712 u60 60),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1652 80),Z5598,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2612 113),Z7045,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3462⟩,⟨⟨Z1028,(R (R Z4856 u60 60) u72 72),Z1028,Z1028⟩,⟨Z1854,(R Z5747 u60 60),Z1854,Z1854⟩,⟨(R u103 Z2819 103),(R (R Z7247 u64 64) u92 92),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3726⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4216,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u93 Z1281 93),Z5333,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2193,(R Z6374 u108 108),Z2193,Z2193⟩,⟨(R (R Z3022 u60 60) u63 63),(R Z7643 u24 24),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4492,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1496 93),(R Z5500 u60 60),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2496 49),(R Z6819 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3308,Z7746,Z3308,Z3308⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4782 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1750 102),Z5636,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2666,(R Z7088 u108 108),Z2666,Z2666⟩,Z3536⟩,⟨⟨Z1095,(R Z4892 u72 72),Z1095,Z1095⟩,⟨(R u102 Z1967 102),Z5845,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7333 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3857,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1142,Z5217,Z1142,Z1142⟩,⟨Z2049,Z5994,Z2049,Z2049⟩,⟨Z2890,Z7371,Z2890,Z2890⟩⟩,⟨⟨(R u1 Z195 1),Z4332,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1350,Z5418,Z1350,Z1350⟩,⟨Z2253,(R Z6514 u92 92),Z2253,Z2253⟩,⟨Z3083,(R (R Z7667 u24 24) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z524,Z4576,Z524,Z524⟩,⟨Z1553,Z5530,Z1553,Z1553⟩,⟨(R u49 Z2526 49),Z6850,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3352,(R Z7786 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z933 u81 81),(R Z4815 u72 72),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1815,Z5689,Z1815,Z1815⟩,⟨Z2736,Z7129,Z2736,Z2736⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4004 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z1180 83),Z5245,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u109 Z2115 109),Z6130,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,(R Z7514 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z300,Z4384,Z300,Z300⟩,⟨(R u83 Z1401 83),(R Z5440 u60 60),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u45 Z2332 45),Z6586,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3206 u125 125),(R Z7688 u92 92),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u76 Z546 76),Z4676,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5570,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2558 113),(R (R Z6971 u24 24) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3418,Z7844,Z3418,Z3418⟩⟩,⟨⟨Z1004,(R Z4838 u72 72),Z1004,Z1004⟩,⟨Z1833,Z5732,Z1833,Z1833⟩,⟨(R u102 Z2777 102),(R Z7176 u24 24),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4041 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1240,(R Z5295 u60 60),Z1240,Z1240⟩,⟨Z2170,Z6238,Z2170,Z2170⟩,⟨Z2991,(R (R Z7551 u64 64) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z354,Z4447,Z354,Z354⟩,⟨(R u29 Z1476 29),(R Z5470 u60 60),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2457 u16 16),Z6715,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u127 Z3294 127),(R (R Z7726 u64 64) u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4724 u60 60),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5604,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z7058,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3467⟩,⟨⟨Z1042,(R Z4863 u72 72),Z1042,Z1042⟩,⟨Z1863,Z5770,Z1863,Z1863⟩,⟨(R u103 Z2823 103),Z7261,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3733⟩⟩,⟨⟨⟨Z154,Z4232,Z154,Z154⟩,⟨(R u93 Z1293 93),Z5342,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R (R Z6450 u24 24) u92 92),Z2209,Z2209⟩,⟨Z3029,(R Z7649 u24 24),Z3029,Z3029⟩⟩,⟨⟨Z455,Z4516,Z455,Z455⟩,⟨(R u29 Z1502 29),(R Z5506 u60 60),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),(R Z6823 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3318,(R Z7750 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z894,(R Z4792 u72 72),Z894,Z894⟩,⟨(R u102 Z1756 102),Z5643,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2670,(R (R Z7107 u24 24) u92 92),Z2670,Z2670⟩,Z3566⟩,⟨⟨(R Z1117 u24 24),(R (R Z4898 u60 60) u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5853,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2868,(R Z7337 u24 24),Z2868,Z2868⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3814,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1124,Z5195,Z1124,Z1124⟩,⟨(R u103 Z2010 103),(R Z5860 u60 60),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2878,(R Z7345 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R Z165 u12 12),(R Z4244 u60 60),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1310,Z5368,Z1310,Z1310⟩,⟨Z2229,(R (R Z6466 u24 24) u108 108),Z2229,Z2229⟩,⟨Z3034,(R Z7655 u24 24),Z3034,Z3034⟩⟩,⟨⟨(R u14 Z477 14),Z4532,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1507 29),Z5515,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z6831 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3324,Z7770,Z3324,Z3324⟩⟩,⟨⟨Z908,(R Z4800 u72 72),Z908,Z908⟩,⟨Z1785,(R Z5650 u60 60),Z1785,Z1785⟩,⟨Z2675,(R Z7112 u24 24),Z2675,Z2675⟩,Z3582⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3874,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1147,Z5225,Z1147,Z1147⟩,⟨(R u103 (R u102 Z2058 102) 103),(R Z6026 u64 64),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u113 Z2927 113),(R (R Z7501 u24 24) u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4351,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1357 u92 92),Z5425,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6542 u108 108),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R (R Z7672 u24 24) u64 64) u108 108),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R Z533 u12 12),Z4649,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1565 29),Z5538,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),(R Z6862 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3372,(R Z7800 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u83 Z970 83),(R (R Z4823 u60 60) u72 72),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1822,Z5698,Z1822,Z1822⟩,⟨(R u102 Z2763 102),(R Z7138 u108 108),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4023 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u83 Z1191 83),Z5261,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2133,Z6154,Z2133,Z2133⟩,⟨Z2978,Z7533,Z2978,Z2978⟩⟩,⟨⟨Z317,Z4403,Z317,Z317⟩,⟨(R Z1409 u92 92),(R Z5451 u60 60),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2356 109),Z6610,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 Z3244 127),(R Z7699 u92 92),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z557,Z4687,Z557,Z557⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5577,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2586 49),(R (R Z6991 u64 64) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3451⟩,⟨⟨(R u83 Z1016 83),(R Z4845 u72 72),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1838,Z5738,Z1838,Z1838⟩,⟨Z2787,(R Z7228 u24 24),Z2787,Z2787⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4199,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1251 u72 72),Z5303,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2183 u108 108),Z6270,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2996,(R (R (R Z7636 u24 24) u92 92) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4459 u60 60),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1486 93),(R Z5491 u60 60),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2476 80),(R Z6747 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u127 Z3299 127),Z7735,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4773 u72 72),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1712,Z5613,Z1712,Z1712⟩,⟨(R Z2649 u60 60),Z7063,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3496⟩,⟨⟨(R u93 Z1070 93),(R Z4884 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u108 108),(R Z5786 u60 60),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u127 Z2831 127),Z7268,(R u127 Z2831 127),(R u127 Z2831 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1133,(R Z5205 u60 60),Z1133,Z1133⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),(R Z5869 u60 60),(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,⟨Z2883,Z7353,Z2883,Z2883⟩⟩,⟨⟨(R u76 Z176 76),Z4287,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1322,Z5376,Z1322,Z1322⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6482 u24 24),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3041,(R (R Z7660 u24 24) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z489 76),Z4545,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1527 93),Z5519,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),Z6840,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3331,(R Z7776 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z923,(R Z4806 u72 72),Z923,Z923⟩,⟨Z1789,(R Z5660 u60 60),Z1789,Z1789⟩,⟨Z2679,(R Z7116 u24 24),Z2679,Z2679⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1171 u19 19) u24 24),(R Z5232 u60 60),(R (R Z1171 u19 19) u24 24),(R (R Z1171 u19 19) u24 24)⟩,⟨(R u103 Z2064 103),Z6078,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u113 Z2939 113),(R (R Z7505 u24 24) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 Z258 14),Z4361,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1367,Z5429,Z1367,Z1367⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6563,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3181 u64 64),(R (R Z7677 u24 24) u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z538,Z4656,Z538,Z538⟩,⟨(R u93 Z1582 93),Z5546,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),(R Z6867 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3393,Z7806,Z3393,Z3393⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R Z4828 u72 72),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1826,Z5703,Z1826,Z1826⟩,⟨(R u102 Z2770 102),Z7143,(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4028 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1228,(R Z5265 u60 60),Z1228,Z1228⟩,⟨Z2151,(R Z6186 u24 24),Z2151,Z2151⟩,⟨Z2984,(R Z7539 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u103 Z341 103),(R Z4412 u60 60),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1424,Z5458,Z1424,Z1424⟩,⟨(R u109 Z2361 109),(R (R Z6650 u64 64) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7706 u92 92),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4703,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u80 Z1642 80),Z5582,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2603 113),(R Z7041 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3456⟩,⟨⟨(R u83 Z1022 83),(R Z4853 u72 72),(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1848,Z5743,Z1848,Z1848⟩,⟨(R u103 Z2816 103),(R Z7232 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4207,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z5308,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2187,Z6362,Z2187,Z2187⟩,⟨Z3019,(R (R Z7640 u24 24) u92 92),Z3019,Z3019⟩⟩,⟨⟨(R u1 Z408 1),Z4487,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),(R Z5496 u60 60),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),Z6798,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3303,(R Z7740 u64 64),Z3303,Z3303⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4779 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1736,Z5633,Z1736,Z1736⟩,⟨(R Z2654 u60 60),Z7085,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3528⟩,⟨⟨(R u93 Z1083 93),(R Z4889 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1963 102),Z5841,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2843,Z7311,Z2843,Z2843⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3852,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1137,Z5212,Z1137,Z1137⟩,⟨Z2030,(R Z5982 u24 24),Z2030,Z2030⟩,⟨Z2887,Z7365,Z2887,Z2887⟩⟩,⟨⟨(R u76 Z187 76),Z4296,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1341,Z5408,Z1341,Z1341⟩,⟨Z2243,(R Z6498 u92 92),Z2243,Z2243⟩,⟨Z3049,(R Z7664 u24 24),Z3049,Z3049⟩⟩,⟨⟨Z505,Z4564,Z505,Z505⟩,⟨(R u93 Z1533 93),Z5527,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),(R Z6847 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3341,(R (R Z7781 u64 64) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z930 u81 81),(R Z4811 u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u103 Z1798 103),Z5670,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2714 113),(R Z7120 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3989 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1177,Z5242,Z1177,Z1177⟩,⟨(R u45 Z2084 45),Z6106,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,(R Z7509 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R u102 Z283 102),Z4372,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1383,Z5437,Z1383,Z1383⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R Z6574 u108 108),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125)⟩,⟨Z3196,(R (R Z7681 u24 24) u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z543 76),(R Z4664 u60 60),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5567,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2555 113),(R Z6889 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3412,(R Z7825 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R Z4834 u72 72),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1830,Z5712,Z1830,Z1830⟩,⟨(R u102 Z2774 102),Z7150,(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4037 u60 60) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1234,(R Z5274 u60 60),Z1234,Z1234⟩,⟨Z2158,Z6210,Z2158,Z2158⟩,⟨Z2988,Z7543,Z2988,Z2988⟩⟩,⟨⟨(R u103 Z345 103),Z4428,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1470 29),Z5466,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),Z6678,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u127 Z3291 127),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4715,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1654 u92 92),Z5601,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2613 113),Z7054,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3463⟩,⟨⟨Z1031,(R Z4857 u72 72),Z1031,Z1031⟩,⟨Z1856,Z5748,Z1856,Z1856⟩,⟨Z2820,Z7248,Z2820,Z2820⟩,Z3729⟩⟩,⟨⟨⟨Z141,Z4227,Z141,Z141⟩,⟨(R u93 Z1286 93),Z5335,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,Z6378,Z2197,Z2197⟩,⟨(R Z3023 u60 60),(R Z7644 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4496,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5501,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2497 49),(R Z6820 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3310,(R Z7747 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4786 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1751 102),Z5638,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2667,Z7089,Z2667,Z2667⟩,Z3538⟩,⟨⟨Z1105,(R Z4894 u72 72),Z1105,Z1105⟩,⟨(R u102 Z1968 102),(R Z5847 u60 60),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7334 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1143,(R Z5219 u60 60),Z1143,Z1143⟩,⟨Z2050,Z5998,Z2050,Z2050⟩,⟨Z2892,Z7372,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z200 1),Z4343,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1353,Z5419,Z1353,Z1353⟩,⟨(R Z2264 u12 12),(R Z6518 u92 92),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3089,(R (R Z7668 u24 24) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z525,(R Z4579 u60 60),Z525,Z525⟩,⟨(R u29 Z1554 29),Z5532,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2527 49),Z6851,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3353,Z7789,Z3353,Z3353⟩⟩,⟨⟨(R Z934 u81 81),(R Z4819 u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1818,(R Z5690 u60 60),Z1818,Z1818⟩,⟨Z2745,Z7131,Z2745,Z2745⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4009 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u83 Z1181 83),Z5248,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u109 Z2116 109),Z6134,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2970 u60 60),(R (R Z7521 u64 64) u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z302,Z4393,Z302,Z302⟩,⟨Z1402,Z5441,Z1402,Z1402⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6598 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3207 u125 125),(R (R Z7690 u92 92) u108 108),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u76 Z547 76),Z4679,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1606,Z5572,Z1606,Z1606⟩,⟨Z2575,(R Z6974 u24 24),Z2575,Z2575⟩,⟨Z3422,Z7846,Z3422,Z3422⟩⟩,⟨⟨Z1005,(R Z4839 u72 72),Z1005,Z1005⟩,⟨Z1834,Z5733,Z1834,Z1834⟩,⟨Z2778,Z7180,Z2778,Z2778⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4043 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1242,Z5296,Z1242,Z1242⟩,⟨Z2171,(R Z6246 u24 24),Z2171,Z2171⟩,⟨Z2992,Z7559,Z2992,Z2992⟩⟩,⟨⟨Z357,Z4448,Z357,Z357⟩,⟨(R u29 Z1477 29),Z5471,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6719 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u127 Z3295 127),(R (R Z7729 u64 64) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4769 u72 72),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5605 u60 60),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z7059,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3488⟩,⟨⟨(R u29 Z1044 29),(R Z4864 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1865 u108 108),(R Z5780 u60 60),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7262,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩,Z3735⟩⟩,⟨⟨⟨Z160,Z4236,Z160,Z160⟩,⟨(R u93 Z1299 93),Z5345,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,(R (R Z6451 u24 24) u92 92),Z2210,Z2210⟩,⟨(R u127 Z3030 127),(R (R Z7651 u24 24) u64 64),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z459,Z4525,Z459,Z459⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5509,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2506 113),(R Z6824 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,(R (R Z7753 u64 64) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z904,(R Z4794 u72 72),Z904,Z904⟩,⟨(R u102 Z1757 102),(R Z5644 u60 60),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2671,(R Z7108 u24 24),Z2671,Z2671⟩,Z3572⟩,⟨⟨(R Z1118 u24 24),(R Z4899 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z5854 u60 60),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2871,(R Z7338 u24 24),Z2871,Z2871⟩,Z3797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34752 ok34752)
