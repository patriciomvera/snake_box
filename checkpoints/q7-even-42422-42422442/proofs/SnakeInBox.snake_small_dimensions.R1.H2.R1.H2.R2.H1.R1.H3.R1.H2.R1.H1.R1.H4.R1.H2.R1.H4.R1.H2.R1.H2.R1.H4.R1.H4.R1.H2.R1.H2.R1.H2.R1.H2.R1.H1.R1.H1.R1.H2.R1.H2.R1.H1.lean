import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s20470 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 810727103401459728) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 131953475846196) (lf 1384489) (lf 1384489)) (lf 15772262603) (lf 138554908754148)) (node (node (lf 110512261177481) (lf 7527046286976412385308) (lf 110512261177481) (lf 110512261177481)) (node (lf 16308936883) (lf 131956428636256) (lf 16308936883) (lf 16308936883)) (lf 1108007568553951382) (lf 3359007)) (node (node (lf 1543675923) (lf 963857187447930910) (lf 1543675923) (lf 1543675923)) (node (lf 3825655849) (lf 90169483231246) (lf 3825655849) (lf 3825655849)) (lf 1925349) (lf 3219847)) (node (node (lf 1286173) (lf 7527172396562072010796) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 134156257230956) (lf 12953575599) (lf 12953575599)) (lf 1071986469458493610) (lf 11678277678))) (node (node (node (lf 1409359877) (lf 8265060158517142978576) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 900825484228100160) (lf 128104447402121) (lf 128104447402121)) (lf 1663175) (lf 974965)) (node (node (lf 42333143965709) (lf 7379562406379015110684) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322573461) (lf 91268592222216) (lf 134702322573461) (lf 134702322573461)) (lf 6510157849) (lf 3359023)) (node (node (lf 99516339658901) (lf 7379481348182792060968) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288703145) (lf 1228822) (lf 106115288703145) (lf 106115288703145)) (lf 7315693605) (lf 734172511369134104)) (node (node (lf 1288081174635470862) (lf 123156845821996) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 565315) (lf 127555697705016) (lf 565315) (lf 565315)) (lf 132507057627309) (lf 1008913531800387648))) (node (node (node (lf 13221798021) (lf 9297933715856727310360) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 918844280784126024) (lf 11745452171) (lf 11745452171)) (lf 1843401) (lf 16980549821)) (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772698647) (lf 8707529812508821061644) (lf 31339772698647) (lf 31339772698647)) (lf 8389402717) (lf 3195205)) (node (node (lf 100615582834835) (lf 105564391079976) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564851) (lf 107763145932836) (lf 1564851) (lf 1564851)) (lf 7449927751) (lf 963859940924637212)) (node (node (lf 88255274378863047984037892) (lf 7896125293534955274286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 135256305746036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911023) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674252) (lf 1135019264605585484) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 7852433477) (lf 3547567)) (node (node (lf 11745222795) (lf 95668115193886) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 108861046964236) (lf 135801968320663) (lf 135801968320663)) (lf 6510338079) (lf 3342691)) (node (node (lf 1253401) (lf 138549740404776) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 2015350) (lf 12953559213) (lf 12953559213)) (lf 62129453998121) (lf 1008913530189774888)) (node (node (lf 1368103) (lf 105565196386356) (lf 1368103) (lf 1368103)) (lf 7047028805) (lf 16443662547) (lf 8855148803294062952464)))) (node (node (node (node (lf 1335429) (lf 7527091316375616405520) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 8265006136212335362102) (lf 31338833174537) (lf 31338833174537)) (lf 1679437) (lf 1135041812513980596)) (node (node (lf 7379454313395251101828) (lf 94568469331996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8929043885775664726162) (lf 78074452492296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510272597) (lf 3522847)) (node (node (lf 12013723795) (lf 8265105202209998159902) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 127552879132686) (lf 4362543157) (lf 4362543157)) (lf 1990887) (lf 3441021)) (node (node (lf 10478164998020038557708) (lf 109962706092076) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12819226783) (lf 101166076067876) (lf 12819226783) (lf 12819226783)) (lf 62129722466349) (lf 98966985932852))) (node (node (node (lf 2483200005) (lf 9664364560) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 8265060184905422045248) (lf 128105521160329) (lf 128105521160329)) (lf 1630351) (lf 958569)) (node (node (lf 95117487743115) (lf 7527172387765978988572) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 108860778528776) (lf 134702591025317) (lf 134702591025317)) (lf 778333) (lf 3359031)) (node (node (lf 702645114753925252) (lf 7379508369780556333096) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 864792845495992488) (lf 134150485868566) (lf 864792845495992488) (lf 864792845495992488)) (lf 15638241477) (lf 810737553325326360)) (node (node (lf 122058542669966) (lf 8264952088618760306734) (lf 122058542669966) (lf 122058542669966)) (node (lf 1663171) (lf 108864805060676) (lf 1663171) (lf 1663171)) (lf 139104127393965) (lf 13423108168))) (node (node (node (lf 4764803079) (lf 98966247473176) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 1008916274136907848) (lf 1417261) (lf 1417261)) (lf 1843345) (lf 16980517057)) (node (node (lf 7527046286980976582794) (lf 756691604454309918) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65424633258023) (lf 107761535320076) (lf 65424633258023) (lf 65424633258023)) (lf 6241820701) (lf 3391821)) (node (node (lf 118208171548823) (lf 9298059825442386935848) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 135250937036836) (lf 1548349) (lf 1548349)) (lf 6912794663) (lf 810737553727979550)) (node (node (lf 95119098552453) (lf 11677630510) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 9076843020541638803512) (lf 127008023060679) (lf 127008023060679)) (lf 202317723713640) (lf 1135039058432458864))) (node (node (node (lf 22541666230281) (lf 7895918118056491204636) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049777679) (lf 131955086458956) (lf 61026049777679) (lf 61026049777679)) (lf 1761367) (lf 3375377)) (node (node (lf 11745353871) (lf 8264961087021922041886) (lf 11745353871) (lf 11745353871)) (node (lf 9076626847213796245654) (lf 8560117989505461846028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101321375) (lf 3244397)) (node (node (lf 3825410057) (lf 810742496564248620) (lf 3825410057) (lf 3825410057)) (node (lf 12685058205) (lf 129754720993336) (lf 12685058205) (lf 12685058205)) (lf 128108608430249) (lf 864785697394393132)) (node (node (lf 100617059377319) (lf 109963242962996) (lf 100617059377319) (lf 100617059377319)) (lf 128106595147973) (lf 16309182643) (lf 756683907872915472)))) (node (node (node (node (lf 1335431) (lf 864770298930003984) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 9298077847537477845046) (lf 57728185999397) (lf 57728185999397)) (lf 112713566560397) (lf 7986667575)) (node (node (lf 11476770955) (lf 7527082315773431414812) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 91268592222216) (lf 64324987297813) (lf 64324987297813)) (lf 712777) (lf 3162407)) (node (node (lf 29139004497941) (lf 138549069316126) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543129) (lf 107762072190996) (lf 4362543129) (lf 4362543129)) (lf 1925283) (lf 3383707)) (node (node (lf 120956816359564) (lf 9298077842039919706156) (lf 120956816359564) (lf 120956816359564)) (node (lf 1441187619047702584) (lf 9076689887159191650340) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 110016824881924623630434348) (lf 12080930868))) (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (node (lf 8560118005452542083208) (lf 1135012667535818816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 16040681615) (lf 2072701)) (node (node (lf 86321394720901) (lf 918820091528314908) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702322458773) (lf 134149546344456) (lf 134702322458773) (lf 134702322458773)) (lf 1810635) (lf 3375425)) (node (node (lf 810733705035423876) (lf 9297969753449839362088) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 516157) (lf 91269531746326) (lf 516157) (lf 516157)) (lf 15906676901) (lf 10939990040)) (node (node (lf 1351843) (lf 8264961095818015064110) (lf 1351843) (lf 1351843)) (node (lf 125907840311429) (lf 134153572876356) (lf 125907840311429) (lf 125907840311429)) (lf 9298240007368015970476) (lf 1008918479804039244))) (node (node (node (lf 4765048839) (lf 7896107267041817853976) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 8855446071655795523656) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 16174915729) (lf 16913400000)) (node (node (lf 96216999387275) (lf 7379472335485979164702) (lf 96216999387275) (lf 96216999387275)) (node (lf 101717107957911) (lf 134149814779916) (lf 101717107957911) (lf 101717107957911)) (lf 16980386013) (lf 3375457)) (node (node (lf 118208171532435) (lf 1008898681950863400) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389140541) (lf 134151559610406) (lf 8389140541) (lf 8389140541)) (lf 15638257831) (lf 89620801552414)) (node (node (lf 99517413499013) (lf 123156980039726) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 9076897071433748742214) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175194345) (lf 6641530507245635469328))) (node (node (node (lf 84122371432583) (lf 7379454319987958022172) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071952929991475342) (lf 15033172052) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 135804116164807) (lf 3162391)) (node (node (lf 1224988445433233416) (lf 105563719991326) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953558581) (lf 81373390077966) (lf 35737953558581) (lf 35737953558581)) (lf 1843297) (lf 3457393)) (node (node (lf 101715094462601) (lf 98967589650476) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091037) (lf 127556503011396) (lf 16980091037) (lf 16980091037)) (lf 1080992019110461640) (lf 810743601377476654)) (node (node (lf 100617059360903) (lf 9298077846437966217268) (lf 100617059360903) (lf 100617059360903)) (lf 128106595147913) (lf 7852679221) (lf 7379472327789397770256)))) (node (node (node (node (lf 1597579) (lf 900799095949033488) (lf 1597579) (lf 1597579)) (node (lf 10920940896786378424328) (lf 9298167919530025418806) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 15906480269) (lf 135805928259766)) (node (node (lf 909820592747806859) (lf 98966515908636) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93091568025198314593222676) (lf 108860778528776) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6510256153) (lf 3457321)) (node (node (lf 86321931657363) (lf 774711500521963560) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107974297) (lf 101165002326036) (lf 101717107974297) (lf 101717107974297)) (lf 7315726437) (lf 864780748316999696)) (node (node (lf 1302559) (lf 1080958476085788716) (lf 1302559) (lf 1302559)) (node (lf 175926223011896) (lf 127554489745446) (lf 175926223011896) (lf 175926223011896)) (lf 130307900154029) (lf 12215148598))) (node (node (node (lf 11074117765) (lf 8264852997332330070040) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 9298167925027583557696) (lf 3154485291) (lf 3154485291)) (lf 1679561) (lf 1711436585126035516)) (node (node (lf 112711552868493) (lf 963856087936303132) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002839869819446395028) (lf 6124985642184786214924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 122060556353738) (lf 3506497)) (node (node (lf 47832447000599) (lf 7379562412976084877352) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371881738282) (lf 9076897045045469675542) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1892455) (lf 819744752848519196)) (node (node (lf 1351717) (lf 8265006131814288850990) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 130855172161606) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507192090799) (lf 138549404860500))) (node (node (node (lf 13355786375) (lf 963853888913047576) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 138551887888456) (lf 130303739076749) (lf 130303739076749)) (lf 1080987069563076752) (lf 3293443)) (node (node (lf 96217938927759) (lf 783713202218582046) (lf 96217938927759) (lf 96217938927759)) (node (lf 101717107859607) (lf 7231871351402665394188) (lf 101717107859607) (lf 101717107859607)) (lf 16980353181) (lf 3514795)) (node (node (lf 6715326495144419672198) (lf 117659019165736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094009373) (lf 1900648) (lf 4094009373) (lf 4094009373)) (lf 16577781927) (lf 783718705078321192)) (node (node (lf 8412526040113757855906) (lf 7379562419573154644020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 40136939708425) (lf 16175177961) (lf 8264843985735028801552))) (node (node (node (lf 92919001325701) (lf 92369446043676) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466419) (lf 8855446079352376918102) (lf 1466419) (lf 1466419)) (lf 135804653068439) (lf 3440925)) (node (node (lf 79724190736521) (lf 918821191039942686) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558569) (lf 1163278) (lf 35737953558569) (lf 35737953558569)) (lf 876645) (lf 3252619)) (node (node (lf 101165338640532) (lf 9297978762848117375020) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592287) (lf 129755660517446) (lf 4362592287) (lf 4362592287)) (lf 1080992018976014504) (lf 963865988708352046)) (node (node (lf 8486322024707362447522) (lf 117659824472116) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 15638012041) (lf 7852433461) (lf 783705505637187600))))) (node (node (node (node (node (lf 1106053) (lf 8264952072126085890064) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 138550545711156) (lf 31338833174565) (lf 31338833174565)) (lf 13758980235) (lf 1135041812513980596)) (node (node (lf 110512261243017) (lf 7895981168451274506268) (lf 110512261243017) (lf 110512261243017)) (node (lf 12282388627) (lf 138553498501216) (lf 12282388627) (lf 12282388627)) (lf 1108003719927611542) (lf 3408159)) (node (node (lf 10134659219) (lf 1008893184392724510) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 91268994875406) (lf 3825655833) (lf 3825655833)) (lf 1990885) (lf 3375485)) (node (node (lf 1279055281468375052) (lf 900814489111822380) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953575583) (lf 135255768875116) (lf 12953575583) (lf 12953575583)) (lf 1941613) (lf 819754099167117364))) (node (node (node (lf 2483101701) (lf 112159850332176) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 8265042170506912530496) (lf 101716168319113) (lf 101716168319113)) (lf 1663119) (lf 974953)) (node (node (lf 42334217707533) (lf 864776895999770652) (lf 42334217707533) (lf 42334217707533)) (node (lf 103916265447589) (lf 6789149491433807593480) (lf 103916265447589) (lf 103916265447589)) (lf 794649) (lf 3375413)) (node (node (lf 99516071190661) (lf 8264925063722461151272) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703129) (lf 107762206408726) (lf 106115288703129) (lf 106115288703129)) (lf 6778560549) (lf 756694357796782104)) (node (node (lf 104464276177038) (lf 131952938975276) (lf 104464276177038) (lf 104464276177038)) (node (lf 581699) (lf 129754720993336) (lf 581699) (lf 581699)) (lf 139104127590605) (lf 1135012670153392192))) (node (node (node (lf 7231862348606289805445) (lf 94568200896536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 8855355999663247949896) (lf 15772016811) (lf 15772016811)) (lf 1974473) (lf 16980484317)) (node (node (lf 6346382602072256233604) (lf 123155772080156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424767508519) (lf 90169349013516) (lf 65424767508519) (lf 65424767508519)) (lf 6510321693) (lf 3162439)) (node (node (lf 118207768879251) (lf 900812290088566824) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564843) (lf 108862657576996) (lf 1564843) (lf 1564843)) (lf 7449927719) (lf 1008895937198424092)) (node (node (lf 88255274414891845003001860) (lf 8265060175009817395246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 8560172056890246201400) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1080995317913796782) (lf 15033720928))) (node (node (node (lf 13356032135) (lf 9298167903037351002136) (lf 13356032135) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 13690896460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5704818709) (lf 3178761)) (node (node (lf 96217938911367) (lf 810734799982854174) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 127552744914956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6376054815) (lf 3211625)) (node (node (lf 1677910037) (lf 7895990184446622285868) (lf 1677910037) (lf 1677910037)) (node (lf 12953559197) (lf 107764488110136) (lf 12953559197) (lf 12953559197)) (lf 7047028777) (lf 1080956280485314600)) (node (node (lf 30239724216359) (lf 900818887158333492) (lf 30239724216359) (lf 30239724216359)) (lf 4899512329) (lf 16443662515) (lf 86871082516496)))) (node (node (node (node (lf 1597573) (lf 8264961079325340647440) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 105565330604086) (lf 57728185999399) (lf 57728185999399)) (lf 59928551661581) (lf 138554908639412)) (node (node (lf 7379454317793767399558) (lf 7895990175650529263644) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1482805) (lf 81372987424776) (lf 1482805) (lf 1482805)) (lf 5839167561) (lf 3178789)) (node (node (lf 14161207443) (lf 117658348077086) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 135249460641806) (lf 3825639465) (lf 3825639465)) (lf 1892547) (lf 3473789)) (node (node (lf 103914386137229) (lf 918828887621337132) (lf 103914386137229) (lf 103914386137229)) (node (lf 864796144030826654) (lf 127554355527716) (lf 864796144030826654) (lf 864796144030826654)) (lf 68726792233005) (lf 1008905283517022260))) (node (node (node (lf 4630683653) (lf 117657408552976) (lf 4630683653) (lf 4630683653)) (node (lf 828755251310133384) (lf 112163071557696) (lf 828755251310133384) (lf 828755251310133384)) (lf 1826959) (lf 958521)) (node (node (lf 95118293049483) (lf 900805693018800156) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025301) (lf 127552476479496) (lf 134702591025301) (lf 134702591025301)) (lf 778315) (lf 3424567)) (node (node (lf 810733705035423890) (lf 7527082322370501181480) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 864792845495992472) (lf 135249997512726) (lf 864792845495992472) (lf 864792845495992472)) (lf 15638241445) (lf 819744752580083736)) (node (node (lf 999903581552427150) (lf 98967723868206) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1728707) (lf 127556503011396) (lf 1728707) (lf 1728707)) (lf 9298240007368016167116) (lf 13422362691))) (node (node (node (lf 2617368583) (lf 8264961083723387158552) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964965) (lf 1135017065582329928) (lf 59926403964965) (lf 59926403964965)) (lf 1974417) (lf 16980385985)) (node (node (lf 7527046286980976582788) (lf 8264898036627138740254) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424633159703) (lf 108861046964236) (lf 65424633159703) (lf 65424633159703)) (lf 8389369933) (lf 3457357)) (node (node (lf 100615582834823) (lf 109962437656616) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575925) (lf 1359910) (lf 4362575925) (lf 4362575925)) (lf 16040927463) (lf 819744752982736926)) (node (node (lf 125905692598437) (lf 8265105211006091182126) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 9003074058645175894072) (lf 118210990497927) (lf 118210990497927)) (lf 202317723697256) (lf 16912769148))) (node (node (node (lf 40133852274697) (lf 9297870667660967264284) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142112669538808283150) (lf 138552156323916) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 7986667591) (lf 3408145)) (node (node (lf 6420178585566483398790) (lf 100066161770526) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651826838) (lf 8707691942095406694412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1827031) (lf 3244399)) (node (node (lf 10330428896601853558792) (lf 8264952087519248678956) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980091061) (lf 134152767569976) (lf 16980091061) (lf 16980091061)) (lf 132506789388457) (lf 94568939421740)) (node (node (lf 96218610196615) (lf 918833285667848244) (lf 96218610196615) (lf 96218610196615)) (lf 110514274869385) (lf 1108019665060905138) (lf 8264898028930557345808)))) (node (node (node (node (lf 1597575) (lf 8265006115321614434320) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 12214501430) (lf 57727112224777) (lf 57727112224777)) (lf 15906480325) (lf 135805995245751)) (node (node (lf 13624254603) (lf 810733700471226396) (lf 13624254603) (lf 13624254603)) (node (lf 93089501971846011145191444) (lf 1114120) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 712729) (lf 3211559)) (node (node (lf 46731190542357) (lf 6641602578033813061672) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 127553281785876) (lf 3825541145) (lf 3825541145)) (lf 1990851) (lf 756694357259911184)) (node (node (lf 120958896808084) (lf 112161729380396) (lf 120958896808084) (lf 120958896808084)) (node (lf 1441187619047702584) (lf 101166210285606) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 110016824881924623227781164) (lf 864791194952532022))) (node (node (node (lf 11074084997) (lf 8264843990133075312664) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468488) (lf 12885590080) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14966907023) (lf 1711436585663037532)) (node (node (lf 95117487743109) (lf 7896125283639350624284) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936804533563976614036) (lf 135249057988616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827027) (lf 3408193)) (node (node (lf 1237015) (lf 98967321215016) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 101165136543766) (lf 516147) (lf 516147)) (lf 16443547845) (lf 756694358065217564)) (node (node (lf 1368227) (lf 100067235512366) (lf 1368227) (lf 1368227)) (node (lf 1026932878649893058) (lf 135253084520516) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9298240007367613317292) (lf 1135019267223158860))) (node (node (node (lf 9597689991) (lf 8265042148516679974936) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 123158724870216) (lf 95119232770189) (lf 95119232770189)) (lf 15101141137) (lf 16913268928)) (node (node (lf 9731956875) (lf 774706002963824670) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669491) (lf 135249326424076) (lf 135802102669491) (lf 135802102669491)) (lf 15101304989) (lf 3408225)) (node (node (lf 100615985488007) (lf 1134999473396285480) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 1507384) (lf 4094074925) (lf 4094074925)) (lf 16577847527) (lf 963859941058854942)) (node (node (lf 125906229502117) (lf 138550143057966) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 9076897090125446414440) (lf 1646665) (lf 1646665)) (lf 16175194345) (lf 6715317483540607893520))) (node (node (node (lf 92919001325703) (lf 7527028272577902870556) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176664260750) (lf 1135039055815114836) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 118211661586583) (lf 3424537)) (node (node (lf 149534722342924) (lf 8265042151815214858270) (lf 149534722342924) (lf 149534722342924)) (node (lf 31339772813353) (lf 82472901722126) (lf 31339772813353) (lf 31339772813353)) (lf 193520556818524) (lf 3482023)) (node (node (lf 101715094446217) (lf 7527091331768779194412) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 134153572876356) (lf 1564735) (lf 1564735)) (lf 1080992019110461608) (lf 900815593925050414)) (node (node (lf 127005875364007) (lf 112162266251316) (lf 127005875364007) (lf 127005875364007)) (lf 15638012101) (lf 8389566549) (lf 774698306382430224)))) (node (node (node (node (lf 1335443) (lf 8265042144118633463824) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 123157516910646) (lf 101716168335525) (lf 101716168335525)) (lf 121509793800333) (lf 135805928128694)) (node (node (lf 1155085) (lf 7527091322972686172188) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 127552476479496) (lf 101716973740197) (lf 101716973740197)) (lf 696393) (lf 3391789)) (node (node (lf 99516071190675) (lf 8264916056523206393896) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719529) (lf 134150351650836) (lf 106115288719529) (lf 106115288719529)) (lf 7047258181) (lf 89619862028304)) (node (node (lf 1288063580368977934) (lf 1135001672419541036) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575609) (lf 134151559610406) (lf 12953575609) (lf 12953575609)) (lf 132507057823917) (lf 900825489529700416))) (node (node (node (lf 13221601413) (lf 7379454317788934766616) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 123158187999296) (lf 11745468587) (lf 11745468587)) (lf 1843405) (lf 14020088509751603462204)) (node (node (lf 95118293049477) (lf 1008892084881096732) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857884217955877012) (lf 81373255860236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810525) (lf 3522881)) (node (node (lf 47832447049751) (lf 864783493069537320) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 91270471270436) (lf 1564861) (lf 1564861)) (lf 7449944167) (lf 864780749122306076)) (node (node (lf 29140078370853) (lf 105564793733166) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878448541828) (lf 134153707094086) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132507192058031) (lf 1335380))) (node (node (node (lf 10134610055) (lf 1008889885857841176) (lf 10134610055) (lf 10134610055)) (node (lf 846771849111306380) (lf 963882476215369804) (lf 846771849111306380) (lf 846771849111306380)) (lf 16309215443) (lf 3449251)) (node (node (lf 10671497359) (lf 7895990176750040891422) (lf 10671497359) (lf 10671497359)) (node (lf 135802102669479) (lf 7305658327697637818380) (lf 135802102669479) (lf 135802102669479)) (lf 1135030266232406172) (lf 3539297)) (node (node (lf 7895918115861830975622) (lf 8855446054063609479208) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107757) (lf 1933420) (lf 8389107757) (lf 8389107757)) (lf 15503777959) (lf 810740302842593320)) (node (node (lf 8412490009117514285188) (lf 864790090139303988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7047028807) (lf 1974509) (lf 85771570872336))) (node (node (node (lf 110511187370117) (lf 6641602571436743295004) (lf 110511187370117) (lf 110511187370117)) (node (lf 3691421747) (lf 123159664394326) (lf 3691421747) (lf 3691421747)) (lf 135804116066455) (lf 3473693)) (node (node (lf 9731940489) (lf 7896125284738862252062) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558553) (lf 101164599672846) (lf 35737953558553) (lf 35737953558553)) (lf 876647) (lf 3424633)) (node (node (lf 828746454143238280) (lf 100067101294636) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 135253218738246) (lf 4228309023) (lf 4228309023)) (lf 7449976939) (lf 1008901984982138926)) (node (node (lf 8486285992611741450374) (lf 9298167918430513791028) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1044945627757707400) (lf 68727329169461) (lf 8264925050528321617936))))) (node (node (node (node (node (lf 1138821) (lf 9297969740255699828752) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 7379562420672666271798) (lf 22542605918217) (lf 22542605918217)) (lf 1925323) (lf 138554908754100)) (node (node (lf 6198790635083801870468) (lf 8264916049926136627228) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16308953267) (lf 138554572243056) (lf 16308953267) (lf 16308953267)) (lf 1108007568553853078) (lf 3440927)) (node (node (lf 12013707411) (lf 1134993975838146590) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 101164599672846) (lf 35737953542185) (lf 35737953542185)) (lf 1876131) (lf 3391869)) (node (node (lf 1279072875734867988) (lf 8265042159511796252716) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12819292335) (lf 135256305746036) (lf 12819292335) (lf 12819292335)) (lf 68727060930637) (lf 864790095440904244))) (node (node (node (lf 4630585349) (lf 1008885487811330064) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 109964048269376) (lf 128105521160357) (lf 128105521160357)) (lf 1827015) (lf 7986815033)) (node (node (lf 42334217805837) (lf 8265006121918684200988) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447573) (lf 101164197019656) (lf 103916265447573) (lf 103916265447573)) (lf 598041) (lf 3391797)) (node (node (lf 99516339626117) (lf 9297942731852075089960) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973658265) (lf 108861718052886) (lf 101716973658265) (lf 101716973658265)) (lf 15906709733) (lf 774708756306296856)) (node (node (lf 122056462221454) (lf 138550008840236) (lf 122056462221454) (lf 122056462221454)) (node (lf 1614019) (lf 134152767569976) (lf 1614019) (lf 1614019)) (lf 139104127590573) (lf 12886237248))) (node (node (node (lf 1006706695) (lf 8264925054926368129048) (lf 1006706695) (lf 1006706695)) (node (lf 15771984011) (lf 9298077857433082495048) (lf 15771984011) (lf 15771984011)) (lf 1646737) (lf 1139544861982818492)) (node (node (lf 7526974222789667537028) (lf 6641584558137745408030) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424767508503) (lf 1146892) (lf 65424767508503) (lf 65424767508503)) (lf 6241820749) (lf 3211591)) (node (node (lf 87421443301511) (lf 7896107275837910876200) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466539) (lf 127554355527716) (lf 1466539) (lf 1466539)) (lf 7986798663) (lf 10940022812)) (node (node (lf 88255274414894044026257412) (lf 112161863598126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430052551) (lf 8560181064089500958776) (lf 14430052551) (lf 14430052551)) (lf 1974385) (lf 15033172035))) (node (node (node (lf 7305658333200028598407) (lf 123155503644696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 117661435084876) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 7852433429) (lf 3211529)) (node (node (lf 10671480967) (lf 8264952079822667284510) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651925158) (lf 134149814779916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321431) (lf 3228009)) (node (node (lf 1677893641) (lf 95669054717996) (lf 1677893641) (lf 1677893641)) (node (lf 16980123837) (lf 108863999754296) (lf 16980123837) (lf 16980123837)) (lf 108807456308923179341512744) (lf 1134999476013858856)) (node (node (lf 88859811084653856798556166) (lf 8265042163909842763828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 57729259970569) (lf 16577880275) (lf 6346436645261274316816)))) (node (node (node (node (lf 1138823) (lf 100065222246416) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 109963377180726) (lf 57727112241161) (lf 57727112241161)) (lf 12249124504285601153036) (lf 2023543)) (node (node (lf 7379454317793767399556) (lf 8264925057125391384604) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339638464533) (lf 82472499068936) (lf 31339638464533) (lf 31339638464533)) (lf 712789) (lf 3195173)) (node (node (lf 945853788350218387) (lf 123155906297886) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3825639449) (lf 1212436) (lf 3825639449) (lf 3825639449)) (lf 1892515) (lf 3506557)) (node (node (lf 121506572181645) (lf 7896125292435443646508) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 134151425392676) (lf 1581121) (lf 1581121)) (lf 110016824881924623630630988) (lf 1080962877555081268))) (node (node (node (lf 4630814725) (lf 123154966773776) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468516) (lf 1008911876090396736) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1958031) (lf 860217)) (node (node (lf 112710479093899) (lf 8265042150715703230492) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915996881045) (lf 129751499767816) (lf 103915996881045) (lf 103915996881045)) (lf 1827037) (lf 3359035)) (node (node (lf 810731505810817156) (lf 810740297540993064) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 833265998702641304) (lf 7305649325995941199894) (lf 833265998702641304) (lf 833265998702641304)) (lf 16443613413) (lf 864780748853870616)) (node (node (lf 303139) (lf 819750795330633774) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 129755526299716) (lf 46734412161093) (lf 46734412161093)) (lf 9298240007368016167084) (lf 112161125466188))) (node (node (node (lf 4764852231) (lf 8265006119719660945432) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 13422461000) (lf 59926403915789) (lf 59926403915789)) (lf 15101173961) (lf 16175079617)) (node (node (lf 1171471) (lf 9297915704756752678942) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 127552744914956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241755165) (lf 3211609)) (node (node (lf 118207768879239) (lf 8265060171711282511912) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575917) (lf 101166210285606) (lf 4362575917) (lf 4362575917)) (lf 16577798375) (lf 900809546275553310)) (node (node (lf 99517145063557) (lf 117659421818926) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503909063) (lf 9076897063737167347768) (lf 15503909063) (lf 15503909063)) (lf 132507192107241) (lf 7379382255796850196496))) (node (node (node (lf 40134926016521) (lf 86871887822876) (lf 40134926016521) (lf 40134926016521)) (node (lf 855780147877691534) (lf 14362001492) (lf 855780147877691534) (lf 855780147877691534)) (lf 5839052823) (lf 3457297)) (node (node (lf 1187857) (lf 864777995511398430) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 9002839847275296391180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14967038111) (lf 3309935)) (node (node (lf 84122774184073) (lf 8855247897879028072492) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 135252279214136) (lf 12684992669) (lf 12684992669)) (lf 128108474212521) (lf 1135001675037114412)) (node (node (lf 127005338443943) (lf 8265060178308352278580) (lf 127005338443943) (lf 127005338443943)) (lf 15638012103) (lf 2007157) (lf 92368640737296)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 8265105215404137693238) (lf 57728185999369) (lf 57728185999369)) (lf 13758931085) (lf 135805189939383)) (node (node (lf 11476787339) (lf 8264952078723155656732) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 101164197019656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510256201) (lf 3309863)) (node (node (lf 46732801155093) (lf 7379472340983537303592) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 134150351650836) (lf 106115288719541) (lf 106115288719541)) (lf 1990819) (lf 774708755769425936)) (node (node (lf 120958896808076) (lf 963864884029325356) (lf 120958896808076) (lf 120958896808076)) (node (lf 175926223028284) (lf 107763280150566) (lf 175926223028284) (lf 175926223028284)) (lf 132507057873069) (lf 1008906383028650038))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962452104) (lf 8265105220901695832128) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 16040648847) (lf 1711436585663037500)) (node (node (lf 95118293082253) (lf 8265060165114212745244) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857885867424759972) (lf 78074720927756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1827019) (lf 3440961)) (node (node (lf 30238650343447) (lf 8264961092519480180776) (lf 30238650343447) (lf 30238650343447)) (node (lf 516139) (lf 135249997512726) (lf 516139) (lf 516139)) (lf 16443547813) (lf 783715955829489692)) (node (node (lf 1400995) (lf 7379562416274619760686) (lf 1400995) (lf 1400995)) (node (lf 918844288368394372) (lf 127556637229126) (lf 918844288368394372) (lf 918844288368394372)) (lf 1957999) (lf 13691543628))) (node (node (node (lf 10134560903) (lf 109961363914776) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 9298239987019668127816) (lf 130303739125925) (lf 130303739125925)) (lf 16174882961) (lf 16107962560)) (node (node (lf 96216999387271) (lf 8264916051025648255006) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015777091751) (lf 90169349013516) (lf 105015777091751) (lf 105015777091751)) (lf 16980353229) (lf 3473761)) (node (node (lf 118208171532423) (lf 11274977320) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 1605700) (lf 4094074909) (lf 4094074909)) (lf 16040911015) (lf 10940039198)) (node (node (lf 125905692565637) (lf 7379517383576880857140) (lf 125905692565637) (lf 125905692565637)) (lf 4899528773) (lf 1974511) (lf 7379400270195359711248))) (node (node (node (lf 110511187370119) (lf 756690504942682140) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176664227982) (lf 16107044948) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 135804116164759) (lf 3375389)) (node (node (lf 149534722342920) (lf 9298059819944828796958) (lf 149534722342920) (lf 149534722342920)) (node (lf 31339772813337) (lf 82472901722126) (lf 31339772813337) (lf 31339772813337)) (lf 1843423) (lf 3506545)) (node (node (lf 828746454143238280) (lf 7896026213243641315372) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592311) (lf 135253084520516) (lf 4362592311) (lf 4362592311)) (lf 1049465172316979368) (lf 918829992434565166)) (node (node (lf 127005338427527) (lf 1008905279020630068) (lf 127005338427527) (lf 127005338427527)) (lf 13490495625) (lf 8389566517) (lf 94567664025616)))) (node (node (node (node (lf 7158066364012550996100) (lf 109960827043856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 131953610063926) (lf 92919941079177) (lf 92919941079177)) (lf 130305886822541) (lf 135805122822326)) (node (node (lf 15944059559947) (lf 8264961085922410414108) (lf 15944059559947) (lf 15944059559947)) (node (lf 101716973740181) (lf 134149546344456) (lf 101716973740181) (lf 101716973740181)) (lf 696345) (lf 3440941)) (node (node (lf 99516339626131) (lf 94569274638376) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719513) (lf 8707691946493453205524) (lf 106115288719513) (lf 106115288719513)) (lf 7047258149) (lf 1134996725959720976)) (node (node (lf 1288081172555022350) (lf 11543412780) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953559225) (lf 135251071254566) (lf 12953559225) (lf 12953559225)) (lf 139104396091597) (lf 105564055699520))) (node (node (node (lf 11074183301) (lf 8264898033328603856920) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 131954281152576) (lf 11611234443) (lf 11611234443)) (lf 1974477) (lf 16980549869)) (node (node (lf 112710479093893) (lf 1134992876326518812) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424645268) (lf 7231790286609372577804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510321749) (lf 3547567)) (node (node (lf 84023517546404981246148614) (lf 8265006128515753967656) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 1343524) (lf 1548467) (lf 1548467)) (lf 7047274567) (lf 900809546141335580)) (node (node (lf 88253503491431971867082756) (lf 8265042160611307880494) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 135253218738246) (lf 1630279) (lf 1630279)) (lf 16175194287) (lf 688195))) (node (node (node (lf 11208351879) (lf 10201235480) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 1008918473160163404) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 14430134419) (lf 3482023)) (node (node (lf 96217938911371) (lf 8264925058224903012382) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669463) (lf 101164465455116) (lf 135802102669463) (lf 135802102669463)) (lf 1826911) (lf 3162467)) (node (node (lf 7896026202252887867526) (lf 123156577386536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107741) (lf 1949806) (lf 8389107741) (lf 8389107741)) (lf 7584161865) (lf 864783498371137576)) (node (node (lf 8412526037914533249156) (lf 8265006135112823734324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4899528713) (lf 1974505) (lf 6346391609265000529936))) (node (node (node (lf 92919001391241) (lf 6715389547731715719196) (lf 92919001391241) (lf 92919001391241)) (node (lf 12282405043) (lf 131955757547606) (lf 12282405043) (lf 12282405043)) (lf 1108007568553951430) (lf 3490077)) (node (node (lf 79724123619464) (lf 9298077834343338311710) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543159) (lf 108861181181966) (lf 4362543159) (lf 4362543159)) (lf 106994141370981130044981282) (lf 3449251)) (node (node (lf 101165338640520) (lf 8265006130714777223212) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228243487) (lf 134155988795496) (lf 4228243487) (lf 4228243487)) (lf 16040960235) (lf 1008913530592428078)) (node (node (lf 8486322021408760414342) (lf 123157382692916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1663051) (lf 139104664576181) (lf 95667175669776))))) (node (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 864791189650931766) (lf 57727112241189) (lf 57727112241189)) (lf 1663115) (lf 134706416615604)) (node (node (lf 7379382255801213173892) (lf 9297933718055750565916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16308920467) (lf 76974940848136) (lf 16308920467) (lf 16308920467)) (lf 9076798001593970114710) (lf 3473695)) (node (node (lf 14161191059) (lf 10603888670) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 107761669537806) (lf 35737953542169) (lf 35737953542169)) (lf 1925351) (lf 3416479)) (node (node (lf 1279072875734867980) (lf 9298059827641410191404) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12819292319) (lf 91270471270436) (lf 12819292319) (lf 12819292319)) (lf 68727060930605) (lf 918833290969448500))) (node (node (node (lf 2483134469) (lf 1134986279256752144) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 918839882737614912) (lf 128104447385737) (lf 128104447385737)) (lf 1958087) (lf 974905)) (node (node (lf 86321394720907) (lf 105563585773596) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973625493) (lf 107761266884616) (lf 101716973625493) (lf 101716973625493)) (lf 12691792315561036808216) (lf 3424565)) (node (node (lf 6641530511650192507012) (lf 95668786282536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288604825) (lf 127553416003606) (lf 106115288604825) (lf 106115288604825)) (lf 16443580645) (lf 783715955561054232)) (node (node (lf 122058542669974) (lf 810743596075876398) (lf 122058542669974) (lf 122058542669974)) (node (lf 1630403) (lf 135252279214136) (lf 1630403) (lf 1630403)) (lf 130307497500845) (lf 109962102210632))) (node (node (node (lf 2617319431) (lf 8264952076524132401176) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 112163608428616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1974497) (lf 16980517089)) (node (node (lf 7527046280383705464964) (lf 7379454321087469649950) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239992635415) (lf 101164465455116) (lf 30239992635415) (lf 30239992635415)) (lf 8389369941) (lf 3293511)) (node (node (lf 100615985504407) (lf 8265042157312772997160) (lf 100615985504407) (lf 100615985504407)) (node (lf 104466222563498) (lf 134151425392676) (lf 104466222563498) (lf 104466222563498)) (lf 7986798631) (lf 774708756708950046)) (node (node (lf 99517413531813) (lf 1008901980485746734) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512007) (lf 9003056044246666379320) (lf 13490512007) (lf 13490512007)) (lf 202317723713644) (lf 15033983072))) (node (node (node (lf 1122313) (lf 711654508668895260) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 123158993305676) (lf 1433647) (lf 1433647)) (lf 64327135043605) (lf 3293449)) (node (node (lf 11745222791) (lf 98966650126366) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 135249326424076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1843423) (lf 3195245)) (node (node (lf 3825410069) (lf 7527082324569524437036) (lf 3825410069) (lf 3825410069)) (node (lf 12685058221) (lf 127555697705016) (lf 12685058221) (lf 12685058221)) (lf 132506789404873) (lf 11275624488)) (node (node (lf 88859811120682653817520134) (lf 9298059832039456702516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7047028745) (lf 16577880243) (lf 7527028265980833103888)))) (node (node (node (node (lf 1204359) (lf 7379562399781945344016) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 8265060179407863906358) (lf 31338833158153) (lf 31338833158153)) (lf 13758980237) (lf 7986896951)) (node (node (lf 9597722763) (lf 95667980976156) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 90169080578056) (lf 64325255864357) (lf 64325255864357)) (lf 794711) (lf 3227941)) (node (node (lf 1220629) (lf 131951999451166) (lf 1220629) (lf 1220629)) (node (lf 4362543145) (lf 101165002326036) (lf 4362543145) (lf 4362543145)) (lf 1990891) (lf 3539325)) (node (node (lf 103364630315148) (lf 8265060173910305767468) (lf 103364630315148) (lf 103364630315148)) (node (lf 1441187619047702584) (lf 9002839860469435924516) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 110016824881924623630630956) (lf 1135006073083625524))) (node (node (node (lf 9463472261) (lf 131951059927056) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 1080969471202066496) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13624729743) (lf 1693418338862825528)) (node (node (lf 112711552835723) (lf 109961632350236) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460757) (lf 130851011411976) (lf 134702859460757) (lf 134702859460757)) (lf 1810643) (lf 3350935)) (node (node (lf 810733704834072708) (lf 8264952085320225423400) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 864792845495894168) (lf 9076536757075279380502) (lf 864792845495894168) (lf 864792845495894168)) (lf 15906676933) (lf 89620398899224)) (node (node (lf 319523) (lf 7896026214343152943150) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 130855037943876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8855504637150434525356) (lf 1008918477656555596))) (node (node (node (lf 2617434119) (lf 900803493995544600) (lf 2617434119) (lf 2617434119)) (node (lf 11068316684945203691532) (lf 117661166649416) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 15101173905) (lf 16913400032)) (node (node (lf 25840603766799) (lf 92369580261406) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957927) (lf 129751768203276) (lf 101717107957927) (lf 101717107957927)) (lf 8389369885) (lf 3318163)) (node (node (lf 118209782161559) (lf 112161460944936) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575901) (lf 127554489745446) (lf 4362575901) (lf 4362575901)) (lf 15638257863) (lf 918823944785068062)) (node (node (lf 125906229469349) (lf 9298167915131978907694) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430036103) (lf 9003056050843736145988) (lf 14430036103) (lf 14430036103)) (lf 16175194349) (lf 6198808649475800924176))) (node (node (node (lf 79791760605869319544422404) (lf 6346436651858344083484) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071961176664260774) (lf 1135030259721961556) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7986667543) (lf 3490065)) (node (node (lf 9346855575561) (lf 8265006123018195828766) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 9003056020057410568204) (lf 1515577) (lf 1515577)) (lf 1826975) (lf 3408241)) (node (node (lf 101715094462613) (lf 9297969755648862617644) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091053) (lf 108864805060676) (lf 16980091053) (lf 16980091053)) (lf 132506789159081) (lf 11544059948)) (node (node (lf 100616656707719) (lf 8855355988668131672116) (lf 100616656707719) (lf 100616656707719)) (lf 13490512009) (lf 8389566579) (lf 6641602564839673528336)))) (node (node (node (node (lf 1335435) (lf 7527172381168909221904) (lf 1335435) (lf 1335435)) (node (lf 10920940896786378440712) (lf 117659958689846) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 14832738445) (lf 135805928259798)) (node (node (lf 13624500363) (lf 9297969746852769595420) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 107761266884616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 794709) (lf 3326247)) (node (node (lf 46732801187861) (lf 7527046293573482151976) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974313) (lf 8707601874500905631764) (lf 101717107974313) (lf 101717107974313)) (lf 8929278100447367282850) (lf 810737552788455440)) (node (node (lf 990895282651824268) (lf 1008900880974118956) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 175926223028280) (lf 108862791794726) (lf 175926223028280) (lf 175926223028280)) (lf 139104127639725) (lf 1008913531129298998))) (node (node (node (lf 10000375941) (lf 711652309645639704) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 117660629778496) (lf 1400875) (lf 1400875)) (lf 1071978770662473870) (lf 1711436585662906428)) (node (node (lf 112710479126669) (lf 112160655638556) (lf 112710479126669) (lf 112710479126669)) (node (lf 9002857885867424759956) (lf 81373255860236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1728715) (lf 3473729)) (node (node (lf 47830836387863) (lf 100066832859176) (lf 47830836387863) (lf 47830836387863)) (node (lf 417835) (lf 9002902903167637831702) (lf 417835) (lf 417835)) (lf 15369543845) (lf 810737553593761820)) (node (node (lf 1466531) (lf 864786791604420654) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 129755660517446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1648379043718709350) (lf 123156241842260))) (node (node (node (lf 11208302727) (lf 8265060162915189489688) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 131954818023496) (lf 130303739125901) (lf 130303739125901)) (lf 16175079569) (lf 3187075)) (node (node (lf 9731956871) (lf 94568603549726) (lf 9731956871) (lf 9731956871)) (node (lf 135802505339063) (lf 91268860657676) (lf 135802505339063) (lf 135802505339063)) (lf 14832738461) (lf 3490145)) (node (node (lf 118209782210711) (lf 8265105207707556298792) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 1622086) (lf 8389107765) (lf 8389107765)) (lf 16577781959) (lf 774711505823563816)) (node (node (lf 6641602578041397330052) (lf 8264961099116549947444) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 57729259987013) (lf 16175177961) (lf 702640712344371216))) (node (node (node (lf 84122371432581) (lf 8264898035527627112476) (lf 84122371432581) (lf 84122371432581)) (node (lf 8781505959233624260750) (lf 16912449620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 135804653068487) (lf 3391773)) (node (node (lf 149534722326536) (lf 109961766567966) (lf 149534722326536) (lf 149534722326536)) (node (lf 3825655861) (lf 90169483231246) (lf 3825655861) (lf 3825655861)) (lf 1843421) (lf 3539313)) (node (node (lf 84122707067016) (lf 8264961094718503436332) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592303) (lf 127556637229126) (lf 4362592303) (lf 4362592303)) (lf 1080992019110232232) (lf 95668451049518)) (node (node (lf 6715398561535624495238) (lf 12080283700) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 128106595131529) (lf 7852564533) (lf 7379481334988652527632)))) (node (node (node (node (lf 1089541) (lf 918813494458548240) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 7527172407557188288576) (lf 128105521160359) (lf 128105521160359)) (lf 8707854107422429315212) (lf 7986913385)) (node (node (lf 24740957921293) (lf 100066027552796) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517816152213) (lf 90169080578056) (lf 99517816152213) (lf 99517816152213)) (lf 794697) (lf 3457325)) (node (node (lf 86321931657349) (lf 6641611585233067819048) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107875993) (lf 9003074038853966594068) (lf 101717107875993) (lf 101717107875993)) (lf 7852630117) (lf 10939924496)) (node (node (lf 1288081174635470870) (lf 117659287601196) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 106115624304824) (lf 107764488110136) (lf 106115624304824) (lf 106115624304824)) (lf 139104396091565) (lf 1008911880586788928))) (node (node (node (lf 13221666949) (lf 8264916047727113371672) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 138551351017536) (lf 15772000427) (lf 15772000427)) (lf 1679505) (lf 16980549853)) (node (node (lf 112711552835717) (lf 10469670940) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 7305577262904345001996) (lf 1499191) (lf 1499191)) (lf 6510321741) (lf 3178821)) (node (node (lf 87421443301523) (lf 8855301938875533361192) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548459) (lf 101166076067876) (lf 1548459) (lf 1548459)) (lf 7047274535) (lf 89620667334684)) (node (node (lf 88255274414894044227608610) (lf 109962840309806) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027736542807803314182) (lf 135255500439656) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040943791) (lf 1597524))) (node (node (node (lf 11208417415) (lf 8265105198911463276568) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 1080976068271833164) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1089988771729391762) (lf 3514795)) (node (node (lf 10671480971) (lf 9297942726354516951070) (lf 10671480971) (lf 10671480971)) (node (lf 135801968418967) (lf 107761535320076) (lf 135801968418967) (lf 135801968418967)) (lf 6510338135) (lf 3309923)) (node (node (lf 7896026205551422750854) (lf 131952670539816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 1998964) (lf 12953559221) (lf 12953559221)) (lf 7584161833) (lf 918826693899681832)) (node (node (lf 8412526040113556504708) (lf 9298023803242437673012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57729259986953) (lf 16577896691) (lf 711647911599128592))) (node (node (node (lf 110511187435657) (lf 7379472334386467536924) (lf 110511187435657) (lf 110511187435657)) (node (lf 12148170899) (lf 138552827412566) (lf 12148170899) (lf 12148170899)) (lf 999917328870719638) (lf 3522845)) (node (node (lf 1204243) (lf 112160789856286) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 127552879132686) (lf 31339772715033) (lf 31339772715033)) (lf 1892581) (lf 3187075)) (node (node (lf 101165338624136) (lf 105564659515436) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953575607) (lf 135255500439656) (lf 12953575607) (lf 12953575607)) (lf 15906726059) (lf 1135002774548742190)) (node (node (lf 8486322024707295297670) (lf 9298239976024551850036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1679563) (lf 139104664461493) (lf 7527082309176361648144))))))
set_option maxRecDepth 524288 in
private def p20470 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1af433f46cf8db21b5a000c6cf00011b1e36786c68d971bcc36546998de61a62336c6f30cd91a9e37e86a68d931c1c36446a98e221aa227ec6e109f9196636f84fc8003196400042eb874e0baa013c521004d31d60288c9298b70e9463e4c33870230ca5fec3a518e9091e0da824683f706cc0fd41f9836607e20efc1b103bd07760d881dc83b306c40ec41db8362076a0fbc1b303ed0ed61d283b487770e941dd43d1874e0f42144c1b70511117e1d5845e83af06c40eb46eb86ba2ff21dbc3a5076d155e2ab86ea98a7018c6294c25874a316a607c4d51849099609f801c84bf097c19f8264890b14cc242402b805632e2357c385181d1a5e357869699b30b3c1a34cd7896e121a66ac4eb0901334e0d982db0ab207e2380c1b30e0132e61d0851b1971334660f838e999f178425c810b08bd333608384b88c8319042d941e5835e09a40f243af87420eba0f3c1af03cd0b861b5834683ff017c0d982e103fd332e29e83be9983038400e4cbf812612e2380c559197d1be631e85aa88ef11dc6604433886612e2375c3a700c211ec1e846e78e021b9a356c6f90dd50ee61d2803b07710ce638886ad06710fa62a783e899930d9c15d4c5183663142663c36104b51bfe1d283b88d7f149c338c54d0ae504f6275810708fd0406015846302020ebc09e86bf0dfe19c2662c4b708f90a96152829d068d330e2f386188837327c65242d185a20d1a208c41b082212e21f4c52907d1330623884b883fb06cc0fe43e987d215c265fc2db03f9322e64585aa8d0719dc34145458746151423583c0997b1b0436245538aa630d428785c29917143c3004485874e0fac6454483890612cc2424cbb8bbe14cc28b4cb988c60eba5fcc3a517f1199e367866685d7155c02c83d085d30ba41a082ea996f00bc07c861c857b001c001815885730af419e82b8996b13ac1e2847c98a3018c6284b0f87e614a42b8416982d20594587460b8c1632d45a2820f16cd32d61098215167d182e54d8a9504222a3a302c1b10072075a2d9c60b0a0618122d8c5b30a0216c2659c4cb014631fc2c5825119631c2c34fc6f30d3d32be2fa85f914610b7617082dd045932b62be85c29957023c0614aed81be0072169c2d705a60d1a574c38505c5070657681c115d132a627f85010b852bbe05188b495db18b43158aee838318a45764027835a009c12681c0994f040c0964ca5811e03aa651c4eb0971187604780c68c37186c284861c9833306425c4ca1836607fe2ac81fe98b30e0462c4c9f89de069a355c6fd0d55327612e8265047a031262ac38918a9326e1c085c298ef023c0624bbf98ee2efa64cc1b5047a007264bc381073d32560088516992715241dfc3a3077d0ece1d283b2979b18a43168bcc992309f41a34c8f8366155428b4801991e20142f98800991f17d42fc8826991b08ec1364c8b806a0ee2644c54b0ae524fe1bb83908df7158c49f465b8cb61bea361c6ff0d85321e59e8b59040e2d2a642c1ad0381320e02a8086990306cc2aa8517002607f22f0c5e10971032e11d809501d50326064800501952fee1c38bfa98d70ddc6354c7f86b6162c31c413189e60e54095c6d70db21ae2046c12b000e04c2045c08d0006022a63ec03f076931ee22e842908fd31e6049840f018d19ce37e8672977f2e843138bbe98ef18b43118ba698eb14a41d94c738a3a0702022c049008a315a638c2e704fa04ba637c285068d31b613e82e498d70d441ca4c69874a0eec21c83b898cf1084632c42508e612e2371c68d0dc5316e29b8041076d1a36380868c909f118c427468983920072330c68909e6198436d468198b61a02631c1b303fd3186084815898bf040c0ac4be389a62f8a62ec0e904e5316e38886d098b308ec1394c5795f210a45ab4c5589de03a40d44c538366156c0ff46e98df21ba2360c7010d8131462ad81fc989f19dc369469b8e0e1a6a626c4d718970d8c0ca4c4989aa107a623c361184d1b3636087010d99030626b80c0988b1a9c37e8678988713641b88194988317d41ab8636987f08ec1374c3d8a9a15c22d3c23b0b4e072c12e4c3b89fe18622bcc6290c562d9a2bbc57709fe15e261ccb6b0c5a2df261bc67d0e1930d62a986188de301a4549465d8cba1bc2619c361073d308e1aa8c2298630c9c1cf4c2f86462f9a616c34504ed30ae05e8194985306d40db8346984f08ec1304c2586de16a43224c23899e17d431b4c2186ea300260fc6b30cef1c1c33b4c1d980e0e42337c6b901e6197e32f866e9837071c1b3825a9833042c0d34c178d661a9638386a4982b0ea41d584b898270a6c60646ef8dde172a608c58704a1303e13e8c0d84760d9c1a34c0b899e0612604c3090bea0e4431a8c078e0a1aca602c3690242064a601c19503220da40964c0184f60b325ffc31f02f92ff6267863697f7051c0d34bf98a660ee25fbc68b0d231bfc34846dd819e2be235dc6610d75195e32b86dd09f92fd60a5817c8d431c443504bf382060072377c6ef0e0b1c1c3824bf186f20e540d08bef8d622fb6388868097d70cf41724be986422f9e1af839e97cb0d9c12e40c181822f8e1b6819497c30ddc5efc34f072a027c35c8bdd830e19f632f867c97b7027c0c38bd981e62f5e33b87070cd50e66287850106e213640c986450242181a1cbc39906620e5a5eac08302fd) (ReplayFast.packedGroup 6 0xd746f243ef80b20fba31dc35b0c75380e1c18c2098130d446044bcd8c462f326f9c4ef1be50ebe29883ae9bbf0a846ef4ddd8a66377266fc3f719bd0f4603183d09c030e0c6de4dff83da30fa6c2cd85049d1fe626687f89bfb13341c98c1f0ff137ee0ca8dcd018d37e60f48ae89bef0d341c74db78766135c6db4df5899236ca331c4cd0cc537ce1c480e9035535ae1b68d6a816b02d46c84df186220e5a667c157199d37be2718137033d31a61ff8c0f0b52312412f8533008231a26f6c4ef1bd7036c0d44d2f870a34ba6f4c147070e0b8a6f3c3511a85379626781869bc722840508a1e9bc301746504cb989ae0652360c6610341198e05081868a37125c51043c1897e13ca1d7c03904b2077a012c0250a3614f465c806f0cca198c36086c3075e12341e04cb98a7a009428d849d092632e41d74ddf820a347a1f7c3ef1bad377601f83ba991700b429183ae8a5b14b46454c95864e08aa05cc0b90b55004e0098c94909f16ac05f85ac8dc70594427441d8a5e00ec20e83ba8db31b8c36c47e58a4a1f926edc52f07651ffe0a781788fdf1fbc05287fe990b2fdc6424dd9806e030a6ebc0fb005e02226eac03f025d205e267835d0c711fc65f783928ab7018c2ad47e78d3e1ada3f2c5d70ae51f5640b87d5014a1fc23e7c7cf0fce02943f24dd38aa215ca6e5c03d1b9537462978dd0878301241e0457d8afa323a6e8c413076534960e8825a8ddb152c69246c78d8e1bb21d3c3a7086d373e1bc83928ff302940c347f78ff212543fb4dcd988600dc354415582a2055400e4dcb856236ba6e4c24104e5371e2fe85ff0a2d37161c384ed02ae069a6e1c50909fe181a6e0c387028e068a6dfc4ed029206926dec4ed0292069a0a9c38702a6068a6ddc4c31b6536e62618db3189f313c2794db78a6610cc37f80bd032d36d625b84b50901335e2758cd7086d36ce1ac809f030d36c60f482708d531364354439186120e426d7c53503bd36a626c8da884eb13ac1e7843684e309d41a182709b230da46c849d586120bf44ea4dad829a05f26d5c4d3180936a609086a986e2064a351c6a90d45369e2ac81f89b4b13046204d538bea354a6d1c2390dc1368608c8d9f88ba04326cec3811861366e6c089be9b3300c40444d9780ba07da6cac2390b120294128429986a606ec18582989b27101c04c4d918242063a6c7c381185d13161ac84c50bf619fc387863a9b1b132c31c4d8b83d607c41964d898b12291a6c3c5e71a51361619b82949b0714d42988644816f02dc6264d818472094231dc58b099618ea63fc4cb18fd0e462fc834d1afa1acc1c883350666094414b86a70d3935f634d86a51af935fe19982969afb094419b829681a7101c069465983e22ba2000c0010cb116562cd85950a2d33ae1bf8cea9af71c3c69f4d7986360e7a6bbc27b05ee1aaa6b9c0b31ae535d60e382b29ae702a400e40d381a602626b8c52f0dfd1af635486110d7935be60e86369adb301c31c4d6b89a62f8c0c980370156046400e4d5f84f61aae1ab8d5e8d0b1aac3424d698aaa07e269ac36d1a69359e1028b989a6b134c69a48ab892e22aa6b2c2611ac7096c6b0c53103b9357e14b86a70e1218da6aec55f0b95356e193807302f9356609082b69aaf071c6aa863d04b935560e382b49aa717e45254d51879e05342414d4f8be617d44f14d4d898e31026a5c4e917f534e61c48d388bc317843034d49822206126a3c34504b935161cf834304b9350e26385f30c6d3506255840c9a7f17cc3754d3d89a63372262c353098a029469dc117031134e606c8c209a6f15440fc4d35816a0652699c37f062a2f9a698c03d03ad34be0f4826c9a5b14ac0ec4d2b89a6312a649c4d303291a1e079866d0d0d0fc61f88c9297e7016c5f942e18c0e180413e82e09a5304141444d278072076a692c5d3161d348e27681a89a43000c0ee4d1f8bc60a2268ec1fb0d5e07f268dc05f05b207f268cc03d0a6a0ac40ee4d1786fe30ba68ac6b30725140628785010c0d344e129834687e710ac25c43b98a520fcc1dc4433807e2fe2217c42f086534462938570880310042c0455b8ab607ea687c53503b9343625684809a1713fc0ed4d0986ce309a683c143021934160a08c989a0714ac0ed45378a6e0772680c361073e0d0c1304cff806a0ed267ec05502e2021267dc03303ad33e634682f7038533de34681c299eb01641f8808899e700d41fb808899e304841b48cef89ae064a676c4f10ca92cbe2368b2e99d70c741cf425784ae15fe2bf8b9099d3090c28b4ce78a0e16aa5c8c091048d2cb65c88b2c99cb0e0c38345cd8a9614942e6857299c714942b94ce18d8631d266fc0350a520eda66ec3630325336e1c181a2965f11ac5974ccf870e068a5edcbdb171132ee26b8190997332f41e04b9188da11bc5c84cb389d20692649c05902c531f629486fe8807100c04c4c7389de0692428c48f0946214261cc5eb0a2d30ae053801c984313a40d44c1189a606425edcb8b04162e1a388c3870e0f13bc0d443d18ab60f420b1c54f07a104060b181008dfb305466746f386b22f6a370c35b19651b7e1ad8c108af315e461c43a5874a32ea36cc1ad18e51b5e26b8c2a837f06b40df41c5835a07120dec1ad0379070e0d681c28d7b0bc461043c187460f021e1c3a3078500ae1f0802a8cff)) (q (ReplayFast.packedGroup 6 0x335c4e54a35946a085406788e919ae0c044848aa38c222e9a51ac9351d1a2bd473982c516151e861ff8436842b2a247398215161108260658ca504c107be33e86f482a73acc1b380ed073e26e41048153154607bc76581c706ce09f41598eb3073e1e846e28a3515e6124c4264af384fa046c73c4aa382a6071c1048367073e26e455182350aa2318c02e805f03463412551c367073e28240a981c7041226e43cf87a101da015c551884d15fa23bc71d80cf026a2bcc751815895fb327c57f81c706ce3a8c76084ed15fa06a257fc1c706ce00c40178c1a95fb055464c8e369547082402b81530442314c1b3839f137203b403c808314463b244778e3b019e2bf41ed8afe82a708241b3839f13721e84076893d16a63b3413e834715460b9c2ac81fb00ba054c682caf9019e23ba551cb531d9a09f402f81fb0aa22d641088215167a2a4c0e88d0515453b360f081f91c5215446aac21516b108261b3839f13721e7c3d08209038e08b47668a0904fa0b946aa854d0bbe149c35085169d9b0d9c1cf8ecd109a0c0c5a94ecf805e021a766c367073e26e410481c7045603b403c80731d923b2e4778e3b0db93b263cf87a11d3908261b3839f0f4203b449e8e3d16a62d2c504820904fa0b8c54980551546050473c4d7b86ba302c33f8d7a9d8f014c044800501d517262ae85c89d8b117c25c4a919522083c1048b3a95232a441018a8e9d033a04105820915353a065a78215152138be1ae81811c5e30dc740429f853e0d1a761c43912992a8e1b3805515460212752c10f02f53a7627781a71d3a06a2551c1d11d490bfe0f182ff15453b0602a815c9d7f3acc51d4ebd805e096a73cc367068e39e40918c989d77016c0654eb987060e7a75bc1f71b2e017c0d14e6d815639b275ac38317d13ace1c686529d630af467e48d584760e2446a4c1b98360d141594ead99a63ab2757cda71d5b314c0fb805f09053aae034806b128d3aa61ba82fb07253a9e09a8b209d4b00c4159406d80d201b44294ea384fe040c1594e7b868a0aea31bc3510c6d31761a68e7a91ab16f462e459391aa37d4481459195da06a20c1ccd1030513e62c984f90b213a860a481789d3f0c643ff4e9d827e2bb273dc2b3068e06e411b824e8487090c2c046af8d5e048473d86a915053a5671c8a1b13a2268448682fd069a08e46fb86b104d7033c1354e939cc6198a6e3c63f182a371a748c09f15891abe35786549d0b0dd466886629a1334dc5ac4bd981422f62357cd0906321aba709c0c91589342673d8e9105de3a146848a1b118626841ba8df7183e3a4a684c36704762a0c2cf8d0904ba026c1548645118612ec1a78187183e384a742ce9105de38e47428e951d313a167488e7b05de230c1cb834f0d6619dc3318a8314ce167c60782a914e213240c3809b04bd1abe748827d11860d3c74286af134229c46fa86770d660e541cb8379061e24344ae81e91bd13a16461834f13a20ddc1ca86b30cee198c7424e9b82460aca74cc38f1bee0d3c4424e919d22286a74ac6b30cee3a5274bc34f0cc53a564618e93934237d45384e9185fa2d4a747c4c9030d3a3649180cf11953a2e029805b02ed3a2612083469d0f05341e584829d0b10f4533441f895e12dc20f4e83861e0e5a728c1b71ca13a064ad8d8d129937ce0a48df29cff30dc6f246a1847e0d1a135cbed0d4209ac19c4e4f9c9e03d2132c14504c939f602980889cf718c43294e7986ce0d1c15981d119312bb60728aec9cef01b42b182189ce30df40d04cc181ce3302071c4cf06ba39c40c240dd81c6037273ac1d102460ae2739cb051b2e2e4a70ec0cf06fa3872738cc370dd539be34f867a9cdb02ec00e4e6b8c020ad2734c11d024a0072733c6010571399618882fd1095398e60f83949cc3051c6f94e5f97de0e5272ec30f062220f272dc1e305f22e4a72cc345067e33a272bc85f027620e272ac345067e0ad206ec0dd00390e9e1d483a6826f212c50a813711d1394e14085ea83b700f40ed4581880a1602728c27f00390b1e26584c714b909ae13582c7033538461ad84cf1c2230dc31c4e4f8cbe1ae2724c26f1c9209ca723c1931c8e0652674cc2919d20d1a726c37906ea23a271cc3771c71392e70b839714ba1acc3828de68e0301743804e4980ba07f2723c037018d39160ca8193006e1872721cc1f072d390657c8e3f927a26e45048d971c7b078c5a54e3b8196329460d4e3986ea26c271bc08f183538d60d882a903a630e2719c8bb0cc62972718c347185208fc28b4e2386ce388a717c94d0cc621da716c09b01ed38ae26b8419032938a65498b4b1c4f015c0fb4c1384760d9c609825a9c4b074412f4e2384ba388614d83469c3f16d42e44e0f8b16383a200c23f0801387627181a09c370de40d04e19819a06a270bc35118fe1b8438783350d760e5270ac387068d31ae6358a829c270bbc1cb4c6b94760d4470a8e1306a20e5c6358395061e0bf418889d106f2257450d886503d2243413e8de88ddf16143778d8c9c2b28ec1a882ef072e384e35987051a8629c26c6c5851b1938462678db29c1f028c1284e0d82420da40cb4e0b86d2064a704c1c70469381e11d825c8b7316e42dd8516804b0f5c01246e387c61b8a6dbc5331b6d35661b48d589a930d546a44d5586ce3552428c49f10a138161ac87f89bcb) (q (ReplayFast.packedGroup 6 0x9420abc15702a5164e4618aa506d623bc00080ed13a22e2c04f81650b2628ec1bb87e504fa1c4474c8ac715f62bfc3598cab070e1a6c01b8c5c8e2328ec18888648b27274406680cf0efa0ddc2c987110fcb027c73287e48b2720e42c98c1f1be12e2e00089d112fa265c357834f06ee20fc585c395183e13e2584cc0707292bfe5638afb194a000c6554aa591de194a54fcc070dd5248e0348922951b0e0c0d44a35822635ea31dc35b0c7632c470749cb87062f9a477c35f1d7223ba4dcc4ef17f523be47789d1121a230c0678a7109921bca135c26b143526c62ac861891df00044d046e984222e62347c37d121906fe461809f134100a67408a95169a08345b340218b3e1952000c0210052071c000859f0b8a0804318824905162d6c59e8521037e1a3c374858f0af617545ae484d91861f961a783930d6619dc0c384c914e11df6426849d145913ee5eb80f689f313243be441b869e3a3a14dcca5000631da014c0010052167c010c0210ca9071642688ef114900a620d800106ce00a40dec4d90d520aac32240298536106c177800106ce06f40148c0f0c8a12ec1cb86b30cee1f9445d849d106500a6010841b05360cbc15f8b5b000218c41b38249051603b415585fd0bfe0aa45868b3d005214840e2868b0d1e1a4437484f90b8a195227ccb5b167a148412e823f04be092427c858f081213ec2bd8c9d16ba002c0178c8f15262d2c102804703cd06f614d841b00420004076893d109a22940348a9311de303c51480a1145a2b140898afd005e06f458648ef85562c340898a2c91d3314421b48dd941224f44dc8e3f1c8238f406781f711de213e0a28c728ec31d845c58d6715551d863b0820d04262e1a3f2c34f1c660614331811310ad1e5e264834f0efb044c0c2470780a6015c13646f18b8207f413646598296196220dc02116a60a6c189ce5d127a0c4c426429b804205963578a3a819703bc552402186ce00040108321073e0c841b383410686355a010c95d0002059401083810476388c2cb85a50c920c5460680cb05020a6c6448c81190d0a6e0b28021070208ec609832301da09bc62c805d15fa106a010c95d02ca0c5419186a102ca1c1c18a832300020d9c0ae829b004218f406580311cf61bc2350c1e10d4238a214dc1650e0e0c54191815d00420744017825e82bb2a4c0ae8069108900860b280ed19fa327c01040cb86ce0a6c0654761953e081c55047078736059661981648de30d9c0e88ebc8d4301a443241bd801e04a20b2c3671d7224340b28d33143505964ae82bf037a059210ac30116a506f60f08c5303f235a46d38d9703ee389c2a8805f042a033c4e540019d6600040de8381147512d625a85ef815602622e6c35d0cc514e62de8270837b3acc0de8a3a8a3f2bb4639442d86ba302a0b5c10f02d506f6000839b0c9e00041a18367037a071c2ed825c837b00041bf81bd0706389c51a4255824205d20dec00106860d9c32781bd038e09742eb822c837b00041bf8165143506be2ca85810a2d05964ae8e3d13a1000675f816506420c8c12a8001047603b40de81f5035e257420dc6f110c906f60008165062a0c8411d81bd1c9106be1b38afd035d09560008c3f037b16f432741af9a4a02120b2cc330001054e13e82e280033acc0a98001147607841918321062a389c0fb8d9700be3adc2168e2915f23a340678069107100060008ebe819709541a3400182a60004010c021062a0c8419180cb0a72106c0298af91d1a033c71e88e88197015402d81ae80430d9c18a8321064603b40de802102ca096c12f80cb0a3e14e64d888451d4e237228fc09d15f217346438e8c82cb03b46528afd02ca10b649189b1108a23740348135151900861918321062a06f407681d1010a008420dc15d107a24d475388ca837b03b415e8159010a005407581af804205960ae8e8d15f1000600084ef003d057671e86f11095007e0d3805b035100060a98321062a0d9c191841b0002007c1a381650ec205720b2c367024a02ec0c7415d81da0d9c07f8c99023a059207fc08515fa00c40c7401f86ce054c1538d13031d000664f80010836054c19083150ec20d9c1918249051603fc1a381af000e007c0ae8b4b15262cf410281bd107a1a2c0358ce1128e0f145ab41af9932040c0b2cb4b15262c3459e820502ca20f207fc249051603b4045808507a6001c00f803502ba0f145a58b3d16aa2d5c63a85230d8a1a340e240018836054c19083150ec20d9c0e882a7068e3264000810d0966069a000c15301da0c8419181d1010a00840008706813b2d2c57c826916b9008649186f110890006076815306420c8c0e88085054e0aa420d83150ec20d9c54186a10a720d1c64c825304aa03fc0668b4b15262c345af8ac516b606bc02380210a3e315c21683a316ba15ec0008e3d00d2212a000c8770bde027400046a183a206c41b386a1062a0d1c11e8c9902aa042c30d8e348837054c19083150ec20d9c1918a8301da06dc1a2828104fe0a6c12e825b083639b43be441b8836068a3bec76102ba13b40d4808f0fc91d863be87971c7a1d823f2c01d017e1f9427f8507109e175c643883d093a25423f2c7e50b2a321c717887695fb00bc0424af3895a12c421b4a358ab607840fc8d691b4e07dc6cb855100be28d44e849cb924626c41808ba70c22) (ReplayFast.packedGroup 6 0x3734096459189de30a426b86d707fe30642c84c31839230c264bc36f068d323e0e5825e9913045c58a4c838a66181a640c355037e0be263ac017002203aa635c5b316bd317e2fc8a6e98bb17cc4fa42f386ba0bca618c0bf04b517a62f4845d0511306e1788856982b0dbc2d480f1181d304e14282e4850f0a1c1a34c0d802a001c0624c0b802a0312355c5fb098e04543554be7869e0e525ebc37f1af12e661a78e9285bb09ec17882dc95ff0be461b8d4c95df307c17c491b839201e411a48e9836206cc11641bf822e06fa442c02f018921361c18c30908b0a0c1734125899e04923fcc375143519be3378396868b08b41a282328d5f14d401c81de8bef0d941cf45f18bf2254227ec5f10bee13f2342cd811cde1fe231dc5df1b8618622e6c1110b47023458644dd89ba386229cc309072514de1418df8868b00cc6d743138a56097a092c12518450be61aa84c9022e0612179c5cd186e3632020c0410a6d0b3609d84e3059a1a140cf42dd871e305c14a42a18a4e180a140c28113ae0c14504428185e60be44ee41bf988a0a5a092c70d0cfa3522078c26104ba00e4687400b802e0024062400181da0004078853906d6002c13e8385024a13643548347048237ec0df831505560a820dfc0ed000214e41b5812509b203c4005838504fa0d1c1208dfb0d5206fc699828105431df432a4281870a09f40f482e51bf2372c32a85dd05b906fe29c8125001636a469981be824b04940058d330ca906fe1898b5282cb00e401b82b2824b000457f8844801703c462a800a823b286c036c61114f5002e0368655087a14e40058c4300020474562400b80da1954005806d15de14e409286a909b20dac3578b52824b026c005806d15de0494726884c824b28ec036c06d000214e462181bf158901b6078853907020dac00080ed123601b426c86a905560a743228347048238ac6fd406d8002002c48d832101da0324204812500da2a4a005c1651436000429c832306d603c46ce800b1b520a040df8ac685030c044ae400b82ca0c8c00582a1024600bc0bf400b81da0004078853906d636a41c083231b3a18ec1408c290192135400583450c8a168c2c94345800203b4005853901e217fc2c942a181da14e46d4800106d6032426a888501da0004078853906d636a41c083231b3a18ec13f83450542030c0068cab01260324474843909d602240af81768c773a2431d40cb95ba032c5824b8b886e0f1422c463b9bb218ea5c4c00d0006031a552c4b908e61bf2005c0190016030a42dc1cd1d3514e60788c550a7231aa429c1210c76364229ccd330a71212e42584a5093a2922425c85b0936214a29cc653154a193c190832306be03c400080ed13422e244258a93171603fc02b80530a712e2e4258a9301da22740928e9097130c8c190890d12ba2194076813500d22c847588a9295fb0af46414aef95de39945044aef94760bec4324aa59236194a491cc5f0325246e078890986be325a474c8e904ed23be12080ad0805215e1ba838e846f08dc13b406d80da3aac0348ec280db20f442b843900d904e609c8135121123761208d9284df06d40d9826e838b33040e247b188ba056231ac35b0b0e1b7c65886348de32e8c5c4824d15b9164e2df85c10a2d15fe4d8827085af03246c941c584e237240f8801c82bb1bc413940f18002164c078827d062a23bc1b5815d09b21aa462182ab0c8a2d7c2bf834705ae19545b085d70c3e2d620aec8ef06d600042c980f1062a19540e28ac5023a1df42ce82a916b62cf4126815c838b164c078831501da000418b88ef063219541b580c9024a1df454981c512361ec446e8be109922544034885a91df164c07883150ca5221620c86448d4312c42038e4682bb00045c5888481e3057407880010caa1a846218845958a10f408e46a18b260574078865506d61a8426c86a90d5f0aac2ed86448d4300042c9815d01e21abc32a836b01da03243be82ab11de2c320aec59306460c840ae80671c52286c4ae81e313a105764ae86a102b91ec64918844823b2a9444280a1131d03c6078835f0ca503c6329811d0002164c191832101e20e0c57784ad003e07dc3d8806715f91ec62c9832306421ec2577cac5032a1ec448d809f11bb20cc03488768f6303b4549864f0886022a078c00101e226840518a67189a06fa08ec09b11ba047432984ad0f62164c076832107062bbc00f81f715fb05744ae411d823a194a092cafd005e0034061411d813623745cc8e0b024a04741c18c290b21246e41f80691235212e425806912692e663278aff800203b421e80c895df327c02a8afc91bb00040788e9514751abe2c986af064a2372078c0010b260c8c19089d11342219411c8a8306b603c2552c09f15dd23be4618865022629c23d8c5930646194a3d7c45d097116462778c150b2118961a683948b2718942c984d9180a219424e8a708dc31ebc3d8801c8c7720e469382b28c4b193c329862506fe164c1b4839e81e303c448646258c4a00044d08b53087a18ec50c830310c518ee4e882390dc218ec2f98a5c8c4b164c1b485dd073e164c09083690682356441c8b5316b2180431285df16c120e61598535056d1f9620384368d1f09f470a426b845a08d402b8c6281e3033c347826b12ba19a403480f08c7718ec533477d89aa167432247119cde)))) (q (q (ReplayFast.packedGroup 6 0x7fc06581d102ca097a0e8c1b103a20efa202c04509de010c27886530886167c1d38367042606a463983410686155c12e858103a639441e684731b8e30e2197c04309e2194c2cf804509de0d9c0d48343070e09740e3832f1b7e394212ac3e71241010e2ed8042846b0dac32241cd86820cec15a40cb824205fa021c0cb1d6a032c02185dd0baa110c02284f10ca6315411a81cd04661b1c27783a7080a10dc20383bf04aa31ca202cc53199e0f421dfc36b0962101c3228265056205ea065c0431396032a1beccc5086d032e2ee8443087a010c022837d18aa032428d87f301960c3c2c7437d89e2194c0228da918aa07fe41d88590052333c75740438baa01142778a8d06fa0114277843d01920e9c62a8043064a0c5c0d48c730686364c22185dd04aa08bc0ff8c53086e12dc23e885084ab06c40e6815510a1010e1be8c55008a10f422185dd09e2194c1b580c909de0e9c1df81b30ab610dc2588405080e19146e385ff05560aa412a83b300860cbc0fb8265001e147a1dfc58d05521d842c7437d89de01142788369035206f41c1865284ab3204123868e842706c41df420d89b21912022c5d50089059606281d11a8e05920cec49f033906861098b3c833b128c3e6404995262d641068b4a808b10f40248649008a110c0668a611a6610ac2ed85dd0852142c12a883710a21384279819d0da204cc5f6847f0906068422d861906e60df41bd8559187e26ca12ac367064630cc68082090536016c12a450b9a6603a406f8383185e2fa40d38d970f4e214441d850b02aa0744643450b8756144c285861908f9163e24f894a8a33186424343bf836a0972024c04509e2194c2cf8631049203342e28a9316ba315c5ad80490a820f741df857b0bba1b145ac86e70a32163a2c6cb5f0a7718a45ac4045887a110c022858d1b5218c406685c50bb6177429d427f88ba09fa2c6c0450b1a0c94278865306be1774119823500ba073c6ce8d3318c6142430085788fd31fa40508dbb093e26023f4c7e90146214a3fbca610fed214e24f887e8fd3127c454458d887a011422180cd0b8a176c2ee858d06be19241918c2f1a6629841a083811b2e214c3f4458d819a13c432986311b5214ee0648ac516b62a4c5ae8b5918ae15ec28c83e70a7601241df87d50d8a1b9c2c780a30b191fde33b867f0da61c3c46847e9805224543fb86f30fd11fde24f88708fd3125c3f447f38fe6125c3fb881f1cba1f5a2dbc14f02a501162db8443019a10f42ee88351bf6080462b8a9316b22d54012c045004937ee2ee85b70886355641d8b531aaa2a4a41acc250766316c29982b88f631364621808f1bf516de3d882010b8a176c2ee85b68f63110c7378315106a17742148ccb09d601743808ead08fa120c07487b08dc72c3454986e316a939be2788443019a194c1978835087a176c7368e651b8a146c47a88369cdb0dac0de48358886214224cc8bf093220d2735c37f0702314a732c4c3097e12f44584901891e125c4804dfd86b237f2728c48f092e29b2718c3691ca20adc15a81b11cd1341e4438dce8943061c6f2835909411b1e0d886c6833b1384330819c84ff09fc6834ccb96b22a4c5a5820d10750016002800301d522f61b38e309157130426184bd11791e9e24f84970f4d1b9624f88aa8d8f06cc11546ad8cee38122dbcb5b16b22d7428c853b0af616dc35686e5093e1592026cb5b16b22be45ae8b570a7615ec02683db0b6e1b1c6654887869e0d341a888869cbb0ddc71448598946216272bc05900660222340c681033d216624788589c4300cc73e42a385463882153c177054e05f2727c12302362bb241dc4a3093e20ea726c203167923f626084bf11f9390660383969033125c24f881891a3234427084f29c7f142427f86009c7b0f1c1e78850908306c40db8840906f128c24b88369613125c482463786a22c2431b48418a2a141473544a1930e12844204e3b9bce0d4460e48f589c20de436047df892e1f7a468ce3711a231fc47a48d191a2126c469491986721ac228dc49f0a351fce24b87f2922b245424d891894c3130425f84bd14c123d624f88f49c6f125c47c4e35896e10da719c5dd0af1216624b88589c5f393c1cb4e2d81b636fa715c00f000604ba714ce05183e18926f5c3871bd934c61bc890c8d0b02942c486848d471a8c14b4c8183e617041384c5f8bf23202302c4ef070637aa0a5c14b03e20ba2167c6051a62063a09cc347059e09b209bc139026d317662e8c5f13f531762fa8c5c9c4f0c6c1908288803331d400c8516827304e472b4281850224d449782f11279386605d82df823e063a084c2df021138565628a9301de2be200ac015001e03aa00cc013003203aa707c22d0456020c2b84b1b851e0a3458d4ad795ae2a1c1068ae282130424705c5e705110b361bd82cc9be3039c1384d3b86aa34ea689c6a90232344c6e04dd9837624f269dc4c91a75372e0668dc09a4f135c08f8d268a6f050429b4dc986a20bc46a68c07127d36be0a6805302f9369e0678d6901e536367168c429af7157c3774d7980be31826b4c09b1885359e0dd8b3c9ab30d2c14b4d27817a0642692c34b069a25aa689cdcd01b934161e780648c3b310c6e68dfb0c3a3722670caab07b62aa2427caed109e007266bc53504d52e2e2758b8a993f0bd414b46d78d52) (q (ReplayFast.packedGroup 6 0xf4c0b98b5716aa013c2368b0d0a460402105c1b3036239345a54203840203b40048011036206cc548808904062cec10583f91689080e1008009002206c40d98a910112080c10883f9169d315e3ab809f0e651c96390809f0e491f1e1c2823b04e60db41a38283050a1f1c05580bb0039313e0f48c6c9873028c05088889797189c3108bca8a8309cc2a0826c986f16a43274c2b98a21ba240dc00110351fae00087ea908726944ce8889146a210a600c00d0006031209dc13b05ee18441bd8c008fe31fc40cf4c2184fa0c6415b4c1d899a02841294b6d96da188c5b34c1986f2397c0224c1381b631ca603c4bf0c7d2fce1c08be88bff0d8c2698c930bfe064a0a8c45d02a212022ffc5ff0752380a5f7c4e100892f6e1a88d6d072916461c1859097430f140d747c7847609b461387c704b5038611d80ab01c2364a5cec10f0cee10b2585c34f161513e666884f8808f008c1028047190a079a5bdc2c505822e72161cb3505862cc25bcc07b00ea00721d4c08f006e0ea2576c1a9067606524ffce431b6527c626884e906e2064c6498dcd1842069c04783a891530d446a18c07115100ee01d841d077614ce299864487530ea45f949ef875238c245ec3a9117925be1d48e4e909f0ea473446958752213a132c3a904c9147e1d4851e8d1b0ea468941c5875207122c9c3a90b25199e1d48e9c8ccb0ea466045b987522bb206ec3a901b916561d48ce88afb0ea472c4541875215f229fc3a91ad514761d485948a2f0ea42dc4155875205521d1c3a91ae50c0e1d48c98841f0ea428b401d875200720e1c3a30a8101be29f8047041e008c0e181e70a3a0c0c037451d8a3a33e433241c3808e147410780230d261a54346866703860c340374575845615d24b6c96f13de259c2c2896c93df162c2c389ee92df27c44b7858913fd2d762928b438bae16b259fc5dd0aed0f0e1e1868a9657153430b4b2581f63b3a58ac03100aa05b40434b1189fe185a4f3cd531a9e279a577c10718320cec0c941ff869e130c0ff8186809b0c1c02646898752098412e808f0d112b561d480b118552b2e20e8c830c891f1e1d485310af91efe2ef8c1287530ea43df87c682570c240954629869e18a2374c381187d081e5ed820704061ba2552cacb168609345bc4a9b86c633aa103cb93040e2e8252fc31d186529460dd8ad493ab0ddc1ca468586b21a124e5c363073d26661bc8be6809b01345f78dce92b7130c1a7863e929313041a8863e928f17e46bf8392825704ac1c946ad8d5a1b4a4a1c4c30de524a62cf8e06922b0dc40cb43d987b22a6a166c27b05ee184416648dd86ae30746a648d1983e0612454c3511d5121fe54885be88a7114c2b8487189ca11fa42cc3831a45214e1b08d4490a30d0c1cf483b870232323fbc4ad032508fe270837b047d0eae27384b887530ea41d584f50fe713dc25c47e984fa0d9c6ba40cb819638123dfc4970f7d1f962f6810f01c51f3673f881685ab0b5466c47a789fe141c2d745658a3a159231cc35b0b0e130431c446588ca2c942378b7a88cb11b42358b2a88c31194588846116291196232846316e51b9e5ac862d16a51b8e1cf83650c9d1b16362895b0aba251a362c55f0ac62942361c35d183a205a350c5dd0ae51a3e4a489430bf624a2341c9d5140a0bdc4ec405780ae00cc10e80888d030d8c0c7463f86f21384098462985fa215a2ffc4e90706069a2a0c5410cad0f0e36183c28b7f2cfc5a682051529163e577838e8b032a9c1ea8aa88ab326642c58a5e8aaf38ac6cc41fb80ae07ea29bc683033d144e1b08cea83f30d2c29c41d983f207dc27f8d2083af075c0ec800309fe07f2285c6bb072d128618f85368933038446e42438b7e090a215c3531b0910961a98d7c87430d9c6ab410187420402129c34f04a510161bb837513650efe2518860874f0d640c340438896010a197c373068d0c5627088ce85cf0cec173427f892e219a12ac8a712fe3814515425399a2061a0e9c11b04fd059627084df1215032e61b8c7e809b0de46f74045819e39c2021c5d5009a094c065864902fe04840be804306ce0114278843d0bb6136c7288d0109d6319c3f2816481971754026804306ce011421e85db0426094c0bf817d0246048464e81d3056213c43298e51046a13ac2578af3074e0f3423d80ca84a7010c22185dd009a38246aa419d87160d1a026c5d5033a01142ed85dd0b8a01320cec5d50bba0114221819d064a0c64628827116b22a4c024809d04a9067622185dd00860114197831506420e6c628819d10763854643825305450cbe22185dd00860d9c27886530b3e0cbc18b81c7045e381c629432f90b238f41e68d1d199506be275847e808706bc021817f024210f40648443008a385440c42a9896638d211fc68109e507fe2708c4e83a32e240ca41af88860686251849f10a9010e2ea8043008a06bc21e84430bb617740d0835f0c920c8c53087f710b2067427584370d421fa4250849883432bcc2788653046a0aac15485ff0766068419286e283432a4c5ac81a10b1d06be221843d0bba06bc19183150642314466541af8842109427886530b1a18fc2ff83b305561b8c55281768087175402140cb9ca6145c11f81ae808701142778a8d08860114277843d074e010c1b384f10ca6167c1978405086e101c2ee8e0911aa) (ReplayFast.packedGroup 6 0x2d22355c2fd0f311a8638e8d3f0e3516b61b382628b570cec42044f984222b3c042c0851589122e13d86aa88f32a7c1c94411869e0b0a1cec34f09f10d2635986770e621e5c3dd42c389c2130c1c982c18d721b3c27942a186f20dd43a540d9836606d41c480d884171ce43088740840b130431b4115822a11e43974115822a10443c440eb89b22452035c06b0f061e4c183872a80df0814075806f07020dfc1c1833b0a1a14140d98011003614540db81b10c321d543c082a102b20c8c159820b177e08ac42086490ae50a860d9828d06420c8c3b3873103c604d4598428d851a0a841618b3285430b2c5bd8b92851b2e9c5bd8b348417004400d816d02b10816037837f0f3103ae03783830eaa01bc1c0837f070606cc00881b1002e1e443b787990f02082c15087670e420c9c10280eb0e3e033c5808b03160a0b0457a828d02da2bc2150c1b30362078c0dd8b86841701bc1bf87990e6204d400d801107060564590420580fa1c82037c1b5036e01bc1b2834680df01bc0da81b7073a0d1a037c76f073e082c03742038a1a14142b9406f84061ca4282851503620d241af83630f960a84399875b099e180c0378c230e5a0812150c5870a2a23a4150848b0a1a141400481b1002e16b42b882050102030a245c51511d20a842b7864d09161d0c24f873c89171e4400481b1002e1a841e980c3040a16ac04f848a8d43002400d81270e4a1cc2102cae5049a2e32101c729036a06dc1a3835f06c60e74363820504061b1c2868505036606c43508206840b0e741af81b30a2a06c43898207054206c40d982bf04090bb62fa82ec8e270e7436387650eae1c4c2c3858b0ec611443af472d81362f743864205971a2e6c1028ab081b30364136472998521cb40d881b3190e1444394472d86be141428a872d0eb61d9439bc6030bea2d7a39acb1d163e0a3c58b472d873a1444474872996ba2d6a392c11116191c860d981b11929080e004801701da030c62b82028e2f06d40db8361068d16b63c685f50f9116ae38e85f50e2d15d62d4836f042511e639481170e411046088873e87e7144428280c106da16ac109437d98ce0df21e9c07d0d8d0b861bc8754822b044c08a873682b72cbc596406b80d60bd4178872c80d71ca417d8784809f03b40048011002e01ac1f982e10bda013c4f78724809f1e442ba82e107e6013c03580ed0012006c0d8801705160f4c041848b0186031c0ad8411067604b42d64411836606dc17282e30e4630a423a84790bda062c20884610bea1ee20adc0ed036201ac1f982e1091615d4027815b07a51c8e1b88c2882b7020c004828b003604b400b8009018e0ffc06184d70366004400d8515036e16b419d82e302b613bc762448b95860a3c56343d381da00441f981b3036e15d400480871bd20b8439a814f09160e141e9448b836203b463a87230eb2033c3a6875309161d423acc7730ef2122c3bb47358aea03b40048011010e06c41f982e1036606dc6f480ed15d231d439185f90eee033c3a8472395f60a3c57b4575809e0fcc36342e187e6013c0358b5f05c20e1c1c285748b5b002400b80c319de031a2bac0ed067616b428280090022145400b86010c0e1c8c2ba808702421c960618ac48aeb143428281b3036215d41184723836606c4115801701da002400d80830252310c21c80c68b5b03b463a8505001214540db81b1002e0acc30186a901862b0c5638ab5156e0a342d642e196be14140da851505c116b63a480cf0ee10fce02785050a2a0c5c2d6860307e62d7a2d6c0ed0012005c035804f062e0c7c56280c300361b5a1f9c0ed0012005c035804f06362b1406180c70bda0fcc1b8877d087619521f9c04f062e0afe15f82ed0f1d0afe2fa83f2809f1d9c027820b84162d4a101c75b0eca141428a86030bea2b420ccc5f5168d013e07682bf009e1d9a037c75b0bea1d92035c1b10136080c3b780a30b5a01ac62b87870eb2310c1b183690eca1d743ad808506ee3022035c5ad01da01bc0cc8c750ede027c051806b01360024008872515f603bc0678a950eea1cd43918a91010d1c962d680ed00de066463a876f01360024008831f1c2a021c36e8723814610e43ba406f8eaa13bc5fd876f013e028c04d87b500de1d122d6c76f013e028c0358203013631543b385ad0e461d522d6c38503620c6c2d682108e471c8c62187448e471ed43d283790e8a1f2c26b819506d21e4446e87ba8b5b144428288e9073e0d945a143d385ca143428a861680d71dbc03581b104232d6c042c24d167901be004801b00dd01ae101821100d501be26b8c0280d7021454983d305de06cc0d885d904562d2c59e8b590e4601ac03743d3813e026c28885050b5e16b4621872500d610e439e408581da144428280090022021c04283d3087216ba1e9c2ef07a51e1e04d8c5719721d7a1e9c56f11d10846108809f0e89084604d8d91188608441e9878f07e717e43dc43d38136364417781b3036e028c00d851503620f4c3c384d715220654547833b01de0b8c57b814f08be0ffc1f947878f0e17ec3d64a91836606dc26b8cbb032a05b419d82e287a70a3c176c5f30f11084604d8d910a0a1454621860916bd080e10180ed057e013c5a94101828e185c176404f83662d2c0d88b3d0366321c1008009002208145498cfd0112021467a8cf31642))) (q (ReplayFast.packedGroup 6 0x6603783f300de0d84109840906cd002e3b385110a1a14140d985150362002c03781b506c20cac04d82130b060d9c1488383073608b42eb80b9193600643a2809d0f9a1dfa005c7450f4a013c005834f06920e52005c767001601ac07180d905c901ae0058767024e1cec3b387a306ba01ac04d8de50cfe1c3c6a1879c80d71e8c0d8806b064a09341e980851c221c62035c7a30a0a145439b878480171d9c005873b00d60bbc18f83250f261e1413d8c5f0f3901ae3cf81b3036208ac041849f0f35002e080804f0ece143428281b30362045411683d31c1e194c0d8806b0656002c38a80850422175c5674115822a1d0c24b873e822b092c19282ef022a1e2c13d8c5f0f6d045619282ef022a01ac195871f069e0b0c3a38dfd087e1d3a125c31f05de1ce43a584110f29040608080810ca5040602787670f4a1d142868515020218645b0865306561dbc1a781b3036208441298b3d16962d6c1ca824b0d621acc19c867705920e9c2618794842306c42ed821084a716742eb825305de23a20dbc61116c1049e195806f00d61c6406cc1b1036601f4212822e809f06dc02780d906ea1e6206cc06f0f49013e037804f0f4a0b8409380d90e3d06de1b9832b0a1a141428a81b70cc106d60da81b1198e01ba080c50d036614540db83871b7a0402094c5050012004428a80170c0227bc094468789c23062330c8bd0229113e1b4844e8c5313045ed46098396381a2dbc1eb1be116be26a86448b571fdc0d345998c7a14b2287c50f0b5d15f62148270841b0dc4106426f869609ba0e2c38503890fce19583f2809b0d2c026415189da05422bac72313e110061a1857c85bb16642004139870a04e2137c37505b9071613781c488f30c9442d4457897a2552229c4bd0982254a195c08106de0caa204c5d7073623a2129c0090022006c00b82530812130c370444f864a2102212c50d0a0a115c22940b98a2214140da81b104b602e410941bd89b2191428285150379020604082e508921952204c4cd04a506f60de86068103143428281b303620204100857306ce0e6c103408186ce0b941cd87670a1a141447486c7010215c21b3c71700dd0b9638f806b85ca01aa197c2f104f63562035c06b0f850cae2cf821285cb125c3dd42cb89c219845f740c386de24a2005c009002e030c2ba800a85230e0438b426380860002105c3550cc501ae323806b0e62129422087a880d7098c1c6806b0a1a14140d981b11b561aa410582911c1e15cc10387668523352c2868505036606c40b98329045e11042b8420b80d636ac3c8806b04160a44288850d0b8603b463a81b3013a1ddc2fc8b5e852301ac391838500d636ac3c887bb04c601ac6d5851506e2082c26886450b061aa4621809b15961c8c1b985f9069636ac31485150a1a186408781b303622dac5b98b85168e2d441c9817302de148c2a386b3153a2ca41658425008d098e32587a48417141428a8dab0c0d049e1bb878080d70d9c105864b05ca111c286850500121024035836b0e8a028419784410ae20edc23c879a80d7002400d812704c60cac03585ab158d098e0da81b1009e0dbc131863d0e8a02841978ac315a22adc1488784865f06d40db832f1731082e32582e5088e06d40d8820b1a96013c1b782630b521ed43aa87450f4a0a861bc8b988417143428a86190542082c1b3c43b0f69082e204850d0a0a00242208571076e113c10580a106cd0a8628685050012110421d8571076e1ed415084790b5702843a2447995920f8456642a18f361cf41508b98889f2b4c5ba8b7f01420f8439e43678c462b32172c0ed0012005c21d80c4857f2fbc0678686857705c424042b38c7a0732126c36705660d7c3b441158f22006c004812f0e8a0afc28285150c1232243dd40e3849a045407181298a0a002400d8515036204a47334157870e055a071c7cb049a1d1415f80e2822b1f2c1268745022a1f2c177824d0e8a1414004801b0a2a04a430086ab0576210a126c24d0b561d1423c831905420bbc1a785050a2a180417287b9099e0e4c35986770e0a061408786ab0ed6032c5ef87ad089e1a82172c5050a2a180412685ab0e8a11e418c82a105de0d3c26483930d6619dc0c2810f0d5616dc172876d17be113c38e45b78e8a09342d5847905de0c6471d82a186e636f4150447985de0afc1a785b70f7211e41b983791b7a1d422dbc34f0b6e1e3c17c8c5f0cee0ccc68a45b7869e11e457f837306f236f43a445ab8b5609342db87448c530c2417e87828b6f1b0c1a785b70f1e0c241c786b30cee18a22dbc5b70d870dcc1bc8dbd0ea916de26782bf0c6d16ae3e581b3049a210419d85b71b7a0a843a281b1099e0d3c1ca85ab0c6d0d9e1b382b2822b0bb4071c11501c51aae0db81b1199118a617c87b88b5b0c5c62745ab8bda1acc5ce82b8856706dc0d882b50fca0aca172c76d1bfa1eca126c745049a145428686170f961f042d681b3036e0bbc18482e50b561e422d6c4cf036a06c415d876f0c5219dc3828de5102e310404d85830b5a1e42314c34f0d66373c3aa8d4b09261cc215dc4cf069e27fc38f82bb0d66373c1c9875506ee34e43c042bb8e0a34fc3dd424d8a2a143430b8745069e06dc0d887cb0f821e6435584cf06ea184431482530d8611e435985ed0bea19dc3c8842d021e0aec1b3876f049a) (q (ReplayFast.packedGroup 6 0x1b4c33b820b13f1173e09885cf15361a2234ac28516551a261ae81310c96394430146878702272a333ce4701220d1c2f2cddf1a520834287c5030a1d173e098835d0c9617422bacbed17de27322b7c23b054a30ca0c1c3070222060a27ec3890ae904c6098844114da126c5274131826229ea148c20d0b9e0e8a098c655087a04c20ffc34f052104c61df8a370caa20ac2b781310dc21ab427e88c1133e07fc5ef8695121513f653288c10cc238a44cf41318ade0d7441585e518aa29944cf816509fa12fc1a681308bcb1794333898d11f61a1c4e04667897e1c6c48545e59b5226e44fc8661139a267c50b834b0a7208e413d89188adf0d74415856f10561a242f2835d0b3e0dbc41580c30476309c2de803918ee09cc46084fd070a199a2b7ca65097e15bc0b2890b09e623d406786db019a273435d823b0b7a09cc1c28a1705fa0e5a344c8d50d111a8605d80188d2b3984350456f8d52047c2b78c428bcb1a5437085e512b62e6447d45e5911617944344687869a1a1a38dc8f50c7e033c1a689628bcb033c47a425181461624128410b8bca042c22f46e1898612fc459468994ca19845cc88c08cd316942cb801a8ccf299450b82fd183912d613d82f718bd03661c4823b06da1c742d581a301b2055425a81a88b5704fc08c85aa86bb0d7453f463780aa057a2fdc03502fd0d762fd86690dc210ec37085fb0c9a18dc415835d0d1229f21aeca7d10561c6c2fd86670c6e1c941ae87208e4b0d84426472194ca35ec4ac4689899e2734532890b0b0a1a2231bc6e10876230437086671b56111c2208a6513f229f452783570aba1bba2fdc6e10cce20ac51b85fb087618dc27e87208c6f352c3508b9914c917ee51b86670dc218dc4608c5509fa36ac2fd46378dc220ac51b86370cc22e6421d8a648e43133c5cc87208c6f28dc3708667118236ac33085fb8bf618dc2638a6c8e47134c38e836d009e064c00683f68e4318dc2f98a5a8e3f0c241cb45fb93f217ec536471d86da3862361c3630d851b7e65886de8d872fec3618dc08e37267c5328da313991c6605e8c4c8e2f0c9c4e54715815612bc0c88155021919a63338381185e19a4635453f847617542ed8e4904ba13fc0ee426589de349c26b826518e614fc5764713969a34dc5b346e19056394400086c798ba31aa361c4ad1c891ab635680a30142220a356c98d013e22ca355c12102f11a0608f80bb0d011a861ba8a1689fb0de44854409881213f232bc4090cad1a561bc837711b5199e33388608d1b078c55c468981420112168c38106c208ec1688c328cd7161420646698be629b2333c5d1088212945274045819e03cc334866b17da1b246a080448ccb133c6a4466186ee273230ec0d911dd17be20385ee8c07285430d806d80da2d822ffc497117117461df8a7a8b73365c0fb805f19b516765c883468b2717ec2638d768b231aa40048c42874b02e41d2456f81560fda2a2c37f0636272a129c38309de094c12681a88a7f02b40aa43c18d5a0f0216fc1b505bd14be00d845b1ca514461bb8b98881314442044425870613b42128858835713b403781aa865f305c197451f8a9a147628b857288671054208441d86e210cc6db841d01d502f605680bd0031145e2938525041914561e781ae8a23125c3de450d811e05dc745802f0031141609081d31b2206d40a6807102ed10ce01f84331ae2083220ec41d0419113e27688590706310c35484258012069a0d1c38901b2068a208c37109b200ec075803f1bba0eec297820c80230e0c0088cdc88131f143de844109361eaa1fbc11903210fce61183091c810f4e2f986368753161440b43a786be32421d2c23b067a0a0c12e8c27007200621d1c37109b218721c3cb6316ce0f5c5b2436789a219121a4c05107aa151465e8c8a867300d41fb8c7c8657176461e42ed8c620a2c2fa85b316d50b96270890685c313cc27082c9892e241a148ce63030d099627783ff09ae037457784b884a70d8c2c8424d86e21ec2125c81b13c908b61a08c2c842703ec017805318ee013c592400980120ea2108c00916f1083e00487c6840700242ff41bd80121a220dac00915a906ce004896e83630024427419180121a520aac00904c904a6004851e824f002434641158012164a080c0090ccd038e004866481bb00242dc40d98012037205cc0090a390206004851680df00240aa406b80120e8a027c0090a7d007600483a4803700241074019803a00260048201003217741014019801206cc0d88c86802f063c0c8833b002312b40d3400b89e2194a004c04f00321d9c00581b3001200440d8872306e2310c040838900d6005c0de8647045a08ac2b785d1010e03e405c40178ece002c0408c43065606cc00481b1002e1674063801b01f608ba00dc5d7010100663b3800b0032006c040865080371d9c005804f00d606cc00d81b10dae01bc115822f0bae39b2037c01b00d61b5c62181b3001200440d8806f045a15bc04380f9036606c411686470ba209c405cc0b901b2128c3bd40d98366027205cc1b3013a1c9a037cc430e460cac00c81b31cda0c5c2ce85cf071632dc138406b86e213641958505036614540d880171b52181c106877d0bae391c03e822e809f1d9c0058019009e113c3e58129062e1e94398879911521eea027c5150f96141430182ed16bd) (ReplayFast.packedGroup 6 0x192422c8c6909aa02fc3d780dd0465031609580150066016c1b084f10c9e098c2ed85dd05520824062805d00910aa61c18e011b8a0cb41cf408b8a0630ea019c01502560d8427582bd011638046758eaf05b619242ed85dd0baa10f416c843715e60aa4203840f018a321c01981dd09ba140c27f8518881f0c8c60288851a010b6e0958361002a0af40458ceb09d613c422c83ff05b610dc2a9864f18d2375c02a848285b711641f78c690c9d0b661f78e5704bd0af600a812b06c213c442c8e150466192413185dd018a01242ad8eaf06fe0e7c16c8cd30905031618a8453018908ce04d84eb02560d84278857708b20ffc05f80af082e10543d78019079e0f5c11980491d5e017c1bf848305b60e7a119c921057e231a062c4f30da61c140628da5124a0b2c46640c5923e0b2c462405b9d8e3804045401580b6110c02d84eb02560d843b6839f07060d0c1a084f10c9e0e8406280151a02190c31e84230972116c33485690af1005600a8005011e32941df86d708723002062c12b0eda0d841cf84f10c9e016c1bf877500b604ac3b68361073e0d0c1a083a106fe0e0c06280830e35031621c8e15018a14240a18bd5006e04ba062c2bd02b2021e65386a880b704ac1b0876d073e0e0c02d8087018a176c2ee8769041103160958361073e0e0c1bf84f10c9e1d1c029877b0411021e09583610eda0e7c1a18087018a071c2ed8be4818b021c3b6812b0c9216cc719408780b613ac09583610eda0e7c1bf8343068213c432783a1081e031404380730e7a0ffc26a87af0805021e275808700b2120c22c85530f4103160e48ebc80b704ac1b0876d073e0e0c3bc80c5000a005402d85db0edd0316095876d0ef20d841cf82330ee613741a18d93029a050c20185ef0c9213c427580c509b611d42ea837c84670e7c1bf838315fa38542ee85d5087a08cc0ac8e6b00be2bcc491477982560d843b6839f070613c43278779000a005402d876f0ef716a422c477982561db41b0839f06860d04278864f07420dfc1c1840f00aa2bf403c814308061162207c4eb1c2a116420b8419081e303a3b8c61505d11d1e3b8874709051dde22d86188e8f3784119854d0e8d1dd61e284831742154c154477198a61dc23b9c5dd12351dc63a3854f04651d1e119874704551dbe18181bc82b30af46008158818b136c65f80c48edb04ac193871a8e8b311c3a2825c89030c0c1a387571c1612020accc0b02b11dae14d80051ac91da602e805304651d9e11d83611ac6311a143c287003505a60b48a8b02ce2a523b2c4ff19cd1d8e21a8c2a8e0f08ec383808900663af23afc8d9047e26b23aec8cf0596249a3adcc531942120a3acc015000a04b2298c2610a62096a368c4eb0da20d1a3abc5e9068d1b462f4847d09020f3c63042e585ca13cc3688bed17de241a3a4c27b0222327a095c12b0e491cfe3d780e2825704ac25841578632055a095c12b0e7e125c3a4475586ea23aa39fcc550e7e1d4e24b849f087229323a8c54f09051cfe09584970e7d1d3e24f8a468e9b125c45f474b898612f44514749917e256c483440f84ba098429a840f0bc11d1e29585708e8b00e463b43d988b619a21ebc7450e8e0f5c1ec474796ee0f9454c474596de2dc41ef8a968e8702fc1ff85a9181e135462483b10bc11d0601a803f02ed07560ea825c8e7f298c45f8a330a22272239ec4f108b1100e20180af00311cee1b680190d42047c0cb473981821162360c4e10d8114260a681430a11165e2cb850104190f2e1e583fa8e6f32bc4ef85f313b514263508c4285130a2428481fc8e67125c40f4731895e3432397c497102112c624b88288807100c00c40138c2a184c00940bb815602ea217c0dd08ba10bc0d744038606100a05dc0bb00dd026625880988e5b19a410645eb88b617aa395c42f090d1ca605d81c904bd1c9e24b8a628db70aa40d746bb81561372356c34b183507e636d86bb03f113760a684dc8d4302ac35042c58b3e309a095c71b01821c74162812b180a04840e98d91095e12b40558019029a11fc02c8176858b12f4356412b858a1c941bc84e1092e27dc1a5812b09e51c9624b8a328e430a0c64b42c5858a1c6e251849710b90086010820c8e2704a41a08d9e8de7125c47646e1897a12fc47c42c581820b1447888ff120e12fc17086d30db61a9438286bb1bce24443548da9021e239c184834b128d1ab625f8a628d1305346ad46759b16038c41d460394be363c61983810e3a08ec3548c43192e04640b78d87015600642bac3cf090513760a180188917050c08c8178877f00641088dac85eb0bd424542c58e3a061e6de83411b7e052406f819107ee367a0b2c13106ba192c53d81870262173c41588c1058a31540b28db9133d0b16261899f1b6619d42ba890b07061bcc26e8db8830f0d74098864b058a061c1df885f14be180a1dfc13106ba192c0c3864914f20b1411d8c331056180c000831b12ae30542af806916b22a4c1fc8458830f04c4162835d077e363c1b285cf105631540c342c582620d7432585cf14f619241b283bf19d6186c46084c316c229f44e68a17058a0c9c4ac81e30abe34245a542c5942e1a243928b5312160b1411f468992b20c040f1855f0e25061e0b288c109861a242d48c27013613cc26186d30cee061c1aa89f88d13130c0b284f314ca))))) (q (q (q (ReplayFast.packedGroup 6 0x10922f0c5dd0ec1162e43d88971b46224226bc0a1013e259a251c19100162782212c19109450b561c189ca832b340c43f41918e36002c3928383185d051626b8cdd084a065206dc0db09de37b4609833b027e05140da82d50132064215ac61b16c226cc30889cc8017002c1c684f108961952102c48f0bfd002e10289ab001608143fe400b840a002c14d82b50aff36a438d42b58e360ad44474405892e2722102c2050afe201a102c2050afe162c1c6871b1b9a061c202458b85361782102c57f0b1620141bb88010409162e14d857f0bce17a41328377140618a44f9858b12e117a62bf84a3894621222f3c57f0bc322642618be112e115fe2f3800b0e361784002857e8bc317841bb8da9087a1fd44118e290fb5179e14d800b0e36179c6d48e650e9a2f8428889928bcf10f42f0c38d19d9169624f8497149900be0178caa8aff0e34202c48f02610ade26184bd117d002e1c6800a856b130c4b28bdf1286372c202425986f214fa0a0c1411089043619e810c8007001c001815e81a7034c00c40b38166389207ec61f16c102a60b085a480d7074c054807100d502a605481d309ba3abc2bf806a81af0dbc31e8e75056a0adc12c811b01a6006403880d701f917462228a53093629c22e3c49b144517063d38ce28b5b01f45ff45a786b2365214cc5f9022e0be46228298848f091c12b83988b4b124c2e8406d8c3601b450d45558612155211bc2370b8d0a761a6829c807b0dc426c8d830079168603f817c83ff13340ff453f869e14fa0dfc3551a7617e40df401d8d7e00745e14591864a2f522bfc0d71a0915ce08d8123003115a60998ea481a708f406942fd85fa37f223cc4790031156e1a18341064a0e822aac30f125d1506237862e853b36043f381de83db13b40f64105986608ec1c08c97188637343548105053a19d4350433f867e0904723453f85f20c14668445788ae219228ccd690cdd115e220845710a9136e23f848308b630d42bf448786de1694293864488af126c42e445396b20f845aa443586de1694304443184760e14390442388c62c3211bc5b5046d105e404809f12e510562de81c4881f0d3431f4153862e054a1d2c2410749100e4bd81f313650cde1a6834b12e10a4e19b8292810f373404341b7836e282a1fbc34d069e2202196c589069a38a419a832c87931ebc36b43a7869a301a118c1e904610e961c28c9083eb1f4c051887c81ab07d413840d181a2035400c437d8b162a12196ce05014a1c42195c49713390c4e4888c7f11ad0b962c2858912f10b7e43688d70d0a243a16ecc390fb602943fa42db869a0d444c842d9899619aa16ac00705bd084e1098cb685a3047c1fb42ad86aa1d2214fc2ad053d0b1619186aa84a7181412942bd86fe0e9a154c52506550a9e1bc875485470dbc162429b800a3942144c23b1a5d0a1e1c285ac850b30cc11d838106c20af2141c4eb06f9098e1bc87f084672c2c531420f86ee0de4470420986ee162c31441f386ee18920f6c06f034d077e1a6893e8353268c2c289a4813306a41a1809915d900f60ef803d007203aa0d7c4eb0bc105761c0823b0a2a06bc3b1815c81eb08ec07a41eb8a9e11f2002c0050961050e1b08bd68257145c2b8405b8eee120a019c05b0ae5005626e8ba0800b00cc21e84f10256001400a80330286363c1c0836103d61ba416e823b03da305432741ed8476169c61881ed050e038a0f5c4f10256001400a80330286363c11d83610c9e135460a8c3103ab13ac218873e81eb07c407a83468287316441d8d8f047613ac2de83ff0c9e1d0c26a8c150f5e07ac2014033800a00cc0958a5f002900ce0958005002a13c40ea83611b3a30cc6c7823b07021d5c27580330b7a1ba4628870108f900ce07383611b3a13ac6198d8f04760e043ab864f192e180c0198643097210c437487010512050c39541d586c236746198d8f04760e043ab8c59107605742aa8d1b000614fc5d0845882b320ec0f8820e821307cc3b8403384760d843a24015825600141c0823b06c213c46198c550066042462380bf068e005414180e3027100561c0810904760d841a38e23002904262d08c36806700140958c33070208ec1b084f10466110c3278033192e31bc09c82d50506038c37485c1022a19a40ea403389e204ac002823304120f1462a8c33070208ec1b0864f192e00cc22d845d0bd2389c71182a30b4a096c2a0811502b21ba43808482806713ac08480e718c2121c2f38c3500661ba2104c4430412193a119c12b000a08cc619823b06c20b4c168813905aa120c21a86e8846700140958c3307020d84278873d0b7a1ba4119870704c60cb2119c21b0bb6381a104c361070208ec1a38c5518661aa414e8014821313ac62c883b0b8235e4661848681eb0a140f983a4806731844d88486802b13ac36887570bce042430c83cd08fd001638d8033002a13c4221843905b2193c066812b1c0208cc1b08ceb000a30bc6d4834305363994104825b05c204cc15386d500ce19b407a40059d5e00141e282a91742120c257845b0c761864322805b1ac2321a16cc0330872110c38d812b1c020d842788ceb0eea04cc32785090413399424b8208857b0a8c12d42a98b223aec3b5423388ae1d72104c2e50ebd0316292831280b70f242a68482806704ac00a803300b613c42758423018a) (ReplayFast.packedGroup 6 0x34e666812e80230b74411400b81a6002c62a80d5002220a453b899d14c6368c4e4401781b60e2435484d9024e0dc408c8e4704820d1c68f82910bc9001e003811f0a1a005a008c01101a603541268dbf18860dc426c8e4701261aa408c8dcd09e213bc129812900d6176c32a40db9a4e036c09f861d02a9036e1c481a3034e04642d584b30219002e069801101aa002c06d8e011b7e37cc515881512fe26ec1268da3147d036e06980110912173a005c0d501a6004400283370912173c6df8dbd1be63714066824d06e6002c06d83950d661adc382866d01e635344d280a314d5036e41887fd1b92203206ac2650021034e06d8011892e1d342618e511c0231540088a33133a2f844e44011892e20a46f5801118aa034c302800b087e28cc4ce8a1314c60dd41788dfc81a73154005801105f20d5433b86b301a61224005811b0cc203541c9814705de0c1424a81088237371400586ad080504262d6817d00fe251206ac6ad135e07cc4ba40118c0a31547168deb00222302069c605091a38b451b40118022304c0998889113e229c44782f103be1af4358407786022a8a008cc55001500161458011000900a60d4899280231c6c00881210b4a394428285910051010e13e8df880230cac02180d300ee3154021842d0022315406a890102120a9c5ef87df08a2046a084c71b06d60c640af8c210bfa09f441c8385029e04242ca411b854e23ac17e88fe81ab19244784077808601dc069cc5510d901de03b8c550086243c483832d11fe125406a40778086315438d8d8f11e1010e3a6895b0329004619580d30e9a01dc1ac871b0196125c1308011008616941bc84e100fe0b0c17782d50c561baa021c43f144d004625880ed002213c4327871b01da074c2d2811b0085034e62a82c880531c6c0698175005236a440c848f024620aa0bac71b01a636a438d8029032e07f40e981db02ea13846dc4175823605d20fec4e1091e125c1028db91329076e0e9811b0dc9065e014806718aa128c13f809f09f636ea069c0d3032b1c6c6c7872482eb125c0ba412383a6046e108849908720322069c11b0e36034c09083690052123c1ae81d3024612ec26084bd14c2065c05e849f00ea292a091c949081e162a08dc38d18aa034c38d8cf103b5034e44380d312b6301c372843907a5034e62a84df071a0654187811a80531c6c014832304121cbc0fe871b00520c8c18c81230412034c1bd851b1b5210e43a580c91c2a0334360420983fa256c38d81231b521d320fec71b024636a4014832305de3154216811a82471c6c014831906460bbc62a8123024230146788177097604cc0ed81fd047e034a0fec4e104c60d441a6858a83b738dc58486f30946385c3ef412382461c6c014832305de1c9445584e10582341a091c71b00520c8c1778c5509be046e13f86f3094627fc3ef40d3892e281a014cc550e3613c40be817f0236048c104821506d6057c014814d01a607f427f855103b6182a104c71b02fe048462a820884c3363c38d42159212194a104c315092e1fb448e8db910e9065624b88c882bf09f432c83a50ae500a60af802900be0652014c60b0052017c0af81fd000e342a0c8c0a1082d035e24b8a1281ab10e447b40d3832a00a205ac4eb07fe1cfa058c27104da152c200407d8b760352038c35909860612035c4d90dfa083202dc05b08fd00167288191056e1c6c03580051a2e01c438d832301621924195874d019601de24b8a76800b10140058005097e1092002c71b064619240028d17016a01c60e9804300ee01c403e80d2816b1c6c0588208800b001432480b30da61c1418940b3897e0b82035c405016a064415b84f10c9e1c6c191835f042a00146758c2f06820d0c2ad80d7016601ac13042158e3636a410a82cb888a169210ac4bf059620bc3fa86850fb502d60c882b7080a002c27880b50c9e1c6c191835f05be33ac617855b119e085447540b583220adc38d8323080a002c6d480b51b2202c404d891107ee1f7416d87e087ef368c46b42b7856e110c2d242b7856e10fc222874e87a7125c4584175893e260a058c1d30242364405380b1036a13740388174856f0f4c38d840507ee0adc212c2cb09610fde2788da90c9d0f4e00583d307ee10fc47f4009801205f21fbc8ff000a33c43f188d710da130c6dd86770da60b821e9c00b106d0b6e11c86df0c7106460c88e508413244446b80cb10d9034e03580d2832306442028ced041212fc165844b096108260c88725080a15a467682090896138400283f71832208a104c71b016a1c6c270857f05b630642828732816b02d414d419180161014676856903221784212844b11fa0ddc00283d30412128a1e9c3d311f1178648884258afe112c37084248b17125c4cd4569887a33b226fc4c1098621aa251c49711a510960028424885b130c25e8866884b1f8c4368be111ad0b56381870d17da19f40cf856908590ad671f8d108323002c4784011891e0d72005c01100161c6c4dd8e0113720ad2008c0110c0a128a008c29b002206444034011894606442128e010022137c0b282d51131137e27882530c9d00462518649002210942518e0103220d7421e858b05ab137c6dc89708023128c32484a3084a06442f386c306c60b5419382cf0bd216e42f0817102e600422f4c9131262368c49545e784ca)) (q (ReplayFast.packedGroup 6 0x9d402e805316aa01245ab8b59004a2a4a00bc653002e00042e7823b06da038432a80210b3e030c2de80f10e5214d42db86070bc6051200bc653000a076c0c38c430136003432a8443002e26f424d89c6802f001432a8443002e240c24d88f2802f00144fe80cf061219ba000c005002e36ac00081a0802f07d4053806b002e192c69e810f0406036c08683570bea1234509890704f60bdc351813a81b70d8c6ce864d0c96297c18e85b3021a17d42468a7512aa03cc4ce40a7802e111c05340bd86da2f8c05580f4814f039c05380170ca201ac27e8129059a138c184834b143a098c6e78a130d6a17e4220865b141a15742a040a7814e18c432840a7814e005c6a58128814f07cc0538c430219029e07380db002e12344ce8a77007a02f405340db80d60e1400b84d306da08ec027819303e2036c087814b024609e41a3414b89c60c241a58bf1072e03344aa86b704ee157c32e8e1e82470de4184834b0bf20a5c3528d1481cf123451940bd80d611a4250831f01ce02f4039865902961a5409140e780d612841b8838509a611a419f8e4718de024c22f83aa81b7039c1444017802e077a06cc64f036a1aa200bc01708d201b6002806c802f2a6c002806b01b2036c0ed8017061234c446e8199800a29c206cc0170bea00140c381db002e03640cb83091c95065e00289a081b3001403581db002e0d5c06c8d3106120b1c6b740d7861206ec0cb4017800a01ac06b80d9002e2a0a06bc00500d6061c0cc8a3b121a19544d083091a62138c1668df714361ac435b8bed0d32386c06685bd1b62257406b844314a50666002806b06da08ec541890d0caa00842cf80c305460b3407881cb0156020450d406b833201ac6d581f5891a27da0efc00513f906de0028000834b00144124195800a28b2084c00513e904062ac85870b0a262a035c06b020204241018631088e1942084c005020211a44dc806c80d701ac4e981010212080c6a5806b0d52043c4dd834b139226cc2fc8174821300144e8806b8332111c0d28199036e01ac080872304ca2a144d28a6b06121624051829c80d70404132806a815b310c3548119017a373427480ad0212014c02e80c1007a11341018d4b065208bc0958419032901ae08086a90232191c621837109a613a42348723049a391c6598093097201ac287845e836f06640808d4b08d2186c10181b6836b310c1b884d90ccd04060ef81b50202083c18488dd120d077e27181b5041e04041ab8309034a306471d89c8836b077c22381b483bf076c0028469153601b208ec0050239076e0028a3a836b06d424689c8836b06d40ed81f30202077c695809b091a267411c85f50c69077e0ef81f3891a29d20efc0c106ae123453186ef0aba110452641db820218c4145873718d506d608086310c9d0686002848d1049040608081a1035f00144e841a1834204062238100830f00144164101835e274c0d78101091a2412080c1b5030e0d2c0d781011c3a2fb43588538836b20c40d7c187035e06d44e48441087610744df89c5075a2d520dac38d0ca906be0c381290696138c60c81a5891a20a20d0c005030e2434002834b09c63064416419d9a5206720ccc005091a29c20c3c48d146629dc002864b14e104e619f813882bf13ac1e4415987fe328a040c23b070a31bc04080f5870a03d461f411f81c21364218811f0e7610d407381591281047e07084d904760db41c2843118de325c39d811503e2039c116400585960a6c002871a82030de40af40d589d6136a04cc55105d1003606a811905a2026400686a081ab1c74080834106da063c38a8192813313bc08f811905a2037404c40079b7e061c0a4800680c30354030419186960c141c741558696215a0a2c4dd1b420062093c33d05cd04260aa81a4802b117400a40d78376049a06ac0ed032103460d0884a816f0d8c0a240b3880a26a202fc21117ea0062005cbcb1705001619580050166125c005805f13ee16cc05b8327153629dc06b82f705d902de1b18005059e29dc05b8198814f02dc59e405f8166125c005805f000a00f462180d50212026c15f8363139236746b389548017002c24b890700be1384053405f80be12c205bc9f703762552053cdb9117d01c6275805a80cb101c5c5406183ea226a02fc05f08aa1692004c00902fd017e05985a500e2001402f84f10c9d017e03f8363016e1aa46e68c430822046405381b500be0c74193816f073617941a3824701a20f1c1fd80650aa2147202fc6a90232310c0da8411007a01fc0be805f00c20fec115851d0b8206566e1820c80e302cc0d780d50e9a01c419384e1078210fc0ca40718e9a035472885a500fe1684038814f06f6035a038c4e102fe05f408781330a6e01c20d7c00b000a125c24f889311c6278c27083c1087227aa0caca63129e0a6445b410d891a29da079c30b0376157c5c78d2d178d02ce39281950166138425f80f3021906560ca8753035d04360ca810c835f125c4c5419581660e9c0ca40b3800a002c0ca88e70e3e1ae436780b28353053c5ff41a38526093a0cbc295066618920cac7530e4d05d61978c1a82bf0ddc46f41478b120e4209fc58714d504a62468906824f0c2c73b4123863e08c2090c3ff035d03ce07984f28237290c0658a54821b00144b84109800a125c4fb40f386f207e206ac00b0591) (q (ReplayFast.packedGroup 6 0x6c404a82a4815318142e780010582080c05442cb81520b02164c48d03290b1e0ed82770612077a13bc1b7030d073e0e7852e80570f8401586cd04ed0b0e04586fe800b00142e842c1800a115a125c00504950afe00287ea826f001409b4281800a0a0215bc00518b90a760028d30853700143fc4299800a38e214bc005107d0a56002880a852700143fd4291800a273a13fc005102509e6002882084ef00142534275800a2272136c00513ad09960028a0e84c700145044261800a286212bc0051435094e0028a48849b001452e4247800a240a11fc00514dd08e600288e48463001451c422d800a28a210ac00514450826002896a840f00144f64205800a200a0fec005108d07e600289dc83eb00144fd41f3800a21920f8c00510650776002886283ab00144bb41cb800a263a0e2c00512f906d600289968343001441e419d800a24ba0c9c00511950636002893482eb001449e415d800a22920a6c0051159052e00288b4828f001444a4145800a22ea09dc0050fb104e600289508257001443b4129800a2532091c0051385047e002888c821b001448640fd800a2a0207bc00514cd03d60028a8281e700144de40e7800a2612071c741076903862cd8c8e81b7194469e864e811f023c07c888481ab30046eb40c789a6301403540c18b8a194205ec0bd10de028c43940bd813e028448b406181da0182056c005118501f600284490ba101ae0078447004a194201dcba50c4e2f02019c03300750096007843b004900ee5e68bc70c4e2f4a019c5ed0c422f343158bc8804b1aa40198173004a15e400680010b9e003c27286470d5200cc0b9824d188637341b8802509a6110431e806718f212e422d8acb01362efc23b84370b6a00ec05c806b14ae2804184838680d701ac4f4806306122da2035c5c90dea197c07b40639b12262201dc00d001e191c3548c430882026c01d40338002173c00784e509a600346218dcd18f212e422d864706e2018c01985170c0e0d9c20c87a7088204aa031c0010b9e003c323800d1b7e052412680ad02f900ce031800f1886134c1b8800d0002173c03583670832391c04884e50c8e1e9c2c1803305de373463c84b908b61aa408780c10c3201f450e8a0114ea17e405e407d80fa142c37b407d8b9603f403e40c185a6029a031c063001e310c2698371001a00042e7806b06ce106427286471b9a31e425c845b159628f44f08a33145628942fc83ad0aba2f3a01dc10f0076203c24d881080fb01f45be406b801e00cc62184d30002173c272800d1b9a31e425c845b1b8614040358619014d02f619b8175140102e6519849b144901ae354816f0002173c6e681190c8e0dc405c843b1b9a310c35481c500d6029a05cc4d30b8610ec0ea813880c71104007403b8fea208c4178807028e20a2019c00f06e2310c26980010b9e13940068dcd18f212e422d8acb02fa018c0a7847508e60f5c3418b6c804b00042e786a902da145c01285d700660832012c517004a00ea007c653001e02e410685d70ca902e600780b91b86177409540b98002173c00785170caa175c2b38399041a006c22d85df1969024e00286c680d706345c48ca5018e1b6c0498476801f194c007841d08a60122007c0010b9e1aa4621806b001d029e5ac807d8c462d82007c0010b9e018c041800f16a5018e6218dcd0d5204641df809309b205f4632806280d705cc1e2806388660fea027c0050b8e28b2024c00514a500ee0958c3d0ea100ce303845b0bbe3352012c08300650086002897d1bb2277200bc0051a49003e002855513ba0c2c49e400d801a1a0400085cf06da003c11d83811b3a2a6c3ab8767015613740ae400f801a1a0406080010b9e003c027864b029a356c32685b308820ed42bb83cf1aa2005c75785530db6014c1eb8b5f00921a3a00bca9b0019004e00989530bea24b2009c5f30bf224c2007c0050d8e00140128021001e003434080010b9e0db432485090d52310c2cb851f023202ac00c803b0c763abc0458d87041a004c0ee8257068e0e6c00b403b863a18540be8daf0b86016436d40258042003c0068681018200042e78a9b01160eec01284430c9d009632486a91886147c08c80ab0d4208441e54021801e003400085cf0a8a0c9c344863b09161a846218d010c9e175c2bc4017840e17c4497400f801a1a0400085cf06da005c2d9800f0232008401286a10606312c398816f1ac63402012c0011aa2173a010c0010b9e003c08c8717064e0d0432785eb0d121a846258d01095e12b405c83cd08f90076002895c802f00042e7800d18861aa408c86a11d0e192439c4013800a1b142bb8b7c801f1c741b68193031e1aec398400d802e013c38e800f001a038c00680170002173c272804f029a004c32885d500fa02f4138806300b5004e006823b002e00042e784d3009e05341b681930c8e11046a883cf01aa185430981f105a60a24095872d1a320084095836d04760b4c2cb801d004a004c1878309126500962ae856312bd0086103894a803b0db411d82d3003a0084009811f06162782010c55d0df500761038938802700741ea8bc4801b005c22386510002173c00b804f029a0db4269819317c6165c0068d510a2a116c009819d0c76095c1b340138002173c027814d09a60db4060864717c600ec28a84b7079e354400985171952) (ReplayFast.packedGroup 6 0x7e200ac0fd087a03d406f80ed01fa047c1928327004a00542de85b702ae0a8c606809c802b037c07a811f064e03b4192802502ae047c19380df01ea03b4192802501fa167c01180e104be072411182251c2a110c21483b707ae0052011c0df01da03f407a836f049203dc08f832707160c94012806d09d630046068ca502ce2a4c221805b16b2008c6128b5507ca0122011cb591526080459e822f0046314c5ab4167864a05c403c8480813b167c1b785bd018608ec10d81bd04e1016e19380ed064a009410f85d304c6027402d411f81ea037c07e8649023d02a607680a8823f03b41638b5280b706dc076805b023d03de06f80ed01ea059c00381310002060c0568167053603b41638c1d01ed060e07a81db02cf0d944264097812e0d1a0abc0c9158a02a661c80a90395052e0078130829306dc10581f88277140c58840bb8bea02ea06bc55f061618ba05dc5f914e5028e2688004804304ec076806b004207e405d81468043028c076806b0276008405d8148814703b4035813b004202ec095835301461a7434d86a70d66035a051c0ed00d604ec01080bb025606ec1a980a3049e0cd40c886b30d4a10ac0a4c5f9028902ee26689fe80430924076806b0276028c010815d099a02ec08b819481770d4c05d8188827703b416340a9815209e4052813a8153028c04f814a802309240548010804714f41ef856500461b62092c54303c902be05782c0824329142c4898681e730e43ea40e5801e110400380d1858202fe25280ae81670ecc6ed8532815f1274526406f83b60ddc0d7400f801e007c32a8443000e0342007cdc5001e02bc0a2400f800e0b0403780b3001e199433c86a70bea0ab2059c0070582003c037812504e902be003806f001e2bfc0f882f504e901be06e8147000e07f40078a350211003e05680f301ba003c1038dc504ca12d4126400f8292003c06e800700de07742e681f480df0e0c06e84d5181e16a4090853504be02fc057806f085e06aa007c0071b8a31540a480f301ba003c04d80e50166081a072c007017e02bc0f6806f011a1c4a059c2c1045a0a640b3400f800e371462a80dd001e07f4059826d03f20ddc17d80e4801f001c6e28c5501e6037400782c1045a0a1414c839d0499003e1aa8c550292001c0ab81dd047e08c41488111001d055e06e83ff06de135460785a9087231240c183b10241052606f80070292027c14b849d0369052606f80ed0292384a0a6c49d03310526003843901a103ce0a480f3019a037c0568bd9041503ce07984ed151a19520a4c0dd03bd03ce06e81df1b8a03cc0ed80df000e0b0405683550cc619e435380dd0c92098415b82ac81e7001c16080df18aa371414c80ad060e3072072c39d0211037e002818681bb001413b405b858e074a00ac0f3042a094c125814d0696045c007c4c90361001e007814901ca03740c7807902fa0bbc0ab8dbf021e037c6a58dbd06e6001c21d80151c5a13b4214848300b615341eb88af103a080c60e84c91481063e6df814909da06920abc0e501ba36f41a08dbf029205dc6cf815681cb110400740dd81be003c0038dbf0876352c00a8e2d02923804276844718f603740c7850d01c9063e0d98031031d03962bb8dbf019a36f41a1833b0292058423481771d42019c71082ef04b6114c0728ae300572aec56f84630055039671787d481bf37cc0a4800f1a9636fc072875b01be36f41a08007087600547168e01037e05dc6cf808f01ba084403c827b042e0a2c13f8293093624ec0f189b685272b641ea842915b50a2e49c8a21101e26d46f181e308c62b6210bc2171272203c4da8de30d19085e10b827f8936204451380a11145085e55e83d508522afa0dfc149001e352c6df8007002a38b470084ed0366085c220817d05de09ec0df89d90936276a13dca050936281a0dfc27b088210ec214848300b615341eb8a21143e203c45080a1037d085e6df814909da00c40d2cc7b01b9055e03c80dc801f38047168157001e06946e28262834b37cc10b81a5035d085e7008e2d02ae081600780ac834b0ddc1a781571c0238b416383930d6619dc10b820505f2069210bc377069e0e4c35986770caa14440f0c43d02a30544264824c83a70d3c0d781df03320ddc2c7415782ae05246df81b302ed055e6df806703a638b46f980df01ba084403c8e0105160b1c0db824b057e09fc1498e830ac61adc34c821703c2078c0ab8294802b05243a0801484c707e40ae8263096a06520a8c34f1d2e06141038117049900566df80df01ba00546e282c302a1048e11681231cb60992142c22d040e0bc4132417b98b60ed401a817a84070d3c7318184836323444ea4155983e05520d3c3170fd1068e2688486831f0ca40be41839ae20ed45fc85ae82cf0d3c0c140b1844202c209fc58107c60f745d4410199c20f741f38bb480870c5c02140ff8202266a074c1bb03bd02ee33d86790d3e1a9c0d140b79582059c57540a985ba027c45b4029805202a42c4813e81530df453440959bbe14042ce401f870637b400f820301520694700849d0581007e10180b706c60e0c05484ed034e02ec0c780ed1c020b0400f8859089e371412b80f503320bd40ef8be9012a03fc00e8069050a16e417f81ae816f02a405b844f040603a407b81971b4603d2074c0a910b2080c07481ae812b)))) (q (q (ReplayFast.packedGroup 6 0x8a410f806b154201fc553802d0a4610a454485dd0ae214942938aad1562012c2138aae809706b42a1804b0af61a4c34b840919ed01fe1f483b908521bb42ec8a8715122abc556802717ee012a035c21f006e01fc0358b9480ff00dc59e81ad00d6153c2ee8d11176218845d985710a4a2eb42818429043e03f405f82c1160e0804192831f186a2ebc1388543009609a42bd86970812269a035c5dd07d1013e03f80ae8057162407085ca802702840158323002603f44fb401781fa22fa009c04f005603ec2bb80170026042c32583230b6603f453b85f516f9004e027802b0c960c8c0b98d3d063a0bbc009896110f224cc49b84cf1abe045c4aa40178056013c19180fb0c9615dc2d9801712be039c5be402b814200ac027843b19fd00ae01580fb014215da015c02b0142013c0b8844900ce0bac5b08131019a11bc0808b2280cf0424035402b823e044c076816102e611a407d80a10aee013c21d8cff09ca019c26880d5024204241e68e57084212e422d81230056028c02d41238cd2097a090c0ed01aa2c4c5b88acd08c603bc02d8b77079a395c210825f07b212e208fc173009e028421d8cff01f615dc224882f01c22c4c5b884631051044e07d8650821303cc0808b6e81f7111c02740cd88de2c9a050c441009d01fe236846b167101ae5d580ef1769019e02780c702e603ec608404f822626e4177811306320c74027807f00d600940c3806703f208e40a38379071e1acc33b8e970872081a033c11300ce0c740ed4067803a019c14e853f0331019e027807f02260c6418e8204809f044c18e831905de00140358025023e371402781750256064c1bc8cd1033a0be409c404f82260c6418e8005030e01ac033804f01423a0c3598677015a3a5c0a840a1830e057411680a109f60332027c113063a013c0898319063a0014035810901fa0512084c113023e371408480fd048d04260898319024203f4084412185de019c0898319063a0014035811f01ce00941bc838f0d6e1a6410c86b50cb613ac0b883f304b206ec11f81b5181e16a42f6862f0c1a120c15d848507de107a08fc113063a001407c81308227037c089832301da05cc01086a90125046e0768020822706dc194403787c600da085c561006d04061f0803681fb126c01b40f9892200da07bc3dd006d03ce1ed803681df0f5401b40eb87ce00da073c563006d03862ae803680230b7400840cd9d2e052201cce0d0071026e1fc809a805f03e4017404b80960492065c0ed00d5030623a810a813b027411a40bb806e04fc5fe8100815f2f4459b848308de04c4325835c80d308ec1b08381068d0046008899280c7018c03440a982fe05a416040a388462d5204fc2270aed027605184d104ed026e1148b3e809306dc0ef40458222044c4b4404187ae00da01ccc4b00d500de0208a25015e00e4022864b006e00140104045808a19340244045808a027c3274045806e22bc52c80cb008a295c17984491039011601180e680730384024864d0c96291c01c8513131100e61248045015200dc03e8038808b00dc08d88ae806f0384024844714ae012404d8037017603ac2e2881d1a6a16c4022409b948e027406080cd006e34ac04d8d3d017603ac2e2881d149a34d42f985b1131203bc5c0835b0e160aac34f86871b3503be63f86330be6260a04ec0bb14b101162d989e7170100de0608d2b0136007c05d80eb008a291c52c83811a7a132c01b8c7f0c6617cc6a7856f130500de695809b1a7a00dc1b184d30e161b2c32e82d91aba0ff404e894b09ca1ebc5f98d9d025901165238a5911ee26fc2658044818302ec06040eb817629642c28a46817701043258a24815304842c285871301010605d80af103a02740548049000e010447b40a981520122070c43b0091010621d8040819b131c2658a408177112402440a9888e295a04fc43b148d01060208a46813b293c2468a4c80d31f4461c889080c7135c3f7405b987222c404f898a808317141c68651071a03b41bc85c5173222bc32a80c705820c4402080cd0a3101062e28379173222bc1c6865501da031c1608311072e1adc336805b0082027202dc2c1129601a46c64041872e1ad433986b70cba1acc364869b0d622fb41bc8b99115e0dc402d80410b06018c1068e07051217b40dc81c7141a09bc4f4409d86220e5c35b866d06f22e644578da7137d016e09a8a0d02660e1414481e902a626240318337046e0942020c19f033612ac254840d013603bc0b580ea807303242d880f3159d008e011807d0a260082011c07d0d0200340008d910b9e02ac26e82c4804302b412b8187036e077c25a8198802f02ec5004015829a07cc07a80fd0c92037c07680fd01ea005401181b7002e00340108025804a07e41a78146804b0d2c1aa815c804303f406f80f5002a008c00b81b701da00340108281033a0634094812b02ea05543314021802a03f406f80f5004606dc14080ed002e00342cf802504be0a8c010804103b20ca45d18b9f0816048a012c2810b3e0dbc6008c0d004a030c12e81f7047a221419485be804b0a0402080391a1e04bc1948b19173e2e94233819880430ca456e4017836e03b400e864900d60a0400b8021019202a40128a5119f634b40eb8ad6804b07140ea81cb1d0a2222010c20700420822011c43d01f9005e00b815d06aa) (q (ReplayFast.packedGroup 6 0x2cf400e802106c61aa46218bd7194a008c029805d073608aa015c64b01da007c0158020805f192c00f80ed00420d8c26c8645005603b401084d906c6310c20c8e4480571aa406e800d0eb10086076864b0c92007c010802f0dba0432011c3630129008632580dd0c921364076802b0002008c01c841900420d8c3d38e4701b201941c08cac8057192c00f810d00562be4067864b020a06ba015c64b01ba03b40f9806b005601b432580dd0c9200845a9839b01b101b618681de80d7192c010806c80570ffc32580dd09b2057a010c0dd09b2312c1d7837101ba2f5c00e8b3c801f07bc0154005800a053c010831f03521ffc03c800f09ee33ac54d8d33024e04bc037813c801f003c002814f088e01ac03f84f700dd01fe002814f0876008418f817b00cd01be2108476801f001400780c7004206a403c831f0ffe01cc21d84eb029e120c6da87310852111c3d780d30ca20064638827d06860e8416b4021800a10ec007814f00420c6474f883502fa111c6cc806b079e019a010c0050876003c0a7806f02fa1ffc2ab8d9909a6031c010836303a101be002814f002605dc21d8c5b006d003e224800580fa09dc0498005001e01bc027837f0bed01be0a7817d063a0014007406b8aee0c7c0058049013215c2027c31f002501262bb800b1879003e0078654806f2a4c01b8b54808b20bc41183a90e161a7c2c28181008a1fd406485b1014a169c41487fd098a201c699832317e6203457583010fd90116417882307521c2c32e87090cb616144148049100e01146ae87ec809317cc0c08117091a20ac2c9880d028601243f6860d01ad01261bf831d029e05043ff817d006231c2012c44b088e061c01281b7009218c404940498c9203d2012c4470896003a010cdab0019003e024800f059609dc0c380cb0042012401282c90295009613b81870196009402782c700de02b41c786b30cee3a5c0f0404f9cc2012613b8049004a02b416381db053a0e3c359867703be0be40cc4049830e032c0a682c0808b0d7c1908be9038e07342968d44803b065c074801c80770124056402981ee03cc0778a9316b2337c5aa402785e60a84518400b8102013c29385250052009c01d836317ae002a01dc04f0a4a00a4013852b0a4e00ec061800a8077013c01480270a4a149c01d837f001500ee0278027073e112421d804f0a4e149401480270a560cf41b0804500d600ec005c08b001501ae01385250a4e13fc28186170015011606482c109f2023406480b7008a1cd4031404f8052009c29285270ad615b432a865106ce0cf419d800b0276022c068803b8352053c11082e28053149429380290102112421d804f013a145c1b381a3019200ec031862b15c900ee293852b089214a42b6807f0a4e14ac013806b06760cf42b68221162a0b8c0458b3d051e00ea035cb1b1679013e040843b089200a4013852b0a4a149c2b58651009e0ae405480db016202ac04280c9180230341b0806a810b14ac2948527018a021423080fe815701e418682c0809f15ac040843b005215b4013852b0a4a149c0278031015602c429585290a4e01fe5af828f015e2a3a027c56b0ca2020421d844909ce00a4013852b0a4a149c27f8503015602c403f810702061fcc210887102ca185c027815a80ff009c29584ff025e04b4695818b0a8a00345c48d9d18c601fc11540c39caa0af2040c5250a4e15ac2b6808080531494293856b0ada00a4040c64f0caa0d940404029804e14ac292856b0186194442980c3087615ac014407f844215ac013856d1a7a151458a808b051a01fa061c43b0892009c29585290a4a145c0d180c908761bc44c98b9f08162b72058c65110a625b2057c037168102ae04e81cd17d2194204bcbbb01de2ec2043c0af006e03dc5b74081800a16bc22c40278a5615b4013407f943a0b94508858712e501a604b84b8809b040c6ea4047808e29f2022c0451111012608880488037043c0d34015803606bc034864903b6043406e86310b8a00540c380cb0d5237341c284d903be0b0402685bd082a04c41d1810702b101a632a802f835e006c06e81df041a01fc0cb806901ba00f41b88d67005e2f5c0d0402f81ba00f4106807f032e359c00e830d063600bc378407f841a01a41c080dd041a18ec26c86a901b21b5c043810702b2047409b8b3480d30e0406e8a9b0002272c354863b01b205bc08c85750e31006e10683710c62006c2e28015188602ac0d780c30a6a020200dc655035e08341b88243047603741c0806900fe178c30481151bfe006a017c6af070207a43df83450456149c05889cb005d02be54c80ef152d028e61782b50399013e147804e81432d84310862716d5000600085ce80ff0dbc31e80f080d70c0c12e4051864a004a025c29f025d011e3088a1c805b019c01f85fa804f2cf40d6802d167e0804114821f00d6014407b8037177a012c5cb8ba90a4e151c1dc86ed15c22ee42ee8d110a0e01fc5db8aa50a42009c2bd80470d16183c32b405181fa2a845548ab3069218845538ab10a520ee437685dd1a222a1c557850700a22ab403fc4130df101462a48051035a1484013857b0d161a440e1860f03cd01ae07c8b3d055201ac5508aa9155a01442a480ef154e0ee454383c3004d01ae2a680f7006e2ea42ee8b0e80972eec3108bbc805b2cfc2a78b3d0402) (ReplayFast.packedGroup 5 0x2c006806100ee00c2006c36110a214c2005cae70c4e2b72004c0070006004c09d84ff01060dfc0a0801d00be12640fd40038016000c18e8d33153605fc026817c8007002400180230029000e017800b000605dc0118c5a8007000c2148ce48007002c01780070046000a005c023006d0026004802f004602ea004c3ed0111001e012800d0046010403180810aee11cc19380070146027c01780ba800f003401280230aee0c9c03184af0102012400c802f0506001c0328008800f0034012802300c615dc1938007010211cc00f80411c7e025c0068025004615dc193802f0016340402e807d0082200402d8ac4801b008c0068021000a0ef40334021805e0fd467f4013864e004a006c041001a0c8c29d8c6a801b00340be817f008200bc2d9802318b601bc010400d805e05f40118835001a008201ac8bf14ee29d41798a62805300a45ab4031817a1f3a016c07d026100ae24684930582209c02287d68033152c00f4015803203dc00a4019955203cc555400b803e153c6e8800b0136021a005c01f0eca18f42928c3d0141001e63e8339007e05fa002c005005a020c03c802f07690016005802d010600140188007014e11ec0bc80510c761632006c03d18cd001e006845b08e2001c0208173010600141e6801900e218046ce8cd6803305cc0194007800e01e4029800d096e12bc03e806b01a611c422e807d00d601e4039801902da05cc0418427000a00bc01283cd0852194401a802b048209cc10e82b300ad00d6135838b0562073c122804a801b014c210800c8063002c016808300cd002e012802d0106002c2b8854f009208a45b0862716c900b6016803500aa016403a800500da019a016c013010a00c40bc807b005a11ec5df80898a9e009400f402d80f62cfc009807b0059021603e8023011101c61578640806b01c403e803500262d92038c33900fa00d43168b76806b00d402c83eb011101b6241854d00e1015e02b875b00da1262031c053003e01240f5405b80b617e40314081803e01243a8407f8bae1d946718083003d01be23d803280db03240488be48007000c1da400d8fe60032035c0c700190196109800c80bb34ac006405389ca0032020c64b001900f627b800c807713d4006403989a20032017c43b001900ae213857c80471104006402187f6010200fc577001615c200ec37f17d633aa006c0df004a003200ac0eb176900360068655002a046c18e837f0dc500561608161001a00ec00681b70b45003632a864f01da007400a864b01ba00340824015804203b426c83631c8a373400f864b003a099c00a80b500d5007632580dd005603b400f802f007a))) (q (ReplayFast.packedGroup 4 0x60018023005e00040c0801100160de40ff800514c5002e515801f12fe003c12a4003804600bc0068003000202fc07e82c10016009c00e400180020342006c0410006008c05c40038006008c0c080fd0029000e015836f00460034001803680570de41608311005608ca012c03b00d1005601280350029009e0138014802301f4008402b983a0052014ce97002900866fa8014803f009451e401d804a28ba00cc023017d005603e802301fa20a2009c02301f1003601c80b280170004515400980fa0004035400780020b02002c999183e106a001c003000a1b9a001c1710005001603e8001000e04c40178005077a0fe4014400787f203e2001c02300060ef400283d105d6001c03e805902c600040988b61019a00940708046800f013c1744003804a000c024807d0002120c2328130800700bc07180668003000c003807d02ca01040008025005e00aa001c02f0012001c001807d002605940008c0d0192023c1b08ce519d6186c31b846507e22efa004c007000601f40b2800900f603e2004c00700fa059407c80030106001c0098009001a005430d800a802b000c0098041004a34cc2d981c10ce2374c00e400d800e000c03e801300820004012801106c23404675807f0b32186c01940098006020c003807d00260594000813b0012) (q (ReplayFast.packedGroup 2 0x640008007058200245f3886c800f00640008e8306e60cc4153820f0582233c1cb831f09420c24473827d050e010c32c89070182001c33f870f1bce244401c836b004a11e2003c01900020b04004886d099200840c2801b11ad001600c800680071acc33b80288003008c000800901a100060008023002d) (ReplayFast.packedGroup 1 0x301ca0002001c005002600b2000c02f000a0004005800911e221b447f8003000d002e00c82c0800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20470 : (runProg 6 (evenMask 217) (s20470,get4 s20470 0) p20470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h63 h64 h80 h88 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s20470 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4831 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R (R Z5649 u63 63) u127 127),Z989,Z989⟩,(R u109 Z1905 109),(R (R Z2993 u106 106) u124 124)⟩,⟨⟨Z186,Z5093,Z186,Z186⟩,⟨(R u93 Z1287 93),(R (R Z5865 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2238 u108 108),Z3460⟩,⟨⟨(R u1 Z408 1),(R Z5292 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1422 60),(R (R Z7083 u24 24) u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2507 113),Z3868⟩,⟨⟨Z671,Z5464,Z671,Z671⟩,⟨(R u93 Z1581 93),(R (R Z7480 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2731 u125 125),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4871,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z5710 u106 106),Z1025,Z1025⟩,(R u104 (R u103 Z2004 103) 104),(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z262,Z5138,Z262,Z262⟩,⟨Z1343,(R (R Z6806 u24 24) u88 88),Z1343,Z1343⟩,(R u44 Z2260 44),Z3536⟩,⟨⟨Z497,Z5330,Z497,Z497⟩,⟨Z1450,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z1450,Z1450⟩,(R u49 Z2529 49),Z4050⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5502 u63 63) u127 127),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7637 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2776,Z4536⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4964,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R Z5754 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u104 (R u103 Z2061 103) 104),(R u128 Z3197 128)⟩,⟨⟨Z293,(R (R Z5182 u63 63) u127 127),Z293,Z293⟩,⟨Z1368,Z6912,Z1368,Z1368⟩,(R u45 Z2332 45),Z3633⟩,⟨⟨Z541,(R (R Z5372 u63 63) u127 127),Z541,Z541⟩,⟨(R u93 Z1489 93),(R (R Z7401 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2587 49),Z4166⟩,⟨⟨Z906,Z5553,Z906,Z906⟩,⟨Z1789,(R (R Z7685 u24 24) u88 88),Z1789,Z1789⟩,(R u103 Z2832 103),(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5046 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),(R Z5800 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u44 Z2150 44),Z3339⟩,⟨⟨(R u103 Z342 103),(R (R Z5234 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1406,(R (R Z6973 u24 24) u88 88),Z1406,Z1406⟩,(R u45 Z2386 45),Z3774⟩,⟨⟨Z565,(R (R Z5417 u63 63) u127 127),Z565,Z565⟩,⟨(R u93 Z1528 93),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2647,Z4296⟩,⟨⟨Z936,(R (R Z5607 u63 63) u127 127),Z936,Z936⟩,(R u44 Z1832 44),(R u113 Z2927 113),Z4780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4840,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,Z5658,Z997,Z997⟩,Z1924,(R Z2997 u106 106)⟩,⟨⟨Z190,(R (R Z5101 u63 63) u127 127),Z190,Z190⟩,⟨Z1304,(R (R Z6736 u24 24) u88 88),Z1304,Z1304⟩,(R u44 Z2243 44),Z3467⟩,⟨⟨(R u65 Z446 65),Z5298,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1426 60),(R (R Z7112 u24 24) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2512 113),Z3876⟩,⟨⟨(R Z696 u13 13),(R (R Z5472 u63 63) u127 127),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1593 93),(R (R Z7501 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2750,(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4888 u63 63) u106 106) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1035,Z5720,Z1035,Z1035⟩,(R u104 (R u103 Z2010 103) 104),(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z276,Z5148,Z276,Z276⟩,⟨Z1348,(R (R Z6820 u24 24) u88 88),Z1348,Z1348⟩,(R u45 Z2297 45),Z3572⟩,⟨⟨(R Z507 u106 106),Z5342,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1461 u124 124),(R (R Z7304 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 Z2551 113),Z4070⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5516,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7643 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2780,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4990 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R Z5769 u106 106),Z1095,Z1095⟩,(R u104 (R u103 Z2065 103) 104),(R u128 Z3305 128)⟩,⟨⟨Z297,(R Z5201 u106 106),Z297,Z297⟩,⟨Z1375,(R (R Z6936 u16 16) u80 80),Z1375,Z1375⟩,(R u45 Z2336 45),Z3672⟩,⟨⟨Z545,Z5380,Z545,Z545⟩,⟨Z1500,(R (R Z7409 u16 16) u80 80),Z1500,Z1500⟩,(R u49 Z2591 49),Z4202⟩,⟨⟨Z921,(R (R (R Z5571 u63 63) u106 106) u127 127),Z921,Z921⟩,⟨Z1799,Z7721,Z1799,Z1799⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),Z4714⟩⟩,⟨⟨⟨Z158,Z5067,Z158,Z158⟩,⟨Z1167,(R (R Z5813 u63 63) u127 127),Z1167,Z1167⟩,Z2189,Z3392⟩,⟨⟨(R u103 Z346 103),Z5253,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1410,Z6986,Z1410,Z1410⟩,(R u109 Z2412 109),Z3813⟩,⟨⟨(R u44 Z585 44),(R Z5436 u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1532 93),(R (R Z7439 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2664,Z4326⟩,⟨⟨Z967,(R (R Z5616 u63 63) u127 127),Z967,Z967⟩,Z1847,(R u113 Z2939 113),(R Z4792 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4852 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z5678,Z1004,Z1004⟩,Z1957,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z226 65),Z5118,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,(R (R Z6780 u16 16) u80 80),Z1327,Z1327⟩,(R u60 (R u44 Z2250 44) 60),Z3498⟩,⟨⟨Z471,(R (R Z5312 u63 63) u127 127),Z471,Z471⟩,⟨(R u60 Z1432 60),(R (R Z7192 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2517 113),Z3881⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5479,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7537,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2758,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4903 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1039,(R Z5736 u106 106),Z1039,Z1039⟩,(R u103 Z2019 103),Z3158⟩,⟨⟨Z284,(R Z5158 u106 106),Z284,Z284⟩,⟨Z1353,(R (R Z6826 u24 24) u88 88),Z1353,Z1353⟩,(R u109 Z2315 109),Z3614⟩,⟨⟨(R Z511 u106 106),Z5350,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1468 29),(R (R Z7320 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2555 113),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5527,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1757,(R (R Z7649 u24 24) u88 88),Z1757,Z1757⟩,Z2784,Z4604⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5015,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1119 u24 24),Z5779,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u104 Z2072 104),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨Z329,Z5212,Z329,Z329⟩,⟨Z1389,(R (R Z6943 u16 16) u80 80),Z1389,Z1389⟩,(R u109 Z2358 109),Z3758⟩,⟨⟨Z551,(R Z5398 u106 106),Z551,Z551⟩,⟨(R u29 Z1504 29),(R (R Z7420 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2605 113),(R Z4226 u106 106)⟩,⟨⟨Z926,(R (R Z5580 u63 63) u127 127),Z926,Z926⟩,⟨Z1815,Z7794,Z1815,Z1815⟩,(R u128 Z2871 128),Z4755⟩⟩,⟨⟨⟨Z172,Z5078,Z172,Z172⟩,⟨(R Z1197 u88 88),(R (R (R Z5846 u63 63) u106 106) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2229,Z3422⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5267 u63 63) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1414,(R (R Z7041 u24 24) u88 88),Z1414,Z1414⟩,Z2435,Z3829⟩,⟨⟨Z599,(R (R Z5442 u63 63) u127 127),Z599,Z599⟩,⟨(R u93 Z1536 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R Z2675 u124 124),Z4370⟩,⟨⟨Z979,Z5623,Z979,Z979⟩,Z1854,(R u60 Z2950 60),Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4861 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1015 u24 24),Z5700,(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u104 Z1966 104),(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z244 u77 77),(R (R Z5126 u63 63) u127 127),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1333,(R (R Z6784 u16 16) u80 80),Z1333,Z1333⟩,(R u44 Z2255 44),Z3512⟩,⟨⟨Z486,(R Z5320 u106 106),Z486,Z486⟩,⟨Z1442,(R (R Z7227 u24 24) u88 88),Z1442,Z1442⟩,(R u49 Z2523 49),Z4006⟩,⟨⟨Z724,(R Z5490 u106 106),Z724,Z724⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7572 u24 24) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2770,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4932,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z5745,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u104 (R u103 Z2057 103) 104),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z289,(R Z5172 u106 106),Z289,Z289⟩,⟨Z1357,Z6904,Z1357,Z1357⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3618⟩,⟨⟨Z522,Z5363,Z522,Z522⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7395,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,Z2575,Z4142⟩,⟨⟨Z883,Z5537,Z883,Z883⟩,⟨(R Z1762 u106 106),(R (R Z7656 u24 24) u88 88),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2817,(R Z4666 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5036 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R (R Z5788 u63 63) u127 127),Z1140,Z1140⟩,(R u104 Z2082 104),Z3325⟩,⟨⟨Z334,(R Z5228 u106 106),Z334,Z334⟩,⟨Z1394,Z6961,Z1394,Z1394⟩,(R u109 Z2365 109),Z3763⟩,⟨⟨Z559,(R (R Z5407 u63 63) u127 127),Z559,Z559⟩,⟨(R u29 Z1508 29),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2616 113),Z4258⟩,⟨⟨Z931,Z5598,Z931,Z931⟩,Z1822,(R u104 Z2878 104),Z4763⟩⟩,⟨⟨⟨Z181,(R (R Z5087 u63 63) u127 127),Z181,Z181⟩,⟨Z1254,Z5853,Z1254,Z1254⟩,Z2234,Z3454⟩,⟨⟨Z380,(R Z5278 u106 106),Z380,Z380⟩,⟨Z1418,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z1418,Z1418⟩,(R u49 Z2491 49),Z3854⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5452,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1556 29),(R (R Z7456 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2680 u124 124),Z4398⟩,⟨⟨Z984,(R (R Z5642 u63 63) u127 127),Z984,Z984⟩,(R u104 Z1863 104),(R u60 Z2962 60),(R Z4819 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R (R Z5652 u63 63) u127 127),Z991,Z991⟩,(R u109 Z1906 109),(R Z2994 u124 124)⟩,⟨⟨Z187,Z5096,Z187,Z187⟩,⟨(R u93 Z1292 93),(R (R Z5868 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2239 u108 108),Z3462⟩,⟨⟨(R u65 Z434 65),(R Z5293 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1423 60),(R (R Z7095 u24 24) u88 88),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2508 113),Z3873⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5466 u106 106),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z7481 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2734,Z4422⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4875 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,Z5712,Z1029,Z1029⟩,(R u104 (R u103 Z2007 103) 104),(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z263,(R Z5141 u106 106),Z263,Z263⟩,⟨Z1344,Z6807,Z1344,Z1344⟩,(R u60 (R u44 Z2261 44) 60),Z3563⟩,⟨⟨Z499,Z5335,Z499,Z499⟩,⟨Z1451,(R (R Z7297 u16 16) u80 80),Z1451,Z1451⟩,(R u49 Z2532 49),Z4058⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5505 u63 63) u127 127),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7638 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2777,Z4546⟩⟩,⟨⟨⟨Z87,(R (R Z4965 u63 63) u127 127),Z87,Z87⟩,⟨(R u93 Z1083 93),Z5757,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u104 (R u103 Z2062 103) 104),(R u128 Z3198 128)⟩,⟨⟨Z294,(R (R Z5186 u63 63) u127 127),Z294,Z294⟩,⟨Z1369,(R (R Z6932 u16 16) u80 80),Z1369,Z1369⟩,(R u45 Z2333 45),Z3642⟩,⟨⟨Z542,(R Z5375 u106 106),Z542,Z542⟩,⟨(R u93 Z1490 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2588 49),Z4170⟩,⟨⟨Z907,Z5554,Z907,Z907⟩,⟨(R Z1791 u39 39),Z7691,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z2835 u127 127),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5049,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1146,(R (R (R Z5801 u63 63) u106 106) u127 127),Z1146,Z1146⟩,(R u44 Z2151 44),Z3351⟩,⟨⟨Z343,(R Z5240 u106 106),Z343,Z343⟩,⟨Z1407,(R (R Z6976 u24 24) u88 88),Z1407,Z1407⟩,(R u45 Z2395 45),Z3794⟩,⟨⟨(R u44 Z569 44),Z5425,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1529 93),(R (R Z7434 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u60 Z2648 60),Z4298⟩,⟨⟨Z941,(R Z5610 u106 106),Z941,Z941⟩,(R u44 Z1833 44),(R u113 Z2928 113),(R (R Z4783 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4844,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,(R (R Z5662 u63 63) u127 127),Z998,Z998⟩,Z1943,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z192,Z5109,Z192,Z192⟩,⟨Z1307,(R (R Z6749 u16 16) u80 80),Z1307,Z1307⟩,(R u44 Z2244 44),Z3488⟩,⟨⟨(R u65 Z447 65),(R (R Z5302 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1428 60),(R (R Z7116 u24 24) u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2513 113),Z3877⟩,⟨⟨Z714,(R Z5474 u106 106),Z714,Z714⟩,⟨(R Z1604 u127 127),(R (R Z7506 u24 24) u88 88),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2754,Z4450⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4893 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1036 u88 88),(R (R Z5724 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u104 (R u103 Z2012 103) 104),(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z281,(R Z5150 u106 106),Z281,Z281⟩,⟨Z1349,(R (R Z6823 u24 24) u88 88),Z1349,Z1349⟩,(R u45 Z2303 45),Z3575⟩,⟨⟨(R Z508 u106 106),Z5343,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1462 u124 124),(R (R Z7305 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2552 113),Z4074⟩,⟨⟨(R Z776 u77 77),(R (R Z5520 u63 63) u127 127),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7646 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2781,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4997,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1102,(R Z5772 u106 106),Z1102,Z1102⟩,(R u104 (R u103 Z2066 103) 104),(R u128 Z3306 128)⟩,⟨⟨Z299,Z5203,Z299,Z299⟩,⟨Z1380,(R (R Z6937 u16 16) u80 80),Z1380,Z1380⟩,(R u45 Z2337 45),Z3675⟩,⟨⟨Z546,(R (R Z5381 u63 63) u127 127),Z546,Z546⟩,⟨(R u29 Z1501 29),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2602 113),Z4206⟩,⟨⟨Z922,Z5572,Z922,Z922⟩,⟨Z1800,Z7724,Z1800,Z1800⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨Z159,Z5071,Z159,Z159⟩,⟨(R Z1169 u24 24),(R (R Z5816 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u44 Z2197 44),Z3393⟩,⟨⟨Z347,(R (R Z5257 u63 63) u127 127),Z347,Z347⟩,⟨Z1411,Z6987,Z1411,Z1411⟩,(R u109 (R u103 Z2419 103) 109),Z3821⟩,⟨⟨(R Z586 u16 16),Z5438,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z7441 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2667,(R Z4342 u106 106)⟩,⟨⟨Z968,(R Z5618 u106 106),Z968,Z968⟩,Z1848,(R Z2942 u125 125),Z4794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R (R (R Z5692 u63 63) u106 106) u127 127),Z1005,Z1005⟩,(R u104 Z1962 104),Z3041⟩,⟨⟨(R u65 Z227 65),(R Z5120 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1328,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1328,Z1328⟩,(R u60 (R u44 Z2252 44) 60),Z3500⟩,⟨⟨Z472,Z5314,Z472,Z472⟩,⟨(R u60 Z1433 60),(R (R Z7196 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u113 Z2518 113),Z3986⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5480 u63 63) u127 127),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7567 u24 24) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2760,Z4470⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4916,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z5737 u63 63) u106 106) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u103 Z2021 103),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z285,Z5159,Z285,Z285⟩,⟨Z1354,(R (R Z6827 u24 24) u88 88),Z1354,Z1354⟩,(R u109 Z2318 109),Z3615⟩,⟨⟨Z512,(R (R Z5351 u63 63) u127 127),Z512,Z512⟩,⟨(R u29 Z1473 29),(R (R Z7332 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2556 113),Z4126⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5531 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1759 u106 106),(R (R Z7650 u24 24) u88 88),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2786,Z4614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5016,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,(R (R Z5782 u63 63) u127 127),Z1127,Z1127⟩,(R u104 Z2074 104),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u103 Z330 103),(R Z5215 u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1390,(R (R Z6944 u16 16) u80 80),Z1390,Z1390⟩,(R u109 Z2359 109),Z3759⟩,⟨⟨Z555,(R Z5401 u106 106),Z555,Z555⟩,⟨(R u29 Z1505 29),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2612 113),Z4230⟩,⟨⟨Z927,(R (R Z5586 u63 63) u127 127),Z927,Z927⟩,⟨Z1818,Z7840,Z1818,Z1818⟩,(R u104 Z2872 104),Z4756⟩⟩,⟨⟨⟨Z175,Z5079,Z175,Z175⟩,⟨(R Z1198 u88 88),(R Z5848 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2230,Z3434⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z5272,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1415,(R (R Z7053 u16 16) u80 80),Z1415,Z1415⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3830⟩,⟨⟨Z605,Z5445,Z605,Z605⟩,⟨Z1553,(R (R Z7450 u16 16) u80 80),Z1553,Z1553⟩,(R Z2676 u124 124),Z4382⟩,⟨⟨Z980,(R (R Z5624 u63 63) u127 127),Z980,Z980⟩,(R u104 Z1856 104),(R u60 Z2958 60),(R Z4806 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,(R (R Z5701 u63 63) u127 127),Z1017,Z1017⟩,Z1968,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z247,Z5129,Z247,Z247⟩,⟨Z1335,(R (R Z6787 u16 16) u80 80),Z1335,Z1335⟩,(R u60 (R u44 Z2256 44) 60),Z3528⟩,⟨⟨Z488,Z5322,Z488,Z488⟩,⟨Z1444,(R (R Z7235 u24 24) u88 88),Z1444,Z1444⟩,(R u49 Z2525 49),(R Z4022 u106 106)⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5492 u106 106),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u128 Z1639 128),(R (R Z7575 u24 24) u88 88),(R u128 Z1639 128),(R u128 Z1639 128)⟩,Z2773,Z4514⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4942,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u104 (R u103 Z2058 103) 104),(R Z3183 u61 61)⟩,⟨⟨Z290,(R Z5173 u106 106),Z290,Z290⟩,⟨Z1358,(R (R Z6905 u24 24) u88 88),Z1358,Z1358⟩,Z2329,Z3619⟩,⟨⟨Z531,(R Z5366 u106 106),Z531,Z531⟩,⟨(R u93 Z1484 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2576 49),Z4146⟩,⟨⟨Z894,(R (R Z5541 u63 63) u127 127),Z894,Z894⟩,⟨(R Z1763 u106 106),(R (R Z7657 u24 24) u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2820,(R (R (R Z4670 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5037 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),(R Z5796 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2121 109),Z3333⟩,⟨⟨(R u103 Z335 103),Z5229,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1395,Z6962,Z1395,Z1395⟩,(R Z2381 u106 106),Z3764⟩,⟨⟨Z560,Z5408,Z560,Z560⟩,⟨(R u29 Z1509 29),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2617 113),Z4262⟩,⟨⟨Z932,(R Z5601 u106 106),Z932,Z932⟩,(R u44 Z1826 44),(R u128 (R u104 Z2880 104) 128),(R (R Z4767 u63 63) u127 127)⟩⟩,⟨⟨⟨Z182,Z5089,Z182,Z182⟩,⟨(R u29 Z1255 29),(R (R Z5856 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2235,Z3455⟩,⟨⟨(R u104 Z392 104),Z5279,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1419,(R (R Z7071 u16 16) u80 80),Z1419,Z1419⟩,(R u49 Z2495 49),Z3860⟩,⟨⟨(R Z615 u108 108),(R (R Z5453 u63 63) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1565 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2682 49),Z4402⟩,⟨⟨Z985,Z5645,Z985,Z985⟩,(R Z1868 u108 108),Z2965,Z4821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4836,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,Z5653,Z992,Z992⟩,(R u109 (R u103 Z1911 103) 109),(R (R Z2995 u106 106) u124 124)⟩,⟨⟨Z188,Z5097,Z188,Z188⟩,⟨(R u93 Z1293 93),(R (R Z5871 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2240 u108 108),Z3463⟩,⟨⟨(R u65 Z440 65),(R Z5296 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,(R (R Z7107 u24 24) u88 88),Z1424,Z1424⟩,(R u113 Z2510 113),Z3874⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5468,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z7486 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2748,Z4426⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4884 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,(R (R Z5716 u63 63) u127 127),Z1030,Z1030⟩,(R u104 (R u103 Z2008 103) 104),(R u60 Z3061 60)⟩,⟨⟨Z267,Z5143,Z267,Z267⟩,⟨Z1345,(R (R Z6818 u24 24) u88 88),Z1345,Z1345⟩,(R u60 (R u44 Z2262 44) 60),Z3564⟩,⟨⟨Z502,Z5338,Z502,Z502⟩,⟨Z1453,(R (R Z7298 u16 16) u80 80),Z1453,Z1453⟩,(R u113 Z2549 113),Z4062⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5508 u63 63) u127 127),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7640 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2778,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4974,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1088 93),Z5759,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u104 (R u103 Z2063 103) 104),(R Z3209 u125 125)⟩,⟨⟨Z295,Z5195,Z295,Z295⟩,⟨Z1370,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1370,Z1370⟩,(R u45 Z2334 45),Z3644⟩,⟨⟨Z543,Z5376,Z543,Z543⟩,⟨(R u93 Z1493 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2589 49),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨Z908,(R (R Z5558 u63 63) u127 127),Z908,Z908⟩,⟨(R u103 Z1796 103),Z7699,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2840,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,(R (R Z5050 u63 63) u127 127),Z139,Z139⟩,⟨(R Z1147 u88 88),(R (R Z5806 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u44 Z2152 44),Z3352⟩,⟨⟨(R u103 Z344 103),Z5242,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1408,(R (R Z6979 u24 24) u88 88),Z1408,Z1408⟩,(R u109 Z2409 109),Z3795⟩,⟨⟨(R u44 Z580 44),(R (R Z5430 u63 63) u127 127),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1530 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2651,Z4306⟩,⟨⟨Z959,Z5612,Z959,Z959⟩,Z1834,(R u113 Z2933 113),Z4784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4848 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R (R Z5671 u63 63) u127 127),Z999,Z999⟩,(R Z1948 u40 40),Z2999⟩,⟨⟨Z193,Z5110,Z193,Z193⟩,⟨Z1321,(R (R Z6764 u16 16) u80 80),Z1321,Z1321⟩,(R u60 (R u44 Z2245 44) 60),Z3489⟩,⟨⟨(R Z455 u77 77),(R (R Z5306 u63 63) u127 127),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 Z1429 60),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2514 113),Z3878⟩,⟨⟨Z715,Z5475,Z715,Z715⟩,⟨Z1606,(R (R Z7509 u24 24) u88 88),Z1606,Z1606⟩,Z2755,Z4454⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4897 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u88 88),(R Z5733 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u104 (R u103 Z2013 103) 104),(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z282,Z5152,Z282,Z282⟩,⟨Z1350,(R (R Z6824 u24 24) u88 88),Z1350,Z1350⟩,(R u109 Z2313 109),Z3589⟩,⟨⟨(R Z509 u106 106),(R Z5345 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1463 u124 124),Z7311,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u113 Z2553 113),Z4078⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5525 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R (R Z7647 u24 24) u88 88),Z1723,Z1723⟩,Z2782,(R Z4594 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5007,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1114,Z1114⟩,(R u104 Z2067 104),(R u128 Z3310 128)⟩,⟨⟨Z300,Z5206,Z300,Z300⟩,⟨Z1383,(R (R Z6940 u16 16) u80 80),Z1383,Z1383⟩,(R u45 Z2338 45),Z3726⟩,⟨⟨Z547,Z5385,Z547,Z547⟩,⟨(R u29 Z1502 29),(R (R Z7412 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2603 113),Z4214⟩,⟨⟨Z923,(R (R Z5576 u63 63) u127 127),Z923,Z923⟩,⟨(R u103 Z1808 103),Z7730,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2867,Z4741⟩⟩,⟨⟨⟨Z160,(R (R Z5072 u63 63) u127 127),Z160,Z160⟩,⟨(R Z1195 u88 88),(R (R (R Z5842 u63 63) u106 106) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u44 Z2198 44),Z3395⟩,⟨⟨Z353,(R Z5261 u106 106),Z353,Z353⟩,⟨Z1412,Z6989,Z1412,Z1412⟩,(R u109 Z2421 109),Z3824⟩,⟨⟨Z593,Z5439,Z593,Z593⟩,⟨(R u93 Z1534 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2670,Z4362⟩,⟨⟨Z969,Z5620,Z969,Z969⟩,(R u104 Z1850 104),Z2946,(R (R Z4798 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4858 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,Z5693,Z1009,Z1009⟩,(R u104 Z1963 104),Z3045⟩,⟨⟨(R u65 Z232 65),Z5122,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1329,(R (R Z6782 u16 16) u80 80),Z1329,Z1329⟩,(R u44 Z2253 44),Z3505⟩,⟨⟨Z475,Z5317,Z475,Z475⟩,⟨Z1440,(R (R Z7199 u16 16) u80 80),Z1440,Z1440⟩,(R u113 Z2519 113),Z3990⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z5488 u106 106),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7568 u24 24) u88 88),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2764,Z4494⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4920 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1041 u88 88),Z5738,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u103 Z2022 103),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z287,Z5160,Z287,Z287⟩,⟨Z1355,(R (R Z6886 u16 16) u80 80),Z1355,Z1355⟩,(R u109 Z2319 109),Z3616⟩,⟨⟨Z518,Z5358,Z518,Z518⟩,⟨(R u29 Z1474 29),(R (R Z7341 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2557 113),Z4134⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5532,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1760 u106 106),(R (R Z7654 u24 24) u88 88),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2787,(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5020 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z5784,Z1128,Z1128⟩,(R u104 Z2075 104),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z332,Z5217,Z332,Z332⟩,⟨Z1391,(R (R Z6947 u24 24) u88 88),Z1391,Z1391⟩,(R u109 Z2363 109),Z3761⟩,⟨⟨Z556,(R (R (R Z5402 u63 63) u106 106) u127 127),Z556,Z556⟩,⟨(R u29 Z1506 29),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2614 113),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨Z928,Z5588,Z928,Z928⟩,(R u44 Z1820 44),(R u128 (R u104 Z2874 104) 128),Z4758⟩⟩,⟨⟨⟨Z176,(R Z5081 u106 106),Z176,Z176⟩,⟨(R Z1199 u88 88),(R (R (R Z5849 u63 63) u106 106) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2231,Z3451⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z5275,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1416,(R (R Z7056 u24 24) u88 88),Z1416,Z1416⟩,(R u128 (R u104 Z2469 104) 128),Z3831⟩,⟨⟨(R Z612 u80 80),Z5448,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z7451 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2678 u124 124),Z4386⟩,⟨⟨Z981,(R Z5633 u106 106),Z981,Z981⟩,(R u104 Z1857 104),(R u60 Z2959 60),(R (R Z4812 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4867 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R (R Z5704 u63 63) u127 127),Z1018,Z1018⟩,Z1969,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z249,Z5133,Z249,Z249⟩,⟨Z1336,(R (R Z6790 u16 16) u80 80),Z1336,Z1336⟩,(R u60 (R u44 Z2258 44) 60),Z3530⟩,⟨⟨Z491,(R (R Z5326 u63 63) u127 127),Z491,Z491⟩,⟨Z1445,Z7243,Z1445,Z1445⟩,(R u49 Z2526 49),Z4042⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R Z5493 u63 63) u106 106) u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u128 Z1645 128),(R (R Z7576 u24 24) u88 88),(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2774,(R Z4526 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4947,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u104 (R u103 Z2059 103) 104),(R u128 Z3195 128)⟩,⟨⟨Z291,(R Z5176 u106 106),Z291,Z291⟩,⟨Z1359,Z6907,Z1359,Z1359⟩,(R u45 Z2330 45),Z3620⟩,⟨⟨Z536,Z5368,Z536,Z536⟩,⟨(R u93 Z1485 93),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2578 49),Z4150⟩,⟨⟨Z904,Z5546,Z904,Z904⟩,⟨Z1765,(R (R Z7658 u24 24) u88 88),Z1765,Z1765⟩,(R u103 Z2823 103),(R (R (R Z4671 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5041 u63 63) u106 106) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R Z5797 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2122 109),Z3335⟩,⟨⟨Z340,Z5230,Z340,Z340⟩,⟨Z1396,(R (R Z6971 u24 24) u88 88),Z1396,Z1396⟩,Z2382,Z3765⟩,⟨⟨Z562,(R (R Z5411 u63 63) u127 127),Z562,Z562⟩,⟨(R u29 Z1510 29),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u60 Z2645 60),Z4270⟩,⟨⟨Z933,Z5603,Z933,Z933⟩,(R u44 Z1827 44),(R u128 (R u104 Z2883 104) 128),Z4769⟩⟩,⟨⟨⟨Z184,Z5090,Z184,Z184⟩,⟨(R u93 Z1281 93),(R (R Z5859 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2236 u108 108),Z3456⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5283,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u60 Z1420 60),(R (R Z7073 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u49 Z2505 49),Z3861⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5459,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1567 29),(R (R Z7476 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2708 113),Z4404⟩,⟨⟨Z986,(R (R Z5646 u63 63) u127 127),Z986,Z986⟩,Z1871,Z2979,(R (R Z4825 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4837 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R Z5656 u106 106),Z993,Z993⟩,(R u109 (R u103 Z1912 103) 109),(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z189,Z5100,Z189,Z189⟩,⟨(R u93 Z1299 93),(R (R Z6719 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2241,Z3464⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5297 u63 63) u106 106) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1425,(R (R Z7108 u24 24) u88 88),Z1425,Z1425⟩,(R u113 Z2511 113),Z3875⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5471,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z7489 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2749,Z4434⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4887 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,(R Z5718 u106 106),Z1031,Z1031⟩,(R u104 (R u103 Z2009 103) 104),(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z275,(R (R Z5147 u63 63) u127 127),Z275,Z275⟩,⟨Z1347,(R (R Z6819 u24 24) u88 88),Z1347,Z1347⟩,(R u44 Z2264 44),Z3566⟩,⟨⟨Z506,(R (R Z5339 u63 63) u127 127),Z506,Z506⟩,⟨Z1456,(R (R Z7301 u16 16) u80 80),Z1456,Z1456⟩,(R u113 Z2550 113),Z4066⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5514 u106 106),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7641 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2779,(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4986,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,(R (R Z5760 u63 63) u127 127),Z1091,Z1091⟩,(R u104 (R u103 Z2064 103) 104),(R u128 Z3304 128)⟩,⟨⟨Z296,Z5198,Z296,Z296⟩,⟨Z1374,(R (R Z6935 u16 16) u80 80),Z1374,Z1374⟩,(R u45 Z2335 45),Z3649⟩,⟨⟨Z544,Z5377,Z544,Z544⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7408 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2590 49),Z4194⟩,⟨⟨Z920,(R Z5567 u106 106),Z920,Z920⟩,⟨(R u103 Z1798 103),Z7720,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5066 u106 106),Z141,Z141⟩,⟨Z1148,(R (R Z5810 u63 63) u127 127),Z1148,Z1148⟩,Z2156,Z3357⟩,⟨⟨(R u103 Z345 103),(R (R Z5246 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1409,(R (R Z6980 u24 24) u88 88),Z1409,Z1409⟩,(R u109 (R u103 Z2410 103) 109),Z3811⟩,⟨⟨(R u44 Z581 44),Z5434,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1531 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2660,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z960,Z5615,Z960,Z960⟩,(R u44 Z1838 44),(R u113 Z2934 113),Z4790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,Z5675,Z1003,Z1003⟩,(R u104 Z1954 104),(R u60 Z3003 60)⟩,⟨⟨(R u65 Z221 65),(R (R Z5114 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,(R (R Z6779 u16 16) u80 80),Z1322,Z1322⟩,(R u60 (R u44 Z2248 44) 60),Z3491⟩,⟨⟨Z459,(R (R Z5309 u63 63) u127 127),Z459,Z459⟩,⟨(R u60 Z1431 60),(R (R Z7191 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u113 Z2515 113),Z3879⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5476,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z7519,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2756,Z4462⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4900 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1038 u88 88),(R Z5734 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u103 Z2016 103),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z283,(R (R Z5156 u63 63) u127 127),Z283,Z283⟩,⟨Z1352,(R (R Z6825 u24 24) u88 88),Z1352,Z1352⟩,(R u109 Z2314 109),Z3613⟩,⟨⟨(R Z510 u106 106),Z5347,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1464 u124 124),Z7318,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2554 113),(R Z4094 u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5526,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R (R Z7648 u24 24) u88 88),Z1736,Z1736⟩,Z2783,Z4602⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5014 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1116 u24 24),(R (R Z5778 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u104 Z2071 104),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨Z308,(R (R Z5207 u63 63) u127 127),Z308,Z308⟩,⟨Z1388,(R (R Z6941 u16 16) u80 80),Z1388,Z1388⟩,(R u45 Z2339 45),Z3756⟩,⟨⟨Z548,(R (R Z5389 u63 63) u127 127),Z548,Z548⟩,⟨(R u29 Z1503 29),(R (R Z7417 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2604 113),Z4218⟩,⟨⟨Z924,Z5579,Z924,Z924⟩,⟨(R u103 Z1809 103),Z7756,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u128 Z2868 128),Z4752⟩⟩,⟨⟨⟨Z165,Z5073,Z165,Z165⟩,⟨(R Z1196 u88 88),(R Z5845 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u44 Z2199 44),Z3397⟩,⟨⟨Z354,Z5263,Z354,Z354⟩,⟨Z1413,Z7024,Z1413,Z1413⟩,(R u109 (R u103 Z2423 103) 109),Z3827⟩,⟨⟨Z594,Z5441,Z594,Z594⟩,⟨(R u93 Z1535 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2673,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z970,Z5621,Z970,Z970⟩,(R u104 Z1851 104),(R u60 Z2947 60),Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1014 u24 24),(R (R Z5697 u63 63) u127 127),(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u104 Z1965 104),(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u65 Z239 65),Z5125,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1330,(R (R Z6783 u16 16) u80 80),Z1330,Z1330⟩,(R u60 (R u44 Z2254 44) 60),Z3506⟩,⟨⟨Z478,Z5318,Z478,Z478⟩,⟨Z1441,Z7210,Z1441,Z1441⟩,(R u113 Z2521 113),Z3998⟩,⟨⟨(R Z722 u77 77),(R Z5489 u106 106),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7569 u24 24) u88 88),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2769,Z4496⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4930 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,(R (R Z5742 u63 63) u127 127),Z1042,Z1042⟩,(R u103 Z2029 103),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z288,(R (R Z5164 u63 63) u127 127),Z288,Z288⟩,⟨Z1356,(R (R Z6902 u16 16) u80 80),Z1356,Z1356⟩,(R u109 Z2322 109),Z3617⟩,⟨⟨Z519,(R (R Z5362 u63 63) u127 127),Z519,Z519⟩,⟨(R u29 Z1477 29),Z7367,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2558 113),Z4138⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5535 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,(R (R Z7655 u24 24) u88 88),Z1761,Z1761⟩,(R (R Z2808 u39 39) u63 63),(R Z4654 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5024,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,(R (R Z5785 u63 63) u127 127),Z1131,Z1131⟩,(R u104 Z2076 104),Z3318⟩,⟨⟨(R u103 Z333 103),(R (R Z5221 u63 63) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1393,(R (R Z6959 u24 24) u88 88),Z1393,Z1393⟩,(R u109 Z2364 109),Z3762⟩,⟨⟨Z557,Z5403,Z557,Z557⟩,⟨(R u29 Z1507 29),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2615 113),Z4254⟩,⟨⟨Z930,Z5593,Z930,Z930⟩,Z1821,(R u128 Z2877 128),(R Z4761 u106 106)⟩⟩,⟨⟨⟨Z178,Z5083,Z178,Z178⟩,⟨Z1200,(R (R (R Z5852 u63 63) u106 106) u127 127),Z1200,Z1200⟩,Z2232,Z3452⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z5276 u63 63) u127 127),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u60 Z1417 60),(R (R Z7068 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u128 (R u104 Z2475 104) 128),Z3832⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5449,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1555 29),(R (R Z7455 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2679 u124 124),(R Z4394 u106 106)⟩,⟨⟨Z983,(R (R (R Z5637 u63 63) u106 106) u127 127),Z983,Z983⟩,Z1860,(R u60 Z2961 60),Z4816⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4869 u106 106),Z35,Z35⟩,⟨Z1024,Z5708,Z1024,Z1024⟩,Z1975,(R u60 Z3054 60)⟩,⟨⟨Z261,(R (R Z5137 u63 63) u127 127),Z261,Z261⟩,⟨Z1341,(R (R Z6794 u24 24) u88 88),Z1341,Z1341⟩,(R u60 (R u44 Z2259 44) 60),Z3531⟩,⟨⟨Z496,Z5327,Z496,Z496⟩,⟨Z1447,Z7284,Z1447,Z1447⟩,(R u49 Z2527 49),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5498 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7633 u24 24) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2775,Z4534⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4961,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u104 (R u103 Z2060 103) 104),(R u128 Z3196 128)⟩,⟨⟨Z292,(R (R (R Z5177 u63 63) u106 106) u127 127),Z292,Z292⟩,⟨Z1360,Z6908,Z1360,Z1360⟩,(R u45 Z2331 45),Z3632⟩,⟨⟨Z539,Z5369,Z539,Z539⟩,⟨(R u93 Z1486 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2579 49),(R Z4162 u106 106)⟩,⟨⟨Z905,(R (R Z5550 u63 63) u127 127),Z905,Z905⟩,⟨(R Z1788 u39 39),(R (R Z7676 u24 24) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u103 Z2829 103),(R (R (R Z4672 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5042,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),(R Z5798 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R Z2133 u106 106),Z3337⟩,⟨⟨(R u103 Z341 103),Z5233,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1402,(R (R Z6972 u24 24) u88 88),Z1402,Z1402⟩,(R u45 Z2383 45),Z3773⟩,⟨⟨Z564,(R (R Z5414 u63 63) u127 127),Z564,Z564⟩,⟨(R u93 Z1527 93),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u60 Z2646 60),Z4278⟩,⟨⟨Z934,Z5606,Z934,Z934⟩,Z1828,(R u113 Z2921 113),(R Z4777 u106 106)⟩⟩,⟨⟨⟨Z185,Z5092,Z185,Z185⟩,⟨(R u93 Z1286 93),(R (R Z5862 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2237 u108 108),Z3458⟩,⟨⟨Z406,(R (R Z5284 u63 63) u127 127),Z406,Z406⟩,⟨Z1421,(R (R Z7076 u16 16) u80 80),Z1421,Z1421⟩,(R u113 Z2506 113),Z3866⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5463 u63 63) u127 127),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2714 113),Z4414⟩,⟨⟨Z988,Z5648,Z988,Z988⟩,(R u109 (R u103 Z1899 103) 109),Z2990,Z4829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20470 ok20470)
