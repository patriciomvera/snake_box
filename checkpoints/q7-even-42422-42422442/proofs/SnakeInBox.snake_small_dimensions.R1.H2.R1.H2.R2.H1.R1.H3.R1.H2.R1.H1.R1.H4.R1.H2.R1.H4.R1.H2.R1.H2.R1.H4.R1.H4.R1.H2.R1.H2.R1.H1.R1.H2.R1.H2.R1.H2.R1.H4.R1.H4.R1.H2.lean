import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s31355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 57349) (lf 57349)) (node (lf 122056462221454) (lf 783709903281045528) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953575607) (lf 7674638242969750470664) (lf 12953575607) (lf 12953575607)) (node (lf 1827031) (lf 9076734923155465437220) (lf 1827031) (lf 1827031))) (node (node (lf 13356032135) (lf 3473755) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432230564) (lf 7527091324072197799966) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 48933166964745) (lf 7969732107153134878732) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 8707755012281399296048) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 1008889885857701912) (lf 11745222791) (lf 11745222791)) (node (lf 4362477615) (lf 810743595673223214) (lf 4362477615) (lf 4362477615)) (node (lf 936861435992506508) (lf 8781532962685419290638) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577896691) (lf 8560226106682844512324) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301511) (lf 900827140743299136) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 963875879145553984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 7969822184643240591382) (lf 122610110881943) (lf 122610110881943)) (node (lf 140753999085790) (lf 9076870055333542608976) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 1597575) (lf 3309881) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 9297978751853001097240) (lf 1400995) (lf 1400995)) (node (lf 141300197695665) (lf 7969876220142187741192) (lf 141300197695665) (lf 141300197695665)) (node (lf 843877) (lf 7969786164642314584102) (lf 843877) (lf 843877))) (node (node (lf 13490004101) (lf 3408241) (lf 13490004101) (lf 13490004101)) (node (lf 24741897609229) (lf 9298077834343338311710) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 8707745985290935238668) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 1153040263674527792) (lf 1925227) (lf 1925227))) (node (node (lf 114358739894408) (lf 918823944785068062) (lf 114358739894408) (lf 114358739894408)) (node (lf 16308936883) (lf 8265042160611307880494) (lf 16308936883) (lf 16308936883)) (node (lf 5436465229) (lf 9076861011850404134926) (lf 5436465229) (lf 5436465229)) (node (lf 7986896983) (lf 1153049061109858372) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551489900678) (lf 109964249645128) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719541) (lf 1135024762163740750) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 9076734915458884042774) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 1153056760107286632) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 1008889885857792024) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 8560226073697495678984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 7969930279830390702118) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 8264952087519248678956) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 1153051256375050252) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 8707746009480191049784) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1243006692703223812) (lf 864785697394393132) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134702322573461) (lf 8265006135112823734324) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990867) (lf 8560172037099036901396) (lf 1990867) (lf 1990867)) (node (lf 7986683961) (lf 8560262136579375169606) (lf 7986683961) (lf 7986683961))) (node (node (lf 31337759285257) (lf 1008923970718318659) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 7674476113383164837896) (lf 417835) (lf 417835)) (node (lf 119311441666201) (lf 7305703376888051138596) (lf 119311441666201) (lf 119311441666201)) (lf 3244303))) (node (node (node (lf 4764803079) (lf 3359055) (lf 4764803079) (lf 4764803079)) (node (lf 11879637129) (lf 7084333437505344225310) (lf 11879637129) (lf 11879637129)) (node (lf 118210990497927) (lf 8781713103371979554824) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 7674674293757002055728) (lf 15638241477) (lf 15638241477))) (node (node (lf 1679501) (lf 819738699561877528) (lf 1679501) (lf 1679501)) (node (lf 131403519221903) (lf 8265042159511796252716) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947140) (lf 7969741115451901263886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976913) (lf 8707836081472738623544) (lf 7449976913) (lf 7449976913))) (node (node (lf 12147925125) (lf 1135014320024813612) (lf 12147925125) (lf 12147925125)) (node (lf 65424633159703) (lf 9298023804341949300790) (lf 65424633159703) (lf 65424633159703)) (node (lf 134154513055892) (lf 6493992586751244533782) (lf 134154513055892) (lf 134154513055892)) (node (lf 14020088513050675216444) (lf 9076897071433748742214) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7969822186296669536392) (lf 9297870665461944008728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559221) (lf 8781325793804024987656) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 8560172045895129923620) (lf 1827019) (lf 1827019)) (lf 3309861)))) (node (node (node (node (lf 548869) (lf 3211569) (lf 548869) (lf 548869)) (node (lf 6509813785) (lf 6715425574329711493144) (lf 6509813785) (lf 6509813785)) (node (lf 12819292335) (lf 8781442887394336833544) (lf 12819292335) (lf 12819292335)) (node (lf 6510338137) (lf 1153040262869221412) (lf 6510338137) (lf 6510338137))) (node (node (lf 9740205143286557491204) (lf 3408225) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936280432214152) (lf 7527136360068471586846) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535120437257) (lf 1153012773467504652) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1153030368069730352) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 1134990677303123992) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11879702701) (lf 7084369475098456277038) (lf 11879702701) (lf 11879702701)) (node (lf 61028331806791) (lf 1153030365788028942) (lf 61028331806791) (lf 61028331806791)) (node (lf 1108019665060905138) (lf 9076734940747651481668) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118207768879239) (lf 105564055650368) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 9298122889031309770816) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 7674728322658879438870) (lf 135804116164807) (lf 135804116164807)) (node (lf 135255903944894) (lf 8781695132953935151192) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 7896071238244798824472) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231119024) (lf 9002893888271801679880) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 106994141370981130044981282) (lf 7674674288259443916838) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1646729) (lf 3252619) (lf 1646729) (lf 1646729)) (node (lf 59926672416781) (lf 8265105202209998159902) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906183) (lf 8707754992490189996044) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 1153049059767681072) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 86866653634590) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 1008901980485697582) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 7969669061156398088212) (lf 53331750395977) (lf 53331750395977)) (node (lf 13798700558169410289718) (lf 1153051260133146692) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13745439023113) (lf 963882476215304259) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 1062946277337956400) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973401673) (lf 1153040261929697302) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 1153055660864077932) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 9298167903037351002136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495621) (lf 9076734907762302648328) (lf 13490495621) (lf 13490495621)) (node (lf 1876069) (lf 9002947947960004640806) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3539325) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709976289488486540) (lf 7527091331768779194412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262138234951729288) (lf 7674521152677973508110) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1067481769849749676) (lf 7969885253729721565240) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268876947) (lf 900814488306475052) (lf 10268876947) (lf 10268876947)) (node (lf 6936804533563976614036) (lf 9298059832039456702516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564352197) (lf 8707754996888236507156) (lf 14564352197) (lf 14564352197)) (node (lf 7047159865) (lf 9076770970644182138950) (lf 7047159865) (lf 7047159865))) (node (node (lf 5973155865) (lf 1135030259721961539) (lf 5973155865) (lf 5973155865)) (node (lf 1548459) (lf 8707502788712033533960) (lf 1548459) (lf 1548459)) (node (lf 123709622395033) (lf 8707655926492527198244) (lf 123709622395033) (lf 123709622395033)) (lf 3277079))) (node (node (node (lf 2617434119) (lf 3539279) (lf 2617434119) (lf 2617434119)) (node (lf 15637733513) (lf 7895990176750040891422) (lf 15637733513) (lf 15637733513)) (node (lf 1035937878814244998) (lf 1153052355618258952) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 7305793455477668479024) (lf 15906676901) (lf 15906676901))) (node (node (lf 13758734477) (lf 878307490654584856) (lf 13758734477) (lf 13758734477)) (node (lf 105015105872015) (lf 8265060173910305767468) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 7305703364793423233038) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449747505) (lf 1153051259327840312) (lf 7449747505) (lf 7449747505))) (node (node (lf 47832447000599) (lf 1135002771931029550) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669491) (lf 8265060179407863906358) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 8707610882799672016918) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224719037) (lf 8707836094666878156880) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221203) (lf 7084324427007554584600) (lf 221203) (lf 221203)) (node (lf 12685058221) (lf 7305649318299359805448) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 1153029267752779812) (lf 8389402717) (lf 8389402717)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 158336117096472) (lf 810731501045317656) (lf 158336117096472) (lf 158336117096472)) (node (lf 1564847) (lf 7231952413996934955016) (lf 1564847) (lf 1564847)) (node (lf 123710025179345) (lf 8781713118765142343716) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1188989885655097348) (lf 3514795) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11611234443) (lf 9298023791147809767454) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 7674638245168773726220) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 8781587024572645507120) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879440521) (lf 878296495940796446) (lf 11879440521) (lf 11879440521)) (node (lf 12953460909) (lf 7527136368864564609070) (lf 12953460909) (lf 12953460909)) (node (lf 61028197523471) (lf 8781587005880947834894) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852564533) (lf 8781623064364780814404) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985488007) (lf 1008911876090257472) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558553) (lf 1008916274136858696) (lf 35737953558553) (lf 35737953558553)) (node (lf 122609976533143) (lf 8560181045397803286550) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304157438144) (lf 9076861052532334362712) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 900803493592891416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614467) (lf 7969885227341442498568) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 7674728331454972461094) (lf 1876163) (lf 1876163))) (node (node (lf 80396297311661228071944203) (lf 3424633) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90673421184014633310388236) (lf 783720898397323308) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107132035269) (lf 8707800028486463782924) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 1153051258790969392) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 1008893184392585246) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 9298167915131978907694) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 7674584206371291693076) (lf 14027432137) (lf 14027432137)) (node (lf 16577781943) (lf 1153056757691367492) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410071) (lf 1135019267223158860) (lf 3825410071) (lf 3825410071)) (node (lf 12953526425) (lf 1071986461069115419) (lf 12953526425) (lf 12953526425)) (node (lf 6510288921) (lf 9076861016248450646038) (lf 6510288921) (lf 6510288921)) (lf 3326217))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 12282290311) (lf 7084324430306089467934) (lf 12282290311) (lf 12282290311)) (node (lf 47834058006599) (lf 8781623031379431981064) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 8707836071577133973542) (lf 7852630117) (lf 7852630117))) (node (node (lf 11610988683) (lf 878288798956634136) (lf 11610988683) (lf 11610988683)) (node (lf 26941189316623) (lf 7527136367765052981292) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 6125057700878335901710) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 1153030368606601272) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 918841537910636588) (lf 10268876933) (lf 10268876933)) (node (lf 9002857885867424645268) (lf 963869282075787316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14161584277) (lf 9076734914359372414996) (lf 14161584277) (lf 14161584277)) (node (lf 1693418338057388088) (lf 9003056051943247773766) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 119307280507017) (lf 6641539518842936737816) (lf 119307280507017) (lf 119307280507017)) (node (lf 104466222563498) (lf 8559955857719852957704) (lf 104466222563498) (lf 104466222563498)) (node (lf 761931) (lf 1153018272636338212) (lf 761931) (lf 761931)) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3473751) (lf 10134560903) (lf 10134560903)) (node (lf 12416491657) (lf 7379508364282998194206) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453701) (lf 9002650696090946486284) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 8707746005082144538672) (lf 1892455) (lf 1892455))) (node (node (lf 43433863536651) (lf 900827138058944536) (lf 43433863536651) (lf 43433863536651)) (node (lf 8781505959783715651750) (lf 1135001672419491884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871749) (lf 7674674275065304383502) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047094321) (lf 7969885260326791331908) (lf 7047094321) (lf 7047094321))) (node (node (lf 84022336846697872777953286) (lf 918833285130903604) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 900825483825446976) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 7674638250666331865110) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754468896956) (lf 8707908152260916215888) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1540236) (lf 7895981166252251250712) (lf 1540236) (lf 1540236)) (node (lf 16980091053) (lf 8781388844198808289288) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 8707755005684329529380) (lf 6510338127) (lf 6510338127)) (lf 3375405)))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 7084369463003828371480) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 8707691939896383438856) (lf 4362543153) (lf 4362543153)) (node (lf 123709958062288) (lf 6789194543922755797030) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 10268778631) (lf 3342691) (lf 10268778631) (lf 10268778631)) (node (lf 8633859947400709554314) (lf 8265042151815214858270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877828) (lf 8707691942095406694412) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 860233) (lf 8560262124484747264048) (lf 860233) (lf 860233))) (node (node (lf 14026907785) (lf 864780749256523806) (lf 14026907785) (lf 14026907785)) (node (lf 1466419) (lf 9298023799943902789678) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 8781623034677966864398) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980549813) (lf 8707908145663846449220) (lf 16980549813) (lf 16980549813))) (node (node (lf 6715326495144419672198) (lf 1135014321366990912) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543157) (lf 1008918473160114252) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571222) (lf 7969930271034297679894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 9003074085033454960744) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 7896125281440327368728) (lf 15369412773) (lf 15369412773)) (node (lf 1663171) (lf 9002902895471056437256) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1153029267886997542) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 7084360466799689891884) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 8707908114877520871436) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501029) (lf 7305793459875714990136) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161207443) (lf 1135014319085289502) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 7379562419573154644020) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 7305739396888977145876) (lf 1728595) (lf 1728595)) (node (lf 7986913369) (lf 8781587036667273412678) (lf 7986913369) (lf 7986913369))) (node (node (lf 48932092846103) (lf 123156241842254) (lf 48932092846103) (lf 48932092846103)) (node (lf 499739) (lf 140753327054956) (lf 499739) (lf 499739)) (node (lf 14564384969) (lf 7674593222366639472676) (lf 14564384969) (lf 14564384969)) (lf 3244301))) (node (node (node (lf 1105927) (lf 3391821) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 7895981169550786134046) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768226848834) (lf 8707908112678497615880) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 9076861025044543668262) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155205) (lf 783709901133471768) (lf 1155205) (lf 1155205)) (node (lf 61026049777679) (lf 9298023798844391161900) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 8781388847497343172622) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943791) (lf 8781587028970692018232) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147957909) (lf 1008900880973979692) (lf 12147957909) (lf 12147957909)) (node (lf 65424767508519) (lf 7379562420672666271798) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443285653) (lf 8781695095570539806740) (lf 16443285653) (lf 16443285653)) (node (lf 2072701) (lf 9003074066341757288518) (lf 2072701) (lf 2072701))) (node (node (lf 119309428007061) (lf 7526983234382605828120) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389140541) (lf 6051207670890045292552) (lf 8389140541) (lf 8389140541)) (node (lf 1007699) (lf 1153022670682914852) (lf 1007699) (lf 1007699)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3211609) (lf 11208351879) (lf 11208351879)) (node (lf 15637881009) (lf 8264952079822667284510) (lf 15637881009) (lf 15637881009)) (node (lf 48933703852103) (lf 6789140486433576091660) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 1153029268558086192) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961593105864873598982) (lf 89620398850072) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8781505959233624260750) (lf 6715425586424339398702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 7674728318260832927758) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385142991847472) (lf 9002902928456405270596) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 84023517546408279781031942) (lf 1008906378532118582) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 918839882334961728) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 8781442895090918227990) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249001695) (lf 8781713142954398154832) (lf 17249001695) (lf 17249001695))) (node (node (lf 86441664369572064459407374) (lf 6715398552731947221016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 7674593206973476683784) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 8560226089090658467876) (lf 6375989279) (lf 6375989279)) (lf 3506477))))) (node (node (node (node (node (lf 90117) (lf 3506479) (lf 90117) (lf 90117)) (node (lf 122058542669974) (lf 7895990173451506008088) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953575599) (lf 7969786148149640167432) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 1153035864822644772) (lf 14967038111) (lf 14967038111))) (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 1044931881714614408) (lf 8264961087021922041886) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259986953) (lf 9002749775282748817420) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 8781541988576371720240) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745353871) (lf 1008913529116033048) (lf 11745353871) (lf 11745353871)) (node (lf 4362477613) (lf 7896017207143898185774) (lf 4362477613) (lf 4362477613)) (node (lf 1062963875027697804) (lf 1153029266276384782) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16443662515) (lf 8707800059272789360708) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985504407) (lf 918839888039215168) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 1008911876090347584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 8707691947592964833302) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753999085758) (lf 1153052360450097232) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 7379562404179991855128) (lf 1466531) (lf 1466531)) (node (lf 869299194305118384) (lf 8560172030501967134728) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 827459) (lf 8707655927592038826022) (lf 827459) (lf 827459))) (node (node (lf 10268778629) (lf 3457393) (lf 10268778629) (lf 10268778629)) (node (lf 33538393350181) (lf 963857187447881758) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311039013063) (lf 7674737324360576057356) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449976939) (lf 8707908134668730171440) (lf 7449976939) (lf 7449976939))) (node (node (lf 114361021612172) (lf 918821190502998046) (lf 114361021612172) (lf 114361021612172)) (node (lf 12282388627) (lf 9298059828740921819182) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 1153051256509267982) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986896951) (lf 8781713136357328388164) (lf 7986896951) (lf 7986896951))) (node (node (lf 7896026205551422750854) (lf 1008916274136809539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 1135030259721961550) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 8560262110191096102934) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 9076870070726705397868) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 1134990677303214104) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11953940559313576148996) (lf 8707800026287440527368) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990851) (lf 8560226090190170095654) (lf 1990851) (lf 1990851))) (node (node (lf 42334217674763) (lf 3441021) (lf 42334217674763) (lf 42334217674763)) (node (lf 6936768500368374268044) (lf 9297969755648862617644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443769540) (lf 7231790287708884205582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104127590605) (lf 8781532985775163473976) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182836929063844724740) (lf 864785690951942188) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 9298023803242437673012) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 8707745989688981749780) (lf 1728659) (lf 1728659)) (node (lf 7852597337) (lf 8707836089169320017990) (lf 7852597337) (lf 7852597337))) (node (node (lf 48929945329673) (lf 1008923977362178134) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558540946620442) (lf 7969624018563054534664) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272265) (lf 7674638258362913259556) (lf 15101272265) (lf 15101272265)) (lf 3195157))) (node (node (node (lf 1543626759) (lf 3408207) (lf 1543626759) (lf 1543626759)) (node (lf 15637815463) (lf 7379481342685233922078) (lf 15637815463) (lf 15637815463)) (node (lf 127008023044231) (lf 9003074032256896827400) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 8707691961886615994416) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758734477) (lf 864774695634100248) (lf 13758734477) (lf 13758734477)) (node (lf 96218744414351) (lf 9298059827641410191404) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 8707610878401625505806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976881) (lf 8707908139066776682552) (lf 7449976881) (lf 7449976881))) (node (node (lf 1237015) (lf 864786796906020910) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 900819986267308086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134154915709076) (lf 7674584207470803320854) (lf 134154915709076) (lf 134154915709076)) (node (lf 14020088513050138345532) (lf 1153055658313941062) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 972878684850667656) (lf 6420241640352802766872) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559213) (lf 1153003977105915912) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 8707745998485074772004) (lf 1728715) (lf 1728715)) (lf 3326245)))) (node (node (node (node (lf 90119) (lf 3244337) (lf 90119) (lf 90119)) (node (lf 6510092319) (lf 7084360455804573614104) (lf 6510092319) (lf 6510092319)) (node (lf 12819292319) (lf 9002803816279254106120) (lf 12819292319) (lf 12819292319)) (node (lf 6510321745) (lf 8707908128071660404772) (lf 6510321745) (lf 6510321745))) (node (node (lf 1188989884648439812) (lf 3440993) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1400875) (lf 864777995108745246) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 6789194529629104635916) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 7969930285327948841008) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722761) (lf 1135014318682636312) (lf 9597722761) (lf 9597722761)) (node (lf 12953460911) (lf 819750794927980590) (lf 12953460911) (lf 12953460911)) (node (lf 44535523106831) (lf 7969930266636251168782) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007157) (lf 1153035866970128452) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 963875879145463872) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558581) (lf 9298167925027583557696) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 8560172038198548529174) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050849) (lf 9076843038133824847960) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 8265006119719660945432) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620096901296) (lf 9076680864566774104072) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892581) (lf 8707691956389057855526) (lf 1892581) (lf 1892581))) (node (node (lf 13490135177) (lf 3277175) (lf 13490135177) (lf 13490135177)) (node (lf 33538124849165) (lf 9298122870339612098590) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502125705) (lf 9002902897670079692812) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 8781713125362212110384) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 963857187447791646) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1135002771931119662) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 8707538824106122330132) (lf 5436448841) (lf 5436448841)) (node (lf 16577880279) (lf 9003083072441500418116) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301653) (lf 1008918477656555596) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 972885277557686299) (lf 12416639129) (lf 12416639129)) (node (lf 48934106505241) (lf 8707908120375079010326) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 1153056760375722092) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 6420241643651337650206) (lf 12282355879) (lf 12282355879)) (node (lf 15369609413) (lf 1153035862943596552) (lf 15369609413) (lf 15369609413)) (node (lf 7852597349) (lf 9076734924254977064998) (lf 7852597349) (lf 7852597349))) (node (node (lf 1207006484530044938) (lf 3383707) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 8707709974640019669132) (lf 8264961094718503436332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769480) (lf 7969669057857863204878) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1135037413930401964) (lf 8560181064089500958776) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10268876947) (lf 900827139401121836) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424759972) (lf 7896125296833490157620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449555) (lf 9076689878363098628116) (lf 16443449555) (lf 16443449555)) (node (lf 1693418338862825560) (lf 1153040265150922822) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48932092846089) (lf 1135030264486920288) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564851) (lf 5534689829625983565832) (lf 1564851) (lf 1564851)) (node (lf 1008925627905540248) (lf 8781442902787499622436) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3359007))) (node (node (node (lf 4764917767) (lf 3359063) (lf 4764917767) (lf 4764917767)) (node (lf 12416589989) (lf 8264925058224903012382) (lf 12416589989) (lf 12416589989)) (node (lf 8486466154191170060422) (lf 1153055654153191432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 7674728336952530599984) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 900803493189935128) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 9298077842039919706156) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114897932) (lf 7674638246268285353998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315726417) (lf 1153052358839484472) (lf 7315726417) (lf 7315726417))) (node (node (lf 47830836371475) (lf 864790095440904244) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015777091751) (lf 8265105215404137693238) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254295) (lf 8781397859094644441110) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304224653501) (lf 8781623070961850581072) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12617678988) (lf 7379472332187444281368) (lf 12617678988) (lf 12617678988)) (node (lf 1548469) (lf 7674584199774221926408) (lf 1548469) (lf 1548469)) (node (lf 8389369933) (lf 7674737337554715590692) (lf 8389369933) (lf 8389369933)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 158336117375006) (lf 7896017195049270280216) (lf 158336117375006) (lf 158336117375006)) (node (lf 1564831) (lf 7305739390291907379208) (lf 1564831) (lf 1564831)) (node (lf 141302345490649) (lf 9076861023945032040484) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10268778631) (lf 3162467) (lf 10268778631) (lf 10268778631)) (node (lf 15772000427) (lf 7527172388865490616350) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 7969786150348663422988) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 9002947953457562779696) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026924169) (lf 783715955963707422) (lf 14026924169) (lf 14026924169)) (node (lf 1450157) (lf 864786791201767470) (lf 1450157) (lf 1450157)) (node (lf 100949364644900102929465414) (lf 9002947934765865107470) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980549875) (lf 9002983993249698086980) (lf 16980549875) (lf 16980549875))) (node (node (lf 118208171532423) (lf 1008913531800387648) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543159) (lf 1135017065582280776) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 8707754997987748134934) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 1153051261475323992) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 8265042148516679974936) (lf 12148121765) (lf 12148121765)) (node (lf 680003) (lf 8560181037701221892104) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 7969876236634862157862) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 7895990184446622285868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455598217) (lf 8781587004781436207116) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 1153052358302613552) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 7084369478396991160372) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206733) (lf 8707655917696434176020) (lf 15101206733) (lf 15101206733)) (node (lf 16577650871) (lf 7969930297422576746566) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972893719) (lf 1135019264605519939) (lf 5972893719) (lf 5972893719)) (node (lf 864792845495992472) (lf 1108015258624950299) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973286937) (lf 1153051257046138902) (lf 5973286937) (lf 5973286937)) (lf 3457291))) (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 7379472335485979164702) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630151028807) (lf 9002983960264349253640) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315693637) (lf 8781623047872106397734) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758472331) (lf 774708756306296856) (lf 13758472331) (lf 13758472331)) (node (lf 61026184060967) (lf 864785691690139692) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302214667) (lf 6493992582353198022670) (lf 5302214667) (lf 5302214667)) (node (lf 7449960495) (lf 7969930289725995352120) (lf 7449960495) (lf 7449960495))) (node (node (lf 12147957909) (lf 94563235029036) (lf 12147957909) (lf 12147957909)) (node (lf 1499191) (lf 1008905279020580916) (lf 1499191) (lf 1499191)) (node (lf 16443449541) (lf 8560262109091584475156) (lf 16443449541) (lf 16443449541)) (node (lf 1693417238545760312) (lf 9076843028238220197958) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 119309428007063) (lf 6715326495137909162008) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548349) (lf 8707529810309797806088) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 7231952429390097743908) (lf 761883) (lf 761883)) (lf 3178785))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (node (lf 15637880997) (lf 7527082316872943042590) (lf 15637880997) (lf 15637880997)) (node (lf 48933166964805) (lf 1152999579327774732) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 8781532981377116962864) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863667727) (lf 918823944382414872) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 8265105209906579554348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 112713566560397) (lf 8707691943194918322190) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385143260479568) (lf 8560181070686570725444) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 84023517438318590189256710) (lf 1008905279020490804) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669463) (lf 7896107289032050409536) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 7969786155846221561878) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140754468831420) (lf 8781695128555888640080) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 12617678988) (lf 8264916047727113371672) (lf 12617678988) (lf 12617678988)) (node (lf 2072765) (lf 1153011673687425032) (lf 2072765) (lf 2072765)) (node (lf 6510338079) (lf 9076689887159191650340) (lf 6510338079) (lf 6510338079)) (lf 3391789)))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 7379517368183718068248) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 1153022668803866632) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668568) (lf 7231916401692590342182) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 13490004103) (lf 3457387) (lf 13490004103) (lf 13490004103)) (node (lf 1417261) (lf 9298059819944828796958) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 7305793435686459179020) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 8707836077074692112432) (lf 15638257865) (lf 15638257865))) (node (node (lf 14027202701) (lf 864777994370547742) (lf 14027202701) (lf 14027202701)) (node (lf 3691421747) (lf 7527172397661583638574) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 8707908115977032499214) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 8781695121958818873412) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 918844280247222339) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 1135019264605536332) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 8560226081394077073430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3350935) (lf 9076861061328427384936) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 8265060162915189489688) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 9076689871766028861448) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 7674737338654227218470) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 7379508371979579588652) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 1153049057351761932) (lf 128107668971721) (lf 128107668971721)) (node (lf 8389501005) (lf 7674728341350577111096) (lf 8389501005) (lf 8389501005))) (node (node (lf 945853788350218387) (lf 783720904101576748) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 64324987297813) (lf 7527136372163099492404) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718232147) (lf 7969822183543728963604) (lf 7718232147) (lf 7718232147)) (node (lf 7986913337) (lf 9002947965552190685254) (lf 7986913337) (lf 7986913337))) (node (node (lf 1677893641) (lf 123151745400899) (lf 1677893641) (lf 1677893641)) (node (lf 1007677) (lf 6493884492663606050824) (lf 1007677) (lf 1007677)) (node (lf 14564384921) (lf 1153012775078117412) (lf 14564384921) (lf 14564384921)) (lf 3293453))) (node (node (node (lf 1006706695) (lf 3457357) (lf 1006706695) (lf 1006706695)) (node (lf 11208532105) (lf 8264916051025648255006) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 8781695088973470040072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 1153051258119880742) (lf 6778560549) (lf 6778560549))) (node (node (lf 11610988677) (lf 783715955561054232) (lf 11610988677) (lf 11610988677)) (node (lf 91277957943850287122169870) (lf 7527172396562072010796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 1153011674090078222) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 9002947957855609290808) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925125) (lf 1008913530458210348) (lf 12147925125) (lf 12147925125)) (node (lf 65424767508503) (lf 7527136373262611120182) (lf 65424767508503) (lf 65424767508503)) (node (lf 134154915823812) (lf 9076843000750429503508) (lf 134154915823812) (lf 134154915823812)) (node (lf 68727329366109) (lf 9076861042636729712710) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 828746454143238280) (lf 711652309242986520) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074925) (lf 7674521149379438624776) (lf 4094074925) (lf 4094074925)) (node (lf 614427) (lf 7305793448880598712356) (lf 614427) (lf 614427)) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3277145) (lf 13355835527) (lf 13355835527)) (node (lf 15637815433) (lf 9297969747952281223198) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874311) (lf 7231862344203410636812) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 7674737344151785357360) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480971) (lf 83568118751256) (lf 10671480971) (lf 10671480971)) (node (lf 1450033) (lf 7084360467899201519662) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 7969876223440722624526) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657384043480219696) (lf 9076689904751377694788) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 87421443301523) (lf 1008913531129298998) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 7896125303430559924288) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 9076590800270807924758) (lf 135804250415315) (lf 135804250415315)) (node (lf 17248936159) (lf 9003074071839315427408) (lf 17248936159) (lf 17248936159))) (node (node (lf 105014031999119) (lf 7084333434206809341976) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 8707610875103090622472) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 8707800041680603316260) (lf 15101321431) (lf 15101321431)) (lf 3522861))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 155653) (lf 155653)) (node (lf 122058542669966) (lf 8264925054926368129048) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953575583) (lf 8560081958509419560968) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 8560262117887677497380) (lf 1826975) (lf 1826975))) (node (node (lf 40133852209159) (lf 3318163) (lf 40133852209159) (lf 40133852209159)) (node (lf 1044936279761125512) (lf 9297978755151535980574) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933703852101) (lf 1153011673955860492) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 9002902917461288992816) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911371) (lf 1134990677302861848) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369129474381430828) (lf 8264952088618760306734) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1062962225558880396) (lf 7969885230639977381902) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880243) (lf 8781587035567761784900) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171548823) (lf 918839882200670272) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 1135012667535769664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 1153022669743390742) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753998954686) (lf 9076897076931306881104) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 7527136356769936703512) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 8707745983091911983112) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 827427) (lf 9076590809066900946982) (lf 827427) (lf 827427))) (node (node (lf 1253513) (lf 3482023) (lf 1253513) (lf 1253513)) (node (lf 26941055082509) (lf 1008893184392675358) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 7969885229540465754124) (lf 128107132035271) (lf 128107132035271)) (node (lf 109412288176133265261412394) (lf 8781695110963702595632) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 114361021612168) (lf 918841536971112478) (lf 114361021612168) (lf 114361021612168)) (node (lf 16308953267) (lf 8265060175009817395246) (lf 16308953267) (lf 16308953267)) (node (lf 5436465225) (lf 9076870019049658892302) (lf 5436465225) (lf 5436465225)) (node (lf 7986667575) (lf 9003074065242245660740) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 1135017065582231619) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 9298167937122211463254) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288983) (lf 8707836062781040951318) (lf 6510288983) (lf 6510288983)) (node (lf 3383707) (lf 1153052362329145452) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 8265105198911463276568) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940561512599404548) (lf 8781587002582412951560) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990819) (lf 8707800042780114944038) (lf 1990819) (lf 1990819))) (node (node (lf 1206988890263601156) (lf 3473789) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8707709976289488486564) (lf 7084369473998944649260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7969930299079227113608) (lf 6124994650483552600078) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1135037413930598604) (lf 1153029269094957112) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1243022085866012676) (lf 878307491996762156) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 134702591025301) (lf 900818886755680308) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 7674737328758622568468) (lf 16309215443) (lf 16309215443)) (node (lf 7852597305) (lf 8781623065464292442182) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825410057) (lf 1135024762163740739) (lf 3825410057) (lf 3825410057)) (node (lf 1564861) (lf 6051171642093026263048) (lf 1564861) (lf 1564861)) (node (lf 15101272217) (lf 7969786163542802956324) (lf 15101272217) (lf 15101272217)) (lf 3277077))) (node (node (node (lf 2617368583) (lf 3440975) (lf 2617368583) (lf 2617368583)) (node (lf 12416508041) (lf 7527055295275178770462) (lf 12416508041) (lf 12416508041)) (node (lf 1035945575462789314) (lf 9076861008551869251592) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 9076626843361478115376) (lf 16443613413) (lf 16443613413))) (node (node (lf 11610988677) (lf 864780748853870616) (lf 11610988677) (lf 11610988677)) (node (lf 131403384971431) (lf 918828887218683948) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827885064449117683724) (lf 1153012773601722382) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449944145) (lf 1153049060304551992) (lf 7449944145) (lf 7449944145))) (node (node (lf 30238650343447) (lf 107214061289518) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 8265042165009354391606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 8707601875600417259542) (lf 1761367) (lf 1761367)) (node (lf 114852565098911132447113276) (lf 1153056757825585222) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 972878684850651272) (lf 6641602569237720039448) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1581245) (lf 6125057697579801018376) (lf 1581245) (lf 1581245)) (node (lf 14899888330) (lf 8781532974780047196196) (lf 14899888330) (lf 14899888330)) (lf 3162407)))) (node (node (node (node (lf 155659) (lf 3309873) (lf 155659) (lf 155659)) (node (lf 6510092313) (lf 7379508360984463310872) (lf 6510092313) (lf 6510092313)) (node (lf 1564855) (lf 9076590792574226530312) (lf 1564855) (lf 1564855)) (node (lf 6510288977) (lf 8781695104366632828964) (lf 6510288977) (lf 6510288977))) (node (node (lf 9740205143286557491204) (lf 3473761) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154485291) (lf 7896071241543333707806) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 7231916387398939181068) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 8560226095687728234544) (lf 16040911047) (lf 16040911047))) (node (node (lf 11879440525) (lf 774708756708950046) (lf 11879440525) (lf 11879440525)) (node (lf 1450159) (lf 8264961095818015064110) (lf 1450159) (lf 1450159)) (node (lf 61028331806735) (lf 8560226076996030562318) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852679221) (lf 8560262135479863541828) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615985488019) (lf 1008911876090232867) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813337) (lf 8265060189303468556360) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164759) (lf 8707745990788493377558) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249050817) (lf 1153049062452035672) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927599370608674) (lf 9298023787849274884120) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 565315) (lf 1153029265873731592) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1153022670817132582) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 9298167906335885885470) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1153030365653811212) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 9003074054247129382960) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 963877533244899358) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579237) (lf 8265105211006091182126) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223437) (lf 1153003977911222292) (lf 6510223437) (lf 6510223437)) (node (lf 16577880247) (lf 1153052359644790852) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945346069) (lf 1008918473160097859) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526453) (lf 972885279906660420) (lf 12953526453) (lf 12953526453)) (node (lf 5973401625) (lf 9076843001849941131286) (lf 5973401625) (lf 5973401625)) (lf 3260681))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 11745419399) (lf 6641602572536254922782) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 8560262102494514708488) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1153035864956862502) (lf 7047258181) (lf 7047258181))) (node (node (lf 1207006484530044932) (lf 734173610880778264) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 8707709976289488437388) (lf 9297978762848117375020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262142083443753096) (lf 8707538820807587446798) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9298226494919463764140) (lf 8707755016679445807160) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925139) (lf 918828892922937388) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 8265060178308352278580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564352149) (lf 8560226080294565445652) (lf 14564352149) (lf 14564352149)) (node (lf 1693418338862825528) (lf 8707908146763358076998) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 84122774184073) (lf 6346391613663047041048) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 6789068426640514777096) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 9002803831672416895012) (lf 778333) (lf 778333)) (lf 3473695))) (node (node (node (lf 4765048839) (lf 3408215) (lf 4765048839) (lf 4765048839)) (node (lf 11879620745) (lf 9297942726354516951070) (lf 11879620745) (lf 11879620745)) (node (lf 1035945575395639430) (lf 1153056753664835592) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 7969876242132420296752) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 900809545872900120) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384938639) (lf 963864884029276204) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 7969786151448175050766) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315726385) (lf 1153055657374416952) (lf 7315726385) (lf 7315726385))) (node (node (lf 47832446984211) (lf 864790088998453300) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505339063) (lf 9298167919530025418806) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426781003799) (lf 6789194535126662774806) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664527037) (lf 9076770976141740277840) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1212556) (lf 7527046284777389129752) (lf 1212556) (lf 1212556)) (node (lf 16980091061) (lf 7969732104954111623176) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 7969885242734605287460) (lf 1826911) (lf 1826911)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 1297089473536049176) (lf 8264952076524132401176) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1581121) (lf 7674674271766769500168) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 1153051257985663012) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1122439) (lf 3195235) (lf 1122439) (lf 1122439)) (node (lf 11745452171) (lf 900806792127774750) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 9002803818478277361676) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 9076734929752535203888) (lf 15503777959) (lf 15503777959))) (node (node (lf 14027202703) (lf 810737553727979550) (lf 14027202703) (lf 14027202703)) (node (lf 12953460909) (lf 7896071250339426730030) (lf 12953460909) (lf 12953460909)) (node (lf 100948774286038799349235726) (lf 8560262105793049591822) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662517) (lf 9076770969544670511172) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782210711) (lf 1135012670153392192) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655833) (lf 8265105225299742343240) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 9076689879462610255894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 1153052360986968152) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 9298059816646293913624) (lf 11611185285) (lf 11611185285)) (node (lf 1614019) (lf 8707754990291166740488) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 8560172046994641551398) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3473785) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 8264925065921484406828) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906181) (lf 8560262104693537964044) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742797) (lf 1153055656837546032) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161191059) (lf 1134996726899245086) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 7379517383576880857140) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 1153018271562596372) (lf 15101206729) (lf 15101206729)) (node (lf 1112522164304265398) (lf 8560226107782356140102) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759301641) (lf 1135019269370642508) (lf 31337759301641) (lf 31337759301641)) (node (lf 499763) (lf 1108015258960576620) (lf 499763) (lf 499763)) (node (lf 12691792317210438467608) (lf 1153052356557783062) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178765))) (node (node (node (lf 13221798021) (lf 3539273) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 7527046288075924013086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 9076770936559321677832) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693605) (lf 8707908129171172032550) (lf 7315693605) (lf 7315693605))) (node (node (lf 11610988683) (lf 774702703288090648) (lf 11610988683) (lf 11610988683)) (node (lf 61026184060943) (lf 7896071249239915102252) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 7674584203072756809742) (lf 15772262603) (lf 15772262603)) (node (lf 7449731119) (lf 8560226100085774745656) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253525) (lf 963864884029186092) (lf 1253525) (lf 1253525)) (node (lf 34638441930791) (lf 9298122882434240004148) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564237461) (lf 8781623037976501747732) (lf 14564237461) (lf 14564237461)) (node (lf 1024123) (lf 1153049061244076102) (lf 1024123) (lf 1024123))) (node (node (lf 101715094446217) (lf 7084261376612771282968) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575925) (lf 8781316786604770230280) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 7674674287159932289060) (lf 778315) (lf 778315)) (lf 3211553))) (node (node (node (lf 13355786375) (lf 3539287) (lf 13355786375) (lf 13355786375)) (node (lf 15637717129) (lf 810734799580200990) (lf 15637717129) (lf 15637717129)) (node (lf 57729259987013) (lf 7969669056758351577100) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 9002893910262034235440) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448981879698046982) (lf 918817891968114712) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8781505959783715651726) (lf 9298122878036193493036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871693) (lf 1153022669206519822) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260479536) (lf 8707755023276515573828) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 84023517546404981246148614) (lf 1008913530995081268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418983) (lf 8265042170506912530496) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 8560081966206000955414) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104597409980) (lf 9003056057440805912656) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1302559) (lf 9297933715856727310360) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 6494001586253917896712) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 1153030367264423972) (lf 6376054863) (lf 6376054863)) (lf 3440941)))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 7527091320773662916632) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 7305793433487435923464) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668560) (lf 7305703377987562766374) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 10268778629) (lf 3285391) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131685) (lf 7896125284738862252062) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502125765) (lf 7674728317161321299980) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241481) (lf 8781623053369664536624) (lf 15638241481) (lf 15638241481))) (node (node (lf 14027202697) (lf 878307491057238046) (lf 14027202697) (lf 14027202697)) (node (lf 12282405043) (lf 900815588220796974) (lf 12282405043) (lf 12282405043)) (node (lf 44535523156041) (lf 1153049057485979662) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135041812513980596) (lf 9003056050843736145988) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026205551489900690) (lf 918844288233209928) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543129) (lf 9298122895628379537484) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061472918) (lf 8707800033984021921814) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3416479) (lf 1153051262549065832) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 9298077831044803428376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1153030365385375752) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 7969885243834116915238) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577741) (lf 7527082324569524437036) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013001) (lf 8781713105571002810380) (lf 119311039013001) (lf 119311039013001)) (node (lf 8389500973) (lf 7969876246530466807864) (lf 8389500973) (lf 8389500973))) (node (node (lf 1220629) (lf 810742501865848876) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 864790089736650804) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839151123) (lf 7305793440084505690132) (lf 5839151123) (lf 5839151123)) (node (lf 7986815065) (lf 9076734941847163109446) (lf 7986815065) (lf 7986815065))) (node (node (lf 3825410069) (lf 123158389325902) (lf 3825410069) (lf 3825410069)) (node (lf 516147) (lf 7231754255613330292744) (lf 516147) (lf 516147)) (node (lf 123709622509769) (lf 6789194542823244169252) (lf 123709622509769) (lf 123709622509769)) (lf 3162383))) (node (node (node (lf 1543577607) (lf 3490125) (lf 1543577607) (lf 1543577607)) (node (lf 15637733541) (lf 9297933719155262193694) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821732469624815622) (lf 9076842994153359736840) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 1153052357631524902) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758472325) (lf 810737553325326360) (lf 13758472325) (lf 13758472325)) (node (lf 97318524477583) (lf 900814488709169196) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 7231871352502177021966) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 9076734934150581715000) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220741) (lf 1135001675037114412) (lf 1220741) (lf 1220741)) (node (lf 30239992635415) (lf 864791189248278582) (lf 30239992635415) (lf 30239992635415)) (node (lf 118761350267028) (lf 9076861015148939018260) (lf 118761350267028) (lf 118761350267028)) (node (lf 14020088513050675347548) (lf 1153051260267364422) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 972861642219094152) (lf 7895918115857467949080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107765) (lf 7969669054559328321544) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608356753915930) (lf 7674728330355460833316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227941))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 15637880969) (lf 7084369466302363254814) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453641) (lf 7305649320498383061004) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 7969885249331675054128) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222795) (lf 963853888912908312) (lf 11745222795) (lf 11745222795)) (node (lf 35737416622125) (lf 7379508373079091216430) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 8560172033800502018062) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 1153030369411907652) (lf 1990771) (lf 1990771))) (node (node (lf 100615582834835) (lf 900825489529700416) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 8265060184905422045248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 1153018271696814102) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248936127) (lf 9076861048134287851600) (lf 17248936127) (lf 17248936127))) (node (node (lf 122606218043535) (lf 7379481339386699038744) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 7231916385199915925512) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 8781587017975575740452) (lf 1843423) (lf 1843423)) (lf 3359023))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 286725) (lf 286725)) (node (lf 4362330137) (lf 9297942723055982067736) (lf 4362330137) (lf 4362330137)) (node (lf 1581247) (lf 8707655911099364409352) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 8707836070477622345764) (lf 1843297) (lf 1843297))) (node (node (lf 1188963496369373188) (lf 3375457) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1044936280432230536) (lf 7379562407478526738462) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874309) (lf 9002758782482003574796) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 9076689893756261417008) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911367) (lf 1134996726496591896) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702701) (lf 9297969756748374245422) (lf 11879702701) (lf 11879702701)) (node (lf 1062963875027648652) (lf 8707754993589701623822) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16309182643) (lf 9002947964452679057476) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834823) (lf 918841539252813888) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 8265105220901695832128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 7305793441184017317910) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753462083774) (lf 8707908156658962727000) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1597579) (lf 3473723) (lf 1597579) (lf 1597579)) (node (lf 29140078338053) (lf 864774696573861912) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620231151792) (lf 8781532959386884407304) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 843843) (lf 1153018272770555942) (lf 843843) (lf 843843))) (node (node (lf 13490135177) (lf 3539313) (lf 13490135177) (lf 13490135177)) (node (lf 59926672416805) (lf 1134993975838097438) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 8560181039900245147660) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 9076843016143592292400) (lf 16040960235) (lf 16040960235))) (node (node (lf 114361021595784) (lf 89620801503262) (lf 114361021595784) (lf 114361021595784)) (node (lf 16308920467) (lf 963865983540903982) (lf 16308920467) (lf 16308920467)) (node (lf 6510223439) (lf 1153052356020912142) (lf 6510223439) (lf 6510223439)) (node (lf 65428660084791) (lf 9076861041537218084932) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1677910037) (lf 112163272900684) (lf 1677910037) (lf 1677910037)) (node (lf 12953526455) (lf 1062946276330831899) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348761) (lf 8781623039076013375510) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 9076897092324469669996) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 9298122867041077215256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758963909) (lf 9002947931467330224136) (lf 13758963909) (lf 13758963909)) (node (lf 8929278100447367282850) (lf 8781587019075087368230) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1207006482449645572) (lf 3506557) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8707655931444491223180) (lf 7379517379178834346028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560226109437932765320) (lf 6493929531958414721038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135037413930598572) (lf 7674737348549831868472) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1243022086067363844) (lf 900814494413422636) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 134702322458773) (lf 8265042163909842763828) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 8560181044298291658772) (lf 14430134419) (lf 14430134419)) (node (lf 7852466233) (lf 9002983994349209714758) (lf 7852466233) (lf 7852466233))) (node (node (lf 5972893705) (lf 1135030262339436640) (lf 5972893705) (lf 5972893705)) (node (lf 1548467) (lf 6493893499862860808200) (lf 1548467) (lf 1548467)) (node (lf 14564270233) (lf 8560081973902582349860) (lf 14564270233) (lf 14564270233)) (lf 3162391))) (node (node (node (lf 4764852231) (lf 3457359) (lf 4764852231) (lf 4764852231)) (node (lf 15637880999) (lf 783713201815928862) (lf 15637880999) (lf 15637880999)) (node (lf 963880284776317062) (lf 1153051256106614792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676933) (lf 1153022671488221232) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758472325) (lf 864774695835664408) (lf 13758472325) (lf 13758472325)) (node (lf 131403384971407) (lf 7896125292435443646508) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 7231916388498450808846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944113) (lf 9076861034940148318264) (lf 7449944113) (lf 7449944113))) (node (node (lf 47830836387863) (lf 1008901984982138926) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957911) (lf 9298059833138968330294) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 6494001593950499291158) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304224719085) (lf 8560262142076933308496) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 253979) (lf 6715389545532692463640) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 6493992579054663139336) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 9076680879959936892964) (lf 6510321741) (lf 6510321741)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 158333969612824) (lf 7527082313574408159256) (lf 158333969612824) (lf 158333969612824)) (node (lf 12819226783) (lf 1153018270757289992) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 1153049058962374692) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1188989885655097350) (lf 3490145) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11745468587) (lf 8265006123018195828766) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 7305703363693911605260) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 8707800048277673082928) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026924173) (lf 774706001822973982) (lf 14026924173) (lf 14026924173)) (node (lf 12953460911) (lf 7379562416274619760686) (lf 12953460911) (lf 12953460911)) (node (lf 52232104501263) (lf 8707800029585975410702) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566517) (lf 8707836088069808390212) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 1008911880586788928) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 9298077857433082495048) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 7674737329858134196246) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248821441) (lf 8781713147352444665944) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 7527172385566955733016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 7674737322161552801800) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 7305793449980110340134) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 7527055302971760164908) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311039013061) (lf 8560226075896518934540) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 9076861030542101807152) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570207763) (lf 1008895937332641822) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864371) (lf 9298122879135705120814) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085556937) (lf 6493992585651732906004) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781975) (lf 1153055658179723332) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910025) (lf 1008918479804039244) (lf 1677910025) (lf 1677910025)) (node (lf 12416622745) (lf 140750642700356) (lf 12416622745) (lf 12416622745)) (node (lf 6510288969) (lf 8781713111068560949270) (lf 6510288969) (lf 6510288969)) (lf 3293449))) (node (node (node (lf 13221601413) (lf 3408201) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 6715389548831227346974) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 8707836055084459556872) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 8560262118987189125158) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155211) (lf 711652308504789016) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 7379562415175108132908) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 8781325797102559870990) (lf 1663051) (lf 1663051)) (node (lf 1135037413527748780) (lf 9076689898154307928120) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1220755) (lf 918828887084392492) (lf 1220755) (lf 1220755)) (node (lf 9002839869819446395028) (lf 9298077846437966217268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443400389) (lf 8781587009179482718228) (lf 16443400389) (lf 16443400389)) (node (lf 1693418338862694456) (lf 8781695123058330501190) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 101715094462613) (lf 6420178589958019465240) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 7969660047360073564168) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 9076590807967389319204) (lf 761939) (lf 761939)) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (node (lf 15637815461) (lf 7084360459103108497438) (lf 15637815461) (lf 15637815461)) (node (lf 1646665) (lf 7969633027961332547596) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 8560172052492199690288) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794827) (lf 900803493190197272) (lf 43432789794827) (lf 43432789794827)) (node (lf 7010555477762724118670) (lf 1008900880974069804) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 1153018271159943182) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315529777) (lf 7674737355146901635140) (lf 7315529777) (lf 7315529777))) (node (node (lf 47832447049751) (lf 900818886352986164) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 7527172407557188288576) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 7305703369191469744150) (lf 65426780905495) (lf 65426780905495)) (node (lf 140754468897004) (lf 1153040265822011472) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 1540244) (lf 774702704026288152) (lf 1540244) (lf 1540244)) (node (lf 1548461) (lf 8707601867903835865096) (lf 1548461) (lf 1548461)) (node (lf 6510338135) (lf 8560181053094384680996) (lf 6510338135) (lf 6510338135)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 158336117375000) (lf 9297969744653746339864) (lf 158336117375000) (lf 158336117375000)) (node (lf 4362592305) (lf 7969822176946659196936) (lf 4362592305) (lf 4362592305)) (node (lf 141302345441489) (lf 1153052357497307172) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13490004103) (lf 3309923) (lf 13490004103) (lf 13490004103)) (node (lf 15772016811) (lf 7896107270340352737310) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 1153018271025725452) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 1153035865627951152) (lf 1908841) (lf 1908841))) (node (node (lf 11879424137) (lf 810734798842003486) (lf 11879424137) (lf 11879424137)) (node (lf 1581233) (lf 8265006131814288850990) (lf 1581233) (lf 1581233)) (node (lf 100949364644900102929465358) (lf 8707836058382994440206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549861) (lf 1153040265016705092) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782145159) (lf 1135012667535679552) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542169) (lf 9298167929425630068808) (lf 35737953542169) (lf 35737953542169)) (node (lf 8191327264458147414166) (lf 1153030366324899862) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3219847) (lf 8781713156148537688168) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 918817892102406168) (lf 12148056197) (lf 12148056197)) (node (lf 1630403) (lf 8781541966586139164680) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 8707745999584586399782) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 9297942734051098345516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119310502109321) (lf 8707836057283482812428) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742765) (lf 1153056756349190192) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013723795) (lf 1134993975838007326) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 8264961099116549947444) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 7231952420594004721684) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913385) (lf 8707800060372300988486) (lf 7986913385) (lf 7986913385))) (node (node (lf 48929945346057) (lf 117653516173379) (lf 48929945346057) (lf 48929945346057)) (node (lf 499755) (lf 140753326931995) (lf 499755) (lf 499755)) (node (lf 15101272279) (lf 6494001601647080685604) (lf 15101272279) (lf 15101272279)) (lf 3195149))) (node (node (node (lf 7231862348606289805445) (lf 3375437) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 774706002561171486) (lf 11879637157) (lf 11879637157)) (node (lf 47834057990151) (lf 1153040260990173192) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 8781713119864653971494) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758472331) (lf 878296495538143256) (lf 13758472331) (lf 13758472331)) (node (lf 34637770711055) (lf 8265006130714777223212) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 7969732108252646506510) (lf 13758980235) (lf 13758980235)) (node (lf 61030076637231) (lf 8707800052675719594040) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10268876933) (lf 1008900885470511148) (lf 10268876933) (lf 10268876933)) (node (lf 31339772698647) (lf 9298167918430513791028) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443449493) (lf 8707908119275567382548) (lf 16443449493) (lf 16443449493)) (node (lf 1007723) (lf 8781713137456840015942) (lf 1007723) (lf 1007723))) (node (node (lf 119307280490633) (lf 7379409281792660979736) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575917) (lf 1153002877594271752) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 8707691955289546227748) (lf 680011) (lf 680011)) (lf 3244321))) (node (node (node (lf 10134610055) (lf 3178841) (lf 10134610055) (lf 10134610055)) (node (lf 12416589961) (lf 7896017198347805163550) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 6493992581253686394892) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 9076680886557006659632) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961593105863866925062) (lf 918841536568459288) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8781505959783715618958) (lf 9298167914032467279916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323589) (lf 7305793436785970806798) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657385143260282928) (lf 8781541999571487998020) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 84023517546408279848181766) (lf 1135006070465912884) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968418967) (lf 9298059838636526469184) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215052822) (lf 8707655918795945803798) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249001711) (lf 9076843033735778336848) (lf 17249001711) (lf 17249001711))) (node (node (lf 2080563215) (lf 6641611576436974796824) (lf 2080563215) (lf 2080563215)) (node (lf 4362592303) (lf 7231871349203642138632) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 7969930278730879074340) (lf 6376054815) (lf 6376054815)) (lf 3457325)))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 8264961083723387158552) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 7674728314962298044424) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589619408) (lf 7674638259462424887334) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 1122437) (lf 3375473) (lf 1122437) (lf 1122437)) (node (lf 26941055131661) (lf 8265060166213724373022) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 8560172032700990390284) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 9076770958549554233392) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96766553849992) (lf 900806791725080606) (lf 96766553849992) (lf 96766553849992)) (node (lf 12148170899) (lf 7896107279136445759534) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412365) (lf 8781713106670514438158) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023543) (lf 9076843027138708570180) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 109956397858883) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511056563710617616408) (lf 9298167931624653324364) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9076798001593970114710) (lf 8781587010278994346006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 1153052362060709992) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 963853888912998424) (lf 1368103) (lf 1368103)) (node (lf 11953832472922519257092) (lf 7969930263337716285448) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925315) (lf 8707755006783841157158) (lf 1925315) (lf 1925315))) (node (node (lf 909820592747806859) (lf 3391869) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130304812884133) (lf 7896017206044386557996) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 9076861010750892507148) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 8560172056890246201400) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182836929063844724740) (lf 810742495423397932) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 7896071253637961613364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761491) (lf 7674728321559367811092) (lf 1761491) (lf 1761491)) (node (lf 7986815033) (lf 1153035867104346182) (lf 7986815033) (lf 7986815033))) (node (node (lf 5972893717) (lf 138546787237955) (lf 5972893717) (lf 5972893717)) (node (lf 516139) (lf 7305541231908302716936) (lf 516139) (lf 516139)) (node (lf 123709622509721) (lf 7231916400593078714404) (lf 123709622509721) (lf 123709622509721)) (lf 3211535))) (node (node (node (lf 2617319431) (lf 3539277) (lf 2617319431) (lf 2617319431)) (node (lf 12416589991) (lf 6641611579735509680158) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768159698950) (lf 1153049057083326472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 7231952435987167510576) (lf 16443580645) (lf 16443580645))) (node (node (lf 1417357) (lf 810731500307120152) (lf 1417357) (lf 1417357)) (node (lf 131403519221927) (lf 7896107278036934131756) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 7674593210272011567118) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976937) (lf 8560262128882793775160) (lf 7449976937) (lf 7449976937))) (node (node (lf 1482901) (lf 1135001672419401772) (lf 1482901) (lf 1482901)) (node (lf 34638307581975) (lf 8265006136212335362102) (lf 34638307581975) (lf 34638307581975)) (node (lf 134154915823764) (lf 1153051256911921172) (lf 134154915823764) (lf 134154915823764)) (node (lf 14020088513050675347516) (lf 1153052359779008582) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 972878684850667668) (lf 8264852997332330070040) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389107757) (lf 8707538817509052563464) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 7969876235535350530084) (lf 1827027) (lf 1827027)) (lf 3260709))) (node (node (node (lf 13355901063) (lf 3391835) (lf 13355901063) (lf 13355901063)) (node (lf 828759099600830600) (lf 7379517371482252951582) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333745223) (lf 7674584201973245181964) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 8560181059691454447664) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480967) (lf 1008895936929988632) (lf 10671480967) (lf 10671480967)) (node (lf 3288719405) (lf 7527082325669036064814) (lf 3288719405) (lf 3288719405)) (node (lf 1062963875027697860) (lf 8707745986390446866446) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7986913395) (lf 7969930296323065118788) (lf 7986913395) (lf 7986913395))) (node (node (lf 118207768879251) (lf 900825483422752832) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 9298077853035035983936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 7674674279463350894614) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577847519) (lf 1153051260938453072) (lf 16577847519) (lf 16577847519))) (node (node (lf 104464276177038) (lf 7527055291976643887128) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228243487) (lf 7305703361494888349704) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 9002947946860493013028) (lf 15101321375) (lf 15101321375)) (lf 3408175))))))
set_option maxRecDepth 524288 in
private def p31355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc6ee84b51bee11bc885c1c7011d44261698244a20f086c33b8628a20b10b418286e3053637ec701876722071b2c880c4db087d1676216865708850ba6127824b098a132c330826305c7370c5f582cf08de127c25a8deb1bee10bc03081cb0b3a37f433c8419011e1ec43d7882b110a2134406845d21320c142b285670a221b8c14d8e0119aa37ec701873505d20b8c31e87050d8e1dac1e8459d97d637dc0e58061086a087c04787b1105621345f58061085e37dc880845d0cfa1672880cdf70ace1676700859d0e021d1c6ff459d8db2191a2cdc59b0bbe167287fc081202d43f62dd90fb8a7e166287cc7010cd6191a002c05d02ea001404650f7835e023287ac36121bd43ce3a487431baa0d146ff50db806a00c463f4173885e11740b990db109143c633e856f08b943be44287ae870b1a4403a846a87070e0c1e58384a1db018c0fb8172a0bf086482f50df8436437a875c21b05a2091407a90e98fd2439e45487c0a1cb161423550e38022066a870c21b048a424404650df8cee01a41234465886e119286ec21b025606ac1ab824702ea1fac86dc89d0f910d4603d8468869f0d441e3834ea1b317ec30c50d782aa157a86ac58308c9434e29786cea1a312c4330869e95870f641ea83d7158506862068784833b068400e819c8d9f170c30c46cb8d9e18b436550cf878a1e2c3c350cd918a1fde45287f68ff720dc3fd50cb851a0b6a337c66f047943261bd83730501431e2a885e4a18b1c0438e50c38e0219ac38e50c1878a0db62ff820486d30db41b483d0a17f102c2078254a17b10241be50bb8262066a85cc41303fd1f6e10d9099108e212c45d88850fb61fb4118838f048d08be10c803b055a08ba85bc15f069942d6059802ca167181410250b19d1e3a4436f8e8ca0f30c6c1e1907911793f6e7ed85e4a15f181410150ad829e07ba855c69304a942a62fe8618a14f101c2134829878620dc41450a58ab207ba851c5ff0c311c262a08708a1434214047508780c2421a84fc359048d427616786dca1371a0484cc42f08b5425e21a844d0026136284ac21b035e0d840439093848e424641a87a6a11f022c846c7db211722ec3d4480b9152202a844c5490bc9420e84090830115421e217845b01164216422908391721e9a7ddc7551f754206217821b0fca2114123872508b941fe25a869ea0fb19943b3907b8d8a3ec436350799196208a83bc5c30f2141d61fb841a9163230c3a7879f8f3e22c2839c3d90ebd41c62f4875ca0df10b42204459885e1162836c8b9108941ae10c822e8ebf1d543af475d8eaa1d72834c75507ba1d7a833c6830d3d4196216864d090e1102831c7b90fb9418636e828f07a1417e19a864f007e08c282ec7190ee1416e2098202a0b3181420987869f87102c7e15057888e140282ac6010e661e12829c7170e26191a827c3df0d821d8a2e8c4070bfa1e3c3c2868b07ce1dcc353842a89d717f482744e589ca174427550518bd61aec7dd504f8f1e4136203878688571dc43b987010cca191a214c42b078a10a23cbc00f0f2e1e52825c6ad09b1412603f84370b261a4423650418b264102823c4110f114116327822ea04710dc8115043881a1e0a820c37b205540fe348903d8e020dcc39a503b863a0dfa81cc131033d207e44e881ea05310dc8145037886a087402a802ca06b14fc2f25033893e4092818c8bb0f8540be3378055089921064428840a05b22ec3ed502b8e021cd2814c5850946119a813c4a5204b1a1c80f50238b0a128c23547e382660f423cdc79b0fc521ee44e887aa04310dc233501f886e11a280bc437202d40762f985f915dd1f363d087cca037401445e501984aa1a3c3498788a02f1a542345015843e09520ccc1370331404e0988198a0230fbc7d7486190c2232c443500f82ba053c016500d886e11b2805c4370d2a11b2804c21f0d2a0952803c3e5084d1ee645487b8a00b232c430483f907e1f1644e87c490d722ec41d4867919621aa3d0c7a110cd1fce46087f290e72244439486f8f3e21ba801c87311222062800c3e503e13ffe42088850fc121e641d88bb10f13ff61f981f09ff71c3c1ee87609ff31a9c3634ff7902622cc4614ff5851e0bc27f9c6850d3d3fc632f871d0c6e1a7a451c7a111453fbe1f184229fdb088411183d09fd70a3c1644fe98fca22e441c4fe789ae17927f2cfb708353f8e11983e905853f861ec83d715c53f7e1f58fdd82be07ba7edc1390405204646088109fb310e421d85e49faf0f641fc83030d7a3f427eac6bd05653f4e14783e907a13f463aa83990e1e106c3af8fb79f7220ba45fc3990e1e1e763aa86bd0ebe22fc46188c50f3a1e7c3d0882f10261fdc20d83bd077e0cfc15987a5827a03040f645cd8eaa0f7c35e86f7113e22843d2879d10c222fc3b185cd1f6d3f3e1ce839914193f364eb8a711f970fac0a981ee9f9305540f64fc786360d927e2c3ab03c53f0e0c182029f83197c34f48938fb220d645c87e48f471e8c41a48058f4620123c9c793112618a2400c8a510011ff646587fc9f7f04c40164fbd8a7e157a7ddc6f70ec622847dcc8c1117d1f2e46587ca8f9f22443e74fb78ba2145a7dac3ad07c2108a7d9c3e905893ec60748cb187de07c2648ccb119221b8c6594faf82aa07ba7d6c63d0c6a080c0c281830e691be618086d50df1) (ReplayFast.packedGroup 6 0x87c310845d0aca1ebc442880d0f5222ec41d86510c92195c6ff907704aa0b3c20c9105060a37f414d86a705d60b94363876d0ece0f443c281370c0a068a83bc0612266022c3d7888510421ea445d883b0ca2099c6ea91330c921a7c0e283530cae37fc32486231c061d9c475863d22021b12475c7670e3a41dc1958415073d0ba66f586510c92454c6fb82e91b72455c6ea88eb1bba10d4030864904f2370c8a7808b005e436c27e910d0899453e31286210f5e22143f68245059e453a475c061006e195c04588eb1bfd455e8a991291bed0ba689e821f1bee37ac030808305d1454e03086490c461884899908701161ea43d887af0f4e22ec415888511721e5442687ed0f8e11742b291531b72449c3809156a2a744f4899864922a6455e6ff865722ab41fc6ee51538c4a188c380873506a6092c1bd8d63036a03bc09591258aae34c2328cdfb0ca6377421a86510d0e4492328c6211bd6018432890838d121a146dc8e01221644cc841465180c237ec3298ddd0ca237fc324907f1bee452c3d8882b109a446c70088eb8e0223aa8a5c1c7000123ae31186210f621ebc4158885109a1fb422e91270aca15a44758db8a0ef1d9c83b512f868a1b5e0dd8d3085c737e417186d70e4237dc8978e01229637541338db90436017c33f85910f5e22143f6824522a30b3c34382791b86453e169913f1bf9453610d805f213f19fc84f514b8e4237dc89791478e823802048c6a70d91023e20883d08003023c0008090a25f1c846fb8687086e451c6dc805f0b221ea445d883b228a44ba8a4c49f0d3d451e89e87211bee072c8a3800100ba02446b187a90b260dec45d883b1209451e3908df70b221ea445d883b0d0e19748a4869ea27f1a9c36e5039839e40e236bcdf90dae0b8a174c1cb011e1ec4415884d227e0954174869ea27f446c7008689085e0dec6b1856908ba19e46fe86a704961b7236bcdeb00c244fc6ea82671b72086c340914b048a1b5c899910b1c061ddc8a346d78d02086c030914b048a0b3c217808b210e1ea43d887a7117620ac45c8895109a42047008685224e18f437e86290dae44828a5c061085e1fbc3f2882b117221343d3845d011e022c2d691331bed44fe030842f225237dc899808b0f521ec43d787a7117620ac44288b9112a21343f6913f1b72086c340909b048a42047008685224e1bf431486d7223d44fe03091291bee44cc04587a9117620ec3449133085e197483f913e91d71cd41bd8d6285c737e417187211bee23ac6dc805f0b221ea445d883b204a452624f91451bb9451e6fe827905a6370a8a2c42d228516463438437011e022c0db802f006e436c6b18ddd093e1984226846b0a7e13cc2c885e4a28700dc221512b8436091c33d912a91d723ac89ec2671ba923ae4758dfaa2730a5c1e849058d0e10dc2358735093e1c046ee89051bfd44be6ee9125893e11a2845d08b1075241601b859c91d71c846fb821f0d0e10dc3a087471c0237fc32f870104c6191c6e18e010d0e40342c4858f0bca1ab489c48e3843619fc1b082468e431a1c21b84a908d10b8e6fd8df91bd610bc03091252266022c3d887af1056221442687ed05c60d4c3938db90e4237541b8836f1c0243c46b147219bf20184899808b0f5e22143f682e306a61c9c6dc87b1105621343d488bb10762254217913d1c0219f439d845d1bfe380c39082631b86450c0e28689049644bc31488eb11b212d46ee844106021aec471878d1209450e344865f0b8e1a7a897c6a10d46448636e8dfc8e4f086c340824685c70184899808b0f6220ac426842f01060b8c6b190f122423802171c7af110a20343d488bb107622543d388b905c637548908727225d448689e91211b710b8e21791431c0219f4840873b1b7237fc32f82631b861064344821f04c6370c12a82cf060a1afc34f82e3088237728a1c42f0d0a44f42c38db90e6a086c34086fd0c521a8c88f51418aaa44fe2218ddc81df05c400781f5015a03bc0848cd4a27b098c6e1913b9c061ddc89cc6e31bf944ce01b803322651c9e7008681043610bc3d487b10f5e22ec4158885112a21343f6845d048e091439382cf0c521a843518dfd0d061b7289bc4130c0a1e1289ac08f011606a401b91339a6244c62aa8ddca127086c0da83572126023a892cdeb1bf637dc8948dd5224a44be1338db8a24b37dc6f58061085e1a04885912f224944863429120a25f44a46ea83730d0a01840e39121011d44b61688244a253018421781cb0e821d1c0478e031c0237fc3d887af0d0a1c044158885109a1fb48938db922520dec6b1856908ba19e4895c7771bf944a621787350eee15946fe867908b9449e217821b0d02091c22e83530aca1cd2892cd630ad206dc850d0a108b94486340821b085e1ea43d887af117620ac4428895109a1fb422e82450aca0b3c890510b9bd637dc0308e012236211445c87a72215448e42591110489448639a863d0dfa1b7431486a31bf9447e6fe911d8eee380a88dc42f0cfa159c22e511984ee375288bc413215d15f60db808d1c061ebc44287ed0dbe15f46fe511590d6211a889c2771b85444644287eca21f178427f457da1ea1ddc70040098b0215f42f2400780fa36e403f8deb0d0201dc66a80030002001c00482d121d609140fa87ef1056213422e85650ace06741b98e00a21b)) (q (ReplayFast.packedGroup 6 0x4dc1bf8401081210644fd90bb037a34c240ec09b10462fac0bc81d1000e11bc6fc881d0262011434f86390c7600b405d80fb001242ea171c06d05c5207604d8db91baa370c036800708de37e46988ff31c020d6483b87e51172207434f8419037a18dc341839f1bfa1cec1958e031bfe1c743b386e31bf527e62fe861c82f3026c4118beb1b7237546e1868100da10bc0038df91ac60d5c8ae87e70fd21fac45d88a9113a20ec3e087c913f21924330865d1bba37ec83f8cd505a207dc87580f9001a11440bc507f821631fc01e84df088927e604d8db900da37546e18d6322ba1fac44e87c90fde20ac426882317d61a04217800708de37e483f8e01070615bc86e845f1a62075c02289f919aa14448338dfc93f30d5c003846f1bf21a7c31c863b0d0606c46fe817505a604a48ab89f8a0ff001c2378ff31bf1208e041827e8137208c04d8df69047001c6fc84811045026e6fc809b104709a45f5409b9bf21a2404d80068b23197c8a841b99196208c1e1409b88ee377401cc66120fd001e6fc8039000e026c03d8cd500ea2fac03f8d63010236e402c8021225a06e46fb81b700021ea43d788bb110a20ec3f691270c42451404c8ddc837344b42548687226a1ebc44287ed224e19fc86a8e00813701fc03a808117d601646dc8dd51ac606d41ab90930cfe380404c8ddd006e02343d788850fda44ac70140998d0e1642003c0391bf2026413e8df9007202645f5809b1b7237ac34081b921c244b403b8cd500b2449c3f288b90f4e022c89980071bed44b613c8dc2a24f086c89650e197d6358c0d7809b1ac637ac6dc868117d601648708df70ad210bc8505121908a22e43d38000a1c32fac8998059011a1ec43d7882b110a21343f680591ac637ac21790f11c021a1404d8db90d02086c04c8279048a449c6e182cf0c7a0b4c89041b9834a37ac5f5809900b206e403b81d3039e33546fb8d31006602243d8882b109a446c8b341b99bd6026c6dc868117d6026421780591ac606e46fb856908ba211445c87a7034a00020dcc1a5226602346b1842f0f6220ac42690f11c021a043d788850fda086c13c824522b6370a04dc2670133438404c80731baa01c46b1806f22be37dc0dc809b2291457e04c807300de01c46b18dd5098206c48a4cdb91baa358c1ab8cd5143609ec6e182d1229227f2894c41321651c862b48720a1c337ac5f590e11bee44a46ea50e19baa01648af807d00ee36e466a9133038a1a0421790e1011a0b3c16c87b10f5e37f441588850d0621343f6845d20ee1c9c2b28e0106a61b7431e8734a2bf44cc6ea80591ac6457c8b48db8a2bf06d48af51699baa358c0da9133085e016403c8cd501121ec4415884d21e2459e8b2911fa23e38028b2c6790a2242628b1c63d0db91c862178720a2c31064107515f811a42448ae47218d021c848aec3570e4d456e169911e84ab101c7da403984aa2fac6fc803922b310dc34384ad08d1455e07e802ca28334c46ea8dff069e0ce4506403984aa2fac6fc827d007144460d38d30807337ac01c8dd504d209ec6dc8dc3222213040e48df68e431c8422e51119baa44440de81c91a620de46fb511180da06940d88d63222231fc0de81c91a6237dc098914105c71c9c83b835305c638028a0c42f0fce22ec41d91410aaa00f46ee51118d0201b410d81a5085e042c66a81bd03920b446988df7048a04c43f7882b109a11742b285cb2176067c882c40b06d900e66f580a9220a358c1348db904f6444401c51558c5a1b728a9c5e30bc216528a8c73b1bfd00e601c8c7e83f70f940f540399b863754052803919aa1064511915107960f140fd84011436404c1c78349141945466ea8dc30832288c8a7c3e5084500e6340806d043610bc16880af048a43ac3f387ef03ea22ec4158795109a11742b290bb033634c40948039001d451e3429146a29342f420483cf05dd441603581631baa10bc134827b1b72086c3408357048e1fbc415884d08ba15a46fb84c11b8637540528a1b220a1064511513d8e763802888c27b1baa44440e88df70e821d1c7008dff0d0a3f02888cdd51b8610646dc8a230216335416889fd221b100c211910b87920bba882c40106fa0f1c2115103808204ac22181751072440645c87c68c4b1894310909f86ae091a328c435009e19421bcc5550aae0de46ee50838b0e0dcc0ce50778436427a482c687086e12a4872480d8a8617923b6c42f06c243c43938721a222212a328c4fd0899188e27985e48b2319848a44589811a00cc69842e38b0e067a12acdf904aa0b8a1bcc6571bfd0ba6030911a84ab1894310865104aa1c846fb82e91c020de46dc805f0b221ebc44287ed048e09141ac91511ba90de61748e0104aa1c846fb82670e823752174c6210ca209543908df70c4a0ba46dc805f0b221ea43d788bb110a20ec3f68247048a0d4c8a889051baa164c8498d6285d344f412a87211bee072c00087a9117620ec10f86490ca2095434384370d3e127c6ee80370cae37fc38086470d521aac17482eb120a0dd62c4858f0bc90bae1ba837907a10ba632486230eda1c741f4910284ab18846f58061210637ac174910b1c020184328913301161ebc44287ed04aa36e48a787271b860d6413c8dd484ab19248aa82631b86380403086232266022c3d8882b109a43c46b182671baa) (ReplayFast.packedGroup 6 0x10bc16f856508ba211445c87a70b12212c44287ed08da370c85085872266380439b8dff1c06108412f8db90436091c1a9912f076542866b18beb1bd60b7c2b281af000e19d42178beb00c242822c4c1a503b216228afc46d04be370a16fcdeb01de0b7c7008beb00c2001c33a846d1b861cdc6ff825f1b72420445c87a7226606ec892515b84be36e216fcdeb22b64474077837317d60184003867508da370c6fe825f1b720b7c000912319aa01dc36bd0390dad448e10d916505b2448a16fc0ef08da370c12f8db904362fac03080070cea10bc3d887af1056221442687ed08b60b7c122515b88da370c6f580ef04be36e46b18beb035e44cc10d8beb00c2001c33a842f0f621ebc4158885109a1fb422d8245223a0b7a899c00117d543c6345913e85bf1b546fe40ef9baa2fac03080070cea10bc077856508ba211445c87a721550a16899808c81df001c34b82851baa2fac030846d1b8603bc16f882b0f6242ae0e2800085bf001c42682df0f8f420c1bcc07d043e0dec85540ef9baa2fac0308d63036a03bc046803306f234c216fc2dd05be33548b28dfc8f2b001c3a287350e0237fa077c0070d2e0a145f58061085e358c3d8882b109a43c470086931baa06d43a28dff1c061c0439a877706a609441258dfd06f22fac03087b1105621340038675085e116c3d388b90f8e1ea445d87951baa358c0da8d31006604ac07786d503b6236288fc2d3223d11b6236800722a341fc8a8513da27a001a8a8c73d1c01452601981c30119451e2b4845ca27b1d246ea51098436442289dc07f08cd44d639b8dfea26312746ee512b8cee449a86ec07b201911b62368df6a1b71db483f8e00a1071cfc700507fa106001a63fcd31006606ec046446d85f6001c34b828318fe358c03e907f086e1a542c2846ca0ff0bec0038697051231fc6b1828300fa087c5f58deb085e19d4241806121ba131c21a907f2256159422e884511721e9c0dd8d310262014c016808b21b602dc004512ba0fe0dbc0e9807d225541fe0308007090619d4217836f03a601f483f845d0aca067c09481311a6200cc04687a9225b22ec3e18140a1bb018400384830cea10bc1b7807d21ba44b42b2845d108a22e43d381bb1a62022c01b9130a25b074c895c19f02621b5a86ec061000e120c33a842f06de074c03e907f143623c422e85650e4a0de42e5819f033a380400a81390bfe1a4c39a902b0bca158431781ed09e6113263fcbeb035e2fac02e82fb000e1a5c1418c7f08de437421b80810d2a12746ee842d0c9a00dc04687a9117620ec22084db225638042c1846ca257001c39b86ed0dce380c6ff8dfb1bfa448633286a721c31d9c36250dd98fe11bc5f5805d000e37ac21790dc98ff2fac17d80070d2e0a0c63f805d000e10bc24190dda0fe43c4849ce012107380c3bb86e71bf941fe003848322410de60038483085e15541bc8ddd006e110c6fcd08b011931fe87f8dea920b11bc80f480780fe24123e9c54d0bc919c621b807f0b2611aa234c06921b9117e343809b886e11a2003c09b1bf21a1c003846f086e117c234c07508d1117e22f8db917d6017c04d8df90ce201fc6b187d30cc2377401b88071c0219fc84a4807800e37e43308ddd091a37dc04d8687086e11bc86a47d3813637e434382e3000d19c604d800708de40946fc445f9bf2026c3438437000e11bc22f4591886e117e0408468813737e43388beb04fa37ac04d867117d601cc6dc868100de33540388d6300b210bc6fc8dd522ba1fbc415884d0b221a0c3428dfd1c0214442b7845e8b231f4c2c88dc28fa719c45f5827b1bf116466ea8df9100e38042c887d2900f37e43e9865d227637ea3e9c00708de1a7c6fc4671813601646f580071bf2120423b8df71bba44cc2a985551bfe34c440386710d121a0c3428db91bfa380410d873b1baa41fc63f8dc2813737ac0038df901361f4c6fb848104fa2faa3e9d07f0fa51ef645c87bca0ff09e46fc47d39bf209f46e180071bf22fac0308477226637742aa8d310fa619c434486831b7237f410d8c7f85a609143f288b90f4e208e0dd80868fa71f4c5f547c183a6420a0bcc0230211026e6f5809b1baa37dc6fc91471bee001c2398ddd0f8237e204dcdeb1bf205e404d827b17d5026e6f5809b1b7201b46ea800708de37e423b91331bba19842aa8d3103821a7c3428e0120ee20763f288b90f4e021a403cdeb0fa737e400384771bba1f0633082e388de1a7a0bcc09b1b721a04036821b1baa10bc6fc8dc310462fac0bc81d1103a18c4319862b0c5a19746fd82e319aa0b4412287e70fca1fa445d88b9115220ec40387c10fa631fc6988131008a00b405690eb01ee07d428890131bfa1b74206829505dd31fe3308ddd0c92010422247d388321afc18242e39bf2207432e8dfb0cc2377431986310136208c5f5817903a236e46ea8dc30fa604c402282e3005a042c3f380ad18fe22ec01e82a909be1edc06447d39bf2207432f8dff0cc218ac31781790136208c5f58db91baa370c003846f227a34c40e8806d0b0e172c39a860706a6158439385430fca066c45c81f50fa610640de8214903b026c4118beb02f207446dc8dd51b861a04036821b085e001c2378df9103a335416882450fde1fa441588a9109a1f0434f86830d0a37f4288845f01f215940fa819d0336))) (q (q (ReplayFast.packedGroup 6 0xe146fb80070f8645446e147c39ac636e41c287e51bed1de603a900c8edb122c3d74385800a001c03480ef048e38041c287371bfe069c8924385800a01a407782471c020d8400390df0fd622743e4838502ea04ac698855722690e1600284ab00ea10dc2b2846685bb0e1416e445b80821eba1c2c00501de001c1c2845b0e7f12ac2bec07508831a3480f4385800e001407782471c021cfc6ea4247895610dc2c1838481df001c34c800701de375412387791bed091e0778dd5000a444c3b680ef1baa20ec698857d000e37ac33a842f20fe380439b8e031bfe154c6ee8041048e36e437390811bfa22e441c84410dda136c8908dfa88871a9c3624247848e03be3b680ef000e37ac3a48745072a37dc6ff857d0aa637742368db908861c9c3ca8d3088db001c3a4846d1bed1db60778d6322221db46e187e50f8637da3f2c005000e1d2488c47c38eda370c002844322311db600386991ac61db46dc90db1bd51db600287e5000e1d242218df6848f091c6ea46518cce194235ac29b018915f6003864b0c9a1ad46ff40ef800e03bc6fb87490e7a15f46ea40ef800e1a6407780051bd61f0c6dc84431baa20ec6b1876d1c0241fc88947ef90561fba41dc005000e01c42ab8dff0e6e38041b9858720711f0e00287c30fcb09946ea47c381de110e00387450aae37fa077c00701de110c3bcc73d0afb38047018005000e1ddc22dcdfd0dce444a221c0070d3203bc22d8db91bd634c4003800504ee370c2218dff0e6e424a221cdf7000e19d421785531bba1934020857d08ba110c423457d800a09dc6e1821b000e19d42be8727048a1c9488f457d9bee154c6ee80070c9a1e5222dc0ef048f099400240ef81de0b720b9c7491bed03be6ea80071bd603bc23a845b1bb903be6ea8d31000e37ac33a800501de358c0e881731bba19342be8db904361cfc70085870f2a212c123868b06a637f437387791b851e56020842f0fce110e45d883b08851de67018587000a07440ce84130ef20444102457d81de358c6ea800708db420c0028261000e1a5c2c390c90d261e520b9c0050aa612dc8a040ef9baa34c46f5800508da36e40398d310256058c6ea80071bd619d400280ef08da36e42be8cd503ee05cc2b78e010d261b5c05489d68daf087c85f81fe8afb001408581ec88db001c21785890e8a1f9c6ff88bb0aa620ec6ee864d0082110a077c0a5000b2fac003800508de123c24184971bba37ac6fb843501de016402f805d1b72358c34a90e481df2fac0038005091e377424b8df70aaa2fac0038005091e377424b8df7090637ac23780ef0b0a10d489d40ef97d634c4019857d000e001424b8df7090637ac237846d1b86358c09581a90dae15942c18e0101de05d43e4889d0fd6437c87f8db88daf001c5f58005092e37dc2418deb091e377423786d71c021f0c0408db9103a43d23e1c00717d600142418deb08de123c6ee843508cd1b5e21a86a18d2243522becdd517d60014003848f1bba125c6fb800708b71d142a98dfe800b2fac3508db900be1a846dc86d708b600146fb8beb000e1cf43a18e011bfe380c2c987011ac61f0c69890f30ab2377401b857d1bf619943b3871c8d43457c35047c3836e001c019914902561ea445d877710761f0c6fe87af1bba1f9436f8dfa8fcb1d9c86187c78656050a3d7c42d0c9a110a36bc45b0aca00146fb8beb000e37ac217867500c211744238845117622e441d87a70e8637fc8a48d31000e15646ee864d2285116e35080051bee2fac003873d0e8638046ff8e0306e236e410d867700be1b5c6b1837320561ddc3488dfd1bd6448c2178cd500ee40e469891490f621ebc4158885109a1fb422d86d504891b5e003873d1c021d0c6ff83711b72017c0db86d72292023469880370ab2377236bc00706e236e433b87b10f5e20ac442884d0fda437c1a9902b0d2237ac369c42f228d0dc6349837120551a8600282dda27a37da142c081201503be1b0915a800b001c5f582850aca03bc2c18e010b0a358c39f8dd508da370c12f8db921ea0d843f287eb117222743d387c9035e0012142c46d1b862fac16e828500be456a16fc21b05b20912142c2df17d6001c1428e010e6e37fc2ab8c7e850b0b7c07786d31ac601fc16e8beb06e61b5c14242df81de1b4c6b1807f05ba2fac00387a90f5e0b7c45d88851b72225441d87ed043619dc1238353207234c401987c71c02001c39187371c0637fc35086b58aa63772350c007085a1934220862909b61a8435a8dfb0cca43823e3c0070d2219c4815849d1bfe377432586fd885a110a369cbeb0da606bc14246d381de10dc00387a90f5e22ec44288950fda0b7c6dc821b0cee43d412290df1c020d4c348902b0e6a37fc37e864b223a37f416c86d319aa441c03d842d226211aa16fd15f05bb001c6ea908308da370c5f582df00be017402d8db91ac6335416e837885bf0b7c5f581c5050b0a145f542df88da370c5f5800705be017c02e805b1b72358c66a82dd0f8d0b7e07780070f5e22143f682df21061a44425c0070f2a44741a9837b1bfa36e433988218436091a16fc0ef17d6358c0da82de8b13086c33b909e85bf1ebc44288210fda10dc00387450e7e37fc7008e030d221c043ca911d06a637f486f8db9010211ac36f8dfb0cca23aa077cbeb1bd6018407780070cea) (ReplayFast.packedGroup 6 0x1bc47cd459b82c63e447ad859b0ad211e456f503f9efa436c4f54fd582c6348406282251f2216247578119096632fc16382a5036607dc05289cd13d608047ea860313e6168c4f840c5814a03146d88f9121923df40d9903ea19303146d88f27044a3e442c48eaf023232fc16382a5036602a404a90c913d540fe7938f91090a03146d88589223a042c69081f70c1a02a481f511d8a363c9c1128eaf197e0b1c28382a509ba27b2062cf271f22162475780c5197e04647be84850c1a448477391230faa4472895c0430cb61bf419a912590861e6c11851238086196c3ed51219efa162475786f1223f09f47cd511d8832072410b40c58b123abc03880430cb60a9483587dd0fc21ee442090c920de13747be8113018a02bc69050c9a1923e4288cc06d0d024422874d0e91f21444e7be8f270cc203ba888c6e72205441e2b4847908b943ae1348e58a1d309c413a90e8a1ab196c8358fff0df94326242848b08e63df486a8f9aa17f1bc47be50a187c6108c6f5c3cd059116262c490be884310847d545898b1243ac7c847db90d61bf22c4c2771dce16243ed8d5d04f609b47cd8e1320be193c01f87e11082428437e8f268b13044469080650fb635746f58f7d220e09dc77390c91e4e01041368e130cb60cd411887d9106a09ec7cd86770b1211d41228db11eb60b643f2868d1f45432688382771dce4284864510788de044469080650fb635747c8827b1f3611fc33b8f5b00ea09dc1368ee71c26417c3ec8835048a0b64881c4411f4537ae2378deb1f22436e24884791f36117e22f8f5a9bd709ec13b8f9b1dce121c8508f268fb743ac7c8811d04f63df47cd87db090e43e23edc7db1eb601d48758f91095609dc773827b1f3604747be86e51f4637ac2c28db10362436a3edd0bf0d020444690811d1efa142c08b8cbf00ce09ec13b826d1f363b9c709847b0c9e00ec3ed50f98aaa3c9a87ac2631f3543ce8168230a1d709ec13b90e9a12a3e6a872c07522b1437e3728fa2a1b7058c1308277014a02a472c83831dce0d5c50d483f907e1bf286ad0271eb511a62348db0a19f428484d50c984f63e6a85fc2611cb142862a987451f4d427e1f581eea1371d247c850958e923b9a849c0430df9212e3a18fa686631ea43d3902d106a08c4835824510420f6c198828d07f61e6440b83648da7017c8a4441d8f2210743c446ab8d0201b4169850910950ea6176868f20290b7609882dd217505c609581ab02e101ae03586d285770ea421140b585761aac05a50838de21b946e55081864a1c2283fc2970c8d37963bb8de4a0fb18d436240f98d5e02d605a829880c7018c07c50658e86373207cc1f701f1415620683d0a0a30f240f8436786ce067a827c68d2019358e0328d62a09737446e4889b1b9941163bb8dca82d705ac3cb484d807a213281fca331faa275a817cdc50ad6373a814c3c5070d408e02490198cc2113245dc2d11175402e1f281ee964f0c7c09d4b0b964e05bc585500997223f5454a4ffb8bc218627eac5ff0401383603a90209c07135c05f4e01879e0e1a6ffc4dd20dd37f605b84f3108937ee032912a9bef19dc1224deb8d1a11aa6eec06505a2091487480f89bab1bc43748e0c909b1374832484b909a212a6e1c66708991efe06387b70f7d36e6067802c9ac7335434082d11099232e1f581f0918315540f648bb81ee43a4122484d909a1fbc12248b38d0e11aa076c0ed0f2d22ae0d691029153017484a48a580ca43aa44ec75520a11c86036872091371a9c83e4899843e406244bc3df1fa903be21a80ee9123017c893462580d21892447c43521f12216036915c9107086482248818eaa413a2e8c5d109d51d963aa8764845b0864116422b843208aa118c219046110fe216843e888b10b422241f983ce07e2124c21b0491090610d824088bb10bc22e424584360912121c21b048520de3aa8ffa8ec31d543b047638eaa1d8a22dc48b08b5206e41b881a8fa320dc3e848259122209242ec891111d20ae448885c8f6320ac3d8400f910a003a3ddc8850f751a9645286a481632294058485b914a216a429c8a510a521464598850902722cc40947b391821eca3ccc8c10f3121664608858904f232c41348159196205243fc89d11551f5e45487d68f6f22ec3db46a591361a92314c8990c5121f644b86288bbb22042ee482790fa1772412c8830bb91ece43f85dc8787209c1e14799904a0f0a058c7b30161003e3cc800e9a6318f43634cd58d0201b463fc50b21312fae346846491d7019c8b248b98b6e4362393c06d0e4d0ba624082e886a310dc1a84895843e42fa337c21d0cdd08be32a822e909701b484d48478bfa433a422c439209520ee03f90288fcb01fc811429984420a6226cc43909b108f610e823c88d710dc235432984460ca2226c435089919c634886708f93103482a4467810240220b9c435205d03be27c844c800f0f3c1e6837e800b001c6f580ef00da36e4002817304ca119a236c53f0b29119e2368dd4870b05ec0164007800a05cc0388437000e37dc255858508cd0b7607d802c800f05cc00387490e7a1d0c6ea8e011bfe0b362c9903e82e700141c280731ac60b340358deb0d2a407c00387c91baa00146b182cd00d637ac2558172859b1f2416e42c7858e0f2416647c9800a09941c247c38942407a1c2cd631b72)) (q (ReplayFast.packedGroup 6 0x3c9c7d185891eb619e40318c6500c211a412e8e13221200d48748f7ca213198425880ef197e3abc0318c651c2600d404587a9205a0a9456f822b0cb2099c7d38ee7066a15646ae40ef809e03ba87ccfa30b123d6c0318c6500c211a4757803701161ea43d3886b106a1ed472c825d1c26421632d86fca067139c42d85dc9fab40cc79348bb80c63194249848921f23e423dac67b221116262348eaf1f4616246b190848b1311a47578fa300c631946908fd51dce162441a911f04ce39622c4cfd51dce439c0318c6508d23abc02d8fa30f4e1ed40458087224232fc05785891aba251c7ad86790a22099c45d8e588b13448465f846f00c631948918f2708ee12342c48f5aa247439c330805304e6113470984db054a0322890c46f00c6319422f8f5b128e357402591211e4e15547c884930cc2448a890c45f1eb6018c632848d0b133e444038588a1cf018c632803504e6384a7eac06318ca11a47578fa31faa32fc873802f006a00dc0198e131e4e357433185551f22072c89087a7000211bc249912381de3df2890c06318ca20d4836911f224239647ad80812065439e7ea8cbf00c631942348eaf1f46016c81f87a90f4e40b441a906d223e396434491211eb6439c12e8e131f82440c7d3512188be23aa88fc67b1121440e19b911ea1cf11a47578fa3094a42163748f7c9fab018c63284691d5e3e8c16a805b006202bc81f87a70f7a03dc28685111faa42147be503f80c631940458087039606d40e08f911b62357440385551eb611dc7934fd580c631942348eaf00b63e8c2888fd51eb636c481281b50102021c72c87a70cf620d44484fd58a2243ac7ad44699f46018c6329091207e32fc018826f04f2098c7098ee71cb219ec7ea846f08d2348405782d9048a1fa43f690e721de03dc0438511036a3d6c6d890eb80fe4092234c46f00c631948758f5b00f622cc6b185651efa12242498f271f22155440384691ab943ae0318c650062424424084771f223c9c2aa8d5d066a070404387a9205a08c432c859a9fab3e8c1318e5900c6319481f8cbf21223f547be8ddd219304546904d638d0e358a6eec67b006237727eacfa304c6396433d826f1c26018c632903f197e00c48818fd521d6432288fc6590461444e0e3808ca20711bc0318c65207e32fc01890911f46022c3d4886b1bfe440c7934dff8cb637fa881c49f1eb619e4875c03121d3142484350db863a0e02864cf5b1a421a1c1a8509180c6319402f82631cb142162528f5aa07f09e477390091f46098c72c867b00c6319402f826f1c2640fc12282d9021a348281fc06318ca00d440e445f80c6319422f8477009e3c9a804c063038a31927eac67b00be377616c808b212209126b1c4a506a1251e0318c650352070c6d888071f211eee0318c6504ce201c77381cb1f211cfe0318c650ce711f423b8f7d0c9743447934589835e36c2062c67900c200c428480c52131117e0318c6508de11f423b9112818b421404440638c9603143398f5b00ea12ac08c810b1efa348486d80c50c9619cc7ad845f1dce12ac13e8f9b0b123abc1328e59021634846fd87e921ce0b4403187ba8ce7117c773911f0c96117c77385891d5e099408c810b1cb23df4690847b1ac5192e65f845f1dce1624757827104fa09947098f9b1cb2193c56f87d9106a37ec6908113217d117e3398f7d0c961624757827504d202947098e5908be34840858cbf058e0a9420c873f1e4e141c88e84dd15a20e541cd8abd159210047da473f9182031222fc6731efa031432584c108be162475791231bba07dc6d88947100e19847ad8f2708e2358a339c73f1f46162475786731cb2192c22f81190226025465f8d21204e02bc0328f5b0a2222ea39fc5891d5e19cc72c80c50c96130422f86830d3e09d408c81130c92384c65f8d2115be019444991268ce709a4325c0c51f361d147d385531e4e19cc7ad84750c9519ce3398e5900e63e6c06291031efa12f480b464b8ce639647cd8fab018a440c7be8617097a1d147d385531e4e192c2c48eaf023232fc01e853709b641bc421879b15be096c70946739f363eac06291031efa185c25e87451f4e154c793864b0b123abc08c8113197e348401e8dfb0fce21ac34c906f09b614da22fc0c508be3e6c33986751f461cfc7ad445fa1d60314260868108bd2b7e01d82a520d5251e06284c10b123abc37490671f45212e034835710411eee6d885851c19192e062864d0c963c9c2cdc5531f4d031606290e91c2512864258f90818b162475780c50f76044c7be8adf1f221eec0898f7d018a042c2c48225058e3abc65f82a509423d6c23c860d00de012421a859b128e2b846d880a5207e06fc6ae88b905b912860378589094211047578f7d0dd23e8a3ddc0c50b123abc7ea8db100e240247be84b30f763d6c86491111f35432625990248f7734848048f7d023232fc05785891d5e0a9401d8225058e03142598f9100ce43247cd902309b603243da87bb106a1f848358621224e43aa864c8830cea11fc3ec906d014a11742d689eaa0133f546d88d21018a43240388f910b123abc8818f9b204a3d6c23c8d6321d53f5669080c51f223f547be90c922423e6c891900908f2117a804c60d03ee058c80451238a16117a890cfd51efa440e2c486f11d5d436e2869102a19316247578adf8972) (ReplayFast.packedGroup 6 0x449c757812b1f3604b479384690d06018c63281c1006604bc7d3910904de44ac709412f8672051a096cd5d010239640318c65006634840788ee700b6070404387a7106a449c757812b1f3609bc709866108d21a0c3d3906d025a31fa095c0f11dce04ac8678f26825703c4773806318ca35740198d2100b60704043848f225903b63d39101106a1ea410d884b06ae04ac313824101da05c2096c7a9205a018c632803308d20cd482f82311f36196c341864a81e3018c6328d5d00660b8c7cd86731d5e020472c80f11f22125c36987a9205a348402d87a7106a19dc410835307122ecc5da812d04d6384c327823106620cac0b181dd076504b61718f9b0ce6108475740f185c63e6c3398eaf00c631940198d2100b6251c04587a910d640c4078812b03521ebc793859b025a0cec1358e12825b018c6328033028503c669082e31f36018c632803300b6020472c894701161e9c41a8df704360e2433b85a110420b5c0788f5b08d21a346d8807f0b0a4032078c03300b6022c3d3906d0f5210bc843845d0a1e03c43cb812b025e04b41b290030ae9251e0318c650066016c234846f092a120c7be8f5b0d1a1f942328db10aca04ac0d480870f4e44048764673810239640318c650066348402d84691bf61fb48778087011606a40e18495090636c47c88f7d1eb61a343f242e380c6319401980811cb2348402d84690d060b8c4a38f5b0d0209e475791270fda43bc339808a85c7018c63280331a42016c17180868b2309e475742e3810239640318c6504e6384c23486830066348402d87a90f4e21ac41a82791d5e449c2c886210d023e9c7ad865f05c6018c632803308d21bf479390e9893e419a81fc7ed08de08ae877808a810302047cd822b21d1164632c833b010e4234118422b80c631940e280811f36018c63285911d5e44cc70980351a42016c81f87a9205a440c7d3865f10d611a4347822b066a357434f846f0ab244d679390938cb6424a899c08104ba3e6a88fc5591f4d442632f82e28e071c0c194422b80c6319401a805b010e1ea481691031f4e197c3d3906d046208ac310865b054a3c9c65f858918ff3df434f806318ca016c237849f18fe3d6a040d11f1e4e1934234868f22123d6c040890500c6319401b8d2100b644be04587db8fb61ea288fd1091eb61644757808122234444378849b1ef944260318c650b223abc69084830cea44247c8912f1e4e44cc01a80311c2632fc88f84f9217d44ce0318c65090619d46908591210e142c7be84af1f56185c29b84f9023d44be0318c650906348402d8037011644b63d4886b0f5d44260318c65090619d4690805b22121e9c836806b1b6201f422e85650f7a1ea4234868f0e923b9c12c836f1c26405481c8035059e35740e1912d0252003407a81f50345447e0318c6502e612bc2aa8f7d1aba142c0199086a213018c632808b000200d40e5911f1c2543e63278adea1eb02dc422509ba01a161484d4ddd8d5e0a622c8d0f508d21a3c690806318ca377487c846f090616447ad50f980c6319402d82571c26405e01a808a9f4700dc0464ddd9bba095c7094ddd80c6319401a87a9205a097c77384eda2063e9c82f84ed1ab923ae234900d0dba1ab43a491311f2113b63a490f888d33e8c2348f9b0dce3abc2768e59202e34844758ddca02f11a47cd8fa30dca3df437381151d5d377612f8ee689db018c6328fa300be13b48978cbf1bba34842348f9b0dca04547be48eb88d23e6c80b8db109da44bc65f8fa300c6319486f86e50f4e3df483688eb1eb61d2434a87e51f21437e018805b01154326018808aa02f13b40318c65225e32fc018805d21ee11a47cd901721be3df280bd0c91c26405c7c884691f363e8c3738eaf0e9209ac773501788d23e6c7d186e71d5e1e9c836883500c6319402e84ed225e32fc7d181151a4223ac6ee8f5b1cb244242519016a19313b47d184691f361b947be91331eb61b9c75791350f4e41b447590c8a26b13b40318c65225e32fc02e803121ed44ce2348f9b0c9e018c632805d09da44bc65f8031226a3e440db808d0f5221ac8168adf1d5e1bf4793849b00c63194276912f197e00c404687a7106a44248995135894611a47cd864f00c6319402e84ed225e32fc018808b0f521e9c816883515be4424757913389da44bc65f8fa300c6319480f8695022a39646ee8d2089db44cc2768db0a26711a47cd806318ca12547be84831eb6125c41d8f9089db44bc65f806318ca00c402e84ed212f06bc04344ed80c631942348f9b091e3c9c24b8f9109063d6c24a8f7d08de1e9c41a9109226644c4276901f0c5618d484b510988d23e6c7d1808100f64422899c06318ca11a47cd84831eb611bc81051099cb2442469051318afe15e42f2512f88d23e6c7d186e70dca3abc08d8f7ca247018c0458c64a243018c0dd8c64a23f0964773510985b237da87cc5571f21208e3a18f908943156425046ab84d6402477345898cc212c4077446988d23abc7d1806318ca16247ad80610d56117c2408477197e3e4479380310aaa357441187a90f4e40b441a87b51cb2097470982a504560cd4874c2671dcd208e2aa8d5d00c6319465f803110451aae7d185891eb619e40318c6500c211a475790f91e4e19848748e5905a61aac1228f7d0fda12c487780ef011600c465f50e9a1f2)))) (q (q (q (ReplayFast.packedGroup 6 0xd5c455906f02ea357426e812900a242d465f40f580c6319401b846f21090206234806b0d0600340318c6500b2017402f8061212236c472c8f5b0f760bb412e84670286129424f8e13201a0b8c7be818b01664472035c46900c631947cd822b1c2601ac02c805d00be01846d88e591eb60964347909b1dcd01ae1158e131f360034234806318ca01ac7ad868d00f6050c48280811aba00cc89187a910d603d47be816b1d5e09ac0868ee7197e1d244268f91093a3c9a0b5c06b1eb63e6c0408d5d217e03d6234868d001a01ec482814300c6319424d84a301e90206006806b1eb601ec234868d201a050c7cd80811dce1d242dc8f9081033e6c1158e1304d63abc0358f5b08d21a34006807b120a018c632808121de44447938037011502067cd822b1c26096472c8677068602040358f5b0fda37dc41082cf06a60ecc234868d0dba3eac3be863d0d5e107c1e880c782660ca2040cf9b00d63d6c234868d001a01ec482806318ca06940408f27006e19343ed808c810311a4006807b1f361a340a1900d0b823e4484a800d0456384c03d8f9b04d64444757406b80c63194035803700663c9c6ae8f9b0aaa1282035c06318ca3e6c2418675085e08ac709800d08d2448c3d487a70f5620d483691011016117404080c702c601ac7c881831bee396403c82ed04ae09640da8eaf1dce0d4c3a28fa70cda05ac0ed8051068e106411e829b060905ae006816b03ea05c42ab8d5c82d7236408489cf015a05aa0dac0790751060e167822b1c26018c6328f9b0906448c3d3906d0cea031c0358f91106a117404087ad103e1eac3eb800d08d2060c72c80790752095c12c83531d5e3b9c3a284191f4e0e7c336832b1f56083c0fa8109002602cc05c8127047a0b2430b876907c61e420c1cf9b0cea018c63284830456384c89187a720da1174063883501021eac3eb8727110a05bc0da40c7801a3e6c33a806318ca120c1158e1322461e9c836845d0aca36c441a80c71cb21c9c1a98df7059e05e40fa87a920621eac3eb8081030606d6773826b036a3aba07acf2701ea3e420bcc07702f2068a0dac301041d060e41a8e590e4e0d4c006807700c63e6c1158e1307121d141438fa70cda060c0d181f50726083a0c1c015025204c46ae83130f8e08f2063c00d00ee08ac709806318ca3e6c24191230f4e20d433a906d08ba02043d6881f0f561f5c3d487b708d20ea4176825704b23abc77380c70046063408440c78456384c0318c651f36120c3a28fa70cda0d4c0068077089e087420c839f0656031c65f804d0166042481b802d021e060c26388f0818f106410781f50212004c05686b5047902062b2822b1c26018c63282ab036a36c40408259018d02061158e1300c61aac72c82870e4e0d4c81c8080836b018c63281b502d23b9c39382591cb10aae006807900ee39646d881690e4d070632780350f521e9c8168835110608c46fb83db051a0702115c06318ca3e6c1558f5b0906018401a8331197e0ce41b58e59211e08aa1b5c06318ca018424183391d5e097c77390ab00c6319401a87a9205a13b219cc035211e43e2198cf9b001a0434757810f217d0aae112800d08d2018c346807b201a0aac65f80b3021a0a2414183a905da0b8c1b581090c06080a171c3a905da065408442e180c6444c63242ab9f3611a4346800d00f624140318c65006a089415582fb21f20a2414187e1075243bc1b7808b00ba36c2155c4690d1a003403d890500c6319401a8eaf05561f84877800105ae3b9c12f8e5900be022a16bc00d00f611a4346900d00c631940e581b51f2216146d842ab88d200347578f9b0d1a01ec482822b1cb2097c773800d08d201ec170868d11d508ae7cd806318ca00d444182a10556193c1188469001a03ac3688bb3176a017c0e0822b0fd9070633b805f1bee208418d83fb03530b6c40083c282ef071c10b41478bfa1e120a1c07b088104b66fc859c81eb00cc8a4908b0ed903b60268126818f07147734081a2423572006c06318ca0034690805b018e3c9c01b808b0f5221ac37e800d00c63194690805b018e3c9c01b808b0f4e20d40408e590c42196c32691271c263e6c1378eae801b11a40318c65018e3c9c2478f9b0d0611dc7ad846f08ca15942468f91100e36c40408e591a42016c07687a70f7a44040d781f721da05dc006835701ea3b9c168859081db031c793806318ca11dc7ad848d1f22123c7cd88071b6200dc690805b212d031e07680c70aaa3e42095c1b90fe20aca063c0c7197e03b40958f9b0b123df445d812d00c6452c632412d825a1e9c83680c7197e03b40408e591a4211a433085891efa22ec66a90e91eb5031e07680c71f3615647d388230aaa03b2097d09d048904b67cd812b81da1d0c88f40f18c6e458a063cd2100c6319401880ed010239642aa8f9101e23d6c3408481018e12c47be850b210d031e07685551f22018c63280f11eb612043308d21015e00c4029844d09b6437c3d487b7018d03c6076855508d21a0c24f855101e21784812846500fe1662078c0ed093e11a434190c70c021192076c0811cb2018c6328d2100b6357401980f11dce070404387a901da21ac6d8812b0c421a0433b8f5b1f3601fc4038f911faa00cc24686fc825734840318c6500b6020472c8d5d006603c477381c1010e1e9c41a87a92062) (ReplayFast.packedGroup 6 0xbec17e841714c6029414e82b5044a089c1148141063629fc0f4c24b075609fa0a0c755037213742ed81e909d220fc0a0429d87820a7419e489787ae225c1df8fd09157106c1de833e8f7b134427347978f8e06940b58a5307ae1e5c455853315261afc181878b153617ac3b18fcd07321ef2455c7c7110717f4402c5c50c311e5e3e3816b14a63ebc1f9879715351f1e4eb820d15321f1c54d880507e63ff40f7878b13ae1dc41158557152e187c2d6811b1d41213631e86c890470acc1e0833e903f1994048480582d60c0c52947c793ae05ac3e38a528fb707b4093812302ba053c04a91568f8f0f5c1ce83030d7a1ef43af870f1fbe29c23dec3d71186231446488130fee1e8c20d83bf077a0acc06081f103da0fac09e8a710e1e0cfa3cbc5fd07ae187428d853315262a54181879711391eee2fe87888f5f094c85e47978da21b543c3841114c50aee20082ba8f2b1c3c2cd477d874e108a3b6c40708451cfe296860e8e4313445b846fd8a66186235ac0db0d691b4e21e855a8d6b034401646af862608cc13f46ab8bc2140a339c825118d193e7f287608c97106c7db87628c6f1d8c2a7c1c309c10d7e3aa85df0a9e186445e853306be1d8a313c4d109c118962fe878b0c35167635d84e08b370c6c26ec3dd09b91646335844c8aa322f480285168a9f2dc429c85df104e1864268853316dd143e2a1813a8a17040417744ed8bf203cc0fc44dd867e204c4618760857b101c1f1878d084e3ff415e877289a714fc2cb44a181be3ff2234c5a10e9d117e268851688433fec28143c380f200b2037c06f02110ea641b8fdd14190e7e463836b90ba183a0b5c3ef02d50d7e35d8b6e86bb0f9c171426f881e09ba1aac69108c90d0e7fb833e86733ee441b4331880e1e3c21342e3861e100c21342e18a96179216bc4510aed0aae0b4836485470c6c0dc422b8bf608aa137c10306d9095e2e2861a847f1e3c20383e503e2046c213422b8b6e186a0fec23f05e1072e4028868838720ac46341838e1e05e6461879f0ea505d668a81f71b4505c626c85e482db231442d84e682d7037c0f840f585261b12058c24b05dd023603f90208103196c56f406b839a42ea031c65f0cc23c92017c05b010d0036234800d00d603d40a18f5b005e1a0472c826304ce3abc0468174805f070c0e58179005e11a400680f502863d6c040806b01d6018c6328bb3176a05c46d881831d5e05ac0ba82671cb243dc10c842f0f521e9c816883520da41ac393909908ba0a8c14e835f06ba05b41e1879709a602c20bac00d00c6319404081cb005e070c0bc8db103063abc0b58cbf01660894234827f00f205d20c1c469001a03d40a18f5b00d6098c13c81831cb23b9c3d38835110905c60e18179005e11a400680f502863d6c040806b01d61b445d98bb502e21ea43d3902d106a41ac118808d07b63abc1318279021a39647738cbf0e4e091419682a106aa06a2046c469001a03d40a18f5b02e21e9c41a822b0f5221ac0468d5d00ee070c0e58179005e02040318c6502d632fc059810903fa44d46fe90c682e3072c0b84183839600bc035827903063b9a0b8c02f02e1070e07a846900d61a0c324869e811b11a400680f502863d6c03581cb0d06018c632808d03863e4434f80390c9218b479386dd0f2a08aa046c469001a03d40a18f5b00d6072c01780810d06018c632808d0f4e20d411586dd0c5a1a7a0e5c469001a03d40a18f5b00d61a0c39f41799c2611a407a806b0cc6419a017c469001a03d40a18f5b00d6018c632802f006a00dc019803121ce384c7938d5d197e3b9c10e825d086a1554059845f1cb23e443908db102ef01dc7df40f580d603d425a8f9108de02040bb82e100d603d425a8f9108de018c63290e71dce072c000417780d603d424f8f5b001a018c63287a7106a05dc01a80330062439c7098d5d197e3b9c12e80b31cb222146d88077026240da0bbc06b01ea127c7ad87a7106a08ac3d587d720da12c47be84b51f2211bc040800d00c631940bb8ee704ce39643408727220e11741a98db10aca01dc0bc903903ea35740e1860d042108ae040800d08d20b3c1768e59041f1a04122417780c6319403580f5096a3e440e584b11efa05dc75787ab0fae1e9c8368835093e3d6c237808108d21a0c00686dd0d5a083c709825d1cb21a04442872708ba36c41a9856502f207d420c860d0429083e07a87a9205a11a48818fa70a9e17943bd8faa82ef1eac3eb87a7106a01ac07a84b11efa12d47c8849f1eb6018c632826304f2396477387270c1a0e4c0bb40f580d611bc0318c651e4e00dc07a8eaf04f209bc7738e130cb61f6c0c1c08100c63194804808c82eb0bb40da8109081a42ba0b8c081224505ae8478ade81eb03d47098f2700c6319401b865b08de020489740f59e4e03d47ad806318ca00dc035846f0102003412e82732246396477387a70f561a0441a906d0fae212c122882108ba36c416783530aca05e40fa81c522c103d60318c65006e01ac237808108d21a0c006843700f612a42529123201a3e447be87a90f4e15944358835220203d470982731dce0b5c0b58db102e232fc26e843e82e301ac12e8e59043a018c63280370102003402680b3005a063c08486fd059e1884122416b80d609cc773825d1cb208740318c65006e10b4040800d0c4a)) (q (ReplayFast.packedGroup 6 0x187e30e861f0bc2155428046d38d5213622edc09506bf0c3409242f789b60bdc198814103fa05ac5678257045232fc3c586cb1fbe1e2c5bb85eb1102231442d86c107be079c59c870f0bb642a45b8851b0bf21344270835f0da5176e3c58b770d82185c2ed8f7a997f050419881fd04ae08a42fe84db05ee05ac56781e70c3a2dc428d85f90d7e31fc5bb86cb0eaa0f7c2f58cbf03e20fac59c8cd58e1e3ea265fc6bf16e2134426d80c109ce215c42f88270ff614e43cb85e5161e43d454d4c7f87e61dc217bcfdf05ed176e2908b7085ef0cc40b58acf16720f6c0a081fd1446095c114839b05ee038463f8cd511722dcc2d6870b16de2ddc2ed88c50fee230c3cf86c101821e5c854874f161e152c38f85fd197e411a66acc7f066205040fe8257150e08a263fc331028207f417b80e116de030459c816b04ae08a456783db0e16146c5b886bf09a2154463f8b76997f43d42f24c7f94c6220e2ab86248aa317ac0b685da85ef0cc40fe8a2316720e6c2a8816b159e0f6c3858141130225f412b82291ffa07c40f68b77078a0f2409e814f02ba155c854853316de0bdc2f58b0f09ba142c18d802d16b203f40584551866205ac5678b3907b61c2c0a081fd04ae08a41868b0f0aa23ff40f68b7705ee155c85445518e160304070811b16de1afc3cb87f7118a176c44142f78a3614cc5b78b710bb617e426880f30daa154212bc2090416288a114cb75040e28ca0fec331028205ac0fe825704160bdc1fc8228971f20bc20d42299f92030407080d904523f2c5a3422995c22e3435f83030e160cac3908b8f172e298c09e839904512e3e35f830307ae176c46288c90fee1e8c5c7841b16420e241c58b65014a0c34125827e85ef095c1058ae107f231fc17b8ffd1fae2e5a63fcc7f056a2e5a63fcae101c22e3435f80c106060f5c3ac85eb0d961d8c46288c90fee1e8c5c782b708362c841128389069e2d1c19b830d1d590d3e0a9834e976b03ac08081f9005a058c09d4b8f87ae0bf45c7450b87920f14126850a85ef200c5a3425784ae2b3c35f82f68e4319b411e42f785ee0ad45bb42f796ea2b3c390852d17690bce17b83cd05e52ed65da85e7118a216c2738c6581823f225dac5e71101200e1f588029767179c1cf8880971f0a341594883950e2dda12bca7f16dd07f644181fd04ae185c0aa8b8e8ce719cc3b1418b8e66062a59ac39907262cd212bc5fd04ad2e460aa855c800f001c1784b8f83ca04640f64b4983f203ac0904abb8cc608f254dc4110f0d2a5e1eb8303083507f61d781fc86c7054c53141fd86c607f2549c0e11ff92a1e2fe878b0c39298e1f981ee86c70fcc0f781d90c4907f61d58331028205ac5318ac307f20e240f385c52152146c29986cb03fa0d8c5638abb15b62b7418d870f0d7617ac268906909ba231409e885b03da030427343638a360c0c35e841b02aa20bc41981ed1f72228c08d875f0df61d0c74d41fd95862d245718b67171e2e4c181831b0d7e106c4168833102a228c2fe86f70da21b54591830d0822411c5d4871f03720d8c14581fc94ff0554538c0e103d9298e5678b3916b20c6c1fe8b770d7a1d541ef838903ce1c3c83488bd118623140dc881311461714145828d053a0cfc8548b0f027a146c0f681ef0dee0f143688a53861a043c17a49d78e1e1b042ed8fd1117a230c0dc88130539251e2f48836920b0f9c203878d084d0cc63b6833091d70f9c3b94897851a03cc16d43819b5607dc68d418b83160e02408c5fd0c351db61f2876c884b101c3c684248edb0ec418b876c9007054c0f545d181e6072e16d81cb0a2d0cc60b58141066208242e847c78bd61d8a095c28d025517462e8823f15c21afc41f8b8c8ba3174411fc23f100517461f281f1107e2e3457083e50ba214845c845d18182101c2e887c7172d17461ef85eb0ec6231442d84e709a22e42198c3e513d60cc4519883f145e1afc29685e70fea28d41ef8763118a216c0f880c109ce1344518433191e223b44f583310ba228d21d4c705018d0cc635e83df200203041f2883f145e17ac1d488c50fee1e5c4fe830f0661200e3c789f88fe306e43f882ae8f9f14dc7bf42a38f9e200a0a0c2a31532204454d8141150e23ac0b58a530d7a0f7c2f48763118e2174462885b07620e9c4eb8a7f112e16c44a38a93018214b42eac4e70baa183a151c141150e23ac15183ad14e10a8e0a08a8711d60e9c0a08a870f1e05ac4088a9b11d60a8c20185fd0f0a1c7c1c48a530d7a0f7c53f831b0e1e1d7c46188130f3e0cfc3a781bf0762275a151ca530d7a0f7c151876307ca2412151ca63051a1af41ef8755117a23143fb879701820e9c53f83fb075a251c53885d30545251e1c483ad14e20c6c38784dd07ca04f40f548eb82822a1c47589470ed92a5612582f0928f05041f28a86920b17ac0f880e1152523ae0a08317150d236646287f70f2d22ee33686690ee9225e0a08a87107f0384800482381821e5a408c141150e1fd61f384070f8f1e3418b84268f2f0a3417f82b28bb71b042f58764882f0fcc3b9433d8bd6220215ac3f31f5d08a61eb8227105e106c1df83bd05660cfc40987f4844f1fcc408882282831e5c54c87c7034a05ac52983d702aa3ebc7e681ed07e60e6406080e115362a4c2f488370e1e1b0445e88c3118a204c3fb885b112e) (ReplayFast.packedGroup 6 0xf6c3cc51698e1e1d7a8b3cfb90ebe0cce3f9879906660aba843d087173e1afc57b50878d76421a8b2d0f7073a28521f8c3f107a1458e16186a70cd21b121b2c38d06c915062a0873489e717942798560a2c31c1c2a38328966f458459b8b40a2c30e641c78b5e864b0c941bf515f860e092c2048ff4a2bb11447634327864e0f423bec4010ef9456e1ee87c6a2b3087410f8280a1ef0e641cd8a2a8e23103487b470d8e1a1c443144b3787262cda172c24b01620bcc1e782e4a2af19fc12242e786463e6a05cc2e701713eb682c91371f5a3962414c82911921d7a8aac663058d45461a083d0a29710ec21a855a9fab1b647ea514987ae0aca8a3c3ed0e321dd2884c5050bc6158285bd147216e44228a3d0b716bd173e2e78574a28705a40b28aa8a28318f431a8734a27b1af43b2481b903622da89dca9b0f061804349c6930e6944d603e82f285cb1ddc17251338442087c17847af84a61ebc03b82f2a19b43343af512f8c021e22645ce631b7a0ab464542e585ca0dfa6eec6350d8d06460c8818d005902e605c8ddca1d3105c87486a720b10aae39282aa8cdb26ac4d7802c869b0d24336834c8ecb0f7c15990cd0ec944b62fa900510ce145c2eb8574a2571b542e651278c0a3f626aec6831ab9448e53183450ee944860c387aea1d344dc82c86050d1643a288fc6010f222a6a88ec475185d444e1018077040928363428a0ca22301c40cf5109872a28aa883ce9d1d321b7c74d48998c0a104c44c431f863e04c41a4510187b21d8287bc7330f1143b636d9046a1d33f6421550e78d321bea86fc29307a10e160c08384a1af1af414682aea1ab05ec28741078b7614fc86b4105820e0412867c791226d42fe22386729f8718147e150bd829a056c01650b7873a0e4c50f50b587d642da859c3f707f229aa44cc89900f242ca855c62b22a942761e882930db9090e41a8242a0bb0f3c1e4905ca13729140b789de820b0414016509584063f6c0cf5091943e2dac0b38a82a11f228c41950878d7a2ba2842c31f00593f463988fd0a0ff0fac18e905ea0c7111c263505f88221cc4396905d9fda41fc1e843f587f20fd4541503787ee0fd458650238c5e18ac39a50098046067a44ac8951fa51de626687790985400e22384fe9fef44dc72c90589fcb111c2e385629fbb181420987889fab1b6c3234fd18e5a191a5c8c5c717213f3e2f184fe8f8f1aec3e3429d87b60a72792c4051e493b9e32c8ee6831710340c542f78a7e0bda2edc1010bb50ede28f83b6818b11f40624dff807637fa7e6c04321a90d9e09b83668eaf019489346a58eae1a927d5c3071f55083e036820e8a170c3428540638cba018a212c3e7084901ae038806a8d4310dc350470387b23f422eec6690bb90d061a087028cdf12e4811405580aa19ba7dfc40503093eae20886db049e3fd27d3c1ef03e202cc8074f9b849642f20d0c5fd03413e4606f88029efb1e4482c4f5b879a0f1418982c49e4f0c0483a4f25862a109a058c409016122561e783c704660b121e1c2f105ea02cc1e145dd809a0b0411e44f189e217921ddc89504050ee61dd83b90bb91c0e09987029bef017c6fb41cd80e204c40e6819e972b16cc2d885ad17293b9e19d82309d5b19dc7564eaf8d023ab605781f7114904be340806d106a04ba690c0430cb641aa51ac4b114692c2e2848d2091231a044484a6785b214445858a669cb31a2c36e4e1388de022a454c67f115137f6449906a9bf300440844db180f20422493c9271312082c4dc4a1b8fee20ca259c667009212cc50d481d80be20743da4d5d8d0a1e22690c679210d32fe83180c8976b224c3da434780a20d1a5a4c2cf10160c1251ac667143528be31a86c8943713dc2264a0d8cba12ec34f49d7a11a021a4c0c0af019123c634190d0901340b440448ed87da4172468c24b07560a1a0f0c159075e0782441c6ad0bc91f6e05d85e48f973ff40258a628e43063c0c9802c8ce714fc2dc855c868f0d1c39043b78bce1ef20cac40b0c06065410141858c0606141014331881606440ff42b78bc617842cc42b1856e0edc15842f78b762e42114cf01188211dc79a41fd841623420a0c2f703fa05ac0a0820713d60fe4198825704521f6c5178a310bf213443398a350eaa1b0419e87cb117919ce0a081fd0662095c11486731103298c4418c7e8ce70bdc0fe8141040e28c40a082f7040e07f4198825704520fe40b589eb0fb619cc51747db87ae14cc0708ffd03e207b451a83eb141a1f6c7e886b30a07141c28185551ff51f6e070853311e223b417d82fd0fb627f2339c14105ee07f40b5820713d6260451a833d117a134433981410bf207f40b582f7040e27ac4c08a350eaa1f2e44087cb02be28324c0c141066207f412b878b0451220617b81fd02d6050410389eb07ae0fe41818fd08f971f2c1eb88f111da0fe40f381ed14c607bc06780d9146a0f1c1e283c907d617ac5068fcf104e3f444eb853905f60bf418d89fd14362ed4058467383fa05ac0a082f7040e1afc4f5461f8eaa19ca17bc33103fa050412b822902d62b3c17b8b6f0a6603840f6861f144607c41f58b39073622e45b98167215214cc45c8b730bee03840f6815d029e07c41f58b391ffa2ddc387813d07a626044be86130fa61af426b875f005a22f446187cb10260cfc04a83bd1691))) (q (q (ReplayFast.packedGroup 6 0xeda0b6c8610c1d00ae30783391111009e2f485e71369008631886431fbe1c7200cc4291396006401580270042074c4c983e522fe19b42f591cf03e205ac060895b137a0cf429084d102d910a621481d30f1a264a214c1d3132632d44e581d313260f9431f86310c8645fc36291cf085225d438e8cd4920745fc25089ae83a71054499890302aa074c4bd4933840e449c4994d7381c2140265accb5082d2ed62508bb4996b18fc318883f23c11ef629087bc98df03844654bb595261b2212ac31704a9270e1f9871c88530c5c1d68428935f1b2420b497b886a10ec2ae41f387e607ca4b2c6dd1fb9167e39a8185882606120e9c9930b4218c421b86430876298c53889cb135e17ac5da897b07263f7c4ba871d0e1e46cc38f8725138618044b281d30b3d2ed65318fdf1326272c318864312ea1c741cc870f075625963c88eec925b04f4805464f87b2193a404c51f17651efe29a869e84c31aec35e895082eb35cc73e406788de18e4318869f00ce05d43df91cb04c11efe03387bf0b5e16cc48147bf814a467a3bfce811b820ab46474511854a2024040417580ce10dc8e3817508e6122c2428f3484c310d4130847308fe3c82130c437086a3bf42458f5482eb10dc21a81751de61244777417588fe11e47804067886a477403391c723ad019e8e38066823b0a9c69040f7854e4712033c43500ce47748cf80f708ea3c3c37691da81ef10d403391dd233e3e1c07b8f890dc6476a07bc0671f0e03dc68a84351e1a47748cf863f0c721b741678119196a04748ed803d0552137c72786810fd10476132826104b63b7c74c8e0523b234843ee880b08320c1207bc113233d019e8cf811900ce10e421d919f23ca17948ee802b0042029408991c71f121dfc7c586050c02066c6d181750ade24b2033d1e523c6136c8ee919f086a1b44089811d00ce09d413482f301ee33ec6768c6f19ae3384040806d176903de36885111c422592033d19f23ba10d465a8f0d1a2a476c01e8067015e144416a87bf01ed47968ee919f086a1a5c8ed91dd08ea3f6421a86e71e221dec78b51e38c7e18c436291e189421b228efc67b109520264048304a3bb10dc34c91c71e81224e44990f885cb103417251dba3ae047474c84751cd9476670282a71f0d32de1528cb6a3af475c77f84751ecd475e23d84711e19467e21a8437233e471c8cdd19b0902125c2468ef2a3ab18042f251d388e611fc61144fb89f63ff28e7c9af0d76272a8cfc435086e11bc31c8631239e467c34f8c4ca39f18c431c846f086e474c23991cea3a718c431c846f086a308421b8c1d08fe1a7c61151d1891630ca8e7c48b0d3e30ca8e6c40f0409472e21c843b0c2a17928e4c2a52389471e23791c38c7218c434f511d891e44728d3c5270a5a269a74fc5fd1fb135ce74f856f1ae528be3158a2ea2f745ec8d3514587be1af42f487628ecf19943b390c4907b1ee441e844496b315742c8855e937319548e14249937224bc07989668437086c37f83610c521fbc1244b398c9a123c8a24b35966a2d641c78b389f47123c7d151c58d021d5c4498d20a3870a9c8354c81854e320284ec66b1f790eee1b783ba9fa71a0c3478282930305ac7f043e987d23f4c84e458f8b1e0d523f4c75713021ee43f451c181c2141a8dfc0431ffd46f633c8792a3770cdc78351b984de1b722f1c5e30ab546de08e8428a36b010c8818fff9ffe11127dec5b71f7946ce4589100820b103c3029129040605ec08251b1914622328d7c4110f0546a634384648d871b0c38b8774a2f746a424784831cd144ce1fe917a85cf0eac17350d582964352773c03f1dcd3c961f18f249d3b00d400243c3a2660f0a30fc3d90c3d089e1ed822685bb01dc16e491d84122472729cc21090e313268cce2119c234641698cec9c43394c74e8e20919b083446648e5841623928d6ce6b180211dc73d51ab809e11328d4ce6f08ee39fa8ced19b1842467462651a7980a2ff423a8bfea34b178c2af51a387da1dd21a5c3cb078a0d2a162c21d0589464e2a181a286430c848c951a1891e3bfa8cdd19b1e1a11dc7a042c584420b128cfd19b1842467623a8c30a337120c2478ef0a31b08748c64b738b5e2dca8ccca5915561b0454e519781ba00b28cac31d081a0df238dc71b0695464e38a8708a3233f7420986710405463e1e28788a31b087c13f518b9e663d9c2418c3e864b10343968324a0ab0c7482a51898bd2179c550518787ae0f644ae51858a522eca842c3eb1fda42141e8518380ea04928c0c5f3104d394e16a82d11ca53a7616c8e9ca2ff03840f848e5841223928becc93055a3712488c92512220cf449c45718bde15c2804c01b2011154636083df0aa145ee2fb816f03f1439e29590e686bf02941af45cf8b9e20da40fcc7f103e105a8b5d0530ee1426e18d916aa123426c84850a787ca429a8bcc65d1ff145de34c8140a2eb00e42b0514382aa158284dd143213543a620983f31fda43a28b2c0e502a207aa87bc37307653ede87b916516810e1e1118029003e066c1c34281850209fc055869e9537180454d4237875e08dc051827e89bb04f426e40e782a2039a173c17d05cd20a67db907485430f6c1508337065a20a28b4c6bd22d145ce16c8e26a2cb10548b2517187aa0cfa8b7c6bd0e05039e07381eca2db0f643b1516b851a) (ReplayFast.packedGroup 6 0x16dc23649a19fb226824adc3cd12b505de27a81768afb129c2be433387b60cca150c2ad0541425688990948383017c0e05123882244ea1c3c21f070d438e1ed9168a1b70c0c8b742ab872a0aaa86bc3df21ad42be30291909c4318046dc87849bff1804033c3e7080e1e34710806699cb1e443e44cbfa15e37fc8944bb58a8615721f8c78b1769088e1108223214e0fc249ec2fb19ca349c1688e5c82b30ebc0ac436787de0d9a1b1d18706c624f23dfc63b0c661efa01dc03b197e41aa853c3c5214e1904319840d094245fc364905d22463ebc1d950c98daa3aca82ec63b0c66456482e918ca01f190431d900e920719043198902a17b0e2c18d917091031e2c44050a7880e3f62845c5fd0f0d42164b189191312263c07986d50a4e344283fc6410c6612847d886c49f8f0e8c7e3505f8a6610820acc223043a05624b2c6410c7609bc4b2415982b20d2282ec0a90d3d3fb6483820d138d39962d687250e9d34a616c82d51c3d103e10f8221081e34a249ec3d507ae24f2262c4c504fa130a70cc4131fd935b67738d34937b161c2e5493b937a24ec1818962937b0bfc180894086b739941ad89bd1ad90d6e1b0835b1c313996732835b1af5339636883a105aa0b4c6724bdd880e2f72829c70f122941364d8895d0d762532367c5350d9d26c635e86bf136134ee69d82ad0552373269dcc83054e3252694c10305dd32666eb8e63054a32625eec3e51fd92f3e4e386bd12ad2f365e781bf038e07245e64bcf97ba305c0de8bce97bb07140dd8d3a97972f2c5ee81af037634a25eecbcb179e069c5ee4bcb837e071c0d98bcaa077231446487f7202f1e8c8a483bf083524863e38920858b19043198fb107de1b14162500f923a1b7482c4e058daa38127edc15503bd3f661f98fec9fab237438789069fa31af4483436586360d9222fc52108bd028e051823504fd3f1e125903a946f149c2968a369f4f474c60e4eed82de0e3c39283fd1f8d389600d80111c493b7e2ff89929d3f103c08181fe9c9f0bf483a4e258bfe0e1407f82009c4310ac3c24e0581e6347a6ffc0fb003137f61029113127136e6397872b0c8d35ce2fe878f080e1e1266ac6010f0132d62ff836d0032080a5dac5fd0f0a10ac3c349cb8e1e0e648d942bf806a017c6fe882085730ae415f83d09387016c0e2808686b70d6c1ab8e24937b35ec1ac8d66936b0aa4064404b8166012c00c49af840a269e1e281f0934317fc1f981ef03e21f2c1b6820301660062215c68b0ee61a9c215499d80f64082018c05b0062021a4ccc4131fb511b62fd846c932714cc30e41778d5202dc26c4019803205da082c0190209261e00c908492f700648b54975803242f20c8c01903210e1600c838492c300647ea495b803241724a8c0191fa1252e00c905e928b006483f493980323e9a1e1c01907851c8600c87209267006480746b580321ad216ec01905b9249600c90528857006421546478032191a016c0190059244621791bc9217407c31a84d891ef0fdc400883308351f0e03a87c291af430c2ae466d95420f7c52a46439bfe422c864463f80be405a31cc53f0b6e156a318c407225d13ee1e783c9069113ae00c80d3232d10ee00c80d91b710c9600a90e2861700641928fd480333f7c00c86310c863ebc4e1830a83fb180c07440218bfa1e0200cc0211d3e006489381fc887309cc163402182d6008221bc60500cd10d62d2860e804f100401343a199de45cc759436781be0b0a033c78d2099009e1d090da80430d9c21a843b004e00842ad40279fb220fc1b3806709d6006401385ed0eda146c2d0860f086e22247dc8209224e244221bc8f711ae2ecc4854367907e18fc31886c90f1a23aa15dc36707a109b641b85a5073d098618b8407229d045e203878280cf20fc033408b87ca0aea033c4eb0032022c27d826d0c7e18c4364811700ce3de47b8831704c1045e18b826d022e1acc03386ed216109b604591c2822f022c0338f730dc63a3408b866d12961afc4ce4117886a3c0413680050872254426f8117195d022e21b8435011602a42634439855a0a9c65781171d1909863738e8e8117022c21a843701521312045c95b0c620c5c1f284c10c7e1b2421c846f00ce10dc21a82611e6e3de47818c431d1e101c01b80610116108c3d38267106a1ed47224439887213ae03384ea8a0b11ec24a8c1c89f713ec4d38529134113ee28f852313390c2e21a843b228503a608191cc80cf3a7c033863f0c6203a45da830b003110e68d3801881d30064033851b0c7e18c421c86c701d21b1221cc0670617146c21c843509fe469a033c0670b4210e421a816b061613ec49c91271d3e006420b8fd90bda18e407085048c7324cc2f4860f11123ee449289111766082c4a244fb82d618fc31886c9087210d46b9863f0c621b1c27d86c884c309844b086bf13690c2e7ec863f0c721b74185877b214d256e31f863107e6128453186c90aae1dd249cc77b1fb103a621c843501d21402033c067087210d449c85311ae524e631f863112723f64250877b135d24e6010914a80cf019c8938140923b040c89448e987b21f1a0fec91d03fa23a248ec20d123924964c3820b124924ce49c820b133119b621b84350cda08a423a88618906307a336c437086a3bbc88e8f348853216c446433988a2144a0e9c88910b2)) (q (ReplayFast.packedGroup 6 0x17ac1ec87c7118a216c48184e0923322cc2168431123e14ac4408637126d24567d788ce922741642ff8625121b220c2a5876e920f22cc481c52b0a42267a47fc41107e123e618083d90a421b5444e463787b217ac31b48f3889219ca31bc6bb0c6d239635a886d0ae5238e19e86c111bb231442d84e891b70fcc1f848d3952626a2466c2b511cd22ce29a85c32151223e3b688f48b3b10b421984310bd6209c42b859c8f87029c0ee47bf886610bc0b385728ed718944cb47218c06134a38ec6910f851b761b082be8d9b092407c46b5886210cc3d9464787260e541c78a0a8c8b01ec4594643881e414405f46418292103a31fc06d08e6446c88a90928c7717fc0c882028057010c015463388220c247fa446389422a4c5178416802f005c2314067802e019a2efc0171bfd16f600b8e208b3f005c65f404b802e012a291c0171c4913ae00b8db88857005c215443b802e32d21f8c01707e1108600b8dfc881f005c21d4387802e13aa185c0170615006600b8018820b005c0824385802e25ea16ec01712e9064600b81908597005c1c24249802e2582111c01712a1088600b8938843f005c390421d802e24ca0e0c0170d69056600b82dc825f005c4474115802e2492088c0170c8d00b600b802c8057424c32d9124804b01a447140178222088410e8bdd002e0d9c207893b004900a62f485af0be2148c0154025804a181c2cf8bdd0f2218cc2cf8645004a00a40ac871d014a0694088821f043a37447138c0f1d6a00d402f80870f5205548168d6c8053181c5ee8111044208741b386410c6604bc01483eb22fe1b347588115049100a608886330c8a1c740148eb4825f181c5ee879080533f54106842113290096012801717ba0444110821d06ce103c49d40258b3e009400b8bdd0222386488b83eb20ba25941b982ca804b2f7408886410c66088c3638bcf003f1e4475840178b3e0e1c0888221043a0d9c320863b0c66005c00f80290d8e009429a8533089a413480f8e711d02050423a87bf1d45009631986410222088410e836700521b1c2fe83870c76087c30c905d004a03848268dc91c463a3c0e0869f007226c413e846f1ce23a04603863f00862c2c3d3812f1d5507060888633043e005c10e82831d4602a42268141090e39c2012c029022217f430c86330c82088410e83670d8e009446e402980522f740e0438780522f740e08111044208741b38bdd0c7618cc10f8017003e00942fe893b08220bc44c382ef20ba0ecc2ef82830d3e1efc30e85bd070d177e2fe81130c3a22e41c3c777070d00a60148bdd022218ec319821f0c8a08742cf82810f2205641d5871d0c8500a64818faf078a18cc32281590e3a041c0aa81110c76087c00f8029043a0a041d581a30e6a1e1405285df050645d40ee46438c66007c01485c51f920554083855f0ac6068c2ef81dd0c3202ac07741c1838225722cfc111214e3f62210c70f12d50d8e2998a86859718142098111081e190431d864520ba1b741d9859f0f11045608a820d1fda234c36088f2838323340e0892e849325044ca86c1130504564e3811512ad07064ae88e5040e23fa08ac6c11355044618b86410c7618cc00f8025049226240888919022a2654189830d12821b1c36e896302121af4702411591f20c341248111059625044c4898f0a4e246417d86410c76007c01286dd12c6042407986d5210a173408d8ffd1329044612489890c8218ec10e8e192252403c48e8115021a1b744b186d50222263c293800519660c4c4a082ad0f221dac7bc41118492403c3c589950eaa445c320863b123a1b747ee90491312258c36a9129021a045408880eb05f618cc10f821d0626250436386bd0b9a32f47ab8bb118c2384472b85250a4201b431f864312fa260c0e08f23084212d47cb43438d7a241a124c34304923f242e2811b215109261a182b50686190431982cb06c61b1c46d8927129a259c18682fb0c8218ec00f80250dba244c08486d51a3e0924483c5270bd23eea46dc791201d0d0e320863b11b6081c1068343125e386448e83f30dba3df21a1c8db040e190431980250bfa23e416586c7068644a408a810d214623760f685550fa6470426c43438596461c17d890d126a1af41ce83430182038481d8920868707b409e815f20a60d0c48a48db91b6237447cc78b1205237617d82cb11a63f447ef890707b223747ea839921c60ef43d2903a91b723e417d88ff0596233429388d31c3244a448e83f301d6236c8958fec859741fc165508b815e00ea481c3f312050b2e110821d01be0b2a4d8c63b0c6612a434f48cd91ca23324aec91911ca263a4a6c9b112ba422c35d8941107e25324d8c9b10d7a259c41f899492cf271c10589349227244c1058966a11724341058956a0d3104484548ab9186232440987a311550ef61cc83d906871c0c83483bd068505661f581588c9f0e6432742cb87de0b2a86cc53f0b6e16622dec5bd21b145ce343917180fe40328b7d0ff050d45ae315844ca2d302dc277884488c714fc2f28a631ffa24cc0bb91430aae24942318594a2b3180429f862305ed22c62f4870f116220da8a5c39b0e1e05e4871514387e61dd2096c037091a04b289dc0150022067a162c6170976172a111c223058901060208444a25f12048e9511d890e447286bc2ff21ad449e02f87b488db) (ReplayFast.packedGroup 6 0x1ecc7ef896c8f6720fc296888e8d57108432186ab12361ecc49189290bd217c428f860f176622244878fb901be20dc46589168f6729fc10688ce8d5720fc49188550d7612640b5890e88430354321893101aa10844c883f901aa3f7c0b5897321b62562321c53f0c0215c688b8193031e44a420787db117d1086210883f044d108606a8601080e108449881e70eaa10cc2188fdf12e620dc45e8571104d10861f284208ae317e44dd451993521e7449544e9867a0bf441444e38a8e063c0a68b26885f10bc21885190a4e05b2082c42d086223748b6402789c6009c06a876d056a40447d78fc9078e0f1406c80cf0bc2041411389b30bce2722113c0d50bd217ac4d64105818203542168433086204144e489ad126225643aa81e70bee1b04413885709d104160608433086217bc08281e7044e1d54105882710ae15c20c3c17d030e103a082c105126d178686a8429059607fa082c0c101b2033c06f8105085a10c448788e3124515c62168431128623944c244e394fe009a214c0ff01f600b2113c20b132d04161659116804f089c06a8901004e17a448485e7152623d2013c0d5120210bc21980270e3e0412013c0d5120210bc2198027020b15c4437888b0bde183c29388fa804f0354480802712120fcc082878d11ce1c94470840d041607bc3e5859f119d041606a89010bde43a44678105080e082c4734105882e1acc1f9842d085e10c43c186d111f60414289886310b207c427080e111e9041606a85271201009e3aa8565004e23842148163033a104c08244298eaa035448085ef086610bc271857302de10a2013c75501aa24042f78433086210340828163109e233c0f3820b104a239c4638027106e237a271c433086221b43d981e70853445c467410581aa24042f78433085e10c42b9810510e2079c3d088cf0c0a3f7410286d101d6146447d44278662102c0ff8205031a17842078643117d0cc607f8330844f109c0b38227085208340b19117123510a60b385ef085a10c441f884f1246179c80080c110aa183c21484e2884f089c104842f086617bc2b9886f111621b47dc8859041a1aac213891f8306246a213c83f084e3ff40608a6307e610bc21985ef0ae621b442c842d0862179c27486b30eea42942ab8bad17560412355c42d08621aac49b891b0bd220fc0b590011246243c06088e58d8213a2355c5ef0f7e265c7ef85e902d625b4307894307ba146c19e8763130a1acc8bf80e1116a0f1435582048a9f179c2f4854e8f7f1814202479d916a44a2213c1831245089e06a88e51262079c10385f702ce1efc4c8886d201604f480080c107ca101c06a8fdf12e605ac8bf8959135a1e744e4878d084a31fc3b9842707121c2c35982fb044d1e763aa879c91cb03542168433085e10c488b91290c0a104c0b1807708420fbc1f98959139222d407d89bb135a08742fa85eb0d8207b42b980c110da216427448bf843a07b245ac0ff124110161f284050841215606a89310a3e24a2427c163222d1d4606a89310307445c7fe8a63009644a206ac0d5116608fc4bf818313161d4447385ab1fbe22044b6899707361c3c1ee869922961d4c4a188af1f623ee43e389848ea3035411f85fd0306262c459897f20223f2c2e282b5128625b430c89970a3616a43a890e31f72213a3cec5eb02091dae29990a28ea310b421789028a9f20fc4d941838b6e17ec30d878f0bf6186428d818301aa26140b589430d7e1dac24cc42d086217ac2a7833c830717ec37e4105886610bc47240d581aa04140c188811365060e08280d502d6253c7ef89710e1e0f640c1879d020a0354181816b129d060e08280d5073a0e6447a8fcb12e104162fe81050b421bf2082c1831f620d8c4af83d7093221543d1810512120e747938969040e09bc49b4105893221543d1836303063ec44af830307ae3f2c073897707323c9c20d896907f2041449b449986c6060c45a88be830717f437e8751030612641ce83991fbe171446f49199aba1a7a3a8d1290ea201dc4904853a252050c85741838eb222fc34c8fb103051d4688b88bf0d323ec41b181830ea2214c4bb8fcb1231214e7d883630ea2257c45f8699222e060c1fc8399152e20cc42988b5923e26fa3a8c8bf0d32445c7d88363030612641c4839d07323f7c46f85c51fb512661fc8fb1117e1a642fe84990e1e22d43a8871f124a20cc451892706061af437a86d10f120f148bf49279fbe24fa492c3f91f622a5c103893f1f96235245acfb1117e22d445b88530f46247c54b895289330f6434c842d085e1d4c45788b5116e3ee442987a320e61264377841a8307243c49b8fdf122e438c1cc8182924303ec10e8a70917f22cc0a080d51336104c7d889a11fbe25244d28fe112de0c0c45f491f885a10bc34c85250931244e2fd90d8920f0b843b7463788ca40843158011089903564838637110203544898919840e2422489c9131102241c31b80d50d320fe47e58977073240444af86bf06062a5c84786fa922703540fa88b3028118de21684310c6d240e34c849881ab035448c80e58f16416489b868b23721a9c48940d592062464459842d134a14ac07280d512be1afc27280c103da104c0ae859e81cb240c48c88b3134a03544af86bf0606216445090e681ab0fbc65880d503de0394209843a920722cc21684310d76))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128420b80c114a21acc1db885911421b5406dc2ff0ded015e51289fb1432289c0e586b1145a19cc2f884d10bce416489491170da203ac07d8517043e218c3d08fb9111a20dc19e860f141627a42d781610476036c51180a10892015a358ca270be228942c689d51ffa105c07980c10d660edc42b90050bd916363009059226e44a488b87190b1a17920e5c60703961e42339c9d503ce1d541fd816b1fbe27a4505828d067a0f7c83c41cb944e17c451284d114320fec36a867313aa128407989e9051a0bfc0e546738c02289c2f88a2509a2179c2099129222e03ac07d8517043e1e84446860f0b4216bc29f8a230bca112426c86730bc61ac43b491508a33180c20b8ffd0f9605dc4cc851883e70824544404d847a014402681f2901320248ea488f8b7243ea43ec6870b290e8649e83a086531e14194878690db34041698cdc90c319748aa48558c021c422cbc291017d0de61bc85968ea30a1c3a8827e909f12347e6484d8c5641f2414d0b1104f203c7b886e71ef1203e37186ed1ee50b262f485e714790b0e1648669058520268b083d08f67125c2458c1e8f271a4434284ca89d713ac66a47618a7e165403f90fa8b3316642ca818908811d46331869e8e3b160c38e47218092370a047c28f011d0ca639587210652437c275474b8be2117a390c62b0c5e18b419490608dbb19fc32d86dc8e3b3f740a190b88e331ab4361c0bb09b11ad636186478c8e1ad2386ce590f0d1b0e32386c28e0b181c67246c3873a0e6450446b594320e6c59946938d260bda082c67321860412349c591020d19ae8638500845308a488e88611ddd19461e981108c9f242c2f245479d8a306c23b8ed082e3008c2a381708c7706240bf802c81eb0b0c163865d01e918a61a080c7228618bc426460d873a0e6450946098daa432a2f6c6d508bd0bae17587050d2517863178d308b470e4c793454f87de4592007c00f0a9d086e35d86bd15cd04ee09d802c802f005c10d459d802e1c322a7c01710f9118600b86288867005c3c9400f802e003a218c4490ac50c461888196885b3ee43aa916d20e6174c19944218be228fa1a1c3df06850ee63a586df20e10d962d8839b1161089e387864e840b102c31d80b306d90666531804b1ff9065e20083a7229d0616348818483171a1c24f8464830b4034824807b2171057e214820481ab0c3446840278daa0ffc44b40178772035400b815f138216b4480876d132206144e4818b135a089c7e490110182009a0c5c0d50772005c0af89c10b5a29fc480418581aa0ee400b815f138216b40c5415f81aa0ee40af81971392061449889bb0bf210820cbc2b502bf0ee406a8901085a24c421880d5077210b449880170b4214fc0af8733137617e430085e5056e065c0f385df2016272410e875509ae26b4290859c82bf03541dc842d1262079c00b89010b66268c300853f0bca16844bc83fd02ca0e5421983e50bbe101c4e48755201604f40af897306361c3c1ee833f101e20540dc836505161c7c1e882b70b2a11840cc443387720354480842d126210c61038990885b0ee406a8017120216cc4d186010a7e1794216854f002602ec24c442d8c02416a210c1e71f9203043aa80d5077210b4219843101c2037c4d68227084110ae3bb842a87a7197c32e914287730ee400b83d30b460ad42d289c48b470f4c2d085e105ee11242d1818902fe00b429f86010bca02dc7e445e187a616bc17b81070cd605544d281f30d6a46aa2d1c2f702aa180487e84d30e3a07722a7c193043e087447943d38b6216844848a630b5e169447788fd0bbe153c473820b119d0ee600b842d086217a41dc8fdf0b62237c1e985af0b4a20dc0f681ef11de23f446280c107de42fc42d88d511ca23d21e9cfdf0bd21d542d084330862237c2d785a5106e23bc47e88bd0a9e233c0f39180877317a421884330eaa005c30483d3117a209c0f383b90bc10f4e1dc85e90eda3ebc0aa83d30ec21c2c08385ed130a262c7f285a312fd17b61dc820b0bc329fc2f043b98c1a18242f486bb0771167e209859e8bc3248c270cfaf1f920f1c1e280d9019e17821dcc42d086610c4270885b118a0ee43b1454f8c0614fc0a7815d09321f6c10f802d08c21c8224cc6030931146630184290933080424c89ae820b14fc28c4027804e0412217c53f0bda1c648a3815f119619442b04421904e256442b88e4804f1b044ac4017804e03542108017139227043a880d50bbe2644103818b856a2402033c3ab0315005e033842f0bce009c210854f0bbe005c4c2820d056a23d200bc0670a7e10bc01384210a9e0fcc36186010bca135c26a84eb002d1ad68ac815503e5153e2a787b2885f019c01384210d6a10bc3d9c9970416083449b8185121110be217893704121db4484442f8c0244a407589bf01d217c421786d512d11ad603385df0d6a082c10683f30306245235ac8cd0412247a2f6c53f0e32057c28cc5b90abd1266067821e80cf009c21089c500ce262c0c1820b1255019e013842d086610c43c6806711d631fc87485ed0d6624ac0f3900b1ffa234c2ac80c10bce14b45d790328843108428c898b01aa270441f89a90d7614b424c816b12a9146606a89c1041614640b589b712aa1aae2f88808884310842f48755086610c435581e70be6082c35a88251112231c104860f106e) (ReplayFast.packedGroup 6 0xb8a0c8c331084e03ec11088bf043a0f1c06c840f0322143a0fec10d1ff9045e1818a4a820b083408b818300ae05ac08b87bf03fa169c2f7912901d6179c30386b10c1e221c44490051f7204143a586d11ef907f63028413222644a42f38ad5171203ec360833d17022314268851f10b6139c06088be822f05ac08b81fd1ffa030402b8209151a169c2f78a510bce1da435f88370c1d07f602b820902d6045c54685a70bde1c4442241179fbe02d402b81170bde169c104835d0a5a169c2f782090bce183c5d988871112219c42c86bf2002065c0608a8503fa139a1aec5e714ba0e7c52641179fbe082452c86bf0a5a02d4555833d118e16c447340b587ca101c3c6841714c63ff41ae842508c644fc05a811707a20da41d442bb8c0a104c889911722520f9c21b842501720aea1cfc52d073e456a28cd1411fb90b7625d8536852310a485c423381be0c4c1d182331fc613ec14882dd012a094435741fd8bae05a43928574832f0c5c0cb4105970a0cf45694057820a1fe428c8a2500ae082c0fe89d88a33083428c45df8a7e475228cc7f9020a015c10481fd15110efe38c88e509b10416082860301d2015a0adc6a90d9104163fc8519146e04144ea85e700ae181c2ef8ffd094203044e683d70d7e0c0c0ad83b710be21643d187fb111222848a486fb077e106c2f887490c1d177e4ea89e10f220f6454d86d10db222741618303139910be368885484af02a40934105841617cc28c80570c02104408285df0ce612841f98a631ffa033c12b85a10a7e10bc10e91d50ec21ccc1d4913909b1095e4f486bf0182179c307888910b20edc513410580ae104410585190ff219cc1058a2d0c0217cc2f386070f2205ac3c287c913d22ecc1058a2d143216bc7ef8257020a282c3238794906f222442c88368d8b1aec5784519841a1462161c3ef01be0c247f586c507de0a3c06f82c291d70a3c1b345198ff2082428c85b10bce1c4447545198a322222475c58d0c1d20de1db8a8a8a333ee442c8519152212847fe8a511516030441b4519867a1462472c29705e1238e0ae814f11c303f4080802c91b3093417948d584963804058484595222ecc52847f98ff2015a41bc6bf076d1fe6187853f20020d0c8ea80cf049a040442282f28d570c3c0cb466d8d5629d21a1c3e5200242b420740db8a5a2eca02bc0570c02101406d433f8daa0bfc1a140db80ae177c06d866d13fe28f40b589ed0d7a0cfa336c0570bbe036c1048a65154205ac52a866d0d7a451446287f711c905e60bc883681b7015c47080da8ecb46c430740db80ae036c3fc87650bbe281a3b2c52d0a7e3f7c0b5900123aa27dc3b289e28ff308243fc85df14d91fe6296853f1fbe05ac80091d514be292c3b2c0c1099e235206dc0570fea036a2eac6bf0ba9036e3fc85e700ae036c4f086bb1fbe05ac80089d1139a0c46060870f051a0bfc3b240db80ae101c44680570ff2036c2f98407062214b40b589f51056290a188c6bb02d60c444f2833fa0020f7c8a280c111b10c460b586bb0bce0f7441b870f1186231440987f7062e453c1c488e513ce0c6c496833e81b7101c42a888d0da2238c50b852d062227d435f80db07b622843f988e591ba1e5a471c6d10bce14b435d823b062227941ee8fbb05f6065a46ac70f0aa11fe602b87f500ae101c446820900ae238c46a8a7b02d6233452e83db11ba175629685d50ff21e5a471c0570412101c471888d0bce14b435d85b102d6239419e88c711cf23742ea48e5949e293426ec39506361c3c26e900a91c7215429f900121ea4752415c2ff051a0ffc26885d18daa17422eac5e710ba20ac2ea4795827a1e52470c6030809237e14682ff22792376060900091ab16c44f0480f901e34a467582d319bd234e37d88cf8d761afc4fa48cd8d761afc52e48978d761afc566488d862e3ed21bcc3790b29203e7488e4705a23442274c3d707b22baa034c52109d1005e03480168e3b1bbc40745858b0a1c7232bc4091f8d010632b804085431d54150485787ae40ea00bc67f002d1c161ca8e648c1711f4585418f87ee0fe453240578e0a015c42b820d041627620adc20d0416276a02bc70500ae215c0c1860b041a27fc0ad8a0f07ee28f4303822705fa063c4f648578a5a015a388c67304121c423b4c6730412060c388c52d15111c1602b86b18a4e14b45bc4673944a147c51346438d7645b22c6c5f10be62a2a1c8c391093113a636a80db8d7e036a0e5c3d71c9d015e02b820b041a190c4ec89cf0396138e4f0816b1fbe27344e883990931072e25089cf139a0bf414683d71ffa03044ec81cb13a60e4c83a882f0fe61afc8a443298c0614fc10087db01fe065608788be831f445c0c786030826056c0ca83ef0f220ca224cc3d909d108ee1ef82ff11390806301849901b226ba0adc60309c6056c06c80cf0852087c100415b8c06138c0ad81d3885226ba02bc1d30e0a015a0e9c05703973ff40c9c6010e2243d481a40578c0e064c3c88057041208ec02b82090bce060c5458ffd094216c42f880c114a2183c35f81d28327015c10481cb0b1a2d6c5448b7f222e0e542d891372252063c0c9871f0852103c458815b16751636104858d15222a2c2d885f1176614660b58a5082b70fac0ad81ea8397015c10481cb0477060c54441cb841214645308a8b1ffa)) (q (ReplayFast.packedGroup 6 0x2e0c58b86d507f6029429084d1014610945478b870bf203cc28b88690fa207e40b185bb03c5109e07580f322522a3a212c5f5162e028c36a8a8f01e6145c3e6913287530ad45c18ad717160f7c2f586bf0ec6231442d8c650f790c2e56b81c1962e0e7c5c1418182d60ea2081ce9f020605ec0c081c106710b0e05283130615031e3c883c2811f0fbc7c882c3011e037c31e80c703d50c2e7d583ab049623448af87510d3a0c2a051c3132252445c7e1889901fe03ec0bd80a287c7109475843a9857a04dc1f183a8884b10647744405812600b21f8c5210c4d0f8e48e90870d961e445db8bb907e217ac8b688c5118e216c20283e314b510161f18aef203a13442908627104a3dfc21e8539172214da1f8caf707c70c0c1868eb087530af484386cb026e1e441d443c38c0a104c7d643a997722edc1d490371f962cdc1f183c3156a436c59843e396ae2b0459b849916090f0e1ea830120ea20bc7dc87c715ee426c5b643a99f860eac774839907523f2c53c43a99f962b04582839f16a5028e051802c86730294186811e862b0e6454b42e187323c9a15ec2b5026f04dc11f82bc826f05ac09b42118a561a6437941998e1e0ef43d28856826f0af409b826f05c2066451289e913f60c5413789fb22520f0c5134199857a04dc170821113da09bc4ff83f70d7a0c0c0cc4211857a04dc17087590d960af4137821113c623e44f74211a25203fc15e826f03ea0c0c1ec87c7118a228c35d8211029a1f5c3d583391402439c29089fd000214d40548c42867323e424c839914210b86137833907520b8451643a984de0b844fa8a0706060fdc52186d500d2227c3fe830fa25203ac86542e184de0b820adc30f0f2d04de0ad8137144a27b44ec86bd06060fe40ccc7031fbe283a09bc2bd02b60ea409b89fb0eb21b2c4f48759119e17ac19e88c510b6228c51385210f7a0304186841103e207b41e483eb14161c3c1f1853502821a640cc86f287c742a42ab8f7a8753056c15e8759119e0f8c1d489cc87c7079c2f58643118a216c46188130eb2233c09b83a913c617f420889ef09a217e43de861f018214e40f881ed0bca0f241f5813d13ca1c3c18690bd13ce092c05883bf81fa0efa1d4c5eb0c86231445183030752146c29a91770df50ea685485eb0c86231445190e70b86050209bc315075227a419e88c5114604da1d4c5eb07ee0f6432188c511921fdc45187a320ea23e43ac88cf13b6079c4f7879721ae01a406082a103e20fac508415b857a056c1d48a3c82b70af40ad83a9145a1b2c50389e107c60fac50b89f506060f5c1fc88cf0732290c20d85211066228c87388d30dee050434b86d10a6a0c3441443e782363ac21f1c9e103e207bc20889f507f2233c521852107c63f7c50b43e3819e030418183d70732106c41788330fe6228c15986f7043a0a2c3688a530bb50ea61f988ff05c1056e167815b06730b8451e431586020bfc4f4430f9436072a0adc2cf062a0c3c0ad8a2d0d9627d451088cf06020fdc1eb83931cc6106c1d483b282b717f4312878b02b60cce3c3878501e21a2c72c83330e690c3e17d8315061e0ce451689f51442233c1fb83d70726106c1d4c82f07d61fcc41181f086731e2c476430f862a0b3c35a83b305c21b2c18788cf1dd10b862fe86250f160ce40adc3c50ee21dcc170871702b50ce63c585fd0f0e0ce43c243338af6220a18ac2cf06660c5451686cb119e0c047588fdf061f28b4180830f142d0c5620685fd0c4a0fc43c58847062a0682199cfdf081a0ccc46d8a1686670bec20685fd059e0c3c0d087870e3e0ce451686cb13ea278446783f715860e6483a828d03ce2ee4417883106661e7c2348810867317f431283159cb243c4486430f8f1628b44fa8ac3073241d441988a300d2290a172c5f509a2147419c42bd85ca0c3c51d8a41057a292420385eb0d760c541f1842307121df47da8a1f142a456c38788c50b36216c09e87bd018207ea187c9f307520b94187890514920f7c51d85eb0d7e1f1c462885b148223743de43a994760b944f98a0505fe1fd452483a913be44a452083c381d6148489543a9940a27cc520839f8a4217e441542e582d628ac1cf89f3060628ec35f8a410a420c3417283478f221b2c75842e593e628ac48e89df07f20c34208830307e63ff43e58a6301820b9485b8a97105e20cc3f988a322921bdc14586d10fc60f0a172cffd0182298c186891d13be0fe420889f30606092c172813318fe3a5c1a3811904fd0b96186830307122a5c41788330fe6228c8a486f70516066636888e305e904ce5318ffd061a0b940808199081e04cc7cd439f947628ac50289f307ae1afc1cf8ffd01821e5c3f988a100d229021cfca2b07ee292486d8fdf142905361f5909f029a103c0f84369861a02c21aec7bd144d0cc67808f67091a3102171d01f06a2460a0f9d19d23363e9a047c3ef011d04de0348a2681f33f7c074c0e9030603a405a810503e503a6171810500ae0cc4209860502d6445c0749113201244ec0cf859f026e08341ae85a7020a015c07c86b516762d6c5bf82998e4a22c207cc41307ca07ec1e8829901f214621aec40516f50cc61718105041a08245408a731542462426e8a8885c7064417141f3841a07ca171c105041a08240cb8a88801f115422b800e85773c9415d422187ca) (ReplayFast.packedGroup 6 0x2a8214ac0bf07f908de07c80d301b627620f0c0a503c103f618683af063a092c1739121046e00b407e829506d110865c4816f16c1105e10d8af4880b152427842eb809e164203bc0772269034e02b85a505d502fe14a80fd09ae034c05f43fd8a620284092812702020e1a1f9c53120ad0fb636d872f0c610c8635d87bc83e746740f9919b225e474217ac47d1e810a5e14b82f482230c8408843c3a20e0f0c37186e71f0d0f0e7c786ed1f110ee603f818487531b7c6d1409d813a10121c5c04b03c50de607c8a38861f119c1bc406f824601bc09342eb81f2277215dc0e3058d07fe07c8a2882af0c0417f8a50820b149c54540e99fbe031c52f820b15f61db407489f7018e082452f40e984aa031c63781ff01f2082c4e740c7820a445c89480fb0596031c0748fcb15f63efc5818fc315f21c940b180eb0b4a2c042f883c30a4e1e3458385e90c1e221c444888b10ce44b47dc879f01120ee457e870b02ae171c218410581d23f7c4fb810501d2031c7ef883f15f504160828afe83ff27ec0828b1081d31384074416d85fe1822074cfdf03fe44a4075838b00ae03a4187878d057503a602b85e901d228441758a13141e28dc36a874b0b4a05b21c5c83f03ff3f7c06381ff1f622ae459e833f03062d0a0ffca0b020a2cea090c191116a053c0ff911102410d063f78460830b06148278fdc865f08e438d430b8b4a2dca063c4130c0a031c88b911302f60c7a063cfdf018e08344fb40c7882a181c1858183018d0c2e7ef879d01d2283c0c1830b061d0cb60b589e4863f103c7e4430f969e041450b430b91f2284217cc09f024d0bae2f7842085af1d9437b42bd8d963722159cd831aca09cc6d542b18e1e1d3c45688af10ce3ee42e742af87fe13b2051cfc902aa028a0eac95b05e104ee04e81d50275023e18b808e822b44fc3158ff8811f0ac4189830d011e0bec5478b1707fe2b5c0158b8b1682079c35e828d022a06061ee875522cd04563ff82bd1705023e158808f030204545388155142906061cc83130566247401582af15ee0acc1ea82fb16620fdc83a882d0ffa06045d142b3811e3ec401582af155a0fe417d83d5083620b43fe82b300562bdc17d8ba3057b03cc30442b3861a2cc2157c2af05631e7404742af811e0bec189830d07320aba150c28d0d7a1d5415042afa1660f5420d882f055e0ac435e828d08590abe535820705650a86157832d05420132159ca7f14090ac652d82070561080645a8200855f1d543f8832f219a0aba158ca7f13e50a2e216882e83fb05840fe4277878e40a20e0c0150022068a047c317011d05860b087b30661058624284910926308a047c02b011e06947db81610f22070413c8ee90626421a135cc191dae11f476641c18626070212fcc41231611fc61741fd9ca630fa029c053089907060159087011e06940b081c10f223edc77441c18056421c04781a502c2097c13582770f220ecc70a8f9d1cb6319c1a987c90cee017c0e381bb10423e4c6af87e70b961554435846f21263ca20c9cc59038e3e1a0b4c0131bf10286050809700590586189802b0d95052e0b0859e821b043489441338d160442015c4a1005504ae191814b0a1d04565a0820714f102d605385c703c900ae3fa802a816302947e240898b520b5a015c02b034a2a4c047402b830600aa026c2ff025500ae7ef804d005628ac1f9917f016210445af8ffd019e298c5478ad7016a18a489c83d1051602245c384d90bbd02261fe81e70bee0222058c02b15ae0fcc8bf8b7d03822a3a044c3db063605a2026c3f322fe3ff40c9802b151e0acc158802b07e645fc54782b3009a07f415e8a6307e60c341258133011202c4179806b21ee0a5c36d8283022a420432842bd91c6298a159c3f322fe0c2c5be41698e4a05a42d682ab102e20643cc88730bb215d2158c31d07da195c1d1830d0496251421591950f5e08e418f819a816b02d45a041fd8f9210341f9881f082e31fc8d78a2f0cca1c4c4a5895b05d60bc40fe82f883031b54187415b814a0772081c3c906d10226125830d030210ac179406988de0222015c3f322fe060c034802b040e2a7a034c3f3082a45fc047402b8056040c15e402b882a136c047810306061afc1eb81a500d242dc1f9818307ea2a0c20d882d105e20cc40a87f310b2228c8738a631ffa03040ad82b1056629ac14583c108220f4415583411552450c55281770a422024272832b005501a60818069057b060c52d40698206105426d808f073a0c0c35f83d700d23ff445088a701821fcc80b40698d7e439c0c18aa51532148403486fb14d61a5c125830d01520a0c14383a30099056e1eb815a8303102446a404d87e622ec0264103882a136c103808f826e023c15e8181153e0e2c08180c68717060454f891d16fa2ba48438181153e2e7c592828d07ee0c0c89491171f8603fc0bd8b6903f22d342078802830340440c041f987b20e2c2168b8e83032df45cf83f915d2436c7e58b4c82930fbc2a780df03d60ce40a488e08147061c0ed408f830210945c586bb0bd604dc1d481f9011e2e2c2f586bb03f22d7c5c18b17018e028c2138a8f075e17e45a085ed2036456a0fcc0a506262e0c7e182c307562a3c58b85f9084e0ffc2f6886310d221643e887bd03f203040b1812703c6171c29b4425826e060425083a88147))) (q (q (ReplayFast.packedGroup 6 0x5ac37e86cb16fe2b6435f818521a23e1c2d98a2d014a035a0c2c02916ee1a645c5863905ee3f0451685b31f0d039e01480e70b862e2a0aec029171605745488b890bee20145168167030a2c645c48b7702d62e14228852503fa036c3658f37011a36720fec0e1017e45fc28588be830b00a45c58fdf100a2ddc0b58ad902ba2a441ff828d05fe06140708a710cd62e1426785250ba106165168b4307361a645bf80db0d9614ac76b8f7104f23a3a0aec18502ba03640f6415d82ba061601481851716428c2a684130bfe0db43ed843a830b00a45c28b8b214617fc0f6909f03de08145a183c521822d84101911301660b2c10f8a2d17120e340c283b30b862ddc292915c83bf14940ef40e78052039c5c541618cba110a09dc26f1fed04862088146822f0f146f5410d85f6326415382a918f1001e3418006820f01ec82740e78a6a42a206bc155020e3f242dd82f705d6039c0ee81ed01ae18ea02bc387005a015c0f8410583fa0584082833109123c32082c495234103e62f5859a81b72b6435f8b7e81a717142b18ff10505033635e86bb15a1032e0148b82818f3fa4222409384020482014cfdf00520f9c17380290126082c10689d081270b9c01482a114de082450540578792380a014c10d00ae00a4150860706ca1c7c8678057128e231c42e80290b6217a4104820d0542041202bc029019a0a843ce811680530a840148fb101a500a604980db00ae0b2410580c7123a276c01480e114e21c3c4a38399028204f429880cb05f6095a063c20b054204ec2f4809301f2031a164c0570126036c15082c9144e00a40708a230a620c3412b42c98126036c15089e913f60cfc51340db854204ec06d42a1907e015a14cc689070509b6038819a84a71c642f242379c1a40840ffc07b023d04ee3ce8056824345fc1e28a7101c2048208bc209041a2a42086ca9300ad03e64e7811713a9036e516820b13c1031e4e6820b13d1015e08682e700ae03340638a470592034c2968fdf02d6400450989f101821c3c2a884d1147d031e063810d0be60b9c0668fdf01f2283c50b85a501b60cb207cc0f905ce04340668a3d01a60a640cb8a1c81f30b9c066810d01f2031c2f9825305ce033408680f901a6031c29682e1032e2882086c7f501a7031c2f982e7019a082c51281ff02d627a40698a2d0b4a036a069c0c705ce3ff406080cd041628940b589e90d7e179c1ae82e7019a031c1058a2503fe14b42f385f310b2222421a40c781a60c5c069830d05ce033406380d302d603fc4ec89d5139e27341ea837909c503fe894810d01f603fc45f411787ee0bf2069c2e700ae033408b80d3123a27742f7816b139a241409d40d3822e0b9c02b80cd123a27744ea85ef02d6273418180d3027708dc4f040d385ce03340b589cd00ae27742f789d90bce3ff453180cf11c60874069813b0da2236208bc2e700ae0334063836b13b227742f385ef0a5a045c482826c822f0b9c066836b139e276406389d502d60fdc1ea8117139a1afc1bc86cb13c22e9c150849886f303344ec8ffd01a603042ea436b8f7e0b9c02b86072252181420980fb01fe060c0c888bf212a43d47be426d84da2782063cfdf018e274218fca9b0db216f2185c7770b310c2620c8ec485cf404404942e18be616941b58eec83ff015c0ff40898bea0222003c409000d0b5e38783bc8593015c1bc41618b42058215ac3d505c109de18488ea81f30b2409b40e981d22c12066c1a501f1032e1ea88aa8007033400180ca83bf114448140938eda024a0c7c6bd154106260c4917d055232020c4ce07196e3a6a0bfc38b03c904ee35f852d05ad024e09d817f031216942d78ad501262b3a0c4c13b1fbe05fc55c82b515b2251c463885d09c229442f98a7f15a2179c39f417f94fe063c270813b0312077c13b80a702fe0cf4462885b117a20543608fdf01b616840aa81ed03ba03040c383b716ba2a2c59e8eed170109de0bf8141061646120efc189027629fc2708fdf03be050413b809316f509de0538fdf14fe04ec59d829916b605540f685c7030e07720efcb3b00522de20c4c1890126077a0c4c1df14fe04ec0c48607056a2e2436587910d7e16942e38f9283bf13840a0813b14fe06242948607056a1b2c3c886bf0f9d062615a8b7e82ff17bc2f98a8c82fb0e7c5c0413b841604ec270817d14b20ad40bf81410127055417b809303da1124067863a82ff138409d8fdf149a29740148a5682fb04ec2708a7f14aa179c7ef8a4d0bde0ad452e826d0a3e295a09dc17d02fe024e0aa85bb0a7e3ebc0f681df03ba0f1c0678093027505fe0be817f03120c7a0c7c1550b760bdc0f6804f019e1a4c31d87c282fb29fc270815502fa0ad40c781ed0182082c5559199067a231442d83b71545063e1058fdf09c205f415a815503da063c2f785e714fe181c365879105ce094e296826c831f29ec2d2866c82fb29fc270817d04162a720bec2b514fe13847ef817d0416063c8c48a7315420bf4532417d9fbe138453f82b5041605548c48a731542169414c89cb15021c7c7d781ed0256061c207825304ed055e7b88f0109be32ba095c17d0255035605280d4822f055c08b41058b1a041430743fd9dae0a9c730436b86d6206214cc5a5071e0a6217ec2fd044d0f9e48e80c685cf2a4417386bf06060f9c7bf42e78a5a) (ReplayFast.packedGroup 6 0x1b541998b67073a0f6483a882d0ffa432c0b58ac681cf104c06d826f0bfe0ccc4c080db01f60fdc89480eb0bfe104c88985a3105a20bc3fe8fb902d60534073816d15c623a445a8ada81cf2b745c990e31689036e06d891d01cd036e015818703220ea41fd87bf05fa0c040b580db051a1af40fc812b1f9631bc16183910309054629185ff0c8205440e940fb8f7e03c6194826f0bfe44a488b83b902c606540788b13162a13b458785ad0d321494228815d01f61daa0aec5f501d62c44268851510ca21bc0ae857681f713b42ff91172252104c29980fa832b0ca488b83b92252104c270826f0bfe04dc5018a010a661dac86989fd0d32149422880fb9e6a357401c8fc10d3e19742838fcf009613ca078c26f01e213b41948b1f163a17d407d878b164616b41ce911702c606547ee871f05623f7c57e41958bea44a407586d10f3a117a07dc26f09da2c7489480eb082617fc76f87871fee186c36887190d4e241c22f40f186520e742ff9117077244a4209826f01f61e1c89b8ff70c3a186c078868b0e6a220c08983730a92151a07dd12901f617fc2099113032a09bc19483e90f162cbc1ce826a87d31e2c1948699073a445c1dc850f0a3209ae2ff912901f6104c8898329222e0ee4270826f02d6064445f88b51fbe1b2c1f4810b076609aa28cc5ff225203ec20991130329143e3c5912901f617fc209911304de2cac228819504de2cac29285ff082618647638f351aba00e413c827d235a05ac1818ab689db17fc3674329865222e222fcb231636117c80d88e886671e2c199862489cb00ac129417f821605fa271c21f0d7a068221bc62b1bb90fa635e86bb155d06ae6cd8ed5035635321e4c05b00c234220c7c8cd031e29521bed0231ae50d3669981bb180d0c9621080f3085908ce0ac8232847331bc09b4233867e0e647ef82e682b3069421b839d07360b9418e8389081a00ac3c887c906f216b41f4835d02ce08cc821872d0e62032c1a6837d04720c9405485cb02b10d36125837b03fa1b546da4239871208e40fe86d5038a31a211cc30d152a09fc11c895a82b30c747ca8da90daa0dec0fe830d05e62a540ac83c9069a256a119c31d04660fac46590b520aa0cbc38a86cc87d3069421b839d07360b940158791226e1cc40158f7d0112103418e81c5222e44a448e83e9031a44fc10584290d7a027c63344dd80561e42267c71d10521ba43788f9689330f6432544698d7a082a231c70f05cd116e245845b10f20f1a230c2070849115e2fe8992805300a4859408f8052023a015c029005504de014813688ab00a484844498052421a21dc029166d10de01490b687eb00a41fa4435805240da218c02916d510b601489de885700a44f9442780522ad2212c02914d510860148a04881300a459843e780522e7a1eac02917310f1e01485b4877b00a458643b780522da21d4c02916c90e360148b5e871700a45b6438380522bca1bcc029170d0db60148ba4842700a41094215805208521b5c029153d0d960148a7886bb00a4547433f805228aa198c02913190cb60148b8a860f00a45be42fd80522dd217bc02915810bae0148b4c85cf00a450a42e580522d02170c02916ad085e0148216859700a452242c980522922161c02914650a860148aca84a700a457b421f8052296a108c02915dd08360148ae8841700a456b420980522e8a102c0291649080e0148b2c840300a459441fd80522c5a0f4c0291481077e0148b52834300a4556418780522e5a0c2c029171904ae0148b4681cf00a459040db80522b8204ecfc902aa04ac2e280cf030e02740ee40b181be457c18383ef0161035e69f8d4d08ea3512058c28f22c63faa044c029171602c404485b71711022601480b10b42039c5bb8b8b01ae2a442ff826f1632036c5bf8b8508a217d436a82e510ca21bc894911702c602240aec5730e3e14e41298fdc81b700a45c580d7152214cc1378b190bfe039c5bb86990826214c5c284510a4a1b5479a8f3920ce357431691b881af00a40588b8b0b8a159406b802901622e2c309861701ce057206bc029145a059c2fb80b101ce2ddc5c58b8508a2035c43888750f421f441578b19030a0b942fe899316fd035e01485a1171615dc38f872503422d82058c0e716ee035c5c485a900522e140738b770a4a077c54880d7171211445c580b1145a059c0f4853303fa05ac36580db1e8507f60468465109a1a343438da50752369a0f4cf33011a3662058c02903be2a4406b8b89170a17d40738b7708a22e2c2fe86fd16fe07f40f482e510ca21bc058857683d300a45c585fd01ae2e240738b77170a114436886d51632411c1aa86991e823fcc18680a52046198c0f441fd80522e2c2fe8b850e3e07f436886d5208e2c620fec029171617f437e8b7f170a039c5bb81df1522035c5c482e510d240143e8889f03fa15b41578b1904221c9406d82c316c107f601480d717122e145c585fd0dfa2dfc0738b7705ca219443781df152217d422885730163058c058842083bf00a45c585ff0dfa2dfc1378b1901ae2e240738b77170a114430c86d505ca21948028851113e44a4429810f0b52077c10884df194906160148b8b0da241a206bc029171617ec30c8b8502d62b6437e8b7f0652035c5488185073e2c620c2c72f21d9035e0148b8b01ce2ddc2fd86190d32)) (q (ReplayFast.packedGroup 6 0x3742207cdd10732370423984b51b7e00dc0308e130c161ea43d38dcb10d641b43bb8dcf0cfa122c290843e873312a41cc86a11b9d0e668728be7100e358434384a90732099c01c8db71b7e00dc4544399a1fe09fa1c9c02b0f223742185ce0d133a049215ac137040e0daa07ec16b013b02740788136813b027415a8aae813b03f404e8ac881fb06940c2820d082203f446d8aea81fb08342fe81a501fa0e4c55e870f0616125c1de430b841a10442fe874d0ea61c7c39285a10f0a1e2457390a90a6a14fc1854393916e1e8c207409d841a03c404e813681fb0e4c1cc8ac901fa2af224bc5350b92186215ac20d0bfa03c409b82b51066228c40286cf0a360ef437c8ae4856b03c415a8185157903c61ce80f0892b0ef424286f881e308342fe841511022bac2748fdf0d9e2af41de82270e1e1d4c45b87a31e4e03c41038a54881f083409b8185157a0ad42fe8aaf014a17140aa8faf1f921b3c28580d916b204d420742a38546009a16ac495092e0b541688d6a892f33141698cce892b359c6bc82d9198d124e3b0901e85cf0b2419f82e71fae10aa0a0c26504ce0502165c6bf05950fa61f383e90341023e7ef808e85970e3c1de86fa84472e5423d82ca8223088c08841338e0204ca248c47108a63c1a247c6bf082d0336066808888df39b423a8e68878f11bc1e3443f88de10fa246c46f20dd1176237845c800311bc000448b88de426222cc46f08b1036e24680da8913123c06d44878916036a242c52501b5120e24480da8903121c06d4085810a036a23fc49301b511f62d580da88f716a406d44798906036a23bc48101b511d623f80da88e711f406d447188f6036a230c47901b5117e23b80da88a711d406d445188e6036a21ac47101b510be22980da87f7125c06d4329892a036a190c49101b5074e0e983fa851f375414742fd86520bf211dc40d04750b7e2f58320812729fc049402785fe009a032c06505bd03c6078828a85770c4c15d436786260d9a07dc0fb0515109617f830316290b9624280da855f0d7417280cb060e17e429084d122b6406c289406780ce03a2151c2a3055d05d60ba85690ace35ea0e9c1d31b4615bc7c544139ade05d42b58e8687f736447a0856b1ea50fae277903487d30e7c1044391899e20a41c888290dca1bac75543d9813e025401643cd80e24444882819a840707945e68136826b04d409c81dd83ba080a1e5c1bb037e31420bbc17709b202ec08f43c18782071c0d98be08783369c0d78c50877b1a6406d40d78b86154c2ab80db1c1a035a1dcc1b7109e362200ec023003a0422082c105099a036a1c7c52b01b50d262a185608633067422a8daa85f3067422a8d76857b45ec06d42ab82de0de214ec45101b503e607c8408852f1dfc12f8c7d054e32a212fc2a5055237c20a0c4cb0282036a0c3c4c7030e036a0f9c1f301b5072e35e81ca844f16cc06d42058a923f3a101cbcb026d035e06b82031a8e11c46a0420388f6121c69e4201861a0be20f5c6f11f3906e626c86ad052d064684e844c814710443dd406781f207f4033842108c21814051853f0ae1028e07c81fd00ce1084387820303220ef421a831b0e0a206c155406789c203e40fe870f057a440445e8815014a109403382031dda0ef41d580a280cf03e40fe82bd0052089c21281e70e1e44044618813117a0e641ee875503d6109c14e81b906320c6c03383bc83d70cac07c81fd07321c3c15e9101117a4014052808f07de037c7d8820103d6047c09382050bf204f4075851b09a2166c28b842f077903e6195819704be0ef4387883f2016081409e80f8857b17ac53f82048563101c15840d18626049c09280d11b61003e352800e82ff14d40bf41c38bd60c840e188e884df0f641ef820a84d709a4179425f877a0e3c074424982de0db20edc4490579054e0a983eb10060d2427d81db019e03641e5807d130d0756208824903a905060a0826b04be09bc61840ed813e03b217cc0bf0bb60e1c17c802c876b14cc28143338312072419943a9835e2f4a147d0831b8d05fe2e4828f014e05fc092432d865a0bda1c8cea30dc23a92199c10d19150cb635e82e085bf19ec16f4329837606bc69642fd97ae069c5f142f5994a3d0c26f8ef085b709f41348e2885870c6c026428b9fbe0b0a0e5c3f7051a0a2c0e542c38f3a05ac3df802b123a039c22486cb011e007e015801e84af14c412b42b186263fba147c0a70a6a049a137c26b08f63132135c14104be124423c8c3284bf125424982f48477088c1bf414184be462c24b84811e69036e06d8140847312ac7064229804613620fcc5332151074e2b385691b59061e0c38229223a14120cac5211139061e1148187091211c46194187984611f477941478bfa0f3414782930e1a051a0c2cfcb0471012e1f581f1213e44a4025911681cf039c1058301084d060e089912882f70f041da88f705b5058e21082ff0855057619683010811054635e83031d61039e17f830303f90396030808681b744a445a80db0f7e039c0728b7701f62dc436a8b6f0a4208ec0b58ace81cf060c073412b8a6604da073c0e701b603ec1fb8301225203ac2ff84132226445c3df819102d605347f08b3520ea20b43fe812b02f6054420781ec825728c40b689ea81cf064406d80fb07ee0c0489480eb082609bc2ff80e716c6) (ReplayFast.packedGroup 6 0x302c330858911e23f045dd8c090c6a0314603810589ee4382062c68100da086432a822f0d461f6441a89110e462082055c0830d0a02ac5ff845121a22ff2055c68508ee036c8688e688107020c60084771cf5020e230847f17fd01a674287391d0d00c6343803304fa099c0188bf501322ff417280430cb630046b18bc70d3e197432f8c0718161ce46068c0f00d21ddc6044069843219ec03286a30fce1fbc2ce90f28063099c06d80310132386a018c06901b611fc3438227006602647358d6319ce1a7c7e0865d1cea1ce473b8083191a1ddc01840838d0e3f0473a87391cee089c2c786870d3e18bc7e085e3010604dc1d583750e69020e1f591a880d3036c04c8e78806300c43d487a7205a20d411780651d5500ce0838dc501562f9c01983fb08fe11dc06d8dc7000a37046df868721a100ce03480ab17ce041c6e281c7006501a60558be7020e371402e805f00c235846db8dc100d236f41338dc70e7a0312034c0ab17ce017c6db80611b821a5402e8d61020e37143a387411b9a41046e7403381562f9c0198dc1025e04dc22380ab17ce020c08380691b8900ce0198dc7010602ac5f381071b8a127c034cdbf006e01a2019c13301562f9c019849b1b7e12ac7d14033820e37143a18dcd0d2e020c0558be7020a1564697803300d301a41cc87ac8267041c6e287491b7a1a5c04180ab1b82050426440c5a092373a055c0c5015612e46e380a1000a041c6e290831ba21cf43bb8dce8157020c0508005018a041c6e28dbf015612b46e38dd10e921d0c39e8dbd1b9a373c1668d61026634bc1a28767096904ce0d6845a8157370408380c50142130c0c58083000a02ac6e5850908b2212443d8dc5098a36f40e483c68157041c06280a10986371405584c50d3a36f40e487410e8e04dc6e78dcd1ba204cc44d86ad2005062e34082691b6d02860838dc5018a12fc6e3845d014234bc06284bf1b8e041c6e287430e7a37446e68dcf0eee0d140db8dca8143031405580a10a5e04dc08381bf1b89028606280ab094e041c6e28097005614c40898119026e0a2c0d981bf1ac234bc098826d202602841b991530b2e076a062c1071b8a03146e084751b8e062c13e8dbc8317041c6e280c51b8211d46e384511b7e19847f987411b9d029e02480a6818b026c0838dc50d0e1a446e3873d1b9d029e226862b0135020e2b28107010637146e3873d1b9e1d246de828f0b5a11ec0628137088e029c6b085691b821a442538778814f01c41b9819f20722ed2041c1071b8a16b423d818b095a37042b38dcf0d0a029c6e887770105062e14781071b8a16b423d8565031604dc22382810d0a0dc46b082e91b7a1d1c6e6902b06f609fa1b8c18b020e37142d6813709b611ec2238dbf17ce00dc21f88430f62017403442e9a07a0dcc2a0855a8503041c6e285651b9e40bc2b38d6122e637020c5c28f17ce041c2b2812f1b821a1c0c5902f22e235820c5c107051e2f9c2b282810316078a147c1071b8a15946e3873d0e861d246e78dcd1b7a0dc414140c5820e37140628d610ad237043488dc70aca1d0c6e887491b9a1ddc6de902b1b960e940dbc7670dbe3722062cdc7036e03143488dc1025e02ac5f341b7820e371433884751b8103162b280c48107041c6e285691ac2159404180c59b8e041c6e287430e92373481e8dbc810704dc6e58107097212fc002850903d23fec27f808301522f9a041cdcb0d0a15940838dc5010637042b4812f1ac20a3c09b81b71b7e12c427e8005018a31da147c107038e37120dbc03700c2041c6e2812d00d237343d38701106a0a3c39a40838106372c34281071b8a127c252828521ba40348248dbf000a36dc13f8cd305e601646b0850d05d20b640db8a00831704bc6e0840f031636fa207c2811ac201740978dc10d0e0ba60d281071b8a0eac096902b1b990a0609790491b8104be0838dc508ee041c6e2812f1ac215a4207412f850236fc22781a5020e371417481cf1b7a000409787471b990ba600282e91a5e00cc6e887770c16372a097c2e9020e020c3c982811b7e04bc3d38835051e45042b2840e851f0d4c1bd828e889f12c40838dc51b8e113c22ec7491b79113e6e381071b8a103c2b282e901060a0c1b89064881f0ba403081a51ba2041c6e2840f08ba19e48224141889e041c6e283c710ee41b422e86750d02371c6db84b102810ba60d2810705d23712140c1a5020e371414082e99b9e159c174840f90920e6643d83c68503041c2278083087a1324342803700c206946e2869d025a01a46e687ad0e0221ec1e381071b8a15942b487351ac20eac1bd8280820f0e646e3840f020e12f45f384af1b7e128c6e08061006e384c255c7a910d62ce2147c7271b6d041e25584b71b820e646e38005051e373c2c1810721050a3e1cc8dc7000a1cdc14786eb209512ae20784b71b8212ac09244b7896e0e6422781870152103a25bc4c1081e12dc5f3849d0732418c2aa8137037634ba260c5c7081d12d63758dc889171204002440f87320ef46e34399873237042078be70982122c00284351b7e1554538866e8917122c2078be7014a103c5f384b504fa36f409b883f046512d62078be704fa06946de81bd1a5e12d40d88d60896b103c5f384c10aae373439d89bd1b9d103e20780050732370425d845f1b7e1624460448b8c2e)))) (q (q (q (ReplayFast.packedGroup 6 0x1bf4093813d0b42075c07980ff14b2081c4f840ff8d7a0c0c07f820705ae284a07fc2d714ed03ce0138ad5167e28a48a58257077903ae11f816b01d62b5408d8b7a81d7012c079816b0436053c09b814d01fe03aa0a7cfdf02d6086c44085fd0d9e17147e481551f5e201406c8119078a0d542558ff12032158a08dc5eb009603cc0b5821b047e17f487188c510b6046c09b8fc901821ef45c0411b8d9e0ef4113914a81ff0c0c47483970331012e270804a81e705ac10d823f004e3f7c59f8abf169629dc18188e90bd60fe4462849911460e24306817f059503ae1038a9c811f14cc538814f0401012e89480eb123a012c11f888102d6009c07d808f15aa02245c083df084a1b540ca85cd16f61214078c0e104ad023e30680fb07ee0c045619075105a20cc3fe88a3011e03c457684ed092903c61fb830102da072c5d0408f96a205b455f4027811e03cc078802701fe0c4c08d814d840e296208dc08f004e03fc7ef80f301e2081c53b839702362aac17d81cb061a29a2047c0f3062e03c4047814d16f614cc0fc8a87011107e604780f3062e03c40a68b7b0a6617f41898ad5004e3f7c30c86cf167e16841de914a829b03cc18b80f1170203c418980f3062e2b5407f8a8d073e0c3458a40f384a207e404785fb004e03fc18986fd01e60534146c207031d053604785fb03f2186429a831304a21bf4365814c81e7023c2fd81f90c3214d418982510dfa1b2c079814d804e05341464251811e1e2c128428d844e0ef477082791f0d09460fc808f0bf6186a0fcc5b7011d06a622f8f5482fb06bc6d5414d804e03fc18b8313073a0e6c186814d14de2ae457d8b3d03620a8a0a6c30d004e0e740a68c6f01e20c5c58a831315aa03fc546817d16f505361868027072a0e7407f83170626023c0a68a7d158a2c240d4853316b60e7c5ae41a99172023a0a6c40d0299060622f84831e71053618e83890e660dfc128814c82f71ad41d983a481e3023c440817b0302009c0788207011e16b418b8089229622cc1de4181804e03c40bd820702ce3f7c18b830d15f60a8c59e417b81e23f7c0138317062605ec1038ab882f7009c0788207011e0c5c189817b11022b620bdc0270736023c2d683170626081c38783dd0bfa1b3c1de8753115e3ee48ad875f03522b42078cfdf011e009c2d680ff062606041ce85fd110205ec52e8a4d0e1e1b3c1de8753115e3ee48ad907301e206a635983b482f70c4c7ef8181011e03fc4408ac302f606a41868a5e8353023c2fe8027073a03fc17d90751066228c367849514e905ee04781811fbe2204186808f0bfa05ec1898ac3004e0e7407f82fb14da41d441988a30d9e1254553417b804e16b40bd808e83030c5c07f8fdf14de0c4c528808f004e16b42fe8881011205ee8a586cf0779046e440808e81e7023c359844701c2417a013c08f03f21714186831701fe03cc4ea81e7062627a4047811b0a660bec4fd83ff051a2a1c04486bd144e009c3ff8181030a282a079c30d01e60d8c50384af030a12b2079c4af06c6115c1fc80f31486009c400818510660c5450b40f388ae0fe417d90db01e6061450840f38d7a1d5414683d707f2079c07980270daa06a43ff87fd02f63ee444f90730e8a1bd2257c363062612bc4fa4363811e0d8c08d44af895e1acc08d808f076b29c407083b4895f115c1fc831305f61c0c0c289e4895b115c1fc90db061a27da22bc31301fe273404784570f16278435e82fb061a273c1fb8703030a274222bc08f08ae046a0fcc08f03f2046a255c1f31b861292074c0e91e76311c22f8f06894f3c4477b8477184d0d565f583550f1112961de8c591f0e11dc7a644a3a156419a24fcc671eba117c794449d9cb6348c7d28f5d14ce36ca08dc08f026e171404790a9026e046c7e4449b8936313c612848718b1126e24d8f0f07f63c6224dc48901b63e1a23fc47b186a313c2288c2488f711bc78784771de911be06d845f1e8511ae241847f1e1d11761b88f1888b7001474e8043183d03a60748ef908e630a2074c48301d111660e38f8e889718b422584d8889f04c41e64447862e0c4c06643a9875206ec0d38bde87530ea46954191893a15540c8846a887f10fc78b8f6f0906315a21fc43f1e1611fc616443f85ca036c625432f80d239b474584831805044618e832f022110ce22f8c1a80cf019c204440f88921b2c0738eb08803081c10f43c7853a0bd21d2c19d1b090e6676a8ebb08a63b1a1b9c4d700dd0dc624384511e990d162298e8085d306840b2838a859b20fc06f80f4857f39e4744845f181d0a3e625845f1e7d0a0641f8136845f1efc0ce81eb88020c5c80341db8dde07aa0dbcc03035b117c736419f88ee11445fe418b88de114c2438e7c82830f1488540fd81fa0c1a099cc5f090e30b2097cbbd177e11445e14107820e036c23b83fb19ee409467e410799f6122422f8d15204a3412082cfbd2326157a07ccf091e7a117c6244083816e020a074cc39086a311a062c0c508ea114478f40c59f16114c78a40ab81f203a2041c4ef09b101a6034847f05ca2ff2034cc0101b639aa018c033043200c413e8267010602ac062847701b63a1c0348e1d1cd2197c33f858911e23a246478e831f8218d40828e81052e195411786a3057e1f643918432818b020c5fa8bff181a18fc39c8bfd181e) (ReplayFast.packedGroup 6 0x1b8c330865f0d2e00d415389b90fb21f8441a90ef041e2244167814301ca08fc087886104a60bdc3ad816c847f33ec436811f0ef606ec8b487d319850666034827d0cc230b477e865d0cc201a40cc8f2884031f6441a817883af43bc072419980d2198c3308de90d3a1984018804100d2021401a89b90fb220d41079127059e42ac7964143a1563caa042c2671c72099c717827d17ee11dc0a58e3280d3006c0348085006e1a7422f80410062198c32e864902963ffc0a1414b8c2e06120a1cdf5023a3d72042c69d00d2117c06d803104ce09f4331865d033238f46f6811d00be1f6441a91271e8a3d2c8558777059e455c7a44069806209f4331865d0c9201a45f480fd186901a6018826704fa198c32e869d0c921144042806917ca2fec07ec04303ad021641c80410cc61a74324801b010a010c222408584fa2fb4042853702962fca042c61717e501a6331827d006201b441a820f0f6a0b3c8558bf1008600c413e865d0c9242ac0eb8c60808300c4133827d01e6198c330865d0d3a001422d806902a226e43ec883501fa1a7433080f304fa099c0188663000a050c04280690cbe03a422d865d02a226e43ec883504021f84420845f1a8a006c0204201983e38c47779127041e04ec78241458fbe1f140a241438cc603cc13e866108b6001401882670cba1a7432482010286310c0ebc9b90fc221040eb41438402076406d8e411ed226e43ec8835224e3dac0a18d0b0eae19fc7b68777087d08060ec8eff1e06307c71889b9054e1f643f0883521de449c782814319f21d5c017867f1e1219c41dc41d983b23bfc60f84771ddd07660ec80db08be3cca0eccc2f08a230fa042c1d900d20804042421b93721f8442082198c92075e00d8444810b198c0798005006209f4330845b0d3a19740a889b90fb220d4042813682a3054478140858062099c13e80f30cc21a7407e869d01e609f4330803104ce02140fc9127030242ac16782450cfe075c07c420180d2198c079827d0cc2116c002803104ce197434e84db0c9208040fc82190fce449c0c090ab059e083c79b8eef1ffe26e210cc86b205a11144dc8f028403192460f80c701f907e6718845f1c75075e893818121561ddc167820f1e7d06060c08f0481fb307c6178bf901fa05e6107813b859e42aa034c2790d3a18ac171403184ce09e413e80f30cc6198432e865f0d3a192401980311cd63a4c0348e8b1c3e300406988071ae23a3c73582190d423a5437f867f0dba009435b8340806309e40bc86630d3a00c4330865f1d4209f413c813b036f46a431c8185829614da0bcc65d0cbe1a740bc91a90d4215fc0bf90ab030a185c015841c830b1a7432f865d02f205fc85586a119aa46a20bfd1a90afe1a846b1826704f203fc0a085370eea10440a3878482f309e413e86610d3a05e430b82be82f309e413e86610d3a14dc15f814b8056051e41f8790827700c4090c1b71cf903fe30b86a1024103f607e8c2f17f2446462240fd88be06048938e3a81a7300422f8e7a8037006c07f80d30cba1a74079862b01fa0e8c32f865d234609e413e80f30cc21a740bf84db0c5618bc44b8639091e1cd4232872501f1006e07f84db01a60ebc09b83ad0cbe19748d1866100361aec044813b0c2e06142b1814b03ad04ee32e866304f2197c8d183ad0d76022426d83af026e18b48d1813b03ae051c7d9401b81fe136c34e865f0cba09f4330801b04fa185c0cc815d8c7246a200dc65d0cc218b4315849f18ce46a480f80db00363e4c26c913081ff1a7406983ad0cbe19748d184db04f203cc33187910a6e136c7bf8e970d7611240ae8f5b1129034e34e865d01e609f40bc80d301fe00ac26d815109be112406f81f881a7034c330865f0c7103fe13c827d0c5603fa0e5cbc901b6345a0c2c27902fd05e626d80d30cc2197c31c869d0a6d034e1e980d281fb09f407e815081a705e413e80f30cc2197434e818501a646a40a881990c2e127a0a8cf3708be310a069c179030a034c1d9840d02a2136c09b86bb039602220fccbc108be328a0ebc4db0519072e0b5828c81a705e40c2869d04ce09e413e86630cc20554069419988de30d42288c4e830b136c13c80f30cba1a743c887cf09b611240bfc0df10c105e626d80f30d3a1efc1d883a7026e06740bc85cb172a115429b8d9882f30e9c1be416d8e1e05e20a8c5fd0c5a18ac8dc911721ee1e220a7c021024242aa07fc351024903f613c82e281e7146c330865d2382009c07f87590d3a0e3c32e814f01e60c1c07e879102a103ce0a780270d3a0e3c28d86610cba05b40b5809d02fe04dc052812501e6050c32285bf08d60cbc3748c6082ff009c242838f16f20c0c1ce8e711cc6120c13e8c0682db053c07f869d071e1af40b5809d813a2b420a7c69d090a0e3c11f83d4829b0d2c44640ff8d3a121407f802b041103fe34e8485071e146c330865d0cbe05343b780fe829b1a74242838f0a36198432e878b23822e6a08dc78b0edd03fe5cd910f132503ce079843508e63092079cef5090630d2075c0270a6601ba025c23f110217f40b5804b01d602245558af507f20c0c0798b9d040e061409b8b55062a20cc4518497059503ce44080eb047e02240258aab0bfa009c29980e114e21bf409381d7040e291a075c04b047e17f40b5802701d614cc0708a7118de)) (q (ReplayFast.packedGroup 6 0x89c6498e6d09be422a018c0630d3a02743c78030813b018c005827b0232218404a80a50226016c34e801b0cc6198432e865f09ba14cc30b9129026e0ccc08d809d026e185c06382271d7a106406640c7831e04dc26f86390ac6105c85d847d02ce31d2031c00b014a044c02d862b0d3a026c134827b0036198c33091b700c608cc7338ec501fe3b42031c00b003646dc13d811910c2044c02d862b0d3a026c13486630cc2197432f86490a661dbc03180c701fa041c0508c9719de137c156908a820f03fc0838dbb190a336c34084df055200f43f44107866e0a9c116809d0d8a1f6426f842f106a32243ab8c7281ff38b46ec80f719e903f614b809d09be32b2063c5330ede46dc08c8e79018e0a9c1548c7a818f027435d83090111018e69d809d1e5e137c6438c711956325407b8c8280b71a7432e86610cc6006c005827b04d218ac04d805b0a66044c08c80a5026e018c0638617066603f41138f0f1c0e3d0c68b91c51ca103f60e48e9a818f3ac472d8d231982385416884190a223ca2031ce2b1d9a3b046eb8e6319e604348e2405b80560294018879104663ba2018c83f0a6d002e00d86630cc2197434e8649033243fc005853709b6016c018806318323b3422f8ec080c7031c8da8062818f37c45f7845f1bc5018e77a815d1849016e005865d0cc61a7429b82bb0056066487f82630036198432f805b018e018c0a38f2e818f00ac7628c111ba6397c3c8803513721b8c15384150fba3b0c405816c80c700ac00d86630cc2197c34e873b00c6094c0638337054e0cb415f814d0f21031e0198de91bce1b8c6f240638036198c32f862d0c561af438782f7069e10ac119839507c20444150405b8d3a197c33086630036002c29b81990056098c0a3805a80831c3c272403ba37e0472005c69d033243fc131801b0cc6198432f800b0c2e00ec020805ba1fe0afc07e86e300b6052c22f8f5f05da42aa02dcc1b17e631a420c82a7023a42ac5a487dc80830afc7628de9185a07140a180611df900ee30b865d21fe198424f40318cba197c7ac806308be318a005c69d033243fc02d869d0cc2197c01882630036198c32e86490a66043c4308041018e06240058c2117da313c097833709be2af40a6809c8017062407f847b038a041c22f8ded194a0bd40a1800b0075041e7788ddf00c2050a020c69d0cbe1984018801b008204ea02dc69d0cc2066487f82630036198c32e8533020e04ec23d8477038e036c7348cf71bb6016c0a1413b8036198434e813b18221144609413b8d3a197c33087470061041e87f80c7020e300c6108bed189e1064153811d0fba202c371830502763142083d0ff018e03fc23d81c5026e078c03e810700b6050c0bf419980361a7431580270ea105fe6ef845f1bd9057601a9103038a075c3f040fd81fa31aa0a5c03708be34247688df5220642344e140ff835a39f2020c0db08ee1d1c75c4031808200c207ecf2f08be3d8a063cc171d7a117c7644085810a11dc06d8efc810b30f42288c2c808301046148451187101a622f8f4a808311dc06d8ef880633c4c7a3845f18a500be6768ce708a233a200dc0fd02960214034826704fa198c32e869d21d6006c07f802f00d21a748d4865d01fa0104133865f1ca21a842bf817f2156198432e865f0c720f4c20e8e5a805f0214324869d0cba198c13e806901fa43ac00d82670062052c07f80c7006e111441c8843106a1ec43ab802f0cfe003435081af1b49031e5f78bdf189e010c350800d018e009207fc64901b62fbc5fd8bdf0086111441c883500ca0094630800d0eee319a07ec0fd00d2198432f869d02b903f607f80fd00821a740c240ff806202140cc8037043601a401880410cc61a740db861701fe1b8c8558e16836f09e402080691ac609f408f869d01c214da0ccc069100e052c020827d0cc6197434e819917e62f6430b853703ee0aec015828b09c506660428031023a1f844208043043103f60cc8085006209f4331864901fa2fca0ccc0850cc61a7406d8e090062021401b821a829702140a58037008201a46b1826704fa197434e819919c6072c4038ccd11521a840064199810a052c01b869d01b601040348d630062099c331819919a2338408e88070fc23314877805d212d06660a5805f010a1a7406d804100d2358c018866321d606dc3718198836f335c66581af02850666034869d21d6052c04280411ac600c4331865d0cbe1a840bf90ab19b2333c69282a70db9052e042804100d2358c018827d0cc619743248bc501fa2f22042c069010a0104330865f0d3a06da0a1c03513ae26e2042c27d0cc230b4042804100d2358c01886630cc2197432f869d1bd200d44dc87e10dc643bc79690ab02fe3c5c68181c7005d0216330865d1e5101a60a1866100d209f460e869d0cba198c0188041010a3bd46ed803513721f84877805f033209f460e8087038e052c778416d82760c120a1c0310cba198413e80690286309432f8c2903321a7402086e3184e1ddc615814b0e7230820a1c0690cc2197434e847702863c3c0cc80410c2e1a74015879107620b14300900107d614da0a1c69d08ee066433086630062010403480850286185c6ef80350dc626e41008f10828700ac018869d08ee06643308663008201a4042826704f209f41c48791075a050c0a58dde8287) (ReplayFast.packedGroup 6 0x228c06583f10a4200dc40e86f282a304840cf80db17fd05368a08782827704ec19e828b0569052e07090f4828f0a2c01581a1040e0b220a0c11d040e04dc6378462823b0a2c387811c82770a2c200842a810b0a2c042838c826700ac36584491dd104be6338f7f08e63d7207fc027013e03fa095c3fb1cfd04767ef836480a309fc14380511575046e1fd80db1e4104460998c56821b041c14c869e820f002c7f940ff809e049a07ec0f9001610447f984a30f0103e6005891881ef3a242298e7881e714fc18740e99da210cc762408582ca0d72034c0851e2e01a462b40d39cda18dc73e40c78032185c00d40ad9e4206a462f40a182ea104a049c533012501ce5fe8bff08a63012038c047097e0166341805780161a7a023c0a900e615f4089801900b2011c02b8d1b08a6341a02bc0270afa01c4056811900ae09c40508cb91e9a472470540a188a637ec65488931be101c61a28ea280af044c0e880a10afa02b4038811900ae32e47a68ee3015e1a040de88a51aae07d42ab90bb1f32161c39d800c80af0b4408981d1014215f408c845319523b3420c81bd0a2235246f88f5d008a185c02b8536815b39542298e3e80af009c2998057215602b48508407111a08f2056cfb101cd015e01380568143009c09b853303d20a2c1928057828245fa023c01903a201c408c8113004e39c467f8ca11c6e3c641688dfb0fce40b487c8de3008e09c476084191e52185c29b80570842443419f4057837a350c098805680b301cc2be801903a2096c1de80590c2e3e72039c57d0232044c05080730d1e1b5c05480c7015a36ac052825b00b204ac0d882651dc502b622980ac818f01cc08986d70232009c7388cff194236340fb80a504b6378c16382a5139a09940d88ec0815b009c6838d9303ee02946548e8104b60b1c12f89cd0362099476640a18232044c05480a1004e02b42298d071d0232a471f8ead1b2502b60138ea31972346c7a683811caa02bc34088a48143009c7388cff19423bd46c68eaf1c6d027601381268137017c81f912680cb00d47094063a142137202cc06305160162031c28b004e3a8c705802b00ca04dc14182bb02c610ac12782a500c613e465c40659f3a31640e2817d0376064c7718d570f82172c3c885810c621f4c8b4900080c7316478c849b08be3d341a887e502fa0e0421640599c16009c7518113023232e416382a50856087c1038381041601c40fd83e50efa404a00dc01b00b23d3421a8f7080b312042298f3680373c6477a84711e05006600c837108ba11d477a40199e1e3e1c2298f42802f3cb47af845f18d1002e079800b0cc21a7400b90ff04d219740a8826301a603f400c80f90eee1b8c0c08c44803303cc005865f0cc21a7400b90ff04d203a400d873b0139005e07e866301e6002c002801b0cc2197432f869d0c56005c76b8f031ef6391402191030fb220d400c809b06a2310c687914d00ca1ddc0064019803603cc005865d002e3b5c32f8f7b0cc600143308f030086440c3ec88351c8a1a740a88f3704f601b4107811b0f6a041a00bc0fd0016006c07986630cc2197c34e8019002e42ac3bb82cf00b2018c05080f680c7398475d8ec704f6018a050c0ad018e09ec05080f90fb20d6433f8242818f1cec74a40ad9d2609ec0744059802e42ac16780fd0eee198c079800b000a006c330865f0d3a18ac324809b06a246a480f90eb08b6159402c80ff015a1f9c3f587ed205a21fc877823102223b6c6bf8edd0cfe1bfc1b08728815b0904122867f1dba0d5c6d040178032198c079800b000a006c330865f0d3a18ac32480c701360d44875845b002e0434056806519e234448ef8cc8815b38a47248bf901b6390435080ac80cb01946228ed9229a036c7c086a11ed504367188f0500ca33e200bc7e7205a08c408687e7205a08c43f690ef02223b6c7148c151db233c46bf80db0d460b6400b8ed30d423b72088c337188e270c68940c78cc603cc002801b0cc2197432f869d02221f9c81680a104f6031c7354111803603cc330869d023609ec08e8111013904760fc8bf88223076408e8c2f1e72017c8a6867b104203e442583530222363a08ec1d900da2214393907706a603e4811858717b6117c6c4411b9cc239ac70f8e7b08a201b444287271d1641dc6b883531d2a04462c3902281ff38a472480ad8e76392a00cc6490cbe197433080f30036002c331800505f60a9c08887dd10161ee43ec88350c561a7413f809b01fa029404f811b023a203c0858507026e006407f82da80330bec0d881bd0dc632446cf8d4f1e0a00f426f89b5015a006208ec6e31e72083c723411ba1561ddc167830502361064714411b841e3cf4763873b1e750446063822d021b46ec75d40fd8cc603cc00580050036198432e865f0d3a18ac01380fd04fe026c7bf8f0b1c9a3a5c79f80c70fb21b8c41a81791f05041e16790ab1ef103fe1698ed881fb03cc00586610d3a09a487f80fc81a7034c73540fd851e3c2a07bce1f03f209ec5fc40c7808634841fe91031d260a9c7bd40a1800a116c0749103013b3aec763806388be305202dc6e31ebe397470b8f2d01ee349a018c6e31f2a3d7c2288f2c805f39e474484511d41002e02d862b0d3a002c04d827b0036198c330865d0c92044c08c80a500c600c405081850a66185c09b8333005e))) (q (q (ReplayFast.packedGroup 6 0x17c30085b901e500ce26e8035006e00cc145845502f500d601a8255000e099c019802b18de1124365823309ba3ba201bc0070496065c01a80e7000e09a4013802b09ba01542074035800e097401b4033800e1a240198057049600cc013808b000e097401a803701cd00d6003826709ba097405281a50d12009c1c98c0f1cce00d400087a910d640b48818eb500a239e401c8ea100ba1d0475b405d801600cc003802b06f607848624051804e00ac32d848d1a42136c14d840e808304840a8819f1cd100ce3b6800704d2099c12e84dd006637640a9843a8067014405c803300ba01e42088007001609a40d2802b050a01045f18d9700c2050c0438db280bb0a2c02e830306ba0aac1c6405d8516087c150816f0705010600380b9050a00cc02882690056010461e805d18ce112415386ef0706084462585310539017603c84110172002c028802b010d010600380b900f20a14019841104ce002c02881a50056010476880610286021c77440418516001c03c824d0172068c0988129006610440058051034a00ac02e80610082050c6af8087a2f20534363405d800e02e403c828500661044133805104d2069402e83c905da1e0c7af86e30dd23d7479f8a0d03c90176003802b028603447ae4041866a00d40d280e50f5240c409f4033800e01e412680b904ba099c0288269034a0a2c013802b006601040d1813109ba399c69a8285066a3a24607805d02a60b8202ec027000e0974019803501ca1ea402e902d01423ac202ec00700560342020c00704ba009c01980790172014413481a5005613746078d7d00ba00d404380410f5240b40508eb101a345e42f0912281431ae435e906a80f3001c02882690d1240540738079014102e6003800b0d12180402f869f08ce40542e0807d09a50286013802b023e0384224834680a3001c133805080bf137405c40518292001c13486890516009c80a807d00f203440f1811f0976038c29b4037804e00ac1f780df1f6203d2003c00b006e02a434f86830c6a041c052827d000e0a2c06e85cb04460284028805f047502861458455033a36041588232800f00dc145802b014a001c005827d01521a7c08386350d061a1c21b80a101ba11540ce85cb044636943718da68143028406ec4eb0c621372050c28b033a172c0504007806e001c028c00b04fa02a40864007806e0294145800709ba1034005827d0152419c083863101b9001e0288037004e002c13e80a90d3e041c003405183d6009c015840f01ce038453f80508143009c1ad80a1086103761bf805f864609b2028c02709ba325c1198e670056002c1398393009a0ab475884370d8e1a7c26a83f2809b01942154041851600ac0d08249071500de1458027005600dc020805100ce20fc1f28273074e0eb416684490d9603740d084e500be0e2c17081e707fe2ea418d83db11ba013206ec83f005611241d683a705161d5406e85d30bd64004106836b05d60edc06083df07fe0b0a06ec83f005611241d68099041a0bac188900081330eb404c809b907e00ac224875d118a216c80080c111be0b7c10840998e1e047417b839f03bd019e01583ad00cd017e01584e505fe1022028c041004e00ac26e8051081e039c02ac027181e03845388127023e358c29882bf1d12155423b8ea080a300dc02a865d04e6014202ac02701be10e2020c03704e609dc01b827300aa009c015804109ca017c0448303006613747588449055a038464b405f8056009c20180990441010601b80270056017c02084dd082202661a1883f0202112404d82ee80830a2c10f800b07121a5c04c842b07560ebc15082f7008202e41c187251dda206c3a640b988220c7a04cc22100cb0a2c10f82070415017e01b82730016015401386bd01723ac470a82a51982319c72d82cf004e017c34f86830d0e0bcc087812e80bf00d402f802b00ca1ea43d3902d106a083c1228f5d0c4219fc04c84a9046200347948f93065643140e3812d1f5102e601386bd001600dc02a841109ba0ec420f80dd03aa1a7c04d832705e20bbc1e882950ef61c1c1df85e48137002c01b805509ba0ec406e869f004e075401583cf01361514300872b083a02e42dc8761024a409c2ca409b801600dc02a84dd0762037434f802703aa1aac1c4869705160be422a819d05022f7c6b482b30752071c01a8da50136155c6d787770e110376355828b0d360fb42e58455044606746d240558cba009c01580631f5618cc22180e304ae1a7a01bc0370cba015406e8063805610dc03140dd80aa009c13f80370cba00ac1608fab0c661d4412b844280c7009c01585e103a9015602a802704fe00dc32e802b00c60b043578235024e047c51a8d6309ba019c06e82570976058407482330876078c821840d06ee0ae2074c0271dd6399c1698e2c81bb137434f810701d21a0c821843a80c700dc01584370d96009c078875080ab009c13f803700560ac4365843704aa1d442ee825680a300ac83d829306cd00de013827f004e198c01b805101c6049c08b853100aa1a7c08386830f05015601380e300c5014601b8c6f006e198c0138055047a014407680dd0a6200ac7f89108806f198c013816b006e101c21183e1047a014407682dd040500de0b586970056112401384dd0266396c7588c6707c605640448307041617ac19e88c510b6) (ReplayFast.packedGroup 6 0x43ea069c3fb08f2034c73e808f06ea124a097c6d1078602e436f8e7f08ee301203ec06700de021c03e412d98be117c790412189b21f4a000d16b00010476045918f03dd045e0e885e5001204e403540b59a9a06f476a406b816a10a4136404580d60734022840b031a057a079c0f3022e120421a8f50822f3be42388f1c822b39ac73784711cd1039e0738d4c820b11c46c54101804e3a347808005030e343407581f704ca3b5469081b108321f743eb821481eb39ec2298e6a81e73dd42488f3a81e33cf47bb84531e1103b671d84531c6103ae7808f351d1a390c8e28d0c818f031c031816b01361b2a063c16b018d036e62a8f8b08f23d2202ec05d1cde3a6406d8c0481d30f2c6ac8d5507f62f52073cd4508a634fa06ac0ff1b85032e06a80ca819b063c10380cc81cb117c62840df9e8a129c06d8c3681af121c3738f2281ab035c19080d481af035c23082e51de5035e06b8f0081bb34dc2288d3881af114479a40d5819611d42438eee81a3023c02b810710f9025e04b815502b5025e052807d012e073c01390ff011a0a0c2c581730ab9025e013916e80fb0554052800f004e05cc14483ab075e056c2708027001e05cc141807d012e07040d1813516b1025e03e8096817312941e186ed0dc63d3c23b8c5a812f02e4050853f012e235a026c4870099032e0658eff1de211c478640cb81963ccc2298f66819710d42408f40818f025c365400183220002061c14f0001030606380008097012c00040bf81d6000205cc105000102d61e680008157035c00040a993f20002010c0210001029e48980008147220400040a188da000204dca87000102661158000812f18940004093a1520002047c5fb0001022e30980008113184400040878b8a0002042c5c3000101e62ff800080ef1e3c000406f8a6a0002033c5330001019630d800080c7185c00040618c2a000202fc69700e611e42448e6880bb01747368489180501761fd848717f9015651784a1109901463548176809b000429980270afa029c73886df1ce5011e00080270c2e07140d881bd181e35f469a8113089d00e62fe8000806f028c0004035800217f420880f88067000409b85332152000409b8a710a66009c07080930aaa140426b808f00dd00ae2388479189100a62db8000803f36246c784531b35003e26481f280171a34003c007203d00060b58000800f009c03a81fe800300ac005800f011220fc365828b000200a435582e9004e088401a81a5000e007c01980391d460ef401b80a900ee404c1a64039805200ac005800f01121aac0008035044220fc365801f04120f9c2908007200200e47b88537023216e40c94039801e00ac01a802900160224110828b00021aac174883f0d96007c01983bd0dce02a401b863118c2161c22c40378056002c007808900521aac01a8221107e1b2c00f90010296177a019c601000e009c6d58d77077a1b9c6d78777111d007e015838b0516000417481a5000e009c1b6819d05f20c6439286e7001a1ddc6d7400f804e00d40148001034a001c145802b001e1aac41f82210d96007c22a819d05f20c6401986e70a6e36bc3bd83432002025c805916917be1f4c0e38da4803f003c41f80290806009c00f80cf0686177c08081b8803f4004007c0350052002c00080070056032c13780390d960c1c20887c70bd6148426888c510b6189c273843d0182003c672911f0c02021426e80370f0a36cc7bf83bd0b0e164c02384c8801f002c01a8039060e082c2f580cb09a2148413787c7118a216c27380c30182189c01e875505160d740f388c70bf2209401586cb06620de429e853b1196007c14f80370c9a1b9c00782ae803f00d4013801e807345fc5388029017e142c10e40378016009c26e820b000e00040d28233006a00a47ce8ee51d5232ec1528e0f04b219a40314035801600ac224883f08d20222019c001034a0a2c01382f908aa1bc46ce4029806600a401a802b05fe095405540358066009c203914f00ce00cc41f8029051600ac1f48033004e00ac41f84490d96101c8a78029006a0f542f58098806b0f7c00380271d46000414586d5032a0dac15183bd035e02a460340338052002c013802b0112039c0fe84dd0d7a3ac408a90c9019500a6213802b04a6002c105883f041a17ac01482f70e1e026a014c00b04aa082a005c0010516100400081a5028e0a2c0058029082a00040d28233152e20bc7dc86bd028241ca005c415000206940268037051600ac01a81a10d7a002c01984150002069401384dd046605047338eb11afa3ad41b7866500c500de015828b006a06840198001034e06cc20a8001034a009c26e81411a6a3a842ab8eb48017002c1eb828b07ea00cc20a8001034a009c01584dd0466399c20d83b3105e3ee401a81a118de04ea01ac207000100ce181800b882a0194000c16b00560004005828b085a04dc63782e6800329fc0058007004e00ac000816b08921b2c26e8eb11f4a1b9c7ce400182d600ac36584490016009c00f802b0d961124005800701ce0294167803309ba3e7463381db1efe14dc00087a90f4e1eac81688350fae37dc10b8e5b06060964129820d0422385487c81c28067001c06a80a5004e0a1c12681b506be0ce429b86410169002e41f876d026d001e003800b04ce0982005c037000e002c34480570066)) (q (ReplayFast.packedGroup 6 0x6c400c401f803e00c40178d86807b06f40084031890210d46c8402f820a007a008c01101cd006600c83988017001c013800b022a10d42408e7e801f001c0074019803210d42408eca80571bbc00d40199d7e11c475c40178f72000a00ac04f2032081431140138116027407f85490c464062000c07500920002008c01108e2120469e40119a8e10d46a0400d801a004400980f1090211c477d4013844e0044009800d00c63cc42298f64802703147a44011801200340038555002600a40088553009206940d381bd002e11c47b08d951d9e09c403580151be5005e2a980491dba3e146d08271000a01ac00ac33b007e3b9c09481448027352c2388d508023003411380db002200ac61d83291e7900460318f6500c611e4636400d844e3e2c7a9800d18ba117c78f81bb0aaa356a006cf53044e3e2c00680071eee10d478f8721080a003e04580a8801b003c7bb800d004e1bbc753400f844e3e2c0318fa08017001c01380f51d19002604980078012019c03780270016003c8728007046e15f405280550052029c1e1400f8016019c0378027001e19bc02484b3089a18bc31580110132023485580390186019439a813300de019c024844d0226112c05e83688023002c033800f0cde01f40198027096601bc0318011044e0f0a008c00f00de019c0058777014219bc0308063001207b40258045077a074a007c00b0012019c037800f00c6031c0528033002201dc00c401180de004c02c8010802701bc3448056802301bc005800f002209f403180a50066019c06381130012009c179801304ea0b1c1998ab115662abc11383c68023018c0084013801e002c13e8063014a00cc030811300de009c68c81c9037e06cc06e82d5008a004629f80d0801f002c089806f004e003c00880a3011a00bc02b868901f601bc013808d001609f40288095013e015c31a8089010e026408980670026066c11481168027015c344862b021a1272008c00f0132002c033807100aa0174353913f0c5e030c39a801101621b2a008c00b0226040c1c2400f8016044c0088097001d00463598009004e013465d8ea91a3a3c8405782a909be00f4329883d0191003e359800b022601bc01380ad005e015c13a868900b6009c056800b04fa02640438033004e011c733400b8012019c0378027023e002c00880150026018c00782bf0dc6005a007c02700de019c00580110012047c00a8013001e015c02a8063093d004e0208069018e017a007c009004e047c00a80110026003a00ac00900ce01bc0138007046e18d436185de8027020c008c00b00de009c008862b0cc2199c003807300c60232008c00b0012009c08f806700de014c2268013002a004403c85df026618dc018807f00ad01e6361890b0da618d403c806300ae023606980ad01bd01e68d28fc100e702e404783c28063019c0ee800b00de009c03e8033033601e403280c701d204bc252400b80de01640058009004e047c033806f00e60bb41418173006219a402e407380160024013811f00ce01bc855805d006205cc2268fd3002202340b4403180de009c00782bd009a018c039402f805e00c47ae8f2908a23e4a03bc18300ee3ff4066407380e6316478c845f1e990176033844309420242026c06f009a0304038849b00c6002c02e40c180de009c37680c1001603da060c06f004e018c005818a809b01bc013804d015a1b7c37680631ce6121c1e1404d80de009c06f80630182126c1e180d70099037e7d286e71d61034e7ce80ad815a1b7c3768eb2815b3e7c3718ea8814f089c019409780de0162005c00900de002a047c08f08ee04aa047cbff08ea3012046c07905060a241dd9014800f0024037800681070024013806f005208dc031805c80ff002401c89a71ab90146013811304d5002603780090112034c08c808f00a246a4030806880a30024030808901a60464037811102363e342448f16801301bc00480830c6a014403f883b0d42029c232407f8012014403180830c6a0464069806f01de01760968f551dfa122461e4051810618d408c80d300de014402b800e80a3020c31a862d00ce43d4013811900a202dc069806f1216119403f82b71fe6126c02e808d012e04da046c1190271002600480a300de023403180fc811b01bc02b80270d061a1c06981190082017e23f86e301be129c22880e48013023403181350066028c069811900de02b4898800900be127a056c08d00c604d401980a30bca043c056854b0ede08bc09d9129019903ee1d080fa819b019c0b580cc8277046404680630146034c09d806f093d02b609d808d00c604d401980a30bca046402f854d0751017e013806f0232034c02f80738dda02b202fc07300be06bc6ba413b811a018c09a8033023220ec3e982fc811b04d401980a30bca034c08c806f004e126c02e800f0a7e02345f581398dc60f0209ac06700de021c04b412d825a114c23c8c2c81df01bc02b40a382d6019c05186ca81a701bc077862d0106034c099c0892111034e2c4806f00ce009c09980ef0c5a020c315804f0232034c25586ed023201bc0338589026603bc316808300fa00cc09a8c4d08fa06fc5e890c7011e012a09ac1c70376354c01c90c6826703bc31680830bbe18da069c0d3180a3a6423b81331cfd034e21e80d3180611d45ff8133a03e18dc03f808f06ea) (ReplayFast.packedGroup 5 0x1202140018009000200e40038027061615e42f2800b07b202ec002400b800e009c004800300020b8c31a830b012a11041238039004605c400580e30b0a00dc05f400b804e001c00082e30c6a002c315809b0d8d002e0018095000211040138007204a0e42001c0010072001c0138127024a038405980d900f600b42a1864e800300240018057000218d402c81070072008407c83c503e2033c090811c8003000c02c81070002001c07080351fba0102002c0b70245000e0048007000200a40014001800a0024006800b0072001c01380010a921794092871907210016006800701a900060048029001a002c0008004801b00242aa8a708017001c00580ff2031002e004800f0a923f9c02b800b000e0054010800900b2041c00380270026048c04a8fdd006a0422005c4f100a90016003800501fe003c2aa854914e207b42f2844d019e112a002c007000702a40c3800b0006031c00d8011003209c400b8005001a1bb478040178152000c063801b0dde002a008c0cb010e00cc0c3809f0091003606580a90016000c063801b030e021c045800d02161bbc00884530066009c11282a701d60404132801f008a02d2008c6ed1e69003600d800b0196061c00686ed0dde3cd2006c0270246194c0438033013e114c21a81570076209c002871904e21f4c08b81aa8007032c0c38095001602a404584db005e09c400b8031000610d432d803b0086111400d884300a21e6c040804a8007061c065802f04e2005c0188095001602a4045800308e200343f3902d21f2327402886ed0035003600b8003030e032c017826508e203b40368087013e002c0548dfb041e1ed467c82cf1e0a042c0208507008e167c44d83488007061c065802f04e2005c0188265010e00cc04f8095001602a40458e350d02003409e803f007a01ac00187d50fce083c3ab82cf19fa00740fa83010425000e26d800b0f6e40b44dc801b00a2327c1528002801b061c065802f1e0209c400b8031001602a40458011015601143e980f3003e196400687e7205a2b7c64f84f50055003600b8187019600bc1328e3500da021c019800b01521ed40128f1b0eee0032018c005086a11c46f04017830e00bc13880171bb6122c6f74017830e032c054808b012a013c028804d09b6002c1528031002e1f72027c00b00361bbc0274031810243e4779402f8196021c0198187013e0064017803080a30e1c27a880c809f3cd4376800a8097012c026cca3194e120464d404b995e114c64e4049836200c6018801e808f01ac1484041804e0dcc2804021820e0164010403d803e069c0084031807a04c4035402f8472))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31355 : (runProg 6 (evenMask 217) (s31355,get4 s31355 0) p31355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h56 h60 h64 h72 h78 h80 h84 h103 h106 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z772 u77 77) u80 80),(R Z4971 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),Z6821,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7544,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z130 65),Z3738,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1037 84),Z5249,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1827,Z6952,Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z7655,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z332 72),Z4103,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u56 Z1210 56),(R Z5513 u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z1972 u110 110),Z7133,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u113 Z2921 113),Z7742,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z543,Z4516,Z543,Z543⟩,⟨Z1409,(R Z5726 u103 103),Z1409,Z1409⟩,⟨Z2222,Z7346,Z2222,Z2222⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7813,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3586,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5000,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1650,Z6841,Z1650,Z1650⟩,⟨(R u49 Z2490 49),Z7571,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3827,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1101,Z5283,Z1101,Z1101⟩,⟨Z1848,Z6996,Z1848,Z1848⟩,⟨Z2681,(R Z7672 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4218,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1287 93),Z5546,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2033 56),Z7165,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u60 Z3002 60),(R Z7758 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z563,(R Z4560 u103 103),Z563,Z563⟩,⟨Z1440,(R Z5826 u103 103),Z1440,Z1440⟩,⟨Z2242,Z7375,Z2242,Z2242⟩,⟨Z3335,(R Z7842 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z957 u20 20),(R Z5031 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1735,Z6857,Z1735,Z1735⟩,⟨(R u113 Z2517 113),Z7605,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1140,Z5438,Z1140,Z1140⟩,⟨Z1864,(R Z7030 u64 64),Z1864,Z1864⟩,⟨Z2754,Z7692,Z2754,Z2754⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4326,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1343,Z5603,Z1343,Z1343⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7251,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3062 60),Z7776,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z579,Z4675,Z579,Z579⟩,⟨(R u29 Z1477 29),Z6723,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2277,Z7503,Z2277,Z2277⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1021 84),Z5224,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1800,Z6874,Z1800,Z1800⟩,⟨(R u113 Z2551 113),Z7635,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4075,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1184,Z5468,Z1184,Z1184⟩,⟨Z1945,Z7100,Z1945,Z1945⟩,⟨(R u56 Z2843 56),Z7713,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u106 Z505 106),Z4364,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1380,Z5661,Z1380,Z1380⟩,⟨(R (R u106 Z2187 106) u110 110),Z7308,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3181 u64 64),Z7794,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z615,Z4935,Z615,Z615⟩,⟨(R u93 Z1527 93),Z6775,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z7525,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 Z784 16),Z4979,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1590 93),Z6825,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2442 16),(R Z7551 u64 64),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R Z163 u8 8),Z3759,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1041 84),Z5259,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1831,(R Z6970 u64 64),Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R Z7659 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4115,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u72 Z1230 72),Z5521,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1983,(R Z7144 u64 64),Z1983,Z1983⟩,⟨(R Z2942 u125 125),Z7746,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z547,(R Z4522 u103 103),Z547,Z547⟩,⟨Z1413,Z5741,Z1413,Z1413⟩,⟨Z2229,Z7354,Z2229,Z2229⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7819,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z901,Z5006,Z901,Z901⟩,⟨(R Z1657 u80 80),Z6845,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2505 49),Z7580,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3854,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1111,Z5298,Z1111,Z1111⟩,⟨Z1852,Z7004,Z1852,Z1852⟩,⟨(R u113 Z2713 113),(R Z7677 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,(R Z4223 u103 103),Z406,Z406⟩,⟨Z1304,(R Z5561 u103 103),Z1304,Z1304⟩,⟨Z2041,Z7181,Z2041,Z2041⟩,⟨(R Z3025 u63 63),(R Z7762 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z567,Z4599,Z567,Z567⟩,⟨Z1445,Z6475,Z1445,Z1445⟩,⟨(R u60 Z2250 60),(R Z7382 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3352,(R Z7847 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z962,Z5049,Z962,Z962⟩,⟨(R u106 Z1753 106),Z6861,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2522,Z7609,Z2522,Z2522⟩⟩,⟨⟨(R Z270 u8 8),Z3879,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1145,Z5445,Z1145,Z1145⟩,⟨Z1868,Z7060,Z1868,Z1868⟩,⟨(R Z2783 u120 120),Z7698,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u78 Z486 78),Z4331,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1354,Z5615,Z1354,Z1354⟩,⟨(R u106 Z2164 106),Z7260,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3072 60),Z7780,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z584 16),Z4703,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1486 93),Z6743,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2286,Z7507,Z2286,Z2286⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3688,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1025 84),Z5229,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1814 u103 103),(R Z6880 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),Z7643,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z293 78),Z4080,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1191,Z5476,Z1191,Z1191⟩,⟨Z1949,Z7109,Z1949,Z1949⟩,⟨(R u56 Z2850 56),(R Z7726 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z522,Z4415,Z522,Z522⟩,⟨Z1390,Z5675,Z1390,Z1390⟩,⟨Z2198,Z7327,Z2198,Z2198⟩,⟨Z3197,Z7798,Z3197,Z3197⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4955,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1531 93),Z6797,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),(R Z7530 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4983 u103 103),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6829,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2466,Z7557,Z2466,Z2466⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3763,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1076 93),Z5266,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z6974,Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z7663,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z385 72),Z4196,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u84 Z1238 84),Z5533,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1996,Z7148,Z1996,Z1996⟩,⟨(R u60 Z2961 60),Z7750,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z555,Z4535,Z555,Z555⟩,⟨Z1419,(R Z5763 u103 103),Z1419,Z1419⟩,⟨Z2233,Z7364,Z2233,Z2233⟩,⟨(R (R Z3316 u120 120) u124 124),Z7825,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z907 u20 20),(R Z5013 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6849,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),Z7589,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z218,Z3860,Z218,Z218⟩,⟨Z1118,(R Z5423 u103 103),Z1118,Z1118⟩,⟨Z1856,Z7011,Z1856,Z1856⟩,⟨(R u113 Z2726 113),(R Z7681 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4235,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,Z5579,Z1315,Z1315⟩,⟨(R u72 Z2069 72),Z7207,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u127 Z3043 127),(R Z7768 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u16 Z571 16),Z4614,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u84 Z1456 84),Z6673,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u60 Z2261 60),Z7390,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z970 84),Z5211,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1770,Z6865,Z1770,Z1770⟩,⟨(R u49 Z2527 49),Z7613,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z276 72),Z4056,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1154,Z5455,Z1154,Z1154⟩,⟨(R u45 Z1873 45),Z7082,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2787,(R Z7704 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z496 78),Z4336,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1359,(R Z5626 u103 103),Z1359,Z1359⟩,⟨(R u106 Z2171 106),Z7270,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7784,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z600,Z4924,Z600,Z600⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z6758,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2299 45),(R Z7511 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1029 84),Z5237,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1819,Z6898,Z1819,Z1819⟩,⟨Z2575,Z7647,Z2575,Z2575⟩⟩,⟨⟨Z316,Z4084,Z316,Z316⟩,⟨Z1196,(R Z5486 u103 103),Z1196,Z1196⟩,⟨Z1956,Z7120,Z1956,Z1956⟩,⟨(R u56 Z2859 56),Z7734,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z533,Z4435,Z533,Z533⟩,⟨Z1395,(R Z5709 u103 103),Z1395,Z1395⟩,⟨Z2210,Z7335,Z2210,Z2210⟩,⟨(R (R Z3207 u110 110) u125 125),Z7803,(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4960,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1535 93),Z6802,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),Z7534,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4991,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1623 16),Z6834,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2483 u80 80) u110 110),Z7567,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u84 Z175 84),Z3774,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1091,Z5272,Z1091,Z1091⟩,⟨Z1839,Z6987,Z1839,Z1839⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7667,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u72 Z392 72),Z4210,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1254,Z5540,Z1254,Z1254⟩,⟨Z2003,Z7154,Z2003,Z2003⟩,⟨(R u106 Z2991 106),Z7754,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z559,Z4548,Z559,Z559⟩,⟨(R u60 Z1426 60),(R Z5791 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2238,Z7370,Z2238,Z2238⟩,⟨Z3325,Z7834,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z924 84),Z5023,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6853,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7596 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,Z5432,Z1128,Z1128⟩,⟨Z1860,Z7022,Z1860,Z1860⟩,⟨(R u56 Z2745 56),Z7688,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4248,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,Z5598,Z1323,Z1323⟩,⟨Z2083,Z7239,Z2083,Z2083⟩,⟨(R u60 Z3055 60),Z7772,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z575,(R Z4630 u103 103),Z575,Z575⟩,⟨(R u29 Z1471 29),(R Z6687 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u106 Z2270 106),Z7493,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3375⟩⟩,⟨⟨⟨Z88,Z3672,Z88,Z88⟩,⟨(R u84 Z1017 84),Z5216,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1786,Z6869,Z1786,Z1786⟩,⟨(R u49 Z2531 49),Z7625,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4065,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1167,Z5462,Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z7091,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u127 Z2828 127),Z7708,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4351,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1369,Z5653,Z1369,Z1369⟩,⟨(R u106 Z2182 106),Z7279,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3158,Z7788,Z3158,Z3158⟩⟩,⟨⟨Z607,Z4928,Z607,Z607⟩,⟨(R u29 Z1504 29),Z6765,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2307 45),(R Z7521 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1033 84),Z5242,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1823,Z6948,Z1823,Z1823⟩,⟨(R u49 Z2587 49),(R Z7651 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4090 u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1200,Z5509,Z1200,Z1200⟩,⟨Z1963,Z7129,Z1963,Z1963⟩,⟨(R (R u56 Z2865 56) u64 64),Z7738,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z538,Z4495,Z538,Z538⟩,⟨Z1404,(R Z5717 u103 103),Z1404,Z1404⟩,⟨Z2217,Z7339,Z2217,Z2217⟩,⟨(R u127 Z3243 127),Z7808,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z750,Z4967,Z750,Z750⟩,⟨(R u29 Z1556 29),Z6810,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),Z7540,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3542,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z773 u77 77) u80 80),Z4973,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),Z6822,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),(R Z7545 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z141,Z3739,Z141,Z141⟩,⟨(R u84 Z1038 84),Z5253,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1828,Z6956,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z7656,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4104,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u56 Z1216 56),Z5515,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z1974 u110 110),(R Z7136 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u113 Z2928 113),Z7743,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z544,Z4518,Z544,Z544⟩,⟨Z1410,(R Z5727 u103 103),Z1410,Z1410⟩,⟨Z2223,Z7348,Z2223,Z2223⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7814 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5002,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1653 u80 80),Z6842,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2493 49),Z7573,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3829,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1106,(R Z5286 u103 103),Z1106,Z1106⟩,⟨Z1849,Z7001,Z1849,Z1849⟩,⟨(R u49 Z2682 49),Z7673,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4219,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u93 Z1292 93),Z5549,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,(R Z7166 u64 64),Z2035,Z2035⟩,⟨(R u60 Z3003 60),Z7759,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z564,Z4571,Z564,Z564⟩,⟨(R u84 Z1441 84),(R Z5830 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2247,Z7377,Z2247,Z2247⟩,⟨Z3339,Z7844,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z958 u20 20),(R Z5034 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1736 u42 42),Z6858,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2518 113),Z7606,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z257,Z3876,Z257,Z257⟩,⟨Z1142,Z5441,Z1142,Z1142⟩,⟨Z1865,Z7043,Z1865,Z1865⟩,⟨Z2777,Z7693,Z2777,Z2777⟩⟩,⟨⟨(R Z483 u42 42),Z4327,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1347,Z5606,Z1347,Z1347⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7252,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3066 60),Z7777,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z580,Z4676,Z580,Z580⟩,⟨(R u29 Z1483 29),Z6724,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u106 Z2279 106),Z7504,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3682,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1022 84),Z5225,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1811,Z6875,Z1811,Z1811⟩,⟨(R u113 Z2552 113),Z7638,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4077,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1186,Z5471,Z1186,Z1186⟩,⟨Z1946,Z7102,Z1946,Z1946⟩,⟨(R u56 Z2844 56),Z7718,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z512,Z4378,Z512,Z512⟩,⟨Z1382,(R Z5664 u103 103),Z1382,Z1382⟩,⟨(R (R u106 Z2188 106) u110 110),Z7312,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z3182 u64 64),(R Z7795 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4952,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1528 93),(R Z6778 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),Z7526,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z787 16),Z4980,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1591 93),Z6826,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u16 Z2450 16),Z7552,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3760,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1042,(R Z5260 u103 103),Z1042,Z1042⟩,⟨Z1832,Z6971,Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z7660,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4116,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u84 Z1232 84),(R Z5524 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1984,Z7145,Z1984,Z1984⟩,⟨Z2946,(R Z7747 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z548,Z4531,Z548,Z548⟩,⟨Z1414,Z5745,Z1414,Z1414⟩,⟨Z2230,Z7356,Z2230,Z2230⟩,⟨(R u127 Z3293 127),Z7821,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z904 u20 20),Z5007,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1658 u80 80),Z6846,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2506 113),Z7583,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3855,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1112,Z5301,Z1112,Z1112⟩,⟨Z1853,Z7006,Z1853,Z1853⟩,⟨(R u113 Z2714 113),Z7678,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4231,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R Z5564 u103 103),Z1307,Z1307⟩,⟨(R u56 Z2042 56),Z7183,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 Z3037 127),Z7763,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z568,Z4602,Z568,Z568⟩,⟨(R u84 Z1447 84),Z6541,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2251,Z7383,Z2251,Z2251⟩,⟨Z3353,(R Z7848 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z967 84),Z5208,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u106 Z1755 106),(R Z6862 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2524 49),Z7610,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3881,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1146,Z5449,Z1146,Z1146⟩,⟨Z1869,Z7061,Z1869,Z1869⟩,⟨(R Z2784 u120 120),Z7699,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u106 Z489 106),Z4332,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1355,Z5619,Z1355,Z1355⟩,⟨(R u106 Z2165 106),Z7263,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7781 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z585,Z4704,Z585,Z585⟩,⟨(R u93 Z1489 93),Z6748,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2293 u124 124),Z7508,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1026 84),Z5230,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1815,(R Z6882 u64 64),Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z7644,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z4081,Z300,Z300⟩,⟨Z1192,Z5479,Z1192,Z1192⟩,⟨Z1950,Z7110,Z1950,Z1950⟩,⟨(R u56 Z2852 56),(R Z7729 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z525,Z4426,Z525,Z525⟩,⟨Z1391,Z5693,Z1391,Z1391⟩,⟨Z2199,Z7328,Z2199,Z2199⟩,⟨Z3199,Z7799,Z3199,Z3199⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4956,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6798,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2337 45),Z7531,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4985,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6830,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2467,Z7559,Z2467,Z2467⟩⟩,⟨⟨(R u72 Z172 72),Z3765,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1077 93),Z5268,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,Z6975,Z1836,Z1836⟩,⟨(R u113 Z2616 113),Z7664,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4198,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u84 (R u72 Z1239 72) 84),(R Z5534 u103 103),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z1998,Z7149,Z1998,Z1998⟩,⟨(R u106 Z2978 106),Z7751,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z556,Z4536,Z556,Z556⟩,⟨(R u60 Z1420 60),(R Z5766 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2235,Z7365,Z2235,Z2235⟩,⟨Z3318,(R Z7826 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z920 84),Z5016,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6850,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z7590,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1119,Z5425,Z1119,Z1119⟩,⟨Z1857,Z7012,Z1857,Z1857⟩,⟨Z2734,(R Z7684 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4236,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,Z5587,Z1316,Z1316⟩,⟨(R u72 Z2071 72),Z7233,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u127 Z3044 127),Z7769,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u16 Z572 16),Z4615,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R Z1462 u124 124),Z6681,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2262 60),(R Z7391 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3366⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,Z5212,Z979,Z979⟩,⟨Z1771,Z6866,Z1771,Z1771⟩,⟨(R u49 Z2528 49),Z7614,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z277 72),Z4062,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1155,(R Z5456 u103 103),Z1155,Z1155⟩,⟨(R u45 Z1886 45),Z7083,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 Z2791 56),Z7705,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4339 u103 103),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1360,(R Z5627 u103 103),Z1360,Z1360⟩,⟨(R u106 Z2176 106),Z7272,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7785,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z601,Z4925,Z601,Z601⟩,⟨Z1500,Z6759,Z1500,Z1500⟩,⟨(R u45 Z2301 45),Z7512,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1030 84),Z5238,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1820,(R Z6900 u64 64),Z1820,Z1820⟩,⟨(R u49 Z2576 49),Z7648,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z320,Z4086,Z320,Z320⟩,⟨Z1197,Z5494,Z1197,Z1197⟩,⟨Z1957,Z7123,Z1957,Z1957⟩,⟨(R (R u56 Z2861 56) u64 64),Z7735,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z534,Z4451,Z534,Z534⟩,⟨Z1396,Z5711,Z1396,Z1396⟩,⟨Z2211,Z7336,Z2211,Z2211⟩,⟨(R (R Z3208 u110 110) u125 125),Z7804,(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4961,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z6805 u64 64),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2386 45),Z7537,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4992,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1628 u64 64),(R Z6838 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7568,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨(R u84 Z177 84),Z3806,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1095,Z5275,Z1095,Z1095⟩,⟨Z1845,Z6992,Z1845,Z1845⟩,⟨(R u84 Z2664 84),Z7668,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u72 Z395 72),Z4211,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u29 Z1255 29),Z5542,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z7158,Z2030,Z2030⟩,⟨(R u106 Z2992 106),Z7755,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z560,Z4555,Z560,Z560⟩,⟨(R u60 Z1429 60),(R Z5794 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2239,Z7371,Z2239,Z2239⟩,⟨Z3328,Z7835,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,Z5024,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6854,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),Z7597,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,Z5433,Z1131,Z1131⟩,⟨Z1861,(R Z7026 u64 64),Z1861,Z1861⟩,⟨(R u56 Z2748 56),Z7689,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z455 u77 77),Z4314,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1327,Z5599,Z1327,Z1327⟩,⟨(R u45 Z2095 45),Z7241,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 Z3056 60),Z7773,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4631 u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1472 29),Z6719,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u106 Z2272 106),(R Z7500 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1018 84),Z5217,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1788,Z6870,Z1788,Z1788⟩,⟨(R u49 Z2532 49),(R Z7626 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z285 72),Z4066,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1172,Z5464,Z1172,Z1172⟩,⟨Z1924,(R Z7094 u64 64),Z1924,Z1924⟩,⟨(R u127 Z2831 127),Z7709,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u78 Z502 78),Z4352,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1370,Z5654,Z1370,Z1370⟩,⟨(R (R u106 Z2183 106) u110 110),Z7281,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3175,Z7789,Z3175,Z3175⟩⟩,⟨⟨(R Z612 u80 80),(R Z4929 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),Z6771,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2310 45),Z7522,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1034 84),Z5245,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1824,Z6949,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z7652,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4091 u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1201,Z5510,Z1201,Z1201⟩,⟨Z1966,Z7130,Z1966,Z1966⟩,⟨(R (R u56 Z2866 56) u64 64),Z7739,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z539,Z4496,Z539,Z539⟩,⟨Z1406,Z5719,Z1406,Z1406⟩,⟨Z2218,Z7341,Z2218,Z2218⟩,⟨(R u127 Z3245 127),Z7809,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z767,Z4968,Z767,Z767⟩,⟨(R u29 Z1564 29),Z6813,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z7541,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z774 u77 77) u80 80),Z4974,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),Z6823,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7546,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z150,Z3756,Z150,Z150⟩,⟨(R u84 Z1039 84),Z5256,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1829,(R Z6958 u64 64),Z1829,Z1829⟩,⟨(R u113 Z2603 113),Z7657,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z340,Z4113,Z340,Z340⟩,⟨(R (R Z1222 u8 8) u20 20),Z5516,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z1975 u110 110),Z7138,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2934 113),Z7744,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z545,Z4519,Z545,Z545⟩,⟨Z1411,(R Z5730 u103 103),Z1411,Z1411⟩,⟨Z2224,(R Z7352 u64 64),Z2224,Z2224⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7815,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z883,Z5003,Z883,Z883⟩,⟨(R Z1655 u80 80),Z6843,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2494 49),Z7576,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3830,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1107,(R Z5287 u103 103),Z1107,Z1107⟩,⟨Z1850,Z7002,Z1850,Z1850⟩,⟨Z2705,Z7674,Z2705,Z2705⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4220,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u93 Z1293 93),Z5554,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2036 56),Z7168,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u60 Z3009 60),Z7760,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z565,Z4583,Z565,Z565⟩,⟨Z1442,Z5855,Z1442,Z1442⟩,⟨(R u60 Z2248 60),Z7378,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3341,(R Z7845 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z959 u20 20),Z5042,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1737 u42 42),Z6859,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2519 113),Z7607,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3877,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1143,Z5443,Z1143,Z1143⟩,⟨Z1866,Z7055,Z1866,Z1866⟩,⟨(R Z2781 u120 120),(R Z7696 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4328,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1349,(R Z5609 u103 103),Z1349,Z1349⟩,⟨(R u109 Z2121 109),Z7257,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3067 60),Z7778,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4687,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1484 93),Z6734,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2281 106),Z7505,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3683,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1023 84),Z5226,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1812 u103 103),Z6876,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),Z7641,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4078,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1187,(R Z5473 u103 103),Z1187,Z1187⟩,⟨Z1947,(R Z7106 u64 64),Z1947,Z1947⟩,⟨(R u56 Z2846 56),(R Z7722 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z518,(R Z4392 u103 103),Z518,Z518⟩,⟨Z1383,Z5667,Z1383,Z1383⟩,⟨Z2189,Z7315,Z2189,Z2189⟩,⟨Z3183,(R Z7796 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z617 u80 80),Z4953,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6793,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z7527,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z796 16),Z4981,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6827,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u16 Z2453 16),Z7553,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z165 u20 20),Z3761,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1044 29),Z5262,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,Z6972,Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z7661,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z382 72),Z4194,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5527,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z1987,Z7146,Z1987,Z1987⟩,⟨(R u60 Z2950 60),Z7748,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z550,Z4533,Z550,Z550⟩,⟨Z1416,Z5756,Z1416,Z1416⟩,⟨Z2231,Z7357,Z2231,Z2231⟩,⟨(R u127 Z3294 127),(R Z7822 u64 64),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z905 u20 20),Z5010,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6847 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7587 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨Z1854,(R Z7008 u64 64),Z1854,Z1854⟩,⟨(R u113 Z2719 113),Z7679,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4232,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1309,Z5572,Z1309,Z1309⟩,⟨(R u56 Z2044 56),(R Z7187 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 Z3038 127),(R Z7765 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z569,Z4603,Z569,Z569⟩,⟨(R u84 Z1450 84),Z6543,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u60 Z2252 60),Z7386,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z968 84),Z5209,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1761,Z6863,Z1761,Z1761⟩,⟨(R u49 Z2525 49),(R Z7611 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4054,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1147,Z5452,Z1147,Z1147⟩,⟨Z1870,Z7063,Z1870,Z1870⟩,⟨Z2785,Z7700,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z491 78),Z4334,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1356,Z5620,Z1356,Z1356⟩,⟨(R u106 Z2166 106),Z7266,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7782,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z593,Z4922,Z593,Z593⟩,⟨(R u93 Z1490 93),Z6753,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z7509,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1027 84),Z5233,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1817 u103 103),(R Z6883 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z7645,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,Z4082,Z314,Z314⟩,⟨Z1193,(R Z5482 u103 103),Z1193,Z1193⟩,⟨Z1951,Z7111,Z1951,Z1951⟩,⟨(R u56 Z2853 56),(R Z7731 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z528,Z4427,Z528,Z528⟩,⟨Z1393,Z5700,Z1393,Z1393⟩,⟨Z2205,Z7332,Z2205,Z2205⟩,⟨Z3202,Z7801,Z3202,Z3202⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4957,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1533 93),Z6799,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z7532,Z2382,Z2382⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4986,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1606,Z6831,Z1606,Z1606⟩,⟨Z2469,(R Z7560 u64 64),Z2469,Z2469⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3767,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u93 Z1082 93),(R Z5269 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z6979,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z7665,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z389 72),Z4202,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u72 Z1241 72),Z5536,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1999,Z7152,Z1999,Z1999⟩,⟨(R u106 Z2982 106),Z7752,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z557,Z4546,Z557,Z557⟩,⟨(R u60 Z1423 60),Z5774,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2236,Z7368,Z2236,Z2236⟩,⟨Z3319,(R Z7829 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z921 84),Z5019,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6851,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),Z7591,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3862,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1120,Z5426,Z1120,Z1120⟩,⟨Z1858,Z7016,Z1858,Z1858⟩,⟨(R u56 Z2737 56),(R Z7686 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4246,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z5588,Z1321,Z1321⟩,⟨(R u72 Z2074 72),(R Z7237 u64 64),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z3049 u124 124),Z7770,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z573,Z4616,Z573,Z573⟩,⟨(R u29 Z1469 29),Z6683,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2264 u42 42),(R Z7394 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3660,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z988,Z5213,Z988,Z988⟩,⟨Z1782,Z6867,Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z7618,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 Z281 78),Z4063,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1158,Z5458,Z1158,Z1158⟩,⟨(R u109 Z1905 109),Z7087,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2797 56),Z7706,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4347,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1365,Z5641,Z1365,Z1365⟩,⟨(R u106 Z2177 106),Z7274,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7786 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z605,Z4926,Z605,Z605⟩,⟨(R u29 Z1501 29),Z6760,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z7514,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1031 84),(R Z5239 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1821,Z6925,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z7649,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z321 u8 8),Z4087,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1198,Z5497,Z1198,Z1198⟩,⟨Z1960,(R Z7127 u64 64),Z1960,Z1960⟩,⟨(R (R u56 Z2862 56) u64 64),Z7736,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z536,Z4452,Z536,Z536⟩,⟨Z1401,Z5712,Z1401,Z1401⟩,⟨Z2212,Z7337,Z2212,Z2212⟩,⟨(R (R Z3209 u110 110) u125 125),Z7805,(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩,⟨⟨Z724,Z4964,Z724,Z724⟩,⟨(R u29 Z1554 29),Z6806,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2393 45),(R Z7538 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4993,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,Z6839,Z1639,Z1639⟩,⟨(R (R Z2485 u80 80) u110 110),Z7569,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨(R u72 Z178 72),Z3823,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1096,Z5279,Z1096,Z1096⟩,⟨Z1846,Z6993,Z1846,Z1846⟩,⟨(R u84 Z2670 84),Z7669,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u72 Z398 72),Z4212,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u93 Z1281 93),(R Z5543 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2031,(R Z7162 u64 64),Z2031,Z2031⟩,⟨(R Z2994 u124 124),Z7756,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z561,Z4556,Z561,Z561⟩,⟨(R u60 Z1432 60),Z5805,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2240,Z7372,Z2240,Z2240⟩,⟨Z3331,(R Z7836 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,Z5027,Z934,Z934⟩,⟨Z1712,(R Z6855 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z7598,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1137,Z5434,Z1137,Z1137⟩,⟨Z1862,Z7027,Z1862,Z1862⟩,⟨(R u56 Z2749 56),Z7690,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z459,Z4318,Z459,Z459⟩,⟨Z1329,(R Z5600 u103 103),Z1329,Z1329⟩,⟨(R u45 Z2096 45),Z7248,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u60 Z3060 60),Z7774,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4632 u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1473 29),Z6721,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2273,Z7501,Z2273,Z2273⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3677,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1019 84),Z5220,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1789,Z6872,Z1789,Z1789⟩,⟨(R u113 Z2549 113),(R Z7629 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4070,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1180,(R Z5465 u103 103),Z1180,Z1180⟩,⟨Z1937,Z7097,Z1937,Z1937⟩,⟨(R (R Z2836 u103 103) u120 120),Z7710,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4362,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1374,(R Z5655 u103 103),Z1374,Z1374⟩,⟨(R (R u106 Z2184 106) u110 110),Z7285,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3179 u64 64),(R Z7790 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4931,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1507 29),Z6772,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2312 45),Z7523,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1035 84),Z5247,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1825,Z6950,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z7653,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z329 72),Z4099,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1203,Z5511,Z1203,Z1203⟩,⟨Z1969,Z7131,Z1969,Z1969⟩,⟨Z2893,(R Z7740 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z541,Z4514,Z541,Z541⟩,⟨Z1407,Z5720,Z1407,Z1407⟩,⟨Z2219,(R Z7342 u64 64),Z2219,Z2219⟩,⟨(R u127 Z3246 127),Z7810,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z768,Z4969,Z768,Z768⟩,⟨(R u29 Z1565 29),Z6819,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7542,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u16 Z783 16),Z4977,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6824,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2435,Z7547,Z2435,Z2435⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3758,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1040 84),Z5258,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1830,Z6968,Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z7658,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z343,Z4114,Z343,Z343⟩,⟨(R u84 Z1228 84),Z5519,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1976 u110 110),Z7140,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u113 Z2939 113),Z7745,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z546,Z4520,Z546,Z546⟩,⟨Z1412,Z5738,Z1412,Z1412⟩,⟨Z2225,Z7353,Z2225,Z2225⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7818,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z900,(R Z5004 u103 103),Z900,Z900⟩,⟨(R Z1656 u80 80),Z6844,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2497 49),(R Z7577 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3832,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1108,(R Z5290 u103 103),Z1108,Z1108⟩,⟨Z1851,Z7003,Z1851,Z1851⟩,⟨(R u113 Z2708 113),Z7676,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R Z4222 u103 103),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u93 Z1299 93),(R Z5560 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2038 56),(R Z7169 u64 64),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3015,Z7761,Z3015,Z3015⟩⟩,⟨⟨(R u16 Z566 16),(R Z4592 u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u84 Z1444 84),Z6473,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2249,Z7379,Z2249,Z2249⟩,⟨Z3351,Z7846,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z960 u20 20),Z5045,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u106 Z1749 106),Z6860,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2521 113),Z7608,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3878,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1144,Z5444,Z1144,Z1144⟩,⟨Z1867,Z7056,Z1867,Z1867⟩,⟨(R Z2782 u120 120),Z7697,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z4330,(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1353,Z5612,Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z7259,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3068 60),Z7779,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z583 16),Z4702,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1485 93),Z6736,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2283 106),Z7506,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3684,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1024 84),(R Z5227 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1813 u103 103),(R Z6877 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2554 113),(R Z7642 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z291 78),Z4079,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1190,Z5475,Z1190,Z1190⟩,⟨Z1948,Z7108,Z1948,Z1948⟩,⟨(R u56 Z2847 56),Z7725,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z519,Z4402,Z519,Z519⟩,⟨Z1389,Z5670,Z1389,Z1389⟩,⟨Z2197,Z7320,Z2197,Z2197⟩,⟨Z3195,Z7797,Z3195,Z3195⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4954,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),Z6794,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z7529,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4982,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u93 Z1593 93),(R Z6828 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2456 u64 64),(R Z7556 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3762,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1070 93),Z5263,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z6973,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z7662,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4195,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u72 Z1235 72),Z5532,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1995,Z7147,Z1995,Z1995⟩,⟨(R u60 Z2959 60),Z7749,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z551,Z4534,Z551,Z551⟩,⟨(R u60 Z1417 60),Z5759,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2232,Z7362,Z2232,Z2232⟩,⟨(R u127 Z3300 127),Z7823,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨(R Z906 u20 20),Z5012,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6848,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z7588,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3859,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1117,Z5422,Z1117,Z1117⟩,⟨Z1855,Z7010,Z1855,Z1855⟩,⟨(R u113 Z2720 113),Z7680,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4234,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1311,Z5575,Z1311,Z1311⟩,⟨Z2067,Z7203,Z2067,Z2067⟩,⟨(R u127 Z3042 127),(R Z7767 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u16 Z570 16),Z4604,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u84 Z1453 84),(R Z6567 u64 64),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u60 Z2259 60),Z7388,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z969 84),Z5210,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1765,Z6864,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z7612,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4055,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1148,Z5454,Z1148,Z1148⟩,⟨Z1871,Z7064,Z1871,Z1871⟩,⟨(R Z2786 u120 120),Z7703,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4335,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1357,Z5623,Z1357,Z1357⟩,⟨(R u106 Z2170 106),Z7268,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7783,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z594,Z4923,Z594,Z594⟩,⟨(R u93 Z1493 93),Z6757,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z7510,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1028 84),Z5236,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1818,Z6894,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z7646,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z315,Z4083,Z315,Z315⟩,⟨Z1195,(R Z5483 u103 103),Z1195,Z1195⟩,⟨Z1954,(R Z7117 u64 64),Z1954,Z1954⟩,⟨(R u56 Z2856 56),Z7733,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z531,Z4431,Z531,Z531⟩,⟨Z1394,Z5708,Z1394,Z1394⟩,⟨Z2209,Z7334,Z2209,Z2209⟩,⟨(R (R Z3205 u110 110) u125 125),(R Z7802 u64 64),(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R Z4958 u103 103),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6801,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2383 45),Z7533,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4989,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u16 Z1614 16),Z6832,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2478,(R Z7563 u64 64),Z2478,Z2478⟩⟩,⟨⟨(R u72 Z174 72),Z3773,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1083 93),Z5271,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,(R Z6981 u64 64),Z1838,Z1838⟩,⟨Z2628,(R Z7666 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z391 72),Z4203,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5537,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z2001,Z7153,Z2001,Z2001⟩,⟨(R u106 Z2989 106),(R Z7753 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z558,Z4547,Z558,Z558⟩,⟨Z1425,Z5781,Z1425,Z1425⟩,⟨Z2237,(R Z7369 u64 64),Z2237,Z2237⟩,⟨Z3320,Z7833,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z923 84),(R Z5021 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6852,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z7592,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1121,Z5429,Z1121,Z1121⟩,⟨Z1859,Z7017,Z1859,Z1859⟩,⟨(R u56 Z2738 56),(R Z7687 u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4247,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z5593,Z1322,Z1322⟩,⟨(R (R Z2077 u103 103) u120 120),Z7238,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 Z3054 60),Z7771,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z574,(R Z4627 u103 103),Z574,Z574⟩,⟨(R u29 Z1470 29),(R Z6685 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2269 106),Z7489,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3373⟩⟩,⟨⟨⟨Z87,Z3671,Z87,Z87⟩,⟨(R u84 Z1016 84),(R Z5214 u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1783,(R Z6868 u64 64),Z1783,Z1783⟩,⟨(R u49 Z2530 49),Z7623,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z282 78),Z4064,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1165,Z5459,Z1165,Z1165⟩,⟨(R u109 Z1906 109),Z7088,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2803,Z7707,Z2803,Z2803⟩⟩,⟨⟨(R u106 Z500 106),Z4350,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1368,Z5645,Z1368,Z1368⟩,⟨(R u106 Z2178 106),Z7278,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7787,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z606,Z4927,Z606,Z606⟩,⟨(R u29 Z1502 29),(R Z6763 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),Z7517,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3725,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1032 84),Z5241,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1822,Z6947,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z7650,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z323 u8 8),Z4088,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1199,Z5501,Z1199,Z1199⟩,⟨Z1962,Z7128,Z1962,Z1962⟩,⟨(R (R u56 Z2864 56) u64 64),Z7737,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z537,Z4463,Z537,Z537⟩,⟨Z1402,Z5715,Z1402,Z1402⟩,⟨Z2214,Z7338,Z2214,Z2214⟩,⟨(R u127 Z3242 127),Z7806,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u16 Z729 16),Z4966,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1555 29),Z6808,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z7539,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4997,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,Z6840,Z1645,Z1645⟩,⟨(R (R Z2487 u80 80) u110 110),Z7570,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3826,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1098,Z5280,Z1098,Z1098⟩,⟨Z1847,Z6995,Z1847,Z1847⟩,⟨(R (R Z2675 u120 120) u124 124),Z7671,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4215,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u93 Z1286 93),Z5545,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2032,Z7163,Z2032,Z2032⟩,⟨Z2999,Z7757,Z2999,Z2999⟩⟩,⟨⟨Z562,(R Z4559 u103 103),Z562,Z562⟩,⟨(R Z1434 u20 20),Z5809,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2241,Z7373,Z2241,Z2241⟩,⟨Z3333,(R Z7839 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R Z5030 u103 103),Z936,Z936⟩,⟨(R Z1734 u42 42),Z6856,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2516 113),Z7600,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3874,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1139,Z5437,Z1139,Z1139⟩,⟨Z1863,Z7029,Z1863,Z1863⟩,⟨(R u56 Z2750 56),Z7691,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z480 u14 14),Z4319,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1330,Z5602,Z1330,Z1330⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7249,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3061 60),(R Z7775 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4643 u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1474 29),Z6722,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2275,Z7502,Z2275,Z2275⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3679,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1020 84),Z5222,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1791,(R Z6873 u64 64),Z1791,Z1791⟩,⟨(R u113 Z2550 113),Z7633,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4071,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1181,Z5467,Z1181,Z1181⟩,⟨Z1943,Z7099,Z1943,Z1943⟩,⟨(R u56 Z2841 56),Z7712,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4363,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1377,Z5658,Z1377,Z1377⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7286 u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3180 u64 64),(R Z7793 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4932,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1509 29),Z6774,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),Z7524,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1036 84),Z5248,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1826,Z6951,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z7654,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z331 72),Z4102,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u56 Z1205 56),Z5512,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1971 u110 110),Z7132,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u49 Z2895 49),Z7741,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z542,Z4515,Z542,Z542⟩,⟨Z1408,Z5723,Z1408,Z1408⟩,⟨Z2220,Z7345,Z2220,Z2220⟩,⟨(R u127 Z3254 127),(R Z7811 u64 64),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4970,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),Z6820,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z7543,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3538⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31355 ok31355)
