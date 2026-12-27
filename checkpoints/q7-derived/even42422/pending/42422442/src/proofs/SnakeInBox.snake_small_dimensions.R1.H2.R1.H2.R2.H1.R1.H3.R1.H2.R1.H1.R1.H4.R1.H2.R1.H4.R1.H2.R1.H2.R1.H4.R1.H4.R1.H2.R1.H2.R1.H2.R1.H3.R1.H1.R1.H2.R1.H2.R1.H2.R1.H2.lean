import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 1286173) (lf 8264952079822667284510) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 792710503989641228) (lf 4094074925) (lf 4094074925)) (lf 106994141370981130044981282)) (node (node (lf 684626317392527492) (lf 12080144436) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046750217) (lf 7084369478396991160372) (lf 7046750217) (lf 7046750217)) (node (lf 8412670172895966150788) (lf 11140923430) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449960495)) (node (node (lf 96217938911367) (lf 7527055287578597376016) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015240155303) (lf 137998105378828) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 972874282441310256) (lf 1728595) (lf 1728595)) (lf 1720445434319454270)) (node (node (lf 7822122132367603810436) (lf 112160387203096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098981675319574676) (lf 138004682096720) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 14564368537) (lf 3457327))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 7084333445201925619756) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 118756785979406) (lf 4228309023) (lf 4228309023)) (lf 7852597349)) (node (node (lf 24740957921293) (lf 13691805772) (lf 24740957921293) (lf 24740957921293)) (node (lf 7181017131) (lf 7896071254737473241142) (lf 7181017131) (lf 7181017131)) (node (lf 14497136836) (lf 13153992772) (lf 14497136836) (lf 14497136836)) (lf 140753462198448)) (node (node (lf 10035244958226898321416) (lf 7822338300747308433424) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 26941189365777) (lf 2056248) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311307530437) (lf 972885278631592004) (lf 119311307530437) (lf 119311307530437)) (lf 3293443)) (node (node (lf 118207768879251) (lf 8264916049926136627228) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418983) (lf 9127264264) (lf 135801968418983) (lf 135801968418983)) (lf 1826971) (lf 3375425))) (node (node (node (lf 13221601413) (lf 9663963152) (lf 13221601413) (lf 13221601413)) (node (lf 6778429477) (lf 8264961094718503436332) (lf 6778429477) (lf 6778429477)) (node (lf 11806492703664705601584) (lf 107762072190996) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 7986864231)) (node (node (lf 112710479126669) (lf 6641512492847125954576) (lf 112710479126669) (lf 112710479126669)) (node (lf 90673421238059478307651596) (lf 8265105220901695832128) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 16509747304) (lf 44535388921925) (lf 44535388921925)) (lf 16443662517)) (node (node (lf 3422724115) (lf 86871619387416) (lf 3422724115) (lf 3422724115)) (node (lf 11879686289) (lf 792724797103849499) (lf 11879686289) (lf 11879686289)) (lf 65426915254295) (lf 3162391)) (node (node (lf 7896026205551489900690) (lf 7822239228152575868956) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543157) (lf 792708304966385672) (lf 4362543157) (lf 4362543157)) (lf 794719) (lf 3293515))) (node (node (node (lf 11208351879) (lf 878307491057238046) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 7527091332868290822190) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 747680005273993238) (lf 1728707) (lf 1728707)) (lf 59930564993069)) (node (node (lf 25840603750411) (lf 6715326490739862650896) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709976289488486540) (lf 1130494775062216712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 891802893152731172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577781943)) (node (node (lf 99516071190675) (lf 6715425574329711493144) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 138001863180344) (lf 1482805) (lf 1482805)) (lf 1777753) (lf 3473695)) (node (node (lf 10330573028832560971784) (lf 123155772080156) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548443) (lf 91268860657676) (lf 1548443) (lf 1548443)) (lf 1585337444088922200) (lf 3277145)))) (node (node (node (node (lf 548883) (lf 3260777) (lf 548883) (lf 548883)) (node (lf 1279055281468424204) (lf 8264961087021922041886) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12953559213) (lf 1152998479011184652) (lf 12953559213) (lf 12953559213)) (lf 1876163)) (node (node (lf 9597722763) (lf 12214255651) (lf 9597722763) (lf 9597722763)) (node (lf 7046897701) (lf 7896071253637961613364) (lf 7046897701) (lf 7046897701)) (node (lf 12027736550504384708614) (lf 11811815472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040943791)) (node (node (lf 6420178585566483398790) (lf 7084360451406527102992) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221903) (lf 1130511268139532302) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309199059) (lf 1153018270220484656) (lf 16309199059) (lf 16309199059)) (lf 2105473)) (node (node (lf 1237015) (lf 6346391615862070296604) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 138004547862632) (lf 1499191) (lf 1499191)) (lf 1777817) (lf 3391797))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999903581552459918) (lf 95669054717996) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516127) (lf 738668411193950222) (lf 516127) (lf 516127)) (lf 7315693605)) (node (node (lf 42333143932933) (lf 1008923970718318659) (lf 42333143932933) (lf 42333143932933)) (node (lf 11611234443) (lf 8265060179407863906358) (lf 11611234443) (lf 11611234443)) (node (lf 14497136776) (lf 13288210502) (lf 14497136776) (lf 14497136776)) (lf 7986896947)) (node (node (lf 10035389090457605734408) (lf 117657408552976) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362477613) (lf 16845946950) (lf 4362477613) (lf 4362477613)) (lf 134705007206597) (lf 3514795)) (node (node (lf 100615582834823) (lf 7527055294175667142684) (lf 100615582834823) (lf 100615582834823)) (node (lf 855784546461073558) (lf 135249057988616) (lf 855784546461073558) (lf 855784546461073558)) (lf 2056395) (lf 3506497))) (node (node (node (lf 4764803079) (lf 864774695835664408) (lf 4764803079) (lf 4764803079)) (node (lf 99517413499013) (lf 7896071249239915102252) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151792) (lf 140747421515796) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16040911015)) (node (node (lf 112711552835717) (lf 5829873768000938803216) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 116561923440716) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 747687701855387684) (lf 59928820162629) (lf 59928820162629)) (lf 16443416757)) (node (node (lf 7748434236364146507923) (lf 7084324427007554584600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 1130511269750145062) (lf 3691421747) (lf 3691421747)) (lf 103367511432038939215151126) (lf 3408153)) (node (node (lf 1253401) (lf 7822284264148849655836) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 972852292208754696) (lf 516157) (lf 516157)) (lf 778271) (lf 3211601))) (node (node (node (lf 13356032135) (lf 13087522846) (lf 13356032135) (lf 13356032135)) (node (lf 1035923583015338118) (lf 100067235512366) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55530505150469) (lf 107763145932836) (lf 55530505150469) (lf 55530505150469)) (lf 13429720636300764741676)) (node (node (lf 87420906365067) (lf 7895918111459421437968) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060971) (lf 1130511267736879112) (lf 61026184060971) (lf 61026184060971)) (node (lf 14966907023) (lf 9002803832771928522790) (lf 14966907023) (lf 14966907023)) (lf 17249001689)) (node (node (lf 117110136283283) (lf 98966247473176) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987412517) (lf 16845176888) (lf 64324987412517) (lf 64324987412517)) (lf 53332287332377) (lf 3260709)) (node (node (lf 84122707067016) (lf 7527046288075924013086) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056383) (lf 9395896332) (lf 2056383) (lf 2056383)) (lf 123709958095064) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 990895282651873428) (lf 105563719991326) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 1152998479011577868) (lf 12684992669) (lf 12684992669)) (lf 1892547)) (node (node (lf 13624270987) (lf 954868679756505152) (lf 13624270987) (lf 13624270987)) (node (lf 7046832137) (lf 8265060178308352278580) (lf 7046832137) (lf 7046832137)) (node (lf 15503909063) (lf 13153894456) (lf 15503909063) (lf 15503909063)) (lf 16040911023)) (node (node (lf 44531361898509) (lf 7084369458605781860368) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715651750) (lf 11007123492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309182611) (lf 9445804919216218685488) (lf 16309182611) (lf 16309182611)) (lf 17248821441)) (node (node (lf 47832447000599) (lf 86871887822876) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 630578721601978376) (lf 65424633159703) (lf 65424633159703)) (lf 1827037) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 352291) (lf 7822230229749414133804) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 882783596854050830) (lf 12819292335) (lf 12819292335)) (lf 15906676901)) (node (node (lf 112709673787531) (lf 15033172003) (lf 112709673787531) (lf 112709673787531)) (node (lf 8633859947400709554314) (lf 117659958689846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996939) (lf 14496235600) (lf 5167996939) (lf 5167996939)) (lf 16577880275)) (node (node (lf 97316510998665) (lf 6641530511643681980440) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783085) (lf 2056296) (lf 106114751783085) (lf 106114751783085)) (lf 8117540287063797563540) (lf 3162383)) (node (node (lf 118208171532435) (lf 6715425576528734748700) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107989974220062870) (lf 7969732104954111623176) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101305037) (lf 3227973))) (node (node (node (lf 4764917767) (lf 10201096216) (lf 4764917767) (lf 4764917767)) (node (lf 1026919682631049378) (lf 112161729380396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140750441906352) (lf 891794094777892884) (lf 140750441906352) (lf 140750441906352)) (lf 197919140266084)) (node (node (lf 7527046280383705464964) (lf 7084252365015470014480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 117661971955796) (lf 103915728511117) (lf 103915728511117)) (node (lf 12248998395249496195084) (lf 7305703376888051138596) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7986896951)) (node (node (lf 15944596496389) (lf 8264916047727113371672) (lf 15944596496389) (lf 15944596496389)) (node (lf 92487031301390908245950482) (lf 1130534359494672422) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 135804653068487) (lf 3391773)) (node (node (lf 48932092846103) (lf 7822338307344378200092) (lf 48932092846103) (lf 48932092846103)) (node (lf 516147) (lf 1152996279987929096) (lf 516147) (lf 516147)) (lf 1827031) (lf 3391829))) (node (node (node (lf 9739988966106397196292) (lf 13087637548) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3825524773) (lf 8265006131814288850990) (lf 3825524773) (lf 3825524773)) (node (lf 14295867589) (lf 11006705700) (lf 14295867589) (lf 14295867589)) (lf 15906726061)) (node (node (lf 96216999387271) (lf 6715389541134645952528) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049810447) (lf 1130534357481406472) (lf 61026049810447) (lf 61026049810447)) (node (lf 130855441318030) (lf 1062940778772758566) (lf 130855441318030) (lf 130855441318030)) (lf 140753999134936)) (node (node (lf 99516071190661) (lf 7896026202248525037592) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 138001863475268) (lf 64324987297813) (lf 64324987297813)) (lf 14564384981) (lf 3195179)) (node (node (lf 118757524684936) (lf 94568603549726) (lf 118757524684936) (lf 118757524684936)) (node (lf 1400987) (lf 135249326424076) (lf 1400987) (lf 1400987)) (lf 140752589652184) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 10551816850382935736334) (lf 116558836432926) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 91268994875406) (lf 4362592303) (lf 4362592303)) (lf 1990851)) (node (node (lf 24740152582155) (lf 12885450816) (lf 24740152582155) (lf 24740152582155)) (node (lf 10920940896786848202760) (lf 117659824472116) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 14564253893) (lf 852024) (lf 14564253893) (lf 14564253893)) (lf 17248919729)) (node (node (lf 26939175837705) (lf 7527136352371890192400) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 11812429872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 6979977272) (lf 48933972254741) (lf 48933972254741)) (lf 3195139)) (node (node (lf 47832447049751) (lf 7084324429206577840156) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 639585920856735752) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1810587) (lf 3440955))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 7084369473998944649260) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 1152999578522812430) (lf 1581121) (lf 1581121)) (lf 1099008066820014244)) (node (node (lf 86321394720901) (lf 5756068777307456864272) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926672416781) (lf 112163071557696) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 17180917840) (lf 13758980235) (lf 13758980235)) (lf 2007157)) (node (node (lf 96766755192972) (lf 85772107743256) (lf 96766755192972) (lf 96766755192972)) (node (lf 12953460911) (lf 792723697592205339) (lf 12953460911) (lf 12953460911)) (lf 9003002018649834291348) (lf 3375377)) (node (node (lf 118209782210711) (lf 8264952078723155656732) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 7969741112153366380552) (lf 31339772813337) (lf 31339772813337)) (lf 14832738461) (lf 3260743))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 10066788374) (lf 680003) (lf 680003)) (lf 15906726059)) (node (node (lf 1171471) (lf 85771570872336) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 1130481580922486792) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472097464516) (lf 972867685371543588) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 13798700558169410289718)) (node (node (lf 29139004465157) (lf 7527055291976643887128) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 138000521101360) (lf 12282388627) (lf 12282388627)) (lf 9076798002144061571222) (lf 3522845)) (node (node (lf 10330428896601853558792) (lf 7896161312436369653788) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11584834534455200006170) (lf 1062924286098735112) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 53332690018385) (lf 3408215))) (node (node (node (lf 84122371432581) (lf 11677319203) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288653833) (lf 7896161322331974303790) (lf 3288653833) (lf 3288653833)) (node (lf 14295801989) (lf 140748495257636) (lf 14295801989) (lf 14295801989)) (lf 15906480301)) (node (node (lf 11745239183) (lf 8264916043329066860560) (lf 11745239183) (lf 11745239183)) (node (lf 91277957943850287122169870) (lf 1130494775330652172) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395921) (lf 1062940778773151782) (lf 53331750395921) (lf 53331750395921)) (lf 2056435)) (node (node (lf 117108525670533) (lf 7896071238244798824472) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996881045) (lf 1130533262130511942) (lf 103915996881045) (lf 103915996881045)) (lf 14564384921) (lf 3506477)) (node (node (lf 1286299) (lf 8264925058224903012382) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 738667311682322444) (lf 1548349) (lf 1548349)) (lf 876647) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 10478020865789331144716) (lf 98966650126366) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 882782497342423052) (lf 4094074909) (lf 4094074909)) (lf 1892581)) (node (node (lf 1138699) (lf 13087703092) (lf 1138699) (lf 1138699)) (node (lf 3825606693) (lf 7527091336166825705524) (lf 3825606693) (lf 3825606693)) (node (lf 1630279) (lf 135251071254566) (lf 1630279) (lf 1630279)) (lf 7449927727)) (node (node (lf 10671480967) (lf 7822203192758487072784) (lf 10671480967) (lf 10671480967)) (node (lf 97318524477583) (lf 1130533258238197772) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 96764003024944) (lf 5839167571) (lf 5839167571)) (lf 1720445434319323198)) (node (node (lf 7822230220957885309074) (lf 116558433779736) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098977826827436180) (lf 138005084799056) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1843417) (lf 3506479))) (node (node (node (lf 1597579) (lf 3342711) (lf 1597579) (lf 1597579)) (node (lf 855771350710796430) (lf 7822203208151649861676) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516151) (lf 9530310670) (lf 516151) (lf 516151)) (lf 7047258181)) (node (node (lf 42333143965709) (lf 963886874261880899) (lf 42333143965709) (lf 42333143965709)) (node (lf 7181033515) (lf 8265006136212335362102) (lf 7181033515) (lf 7181033515)) (node (lf 118760544960648) (lf 118760409858116) (lf 118760544960648) (lf 118760544960648)) (lf 17181819056)) (node (node (lf 10035389073414974177288) (lf 8265060158517142978576) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362477615) (lf 13153894427) (lf 4362477615) (lf 4362477615)) (node (lf 134704470319301) (lf 1062957271447568452) (lf 134704470319301) (lf 134704470319301)) (lf 3391749)) (node (node (lf 87421443301511) (lf 94568469331996) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015642742935) (lf 9127460872) (lf 105015642742935) (lf 105015642742935)) (lf 1728715) (lf 3408193))) (node (node (node (lf 11074183301) (lf 9664225296) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404677) (lf 100067101294636) (lf 55528357404677) (lf 55528357404677)) (node (lf 11806492703664705568816) (lf 108861583835156) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 6912794663)) (node (node (lf 112711552868493) (lf 6715299469142098378768) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238057828838834188) (lf 117660629778496) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162635) (lf 17180917864) (lf 59928820162635) (lf 59928820162635)) (lf 134706483601589)) (node (node (lf 10134659219) (lf 6420241640352802766872) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 1130500274633703462) (lf 12953460881) (lf 12953460881)) (lf 65426781003799) (lf 3277079)) (node (node (lf 7896026202252887867526) (lf 7896026204447548293148) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 7969786148149640167432) (lf 35737953542169) (lf 35737953542169)) (lf 6510338079) (lf 3391821))) (node (node (node (lf 13355835527) (lf 954849988058832926) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 7822239238048180518958) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 91270471270436) (lf 1613893) (lf 1613893)) (lf 59930162339885)) (node (node (lf 25840603750407) (lf 7084261372214724771856) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707709974640019669132) (lf 1130500272620437512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097415308) (lf 972867686445547556) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16577650871)) (node (node (lf 117108257235091) (lf 7084360455804573614104) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638579237) (lf 16844980280) (lf 31339638579237) (lf 31339638579237)) (lf 53332287348821) (lf 3490079)) (node (node (lf 84122774184073) (lf 6420241643651337650206) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056381) (lf 96766418878476) (lf 2056381) (lf 2056381)) (lf 1585337444088922192) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 100066161770526) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 1071933684510752780) (lf 12953559197) (lf 12953559197)) (lf 1876131)) (node (node (lf 11476770955) (lf 12214362166) (lf 11476770955) (lf 11476770955)) (node (lf 7046733833) (lf 8265006135112823734324) (lf 7046733833) (lf 7046733833)) (node (lf 1761479) (lf 118759067680816) (lf 1761479) (lf 1761479)) (lf 1958119)) (node (node (lf 1187857) (lf 7527082309176361648144) (lf 1187857) (lf 1187857)) (node (lf 105015105872015) (lf 137998239596558) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916691) (lf 96764003221552) (lf 14295916691) (lf 14295916691)) (lf 8657838145)) (node (node (lf 17044108140563) (lf 6715326497336932417564) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424767508503) (lf 138005084799080) (lf 65424767508503) (lf 65424767508503)) (lf 680011) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 6715425585324827770924) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 9445480641351349747726) (lf 12953575607) (lf 12953575607)) (lf 7852564517)) (node (node (lf 42334217805837) (lf 14362001443) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772000427) (lf 112162400469046) (lf 15772000427) (lf 15772000427)) (node (lf 14497120392) (lf 118760544075846) (lf 14497120392) (lf 14497120392)) (lf 16577896691)) (node (node (lf 79724190736521) (lf 123154966773776) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288702993) (lf 2056272) (lf 3288702993) (lf 3288702993)) (lf 121510330671253) (lf 3547567)) (node (node (lf 118207768879239) (lf 7822203199355556839452) (lf 118207768879239) (lf 118207768879239)) (node (lf 1107989974220161190) (lf 140746616209416) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1663131) (lf 3522881))) (node (node (node (lf 1543626759) (lf 878307490654584856) (lf 1543626759) (lf 1543626759)) (node (lf 125906229502117) (lf 8265006130714777223212) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 747678905762365460) (lf 140750441922748) (lf 140750441922748)) (lf 16577781959)) (node (node (lf 112711552966797) (lf 6346382602065745772560) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125901) (lf 8265105227498765598796) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 7969741127546529169444) (lf 44535388872717) (lf 44535388872717)) (lf 1103514964915290292)) (node (node (lf 1220629) (lf 7527046284777389129752) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 137999850012710) (lf 3557187603) (lf 3557187603)) (lf 103367511432038389123694614) (lf 3424537)) (node (node (lf 13745439023113) (lf 7896071240443822080028) (lf 13745439023113) (lf 13745439023113)) (node (lf 499763) (lf 74773770469384) (lf 499763) (lf 499763)) (lf 15101321431) (lf 3244369))) (node (node (node (lf 7305658333200028598407) (lf 864785690951942188) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 7527136368864564609070) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953940565911115702338) (lf 108862657576996) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 1639370194860736556)) (node (node (lf 96216999387275) (lf 86871082516496) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026184060967) (lf 137997836746760) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040648847) (lf 9445525690541763067942) (lf 16040648847) (lf 16040648847)) (lf 17248985305)) (node (node (lf 86321931657349) (lf 7084369463003828371480) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638464533) (lf 138004547862584) (lf 31339638464533) (lf 31339638464533)) (lf 1549287205854937112) (lf 3375401)) (node (node (lf 972861642219094152) (lf 7822194193255813709854) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 9396092940) (lf 1466539) (lf 1466539)) (lf 1153045214564942040) (lf 3539291)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 990895282651873420) (lf 7822338308443889827870) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864795044384964764) (lf 82472901722126) (lf 864795044384964764) (lf 864795044384964764)) (lf 1990891)) (node (node (lf 7453250302387237781643) (lf 954870336271843392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046897673) (lf 112162266251316) (lf 7046897673) (lf 7046897673)) (node (lf 14430036103) (lf 13288128568) (lf 14430036103) (lf 14430036103)) (lf 17248936173)) (node (node (lf 26939175854089) (lf 7527091316375616405520) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781442908838841073806) (lf 16845668388) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8929188018558074372242) (lf 9445840948013237714992) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17248821441)) (node (node (lf 30238650327059) (lf 6420241642551826022428) (lf 30238650327059) (lf 30238650327059)) (node (lf 93694038668630720082395158) (lf 78074452492296) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1810643) (lf 3506487))) (node (node (node (lf 78582687194285503361908741) (lf 3441023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 417827) (lf 7896017206044386557996) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 972855590743638030) (lf 12819292319) (lf 12819292319)) (lf 16443547845)) (node (node (lf 95118293049483) (lf 15033720928) (lf 95118293049483) (lf 95118293049483)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (node (lf 12175328511995280900106) (lf 852048) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16577880243)) (node (node (lf 792713258540826760) (lf 6715317487938654404632) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524526737) (lf 15838961772) (lf 97318524526737) (lf 97318524526737)) (lf 9003002018649834406036) (lf 3211535)) (node (node (lf 118209782145171) (lf 7527082315773431414812) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 738665112659066888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101304989) (lf 3162439))) (node (node (node (lf 4765048839) (lf 13087473688) (lf 4765048839) (lf 4765048839)) (node (lf 1026915284114751620) (lf 7896161321232462676012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 81370840236052) (lf 565315) (lf 565315)) (lf 7449976939)) (node (node (lf 7527046286980976582794) (lf 7526974222785304559632) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 123159530176596) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629957) (lf 9445525689442251440164) (lf 130306960629957) (lf 130306960629957)) (lf 7986798679)) (node (node (lf 29139004497941) (lf 94568200896536) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 96767425577008) (lf 12282405043) (lf 12282405043)) (lf 135804116066455) (lf 3440925)) (node (node (lf 48929945329673) (lf 7896125283639350624284) (lf 48929945329673) (lf 48929945329673)) (node (lf 516139) (lf 882780300735184904) (lf 516139) (lf 516139)) (lf 14967038111) (lf 3424597))) (node (node (node (lf 84122371432583) (lf 878301994572759086) (lf 84122371432583) (lf 84122371432583)) (node (lf 2617548809) (lf 105564793733166) (lf 2617548809) (lf 2617548809)) (node (lf 15369609413) (lf 129753378816036) (lf 15369609413) (lf 15369609413)) (lf 130307900154029)) (node (node (lf 9731956871) (lf 7084324422609508073488) (lf 9731956871) (lf 9731956871)) (node (lf 61026049777679) (lf 1130537656016338952) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528078) (lf 1107976775717552166) (lf 130856783528078) (lf 130856783528078)) (lf 16510779608)) (node (node (lf 117108257235077) (lf 100065759117336) (lf 117108257235077) (lf 117108257235077)) (node (lf 93089501971846011145191444) (lf 1130533261996294212) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14564384981) (lf 3375405)) (node (node (lf 118757524668552) (lf 7084333437505344225310) (lf 118757524668552) (lf 118757524668552)) (node (lf 2056363) (lf 140746884644876) (lf 2056363) (lf 2056363)) (lf 843877) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 10551960965571011592206) (lf 117658348077086) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 96766553096206) (lf 4362592287) (lf 4362592287)) (lf 8929278100447367282850)) (node (node (lf 24740957888523) (lf 13087801408) (lf 24740957888523) (lf 24740957888523)) (node (lf 10920940896786848186376) (lf 123157382692916) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 13356277897) (lf 16509747256) (lf 13356277897) (lf 13356277897)) (lf 17181819116)) (node (node (lf 44531361882121) (lf 7822284257551779889168) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450033) (lf 16845766704) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 118754235842616) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3219847)) (node (node (lf 84023517546404981246148614) (lf 7527046286976412385308) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 90169080578056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1827027) (lf 3473723))) (node (node (node (lf 13221568645) (lf 819734301515366416) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 7527091331768779194412) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 90169885884436) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7449944167)) (node (node (lf 95117487743109) (lf 5829855753602429288464) (lf 95117487743109) (lf 95117487743109)) (node (lf 90671650296583557193433100) (lf 7896161332227578953792) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1925323) (lf 14496366680) (lf 1925323) (lf 1925323)) (lf 1675403390463279156)) (node (node (lf 96766755192968) (lf 6715326495137909162008) (lf 96766755192968) (lf 96766755192968)) (node (lf 11879702673) (lf 90170355810340) (lf 11879702673) (lf 11879702673)) (lf 1761367) (lf 3408145)) (node (node (lf 118209782145159) (lf 98966515908636) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 747672311913824264) (lf 4362543159) (lf 4362543159)) (lf 1008927826794610844) (lf 3293511))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (node (lf 3691372583) (lf 7527082325669036064814) (lf 3691372583) (lf 3691372583)) (node (lf 1614019) (lf 118757322850326) (lf 1614019) (lf 1614019)) (lf 16040943787)) (node (node (lf 17043571204107) (lf 6346391609265000529936) (lf 17043571204107) (lf 17043571204107)) (node (lf 6936768500368374268044) (lf 10402988040) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 990904631520952460) (lf 90166933258276) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577880279)) (node (node (lf 46731190509573) (lf 7822203197156533583896) (lf 46731190509573) (lf 46731190509573)) (node (lf 16308953267) (lf 96767425970224) (lf 16308953267) (lf 16308953267)) (lf 9076770979996205891734) (lf 3359007)) (node (node (lf 10330573011789929414664) (lf 8265096193911231774748) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564861) (lf 1152996279988322312) (lf 1564861) (lf 1564861)) (lf 70925010280529) (lf 3424599))) (node (node (node (lf 9731907717) (lf 11677491246) (lf 9731907717) (lf 9731907717)) (node (lf 7046832167) (lf 116559910174766) (lf 7046832167) (lf 7046832167)) (node (lf 15369543813) (lf 96768163708966) (lf 15369543813) (lf 15369543813)) (lf 130307497500845)) (node (node (lf 96217938911371) (lf 94567664025616) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 1130500272888872972) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 184724396580940) (lf 1153012772662738982) (lf 184724396580940) (lf 184724396580940)) (lf 2056427)) (node (node (lf 117110136348821) (lf 8265006119719660945432) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 138003205521488) (lf 134702322458773) (lf 134702322458773)) (lf 14564384921) (lf 3359023)) (node (node (lf 1302683) (lf 95668115193886) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 9445471633052583362572) (lf 4362575925) (lf 4362575925)) (lf 843843) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 1279038238836817932) (lf 7084369466302363254814) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4094009373) (lf 972854491232010252) (lf 4094009373) (lf 4094009373)) (lf 1925349)) (node (node (lf 1006739467) (lf 864791188510081078) (lf 1006739467) (lf 1006739467)) (node (lf 7046832165) (lf 100067638165556) (lf 7046832165) (lf 7046832165)) (node (lf 1468229559387742274) (lf 140748629475366) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 1648378493627318318)) (node (node (lf 11745222791) (lf 8264925050528321617936) (lf 11745222791) (lf 11745222791)) (node (lf 131403519221927) (lf 1130494775464869902) (lf 131403519221927) (lf 131403519221927)) (node (lf 102158438002440724053245970) (lf 1071953475719856176) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1720445433782452286)) (node (node (lf 7822230218758660702340) (lf 117657945423896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 138003205652568) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101272217) (lf 3277107))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 999886538786652302) (lf 7895990184446622285868) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 135249460641806) (lf 4228243487) (lf 4228243487)) (lf 7047258149)) (node (node (lf 42334217707533) (lf 14227767363) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884478223274941366282) (lf 105565330604086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13289160840) (lf 129755526299716) (lf 13289160840) (lf 13289160840)) (lf 17181802672)) (node (node (lf 10035389090457605750796) (lf 112159850332176) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288719377) (lf 16845930564) (lf 3288719377) (lf 3288719377)) (node (lf 117112149942421) (lf 972886378143219782) (lf 117112149942421) (lf 117112149942421)) (lf 3449251)) (node (node (lf 100615985504407) (lf 6715398554930970476572) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 118756383326216) (lf 135802505322663) (lf 135802505322663)) (lf 2056403) (lf 3440961))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275589) (lf 7527136367765052981292) (lf 55528894275589) (lf 55528894275589)) (node (lf 11806492703664571351088) (lf 9932767252) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 16577847527)) (node (node (lf 95118293049477) (lf 7084234350616960499728) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307602444) (lf 123158187999296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921869) (lf 135255768875116) (lf 44535388921869) (lf 44535388921869)) (lf 16443547861)) (node (node (lf 14161191059) (lf 6641602569237720039448) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 137999849816102) (lf 864788446912544912) (lf 864788446912544912)) (lf 103367511432038939215151174) (lf 3326231)) (node (node (lf 7896026205551489900678) (lf 100066027552796) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825639449) (lf 792708308187611144) (lf 3825639449) (lf 3825639449)) (lf 778327) (lf 3457357))) (node (node (node (lf 11208417415) (lf 1008893184392585246) (lf 11208417415) (lf 11208417415)) (node (lf 819750800901554310) (lf 7896026214343152943150) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 55531042086981) (lf 96768029491236) (lf 55531042086981) (lf 55531042086981)) (lf 1639370194860933196)) (node (node (lf 9961376916589078724614) (lf 7526983229984559317008) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8707709976289488437388) (lf 85221278416904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040681671) (lf 792724797640802342) (lf 16040681671) (lf 16040681671)) (lf 1112522164304265398)) (node (node (lf 99516339626131) (lf 7822230218754297856024) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638579221) (lf 138003205521464) (lf 31339638579221) (lf 31339638579221)) (lf 48934106603545) (lf 3522847)) (node (node (lf 119307280507029) (lf 6641602572536254922782) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564851) (lf 9395699724) (lf 1564851) (lf 1564851)) (lf 1585337444088873040) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 846763051944411276) (lf 7527136360068471586846) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 1107962482066587660) (lf 12685058221) (lf 12685058221)) (lf 1925351)) (node (node (lf 13624254603) (lf 13087719478) (lf 13624254603) (lf 13624254603)) (node (lf 3825606665) (lf 105565196386356) (lf 3825606665) (lf 3825606665)) (node (lf 1892551) (lf 11812012080) (lf 1892551) (lf 1892551)) (lf 16040911023)) (node (node (lf 9346855575561) (lf 7822230214356251344912) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384938639) (lf 1130533258372415502) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 1153018270220681264) (lf 16309215443) (lf 16309215443)) (lf 2105569)) (node (node (lf 30238650343447) (lf 7526983236581629083676) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633258023) (lf 76974940848136) (lf 65424633258023) (lf 65424633258023)) (lf 679963) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 303139) (lf 7084360466799689891884) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 792711603501269006) (lf 12953575599) (lf 12953575599)) (lf 16443613413)) (node (node (lf 86321394720907) (lf 14362001475) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745452171) (lf 7896161326730020814902) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 135253218738246) (lf 1663051) (lf 1663051)) (lf 16443662547)) (node (node (lf 97316511015053) (lf 5829873772398985314328) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416605713) (lf 14496235547) (lf 35737416605713) (lf 35737416605713)) (lf 134704470204565) (lf 3490055)) (node (node (lf 118209782161559) (lf 7895990175650529263644) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220161174) (lf 6125057697579801018376) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 9224371956932425629850) (lf 3547567))) (node (node (node (lf 2617368583) (lf 954846689523949592) (lf 2617368583) (lf 2617368583)) (node (lf 125906229436549) (lf 105564659515436) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151792) (lf 792714902036152340) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16577781927)) (node (node (lf 6346382602072256233604) (lf 6641530507245635469328) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 117661435084876) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 747687705076613156) (lf 59928820162573) (lf 59928820162573)) (lf 2023543)) (node (node (lf 29139004465171) (lf 7822194189957278826520) (lf 29139004465171) (lf 29139004465171)) (node (lf 7717953587) (lf 137999850209318) (lf 7717953587) (lf 7717953587)) (lf 119311441649815) (lf 3473689)) (node (node (lf 31337759301653) (lf 8265006121918684200988) (lf 31337759301653) (lf 31337759301653)) (node (lf 499755) (lf 1062924286098341896) (lf 499755) (lf 499755)) (lf 1843423) (lf 3293523))) (node (node (node (lf 1122313) (lf 11543085091) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 7822284274044454305838) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940561512599404548) (lf 11006509092) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1639370194458083372)) (node (node (lf 9731956875) (lf 6420241635954756255760) (lf 9731956875) (lf 9731956875)) (node (lf 61026184060943) (lf 85221278810120) (lf 61026184060943) (lf 61026184060943)) (node (lf 130856783528134) (lf 882796790993584166) (lf 130856783528134) (lf 130856783528134)) (lf 140753999134936)) (node (node (lf 99516339658901) (lf 7527091320773662916632) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864357) (lf 138005084799032) (lf 64325255864357) (lf 64325255864357)) (lf 1549291054346977304) (lf 3408169)) (node (node (lf 118757524684948) (lf 7895981169550786134046) (lf 118757524684948) (lf 118757524684948)) (node (lf 1466523) (lf 129751768203276) (lf 1466523) (lf 1466523)) (lf 140752589668572) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 8117414155484147122316) (lf 8265060166213724373022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 675618014800035854) (lf 1564735) (lf 1564735)) (lf 1925315)) (node (node (lf 1155085) (lf 963875879145463872) (lf 1155085) (lf 1155085)) (node (lf 10920724719606016802824) (lf 7896161325630509187124) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 15503909063) (lf 655416) (lf 15503909063) (lf 15503909063)) (lf 16040960177)) (node (node (lf 44531361898505) (lf 7822239221555506102288) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715651726) (lf 11141341222) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1744981) (lf 891820483057057848) (lf 1744981) (lf 1744981)) (lf 3162371)) (node (node (lf 47830836371475) (lf 6641602571436743295004) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407855654) (lf 6051171642093026263048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1810635) (lf 3359035))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 8264952087519248678956) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 78072305352718) (lf 12819226783) (lf 12819226783)) (lf 16443547813)) (node (node (lf 112710479093899) (lf 15033172035) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941055131685) (lf 7822338327135587500096) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679563) (lf 15838576720) (lf 1679563) (lf 1679563)) (lf 16309182643)) (node (node (lf 79724123619464) (lf 7084252369413516525592) (lf 79724123619464) (lf 79724123619464)) (node (lf 11879702701) (lf 16846258284) (lf 11879702701) (lf 11879702701)) (lf 9002984002601856041108) (lf 3244303)) (node (node (lf 100615985488007) (lf 7822230220953321111580) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 6494001586253917896712) (lf 35737953558581) (lf 35737953558581)) (lf 14832804045) (lf 3211591))) (node (node (node (lf 79187223900077411688054791) (lf 711654507528044572) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1026919682161262724) (lf 116559775957036) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 90170020102166) (lf 581699) (lf 581699)) (lf 7449960523)) (node (node (lf 7527046286980775231620) (lf 7822122127965194256400) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304812884133) (lf 123159664394326) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 882795691481956388) (lf 121509793800333) (lf 121509793800333)) (lf 7986798647)) (node (node (lf 46731190542357) (lf 6715398552731947221016) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 138000520904752) (lf 12148170899) (lf 12148170899)) (lf 9076798002144061571270) (lf 3473693)) (node (node (lf 48932092846101) (lf 8265060165114212745244) (lf 48932092846101) (lf 48932092846101)) (node (lf 516123) (lf 891787499989942280) (lf 516123) (lf 516123)) (lf 1826975) (lf 3539285))) (node (node (node (lf 9731907719) (lf 864786790463569966) (lf 9731907719) (lf 9731907719)) (node (lf 7046750245) (lf 7896125293534955274286) (lf 7046750245) (lf 7046750245)) (node (lf 13758931077) (lf 130852890460196) (lf 13758931077) (lf 13758931077)) (lf 15906676941)) (node (node (lf 96217938927759) (lf 7527046280379342618640) (lf 96217938927759) (lf 96217938927759)) (node (lf 91276186993368266130636814) (lf 1130481581190922252) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130856783495310) (lf 1153012772662345766) (lf 130856783495310) (lf 130856783495310)) (lf 17181884632)) (node (node (lf 117110136316053) (lf 7527136356769936703512) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 1130537660042870852) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 119311441764505) (lf 3391789)) (node (node (lf 237595) (lf 7527055295275178770462) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 738667308461096972) (lf 2056347) (lf 2056347)) (lf 876645) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3195253) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777399830) (lf 123155906297886) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 532543) (lf 9529917454) (lf 532543) (lf 532543)) (lf 1876069)) (node (node (lf 42333143932939) (lf 1008918473160097827) (lf 42333143932939) (lf 42333143932939)) (node (lf 1400875) (lf 7527136373262611120182) (lf 1400875) (lf 1400875)) (node (lf 14564253833) (lf 17180917816) (lf 14564253833) (lf 14564253833)) (lf 140753462198448)) (node (node (lf 44533509398541) (lf 8265006115321614434320) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288719405) (lf 458779) (lf 3288719405) (lf 3288719405)) (node (lf 12544182333624451366932) (lf 129749620686904) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3227907)) (node (node (lf 87421443301523) (lf 7822194192156302082076) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730988573316399126) (lf 91268592222216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1827019) (lf 3506491))) (node (node (node (lf 10000375941) (lf 864770297789153296) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 7822239236948668891180) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 96766955749396) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7047274567)) (node (node (lf 112709673787525) (lf 6346364587667236257808) (lf 112709673787525) (lf 112709673787525)) (node (lf 90673421238059478307651620) (lf 8265096213702441074752) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663115) (lf 130856380121176) (lf 1663115) (lf 1663115)) (lf 13724904574675183108148)) (node (node (lf 96766755176584) (lf 7084261376612771282968) (lf 96766755176584) (lf 96766755176584)) (node (lf 106114751766673) (lf 1130522264732368932) (lf 106114751766673) (lf 106114751766673)) (lf 65426915254355) (lf 3457297)) (node (node (lf 6715326495144419672198) (lf 7084369465202851627036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 8707610875103090622472) (lf 35737953558553) (lf 35737953558553)) (lf 1826911) (lf 3195211))) (node (node (node (lf 13355786375) (lf 878297595452440606) (lf 13355786375) (lf 13355786375)) (node (lf 3154436103) (lf 98967723868206) (lf 3154436103) (lf 3154436103)) (node (lf 1630403) (lf 10067181590) (lf 1630403) (lf 1630403)) (lf 9224444023324234301610)) (node (node (lf 17043571204103) (lf 6420178585559972954128) (lf 17043571204103) (lf 17043571204103)) (node (lf 8707709976289488486564) (lf 738675560167014408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062962225558880396) (lf 1062939679261130788) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577880247)) (node (node (lf 46732801187861) (lf 7895990173451506008088) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308920467) (lf 138000521297968) (lf 16308920467) (lf 16308920467)) (lf 9076798002144061472918) (lf 3408159)) (node (node (lf 10330573028832560988180) (lf 116558702215196) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548467) (lf 78074720927756) (lf 1548467) (lf 1548467)) (lf 12987084341976450662480) (lf 3490135))) (node (node (node (lf 10268778629) (lf 13087653934) (lf 10268778629) (lf 10268778629)) (node (lf 3825524745) (lf 117659421818926) (lf 3825524745) (lf 3825524745)) (node (lf 125908377247941) (lf 11140530214) (lf 125908377247941) (lf 125908377247941)) (lf 1067481769849749676)) (node (node (lf 10671480971) (lf 6715398548333900709904) (lf 10671480971) (lf 10671480971)) (node (lf 97318524510375) (lf 137998104985612) (lf 97318524510375) (lf 97318524510375)) (node (lf 184723389906960) (lf 882802288551723056) (lf 184723389906960) (lf 184723389906960)) (lf 8658018415)) (node (node (lf 117110136283269) (lf 105563317338136) (lf 117110136283269) (lf 117110136283269)) (node (lf 846776247694688404) (lf 16845176912) (lf 846776247694688404) (lf 846776247694688404)) (lf 1777877) (lf 3408175)) (node (node (lf 1269907) (lf 7527082316872943042590) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 747674507715854348) (lf 4362575917) (lf 4362575917)) (lf 942187) (lf 3162467))))) (node (node (node (node (node (lf 548871) (lf 3228009) (lf 548871) (lf 548871)) (node (lf 1279055281468424212) (lf 7527091324072197799966) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12953559221) (lf 1098955282677432332) (lf 12953559221) (lf 12953559221)) (lf 1990885)) (node (node (lf 5033287691) (lf 954863182198366262) (lf 5033287691) (lf 5033287691)) (node (lf 3825508361) (lf 7527136372163099492404) (lf 3825508361) (lf 3825508361)) (node (lf 1468229558381068294) (lf 11811618864) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 1958123)) (node (node (lf 11745353871) (lf 95667175669776) (lf 11745353871) (lf 11745353871)) (node (lf 105015240155279) (lf 137998239203342) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 1107982273275691056) (lf 14430150867) (lf 14430150867)) (lf 1720439936224313406)) (node (node (lf 7822230220957885309060) (lf 123155503644696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098981675319459988) (lf 1130537661385048152) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15101272217) (lf 3375413))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 999903581552459926) (lf 8264925065921484406828) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516143) (lf 738668407972724750) (lf 516143) (lf 516143)) (lf 7315693637)) (node (node (lf 24740957888517) (lf 14228676692) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745468587) (lf 7822338321638029361206) (lf 11745468587) (lf 11745468587)) (node (lf 118760544960648) (lf 135253084520516) (lf 118760544960648) (lf 118760544960648)) (lf 7986896979)) (node (node (lf 10035389090457605750792) (lf 116557896908816) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416622097) (lf 13288128539) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307415701) (lf 140746079141968) (lf 119311307415701) (lf 119311307415701)) (lf 3482023)) (node (node (lf 118208171548823) (lf 7084333436405832597532) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 9127657480) (lf 135801968320663) (lf 135801968320663)) (lf 1728667) (lf 3473729))) (node (node (node (lf 13221798021) (lf 711652308504789016) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 7822284272944942678060) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624304816) (lf 9932963860) (lf 106115624304816) (lf 106115624304816)) (lf 16040911047)) (node (node (lf 112710479093893) (lf 83572547584016) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 8265096220299510841420) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 135255903092846) (lf 42336231399437) (lf 42336231399437)) (lf 16443547829)) (node (node (lf 14161207443) (lf 6715389545532692463640) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 882796790993436699) (lf 1466419) (lf 1466419)) (lf 103366625961301253300994070) (lf 3375385)) (node (node (lf 7896026205551422750854) (lf 7527136358968959959068) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543129) (lf 882780298319167496) (lf 4362543129) (lf 4362543129)) (lf 6376054815) (lf 3178833))) (node (node (node (lf 13355901063) (lf 10603749406) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652258) (lf 8264961095818015064110) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 46734412128261) (lf 11006312484) (lf 46734412128261) (lf 46734412128261)) (lf 1639370194860933164)) (node (node (lf 9961448974183116652550) (lf 7822131135164449013776) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1433647) (lf 137997836550152) (lf 1433647) (lf 1433647)) (node (lf 13624729743) (lf 792724800862027814) (lf 13624729743) (lf 13624729743)) (lf 17249001717)) (node (node (lf 117108525670547) (lf 7896017195049270280216) (lf 117108525670547) (lf 117108525670547)) (node (lf 29140480991253) (lf 10402725944) (lf 29140480991253) (lf 29140480991253)) (lf 53332287348761) (lf 3195173)) (node (node (lf 119307280507017) (lf 7084324430306089467934) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 107761535320076) (lf 1564843) (lf 1564843)) (lf 1153045214564942040) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 990878240020267148) (lf 7896071241543333707806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 1152998479011381260) (lf 12685058205) (lf 12685058205)) (lf 1990887)) (node (node (lf 11476787339) (lf 918839882200670272) (lf 11476787339) (lf 11476787339)) (node (lf 7046897713) (lf 7822338320538517733428) (lf 7046897713) (lf 7046897713)) (node (lf 1630343) (lf 135251742343216) (lf 1630343) (lf 1630343)) (lf 1958063)) (node (node (lf 26939175854093) (lf 98965710602256) (lf 26939175854093) (lf 26939175854093)) (node (lf 7010555477762724118670) (lf 137998641856532) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 972874283515314224) (lf 14430134419) (lf 14430134419)) (lf 2105537)) (node (node (lf 47830836387863) (lf 7895918118056491204636) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633258007) (lf 6124949611188743929864) (lf 65424633258007) (lf 65424633258007)) (lf 1558297153620230170) (lf 3408183))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 319523) (lf 7527082324569524437036) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 9445525677347623534606) (lf 12953575583) (lf 12953575583)) (lf 15906676933)) (node (node (lf 95117487743115) (lf 14362894422) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772016811) (lf 116560447045686) (lf 15772016811) (lf 15772016811)) (node (lf 7181279307) (lf 140750776959046) (lf 7181279307) (lf 7181279307)) (lf 16443662515)) (node (node (lf 97316511015049) (lf 6420169582758764707864) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477585) (lf 1269864) (lf 4362477585) (lf 4362477585)) (lf 9003002018649834406084) (lf 3178761)) (node (node (lf 100615985488019) (lf 95667980976156) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107986125593821334) (lf 738665109437841416) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101305045) (lf 3195205))) (node (node (node (lf 4764852231) (lf 963853888912908312) (lf 4764852231) (lf 4764852231)) (node (lf 810742502000967812) (lf 8265060173910305767468) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140750441922736) (lf 882786895388934164) (lf 140750441922736) (lf 140750441922736)) (lf 15503777959)) (node (node (lf 7526974222789667537028) (lf 6715317483540607893520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 123158993305676) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 792723698129174564) (lf 59928551661581) (lf 59928551661581)) (lf 7986896983)) (node (node (lf 46731190509587) (lf 7895981166252251250712) (lf 46731190509587) (lf 46731190509587)) (node (lf 7717969971) (lf 1130533259983028262) (lf 7717969971) (lf 7717969971)) (lf 135804116164807) (lf 3375389)) (node (node (lf 48929945346069) (lf 105563585773596) (lf 48929945346069) (lf 48929945346069)) (node (lf 499739) (lf 1098953083654176776) (lf 499739) (lf 499739)) (lf 15101321375) (lf 3375445))) (node (node (node (lf 1677860873) (lf 11543273516) (lf 1677860873) (lf 1677860873)) (node (lf 3288653861) (lf 7896071250339426730030) (lf 3288653861) (lf 3288653861)) (node (lf 11953940565910645915652) (lf 118758262374436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15906726093)) (node (node (lf 87420906365063) (lf 6641602564839673528336) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049810471) (lf 137997836943368) (lf 61026049810471) (lf 61026049810471)) (node (lf 122059348295822) (lf 91266444886054) (lf 122059348295822) (lf 122059348295822)) (lf 17181884660)) (node (node (lf 117108525703317) (lf 7822239225953552613400) (lf 117108525703317) (lf 117108525703317)) (node (lf 64325255864341) (lf 138001863278660) (lf 64325255864341) (lf 64325255864341)) (lf 123709622509781) (lf 3457321)) (node (node (lf 972861642219094152) (lf 8264916051025648255006) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056371) (lf 130851279847436) (lf 2056371) (lf 2056371)) (lf 140752589668568) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 1138823) (lf 1138823)) (node (lf 1302559) (lf 112160789856286) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 90169483231246) (lf 4362592311) (lf 4362592311)) (lf 1925283)) (node (node (lf 15944059559947) (lf 963877535526600768) (lf 15944059559947) (lf 15944059559947)) (node (lf 10920940896786848202788) (lf 116560312827956) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 14430036103) (lf 14496235576) (lf 14430036103) (lf 14430036103)) (lf 17248936113)) (node (node (lf 44533509398543) (lf 100065222246416) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781505959783715618958) (lf 16845684774) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327403610181) (lf 1062957271447273528) (lf 64327403610181) (lf 64327403610181)) (lf 3187075)) (node (node (lf 47830836371463) (lf 6715389547731715719196) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104730989123407855638) (lf 639585917635510280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056413) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 98967589650476) (lf 1368227) (lf 1368227)) (node (lf 864796144030826654) (lf 1098956382189060110) (lf 864796144030826654) (lf 864796144030826654)) (lf 15369543845)) (node (node (lf 112711552835723) (lf 15033983072) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055131661) (lf 7896125303430559924288) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772262603) (lf 16509747280) (lf 15772262603) (lf 15772262603)) (lf 9224480056519836713138)) (node (node (lf 792713258540826760) (lf 7895909108658213191704) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783057) (lf 747687700647411739) (lf 106114751783057) (lf 106114751783057)) (lf 9003002017000365523092) (lf 3326223)) (node (node (lf 118208171532423) (lf 7896017197248293535772) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 747672308692598792) (lf 3825655861) (lf 3825655861)) (lf 14832803997) (lf 3227975))) (node (node (node (lf 9597689991) (lf 819740898585133084) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 117659287601196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 91269531746326) (lf 614467) (lf 614467)) (lf 16040960235)) (node (node (lf 7527046286980976582788) (lf 8264843985735028801552) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 1130480481410842632) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 891802890870915108) (lf 130305886822541) (lf 130305886822541)) (lf 7986667575)) (node (node (lf 46732801155093) (lf 7084333434206809341976) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308936883) (lf 1130511270421233712) (lf 16308936883) (lf 16308936883)) (lf 8191327264458147414166) (lf 3490077)) (node (node (lf 48932092846089) (lf 112160655638556) (lf 48932092846089) (lf 48932092846089)) (node (lf 417835) (lf 972852293282758664) (lf 417835) (lf 417835)) (lf 1843297) (lf 3359063))) (node (node (node (lf 10268778631) (lf 878307492130979886) (lf 10268778631) (lf 10268778631)) (node (lf 3825606695) (lf 112161863598126) (lf 3825606695) (lf 3825606695)) (node (lf 15369674949) (lf 135250937036836) (lf 15369674949) (lf 15369674949)) (lf 15906676909)) (node (node (lf 10671497359) (lf 7822194185559232315408) (lf 10671497359) (lf 10671497359)) (node (lf 91277957943850287122169894) (lf 747674506507804684) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978770662473870) (lf 972868785957175334) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17181868248)) (node (node (lf 99516339626117) (lf 7822284261949826400280) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 138001997496390) (lf 99517816152213) (lf 99517816152213)) (lf 1777879) (lf 3457325)) (node (node (lf 253979) (lf 7822203200455068467230) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 7969732107153134878732) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 827459) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399822) (lf 6715398563727063498796) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 9530114062) (lf 4228309039) (lf 4228309039)) (lf 7315726437)) (node (node (lf 24740152582149) (lf 13690830915) (lf 24740152582149) (lf 24740152582149)) (node (lf 3154485291) (lf 7822284278442500816950) (lf 3154485291) (lf 3154485291)) (node (lf 14564237449) (lf 108864805060676) (lf 14564237449) (lf 14564237449)) (lf 15973843120)) (node (node (lf 44533509398537) (lf 105562780467216) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416622125) (lf 1269816) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308436063486623764) (lf 140746079141944) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3260675)) (node (node (lf 100615582834835) (lf 7895981168451274506268) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 96766150443016) (lf 100617327796375) (lf 100617327796375)) (lf 2056415) (lf 3350935))) (node (node (node (lf 11074117765) (lf 918813493921341456) (lf 11074117765) (lf 11074117765)) (node (lf 3557138469) (lf 7896026213243641315372) (lf 3557138469) (lf 3557138469)) (node (lf 11806492703664705601592) (lf 9932570644) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7047274535)) (node (node (lf 95118293082253) (lf 6420151563962208682000) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421184014633310388236) (lf 116561118134336) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679437) (lf 140751984918616) (lf 1679437) (lf 1679437)) (lf 16443662549)) (node (node (lf 1543675923) (lf 7822131139562495524888) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 90170356203556) (lf 12953460909) (lf 12953460909)) (lf 65426915254343) (lf 3522833)) (node (node (lf 7895918115861830975622) (lf 7527091322972686172188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 9445480638052814864392) (lf 3825655833) (lf 3825655833)) (lf 6510338135) (lf 3244363))) (node (node (node (lf 10134610055) (lf 864777994370547742) (lf 10134610055) (lf 10134610055)) (node (lf 6912598055) (lf 7084369475098456277038) (lf 6912598055) (lf 6912598055)) (node (lf 1663171) (lf 130851950936086) (lf 1663171) (lf 1663171)) (lf 1941613)) (node (node (lf 25840603766799) (lf 6641539514444890226704) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 747672307484549128) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472097464460) (lf 1153011673150717988) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577781975)) (node (node (lf 86321931657363) (lf 95667712540696) (lf 86321931657363) (lf 86321931657363)) (node (lf 8929043885775664726162) (lf 1130534360165761072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 9076798001593970114710) (lf 3440927)) (node (node (lf 10330573028832560988168) (lf 117658213859356) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548459) (lf 90169349013516) (lf 1548459) (lf 1548459)) (lf 1585320401457315920) (lf 3539287))) (node (node (node (lf 10268844169) (lf 954862082686738484) (lf 10268844169) (lf 10268844169)) (node (lf 7046897703) (lf 123156980039726) (lf 7046897703) (lf 7046897703)) (node (lf 117111747289221) (lf 11140726822) (lf 117111747289221) (lf 117111747289221)) (lf 1957999)) (node (node (lf 11745222795) (lf 7084333429808762830864) (lf 11745222795) (lf 11745222795)) (node (lf 97318524510351) (lf 137998105182220) (lf 97318524510351) (lf 97318524510351)) (node (lf 184724396580880) (lf 96762392412208) (lf 184724396580880) (lf 184724396580880)) (lf 8657952863)) (node (node (lf 6641530511650192507012) (lf 7896125281440327368728) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675319574692) (lf 138004547862608) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 14564368537) (lf 3440943)) (node (node (lf 1269899) (lf 7822230222052832739358) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 9445480640251838119948) (lf 4362575901) (lf 4362575901)) (lf 942147) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p33274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85212bc23504ad095611a825484a308d41284253846a094a240c45b0901197637d865c86bf08ec1af451388c2144a127c235049d08960fd8224845707ec115422383f6088a6cec0651b39361e0348d8684d300a430882689cb3067401442e58262020216fc2df07be0b9272bc6e30de539562ca84f287631a3c34f403180620ec2729c17f003e0332728c0f90271393e01d84a09c9b16442ca84ee9abb10c46ae47578eae0f643fc879c9c971fc42ef4823896a137a3a2c8230e89367611b83a71b3939262d1855e9c8f1754722c4b509d938362dc8e0c9c87146c720c7f10fa320ac3e843b188a6188c1d8452b9aca10ea292c52b0a4937de0328237074e37da71fc63d090d38f607f80289c7702342d64551827e073c0cd43a58aa20e926dbc5b50a6520362e08db689eb20a440644f189e2167427a4731904e1cc23cac82f0f2a0f6271cc0cb030117ce2f984869afb08dc6be45398dc60eba29ac5350b2614e271bc6e30ab538d62db820e9c67168c2ce85548f6b0fac18747af8f5e20a402987b48e83209c3a046d987161b622a7c4b509e50e962a785ac87430e841d283f690471e7c41147ff90521ffc30047b58f6a1af2718c7510eb90b4615783f684d708dc13542c785a20b1c1fb455d8f7619443f6880a8ab7156c2cd855c9c5f15d4237c5070ab10ec628c846e875f0ebc1f283b08e6b208439a4e2d802200340de4743801a06fa1c3c8150e850e0e1c383dd070538ae0fb85c108521c0c69f821c9c53174424585548b5f16bc2e585e89afb01a46be4e27834e174c2ac4e2582de16dc2994e238b9a17b2710ca8d1c3f0fec1fe8a36838b00d4040801701a107060e280190381387670e8e1f18e20a1c64c4e1f85160a4c6334e1d974e2e841448b9a9c3708d401f824e9c33106c2e18dba9c2f0f141db83c112d5385625a84ee9c27050c0bf4e118b06383e38685ee9c1b007c05a8d548eef206c3bb4e0b89ea13b404881089c130a7c17c4e078c6e095a292c5250b59381604480cc84530f841ed85cf0451380e07e802884db10cc21a826c9c03050c0df47178e2e200a6ffc17b070137f604481089bf717442d64df9811203426b1c1fb1ac616b26f7c1671bdd37de326826c8be316442ca84ec8bdf17c42c885ee9beb174c2aa4df3872e37c64198791904a1e426f7c5b7088937b616e82e50552033a6c4c4351b11084e0fc82129bd7173c2f44de98112033a6f3c5090d6d2076414881c9bcb08e41548028903f10b422347b381e604ea38bc7170f66121a3b4c01b0c351af6321848788aa121a244c45500a61222315c62b048e1af43b48815103d378e1a983f69bc308dc324861a9bbf17342774ddd8c92016c1344ddb80ae371a6eccdcf0f8d375e153830e8fa720943e946b18c361be435885ac9bab106421e4dd38fe217826e8c3ff087d11b6229846c890b11542424dcf904e1eca137cdcf1ba232041378c709ba30a1413d8c629b9f3194646827518f51ab637c86ac9b9b114c311846c9b9712d426d4dc98b9a17a2356c6ad0b59371e153808f021137166e2811d021e307a6e2cbdd022e2fa206bc1430301034e069800f01ad370e27c81249a9f10cc6a74dbb9b7617826e0c5b508e2136a6dfc1f70842063410e4dbd8bc636ee2208db98fee1fe43d4422783f6089a38dc54908a31c943af418786721a720c1c1830022061a227c45107b6113a38cc00b0e361c626dbc5e31b6b1c146d9c82d0fdd35b61988d6c9b631fcc3a5c8250e9536be11b82688a5308dc32782688a47148c29485ac9b5b0d6c1fb4dab8b6a137a6d4c6c90de5369e1a983aa9b4b01140c24265846e09926d1c45b046a011c0144da18a0e16b2269c62f09a612026c9c5b50b59204641388108ecf20144148766812707fc04947e1902a1f82395c7650bc61cac3fd475b9b261d6a6cfc67f06293676326826a9b3708dc1364d99828606f269bc5b31a6d365e08383149b2b10441084d93905e1fba6c8c17902ce00a26c7c16302e600a26c6c2a7062908462db82109b1716d42984d898baa07ec08382289aef07e46bb4d87846e193c1364d85881611326c1c67909b93606204844a901f20844074d7f90521eba6bec64f04d535ee40788210f611f5e41787d68fbb1d443f8477590561dd23edc7f90fb91c9639287da9af31f743fc87929aef16e420582129aeb10246b34d398b7234e26b9c7af105220126b8c2a7062135be11f8c669adb1024223431987660fac18c4d6b818e084a6b4c23904760fda6b3c2a705c1354e20b8d528e4f1c9c39e81249acb1e8c3a8c82b0ea1358e0a382268f1320ac3c44d6188be11842d64d5f8a0615226aec3531ab70a9c20683f69ab3103c6abc16d08893556109820f081e06126a9c349072d35460ba81f29a9f07ec0d282269a9b20e421e87ab8e561eaa3fec7170ffa18026a5c1a903e11e0640d87808ef720bc3bd4d49828600a26a3c1fb0451351628385329a871e846a0c82f0eb534fe41b87638ff21d8a416c82f105934f620384469a7720b441787a09a7307e40658d378822084a69ac41907fe07d418f844101421ea410487298e521d5a699c1f501420824092873b8ea220ac39d421183f205bc108444583f20842221c4450792110a698c1f507fe081a697c1f70b86106c10e4d2d896e1362695c3bd082e110a694c4bb09d9) (ReplayFast.packedGroup 6 0xf046ea4f058e1a388a781c5871c1d3c0621584469dff0cfc2274efd817602bc0144efb81da024a77cc35307013bde2ce84de9deb1b340c483ae9de735e41cb4ef1872e37c66f887029ddf05d42994eed8b6634dc222803d0166057c0144eeb8f221d7a774c64904cd3b962088ee49dcf142c0a447d58eb21f52772c5b31d6d3b5e2d98ed69dc705b41c04ec588120cc47624ee18a0e155a76fc4950c353b7612d83949db70cfc3f24ed982ea0e02388c5b30e223b5e2c385cd0bd53b4e2d98ed29dab19e406182e09da71c4c71147238692096c391878105ed3b4621487031a7e087a767c153040d3b361c28ecb87d60b72764c17b08893b1e3cc88369d8b10b42264ec3885a0c52760c6d70e053afe1a487949d7b1004055815d04053aee07a83149d731f6c41b4eb7817e084a75ac42b1a793ace021824e9d630624757c6cd07593ab6128824f0c0600346d74eab8b66084a754c42b0895370e05280df0642087c6e18ea78e7a1d82752c03904a5352602f8d48861b01841864ea3807e094a750c7a108813a7e31a82509d3b174c6a346af8d5e0d7a12ac0430c6a0dec12a4e9b8fb2151274cc637008e120274bc5030b1d3a5625b865c9d270d4c1d6479d8fa61e72748c35308620eb2747c5910ab13a3630182529d17030c26e4e89834205226fdc5071bf53a1e2da88229d0b01640404e8383c60202740c63704a939fe31b82529cdf0b341294e698072093a703c5d10a9d373602d808099a317442aa4c758baa089a639c057010131ae0b684e3881e16e422244dd89ba16542714c698cf21a7a3f3cdcb096a1644276430d861a1f9a62ac029035e0422589c433075900160028c16905710ac2244809805a132c2f947eb8eee1c8a3dbc5e10f2e1fc22f9c4fd0f921f1c6bf8dcf0be51d061a9837c8adb19346d7452d855e186a27fc59b0b4613ca041c2ed0d0900160418005009e31bc24f8c7118d218f4311855d090d0e862c4808085fb14b4240408398e215840028c6d090639bc04184a085a7120c27840838c7a013c2438dcf100639c43dc87e10076158402d8083021639a4415808118e6135c16980d3039218bc240816f0a2a07b42b58d9d0a7e31da041c0830c7a013c2438dcf100639c43db87bd09fe176c6398c650d3231e2172c63b1cfd0ac604582b0800b31c40028083851e319a002c0051cde016c04187eb19a1020e24e8c6e800b39bc02d8c6d0106042c734882b16222c4c63587e905ca126c3278d7d18ea07246388c691b5e0e2431d862305ce0bf432888051006201c4048d7f10221ef43f080310d0a30ec32981e318e63154169804b000a13ec2b684bf0a82034c63b820b0741001627c8623100a200c6bf87411b9a11ac00285630335020e632808318e239bc02d82e51c0e31b273fc7c70f7a204440386850bea1942703cc6b093631a45ef88210996381a041cc711cde016c3f48083009631ac24d8c7518d2315431d862303c630ec0188e7d9ae61942041cc6d1cde016c3f4807d00fe016c11b8c6b08ba126c3278c7518d236bc31d862305ce19444028803100e35fc39887bd104200c407384fd17be30ec04184bf0052057c0674e7b885e113273cc6c90a5d381e70384fc9cef188c3284e758ea234c2739c3df042539c630f86509cdf318c638827f18cd39b60b48148904300b441047358e6a039a735c68f09e139a608b8c648bdb16742f64ce18c7e190c6704e6788161112732c42f0445398e21982229cc302340674e5f86aa052272ec3590291396e2dc820e8e6b1cd438e4e358a62168c26d4ddd860a3772703c7bd0f6135ae2e782249aab200c3284d538c5e208a699c4b901250c662188318905f175411245f38be611b2415cc1702222f7a414c7a1087d209e25e84f2904b376427f42b7856e0d9438f48218996373240dc6f70d561bd240ac59b0b4613ba400c4bd0051199627a86648ff302b401447f78b9e351a3f6c5b3041d1fae27887e9860a1f9e3248dae8fcb1c3c22747e3837e070c3e6c4330baa351a315c22d0c551f2e0fc8d548f8b101469942e5806a0b92103c1f5040d08660fb8218843f07dc10f47c38b7235aa123c22d048d08260fa8208840707d4101420583ea0812235c45308d51eb61da8d52844307dc110421d83ee087210dc1f704351d963d687648eb31eb43ac473f8f5a1cfa3ccc7f90f3101563fc80548f3f1fe43fb47378f3e1cda282c7ed0a091dc63f687708e431fb439047bb8fda1eea3e0c81b0f891dbe40d876e8e7b206c39e478b904a1e2a3cbc82b0f2d1c7e415871e806720ac01947bf90561f0a3cdc82f0f351e36417878c86a320541a844b3904212ca3dec8210f951e164148784854b20a41524715904e1c52300c8010c01163e3f5858e8f3b1f9c2c7479b8fc6163a3ccc7e90b1d1e5e3f2858e8a0b1f3428244b38f7e12ca3c2c7bd09651dc63e084b287b31e741ec472d8f320f62391c79b07b11c7e3cb83d886a31e141a842a58ee20a9202ac72d00a900ce391803280171c7c005471d8e3a002a38ac71500151c86390800a9bd707e471a45af8b6637aa2b7c56f0b5d09b611b826c9bcf08d47034ddd846e377235ec6f91bcd014e02986bc9adb10b46b644d388b6134a69bc1f91a6d05260fe81488d6f1be435b42b184720ac2133c23704cd08360fc820c841f07e4107421583f2)) (q (ReplayFast.packedGroup 6 0x11c4803852ea08b16e410a504382ca00a27d4c5a309d916ae188903f062916662cc85ab1f52137a659ccb318da09d463f4d69808212aa296cd690a5a0fda820c327065a289a81fc06104d540f61098445007a37e281dcd65088540e612d8c18a06f0a741714dc59b8a2f8c6448111183540d608d8be2a0670d5c1fb503188b61174250502f81be087a816cff707093e4e22f8f92a057092c16f50299f3a36fa813cd43087540960208480a047007c0e1502180b6099280fc11105f1407623884d8a03715fc29a501982f6085280bc6c91ff93f6e2db8fda9ffb15f47fe50158f5610fa79fc57f1e7d404e2e3821ea023106c10f500f8822032c170421981be063410c500d88660fda805c18903d939be01f8e6e9d93103c76450098332171c10e50078b461362802c1750a69400e19a8c86a0030a5411e838306fe052c1a381e1072a158436686f29fff11cc31c4ffd88e214d27fdc3c708853fe630d8ff504c60eaa7fbc3eb05c53fd636e86e10c353fce343868b0c352c4e1a98b129fe302540904fef881e11127f6c5d109e53fae206833504960a9c16e4fe9814a3da2346c48b0ab51a26344868d0c35370e2128dc28bcf17342f3409183f2024215ac401056938360078e0c9faf1b247eb4fc98b6e3f226a9c4b51aa53ed62178fb49f1716fc7c54fe78c7639c27bdc5c71ef53b462e48ed09dc7103c7714ecf88063b3a76ac3411da9141622c850486a308cc1a842a584620a92259c45709651e1622b87848ee3115c3b84f79880a3de27eac5c91fa93b062118ec09ddf16047774eb788223ada764c5b71d911f0e0fc87c29fcb102c1084fcd8baa3f3217ec63305f939fe0238e7e9bcf011c6f34fe1885235044168fe09fc710bc7af4fe18b923f5410e86cd031215621bac37505753f7e2958f789fbb10fc6b28f789fb7111410980891b213f660bc82149faf0d4c6ff4fd588521c0a760c5c51d813f4e36e86e11eed3f461fe832d08753f3e2e48d41105a08741c587029f9b10d4083822a9f971c2c2e085e09f9305ec36485329aa7354c26d4eed88223bb27e3c0bf1e493f160608f449f8706346974fc18b7e1782731c1b91cc51c6e38d821c9f7f0eec2214fbd843e3a9c09345e789e616542f34fbb881e08427dcc5c7031e08727dbc0f702693ed619e844c9f5f036410f4fab8baa3e8607b8d469f3f17846d9cdb30e053e2e2b18d5e9ddf16442cd8ecb8d923bba5b3cdb90bc52d6e0d2843307512d4e2068ecb06fd2cce59984f2967f16e41094b3b81460822599cdfd00c613b2597c65f0d412b6e360861a873705946f2439987360f441cc426d84da089a16ac63105aa094a17ec04505f923362da84b51bf5230602c814303c6070a3b4c01d0ed122e645c88c102aa233245cc15d02ae22e22d0cb330b422b6c597829305222d4a597cf8b16b52bb601f8fb495cb010c7d74add808e3eba2d0cb33165e3e7c7d085ab15ba3ebc00685a11f552b765978b3b15ca2b745764b3b96762cbc59f4adb965e2b6a59dcb6705162cea59fc293167d2b76144829315b92cfe5768287167d3ed631882d704a52cbe58f8b2f05120a3c5888fb116313ece09784ee9f6300e47d74b15962a09d45974faf859e3c8a7d6c3f107c207e40ff80cf01a600fc16e4fab8fd213ca7d4c5ab03f216640ff80d3019a010426c4fa781b213ba7d2c57d09513e8618180610fd23e827d1c5c9043d3e862d585a10a5213b26b9c6511ae620827cfcadb165e0a0458a4f9d9a8610fa294c0690a513e6e3d1843a9f331ddc3d34f978c1600a27cacb2f16320a3c58f4f9388ba13b27c8c1ad1f1d185e30b867c9f1f1b8c1d64f8d846a00a27c5c28d16cd3e26309867c894f116c22e84a69f0f183433e4f85899e11b27c1c5c31e9d09a611b82689f03117427b4f7f883610fa7bec60904a53dee0c7821a9ef302ac1044f778cde19d430d4f758ba61b8c0dc85589cd7122c0838e6a9ee71e443d240918b6e024404485ad07c6084a7b8c47509553dbe0d881b700513db62e081f50f2d3dae15683149ed30cac7b3c06f02513d9621985d30372089a7b1c433034a088a7b0c5d3034e08927afc5d3034e089a7aec433036a088a7adcf490fba17827accf491eaf1f742f1473f8e7e1fea7aac49109413d4e06382149ea3168c2ce85589e9f087c162c75b0bc10afe16283cd057d3d364168d4108523ca410f867f01b213da724c5d11c9213da7a5c5070ba2122c2b88e2b9c52155c36681891c553d2620280a104113d1e04a80d902713d0628185650a3d3c362c885951e19162e1fe831f1e810c5e2c584c10a390c4e18b83e706253d160b78dea9e4b103c7924f4381f21a3c19d83149e830a7c1604f3f82de14c279ec5b31ab13cee41987029e7303041074f378e263c6279ac37d0d8e3a8a799c64d04cd3cc628781489e5f101c2254f2d80c20992795cd7d09e13ca621485c90e093c9e25e80929e4b05b41064f238c62094a69ec42d1a79367e06c8d9e9e43019413242518c6209423c1c7630f053c7e12d82f49e3b102c7544f1b8e1e3aa278cc5870bdd3c5e2d98e2286eb0f5c1ba4f158816112a789c0c11aed3c462168339089934f619b8d3c9e0b16cc7824f0f896a136215ac3d7056a0dd2786c68f01f213ca77dc4bd1df53c2e12c86cd075d3c2633b86710c353c1e20e87029bab) (q (ReplayFast.packedGroup 6 0xd4c8108a7f130e27841ff841d078e2c846438b1f08761e843d18d410ef61d448178b3b143a2b3c2199079058e0fdc33f8c9517ca0a7480f50219d2e0d4c20e810b098a103438488b3116e278453f83ff08821e843d18d41105a1dec3a8902f167628745678f65086619e456a85c50e061b341d683ab036a06bc3f1825901b203f462a82f50492032481b4e97898a261c55983bd1a6a01bc63e90211741355e6ab81c28433261c53f8a1d04322aca6cbc3c7130d355e1aa814306f934d68608ab2870b0fac1c24d078eee1d82626c9ef205e289a61cc57b0ded26863478d968d1b1b347ea466d87ca0d54335ce031a8d17d633f90be8a5b19b42fa866a898b107445988b7134207e4207816d098a29641fe832d21ae1a341a98ee306fa1b1c360823d187229fc2188ff90df618342964c39853e41343b982ba8d1b2acc4d084c514b20cb40b688b7116610746ab83bb1fa21e846a0882d0d1a1c2486f86c70d821a246c48a1d0b923e8c10e80d90312066456a857b0ba213cc27884bb1ea2192c30d468d95663b0456a857b187228742e48fd5043a1b340c4868c898b0cbc4d0816d212a103c8228acf03f222dc4598c4d06a63f5c8508ee306fa2b4c50e86c11a0a29fc2628709041a0b3457686a49a0b0d4c6ae84310df63fe2262c5c903ee107481780df0ec235043b28ed10e7a1e043d086cd0882110c1e682f504b209f41d78121024e06b42628e9715a9313662689a099fb15ec61c4c4d956605b484a840f208a22dc4598d350776355c1538335189a3414771837d0d923a645698cfd0a3216246804d0587ca0d5c3448d05062216ac37e864d1a0d355e55983bb083a29fc8608d57143a40bc06f87611a821e043d082f5079a10ea6abc40f1aae31f42c88f2d04ca068c1124d35956610747df87a11a8220b47608ad50af630e450e85c91faa40bc7d18f29043a1b3453f80d90cfe06242ad83351afa0c4a61cc1a703d9268669a90a31872296419689e107fe107486c87550ea21ddc3d1844113421c242188353116e22cc86f86c70d821a247fc89e114b2028408590cd0cbe19bc15f80d305122faa86fc5890ded43667a48a58a14730e455989e1083a29641dd8fd10f461d447a44d3593c230e452c832d083a29fc14f8d3506a64364826cd410ef640bc8518a1c9a6b278461c8a7f1a6a2964196810b2099437636481750705434e05081f521a60aec11e837d068e436e3ca90d98e9e3d22869c7790e523d22826cab321820d141dd8ce51e663ba468386fd1a0930e661c904d066a0cbc58c504d865e30e419a904d156541de32286e495b7425456d8382987310344f083ff116e22cc20e8a7f064e30e41a9909b21422874817875d1a821d8c3a887a1106e431c59d8441159e1c2433c8209012a41dc862c58903e541de2e484dd093e1bd434d8ff78d9a19fc3834c3994fe0c9c4f0841d18722acc1ff90d298732acc53f832713c20ffc20e90d1156643144f083ff0f461d4459d8acf0cf208243d3876f0f421dec5598a7f064e107404a90c1077630e47fb823d052a043417d86fd20ed3fde2068ff706f930e655983bb2182436461c810d17a1436655990c10776408467a50c594fe0c9c4f083ff083a1c2422087a10f461e9c6a0882d0ea21dbc8178ec1218e2cec50e8ad5159e069c2bd867903de01b486c86e71c4e156c7a885930936431427050d9870608f486083bb0529435e04a80a5042a16e456750d5833a380a69acd3514b1434e86387510f4643461dd843aa19f19e416f50cd855e1972333c4f50ccd3ea67d485568b173e642c54c3998723cb467a50cba0d22cea864c23d06fd431e0a58206a18b025410449a188763f441ff89a0a1870ffc59d50c184b629fa85fc0d90a9d42f602b805f03d5405680a8838a177122c27850b9835642de249855aa16b34fc10e50b39faa3ac410e50a78baa1a3c85350b18b26168c27050af8ea20cb485450ad82ea0d5484850ab857608f41c150a98f461102853c1070a9d412611d9048a14b098c6b84d9f9e52367c7d14b1b834e3f3258ccb1b16313bde2c88ef696332c646ae50a388662d6c0d2825905ea036411150a183f610cc0d283ad213f3fd484ec6fb05560fda84dc40d04961b1c1bf502f8b9240ba84cc67f0d3d39660d18e58a08b032c82250978312052c03681e8a12b092c36383828e4f1c9c3b05093868a1a82848c19d1dcd380e0818e02a11f06642e3843b1a86087283bc78d0ef6096c1dd90769c4b15d42838e24a11b0d1c3ca508b884a087a71ec1051c79356e0fe83551ab542262bc81f0a10f0bd41eb839ca0af040482b5085849205c41c14f5382ee3d4a616cc2d1e5a3392841c0df084a404a840cc1d1e5a31f283fc25b18f941f62c5907b8eee1d5283cc6790d3541de76e83d705e941d623984dca0e70b8c34c82daa0e3103433b824b05c541be0328daea0db123c0844d7b9af619a2835c16502ee00a2834cd650881419e0d28fcca03b16d480e50659a8611026ffc40f1bfd418e6a1821ea0c3106420d89f8a0bf3dbc113505d8aee1a3271cc03d1c71416e1f583df07e214b282cc3eb07be0dfa82bc0fb005141560b080289f03117c7c050538b560fac1ef904ea0a30d5c35b504f86fe0e040218252a09b0eec643504b8b121bca32ec4bb0cb941261aa8028a08f1b1c37750078b6a) (ReplayFast.packedGroup 6 0x44fc1338ba718e630628a7c5d30455431e03781d8987330e456250ab880a1d3c3b990c72155411e202837f070208f461190c69873101c609802f0e1e3aa422583e5209e181c301904718721b92609cc1313c145266fe800d1c09304e0178a5914fe304c05084051bef3d24213829f06421d3c3aa877b0e7a1ddc17a812104e60aea609c0d91826453c53f80df143a17546a383db07ca20bc3648df7046a004c06b837c9bef0364085802f14b229fc06f8a1d0baa351c20a83e9105e07ec19080a1080a45247a48df70ea21e8c2208ac4a29317548a4845d1c2937de36480d30b7635848a38bef05e61bf45f08df717e1453e2628ac4a29b10bc6a3514b8b6a13628a4c5d50a9e451e36386c11fe5451629484f0a28717542a74c13982645062179142982729fc6098427182e451c4f083210142261c50e806f01be048289dc5d51a9d42063948836984741ec15d4c17805e2962609c407182610bc8a04c13a276101c609835308560df460b8c2303c63872611c35321f6307687183ac982f44ec53f913f182e30741448c22a073296405089e0975b2edc5d682891775304e89d8c1301b23cb453f8ab304b642046318c2585123202609d14514fe2acc81c82651e6630746128c128c6713cc345861b1eee18cc26c51478e72350480f5145a27e29fa89dc02f080e18d4129837b0022003401c913b22812e9e5d38c9921020a045d05143880e4506387844aa27f037c50e513d853e1ddc15d513b885610bc89b5139974e2e8463e8281193144de0f981e90af6071a89ac3250656289a326c64d0ddd44ce6b2843ea263140c38dc5c70e3544be6fe800d1bd144b60d1882ea2570ffc894c155040d449e13a8c7ca24b125488251238d2209ac1875121865e0c94538511f89023a6402082da845b1034124822ca23b00540138180a23710bc2255119802e099288bc0a3040944562ce91138166024a888c28d052209e4677510f9c0620ba886c48d09e1442e33c86a0a213143436d91078d824142882cf090cba186a881c4b51f514406384844ea1ff140c38d50b58852172485a8f28a1fb15ec2ad476b88521daa87dc353075143e62ea90f7844e017c6a350f5881a05dc062820ca1e702048778037041943c64168ec0a1df00d404050ed9c06088a573d0e915ce0a3c57750eb8b22165427b50e995c62d541498b5ca1cf2d545a1827d15c543966e38dfd05c13ea62458b998ba213b25cbc5d11f512e565ca8b9705122e623a6c73d0e99438e32680611b5d43864188ec0984b0e2c61250d980ae020400781089d0b38b474250d78a2616b286ac5c708523b040cc90b4973b2e74143827d18c52e765ce827117352e9e86a827f04fa2e9a86acc8105262e72866c37707ed42863c6874ea06f15ec81b5019834a40645ad48018baa380c11584f30346200284fc5d5044e43546a350218512318a80cc3ad0c9a36bc0308222a0071034124817706f9304e0308065182534fe02c81c291531b34383402f9a7e1c240178ac51152113a69fcd3f005e2b144548eb49a7f34fc50e88a9005e2b146b690028ed70a9c1878d7101b219fc3b58fa2a00729fc69a80df064a1c3c6758f2d185d22a601788a89fd700440e14eb184c60c426afc42f088d34fe0178ac5085e103445484469343016c13548a9867e2b123bfceeb07391dae69f8f28805f10e401746ff8f1a1d1a017c4c5130e00bc19783c720050a6619a82a705310b1e33b8fea853310d44d0422d818a0b6a017ca7f08320c9c2628987058e1034085806f078e08b4384802f06a63f5c56982990e721d1c3b586ff04b21dfc50e8d391742172406f8fbd159e048460e84cb00ae324401d80808eff10cc1d481890372077c2b28ad48dff0d4c14a823d06fa052c0f085610aca1bd43718ad4853310347eb8ad306a6426c20c88b7116607e46a0902f143a10cc14c8259213e0eaa14cc4191a8240bc50e84330fae1dec1a983c700de0c9c45b88b30baa0a6421d83cd05ea0bdc06c86ff0dfa398c1158ad503121d9e2b28d5e853317543d387a50ede1d2c14a823d06fa052c0bb816503b2380c0c4822a805f29fc1938419130e0f1c69a8ab3203210ec1e683cb005e086450e82478ec2037c3c082f4805f261c085802f0efe1e44758402f930e01bc1ca876b052a0a643a382b306c2042c17b8683115218940c881d9005e091c3b38650872b1dec3c682f70dfa0e5280ccab31a6a261c1e38a7f0832042c3d08d410f1a0864758ce971153428456a422d898a261c1e3806f14fe106419382c7081a042c22187a10f4e1e946a0882d0ef61e343b7874b205e287411683531fae10cc56988a915aa355637181b9075922a62e285650e063ac40ef422d94fe08b45594865831a0e5a3fec189044d1c062db9018869f3ba481042a38b9236fa116cec104b60a6414a822d0c4a0a8c1a78865214222a21a7c6d50e023b74341834f0ff91b5636886d50ffb1ff46aa42a385461a0417b50c180ca392285fc00d04c9032e06590a38b72208a800c25b200142862e98577091612a4250803b01020164081904d902a155a81bcf331b0e0994032855aa043361c79684f09a0b0d4c84d8d5d0df23412163c32f058d2c6620b83bd087d0b1e26282c7066a2c644c38ab3077a321a80fd02f14393a5e0c886d707312c7e17a83d707250b1e262840d1d2e)))) (q (q (ReplayFast.packedGroup 6 0x1d543ca877707ae0d8c15d519b8afa1bda8ccc4230dae37cc760519784c20c3a8cac35b23271afc35e51919a823e8a600c0a11801463e6a0882d1a460fac6cf518d8dc606b429c852921f930a61438c28a31743fc2d18dc0a31306b42e88e2ea30f19e47435185a3021eb28c1c68f0d4146067b9843aa2ff1b1437b517d88060574103517b882e10fa600c23f1802386c6674d9f8852367a8bcc03702fd40262109008a2ef141c71351758ea2081a740c0471d013bae0cc85c7072e3bac10e51738022006404051718d8a186a8b7c3b719e9449e8938c98a2db3fd4374846108b614ba8b5c03f007a0df28b4ce311ef1459e08a8b9ea2cb40e43d0516387fa0af27f5d15d1fd603428b0c38100860dfa8aec017001a03428acc023002a03328aac5c9085208727e7c4291f9d3e8e2148fa284331234252402f8432362401744e18b6a13842d185369f1f103c8ac44c58b1212aa017c21922aa10c41a9915d158a13144c38a1d083600bc52c8f8f0f420f1c7e84f8f8b922b1420d8d411f7208747c78ad4a2ab457456284c5130e287420d802f14b20cb41fe8ab3077a455421d515fa0c200e41be515d8432456e21684070672111a7c7c1891f1d45660b68ea31e49455e21f91559a860a8a8a9c68f0a9d2efe13f8bbe9a670ab405a8d32a26b025489a514f81b2453a8a8c48b209b1744826513f8c5a19f289ac14b0429448e33f80d906253cae7958312a1ff11c46c5424d82ee09341c150d3a02a1c12864c2ad1e4d0c4611c8237062142ce7758392a0c30df46398252a087162425450418dae1c1a819c3530d8e1b047fc42d18df60b42702ce0d1c09407e28385710b6a11c4297500d905a403433f8f28a01b10840fb8d41105a3e8c1c780d90f2a0a7418a4f53836a06bc014438f884617247ea838f04393cd637c90329c1b00f401f83829b43448c18a4beb8b6a36825f0cbe117d60a045c64d97a1de00d400b80cc8b17162c5d34d618b72103c7a94b1f963e13c268bc50f0b5919ae2ea8d610cd52e9e1fe844094cf09641d448b38ebe22c63a581dc8dab3b2420781f90b7231ac3e18e0d20863fba314c23504760dfa10ccd1704322e9c20781f9005e29fc45988b714b244d414f84270baa1c3c56284c5130e3b245698629159e16e43e18e0d1fde365c0b28e030052019c70a46298e1200bc52c83fd08821e8c3e88775116a22c405282bb047a18a455983531eca0dfc1be8ad50d72052c7a0462987fa1c2422087a30eea02941608661057618a41de8b1d14ce1b9c64c86d519353b7e27984f109763b7a6aac4331aa937fe3648dfe82f71b242db817a9d4731cc751837c9b2f05947018224871b0e3417a4d1784321c240178d171496365c8308a5907fa11043d08d41203e29fa771c0d90cfe381a6cbcd171589348e2e484291a8220b48594d178e1e0862639c37d0c6a0e02626c6cd0abd086610c810b005e292c62684c51b2e0d146434c4d84322b12336c5d50cd9305e2078177070600fc1064b1f80ce070a572cf27005118ce25a84f30d0e18ca565c3532019299e3ba8c730e3d292e8208a4b14e128266a08f7a93f3171c2b290fe82f705ec60c42fb8ec60f62123c37f0c62413a10ccba7048e2b2c4c38219174e103c88d802f089627e41f2842b209e2824301825b077e099c63e4219974e103c2258a67174e103c88d842705f60a7c1238acb005e44d4215821894cf2e9c1238acb130e17245d3840f00de112c1f2842b0702299c0a5818d1b7e0efc520c75f0e9607624a8c67f106e1c1a17dc02f174e091c5658951144e103c88d89ef084a037c62687610ebe1e043c882fb227e109458f8a4106a610ac1bf838115ca112217dc02f174e103c88d82471596254489a802f144e27bc2128c4d0ebe1e443b087810b92037c5d3840f21a602540378b1f1f7a29041a9837f1cfe137434d8a4f0cfe133426582fb1a2e09fc6914acb9dc60f947974ac79fee1bba123cba7081e446c50e8ba7081e446c53f90c9182e00bc79a8987048e025438080a501be0a7c19084270c5a45441a9842b205e1d843af87810e4a0bd412c83ab21f61b3435581890dc61b8456385b90cde08543b48e00958f2b1c56585c90ecd454614f832122a1091e1908246a1932e9c20790c9012a446c60b80a522a6428c50a5153982e29fc14f913f01be109c81787610f020be433f869aa2a3109c10c4b1f831a096c1df8b1ea27f00bc89a50c9889e0c6c0178ba71e6a29fc207911b130e091e2138a1d205e037c8644219943a086469a8246a1a7109c4f780df189a432603790aa9e6b103c0b68f251e5e0f9479a50ab9d4e0482525c3270642292a823c41d088140e64168fd49bef41ec1604ba7974e2782609c25907552e9e609802f20722e9c8208a7f08320ffc0178a59053e42ac6a081f5205e1e5450e83470baa411c1ed8d4701b237da5d3cba71589400603781e0987305a41c04ba798722e9a6a2c29f057531ce1a390c9057530662b98d44974f29fc2038c130e1e2e9c2178449063630641a9837f070208f40a58c17080a028414f8c2304053066387840714fe2e9c21784490636304c0178a5920722acc4c38405053e107c0378c190406052c8694c19877e107c3a787550ea61e343b7874b20012e9e3878407182600bc085844b1d520f94559837f0702413c12d80430c06) (ReplayFast.packedGroup 6 0x12ac34f862f0cbe1684289848118d2094c70e44d3978a2f02185d111061609ec1478bb6861744445dd82771795035e38780d685ab0d5486b40d7a442122c24684e909ce117406c87090bae1a7c32f85a10a260c2c25585610dd21bac2d584d307b60b5413783831afa035c1d645ab84760f941f5835306ae19b42d58f091eee2372269c24706fe0e0484d8671046a0604288861a86171a7c32f85a1091a13a422e862f09a61204634866f04a609bc11b85291afa0c2c71e8f7724520d4c81985108a27122c246845d0022004c30984990dd21bac706923122c20f8c20685131b963ddc2c990508a2716ec2d685130c0e3e22918c01300220d5c86b8f770b75184e00884ab1ee218bc2dd923107c6103430985aca46300447b88045008e16ec1be90d787de0d5c86b522180c6117406c8709246648dc2b0870f0dd648e407e80ff0a522ed49189220a473103c824838106fe08d48355237a466103c34f84ab09a618bc24084d7042548d62dc84d8a46748cc3758c16a46735840bb840f0d3e12ac67b820ca46310a47c14c898312338a504d23111b523760698a091422278c6778be319122e7c08d88dca46323247bc88e49f0f028c4c44a098b863e0c7a784250bc229bc4ab8a090fdd02f605e80289cdb0d5473646178c16185a744c3551d110b163018f868437170c162821a9747306c0898117174548be46d83292431449e8938c66991b12ac23884770cf91b0e7c984ab091a149488286c307010a2e6328c8d05162e7a916c00f001a042263dc2df11fe319463d8273173d48ae47f8bb4a2cf1f4428d505583e607c40b081c6a06b2a948048ac29f2f3e5c240502d807a4152812c7511ef13b362068ecc9a0732ec31e8caa99ef18bc81246138cfa184c2894cef87fe0ff44d14ce59866237670c88dd11ca232446d841924052e36672811517d204345d14115822204545c64ce78eb60872672cc1f17ba046c5c94c1b9836459c6444ce38b860b1410e4ccd814a02844c64ccb8836418a5d9ce7f186a12aa5d6cbb3173a332c13a828b1759332e5d7828119912ece5d98ccb04e20a1c5d64ccb99de09cc5e54bb399b6333413e8bb2977305c40b08e029763338c5d8827505162ee25d8cbb10502332a671cce317ae09cc67b4a21881a0104022902c93c7278c5104bc5978a2fa408c8ba2978b047408f8b8c9783322481a8b9e976b2f046728ce705262ed25e0cd03178a09fc5e04d03850209f46814ded8c360c443b443859bda0b7c16e803d070948a627386b0a44f069c2bc8556a1f7017c03090faa44b1284911c62f0cf94836480831f11e923fe90688fea4171e7c2f14a2193ce27cc19088e291ff482c510832b11fd4836197920ca443488c1979220a447237419188e2a4430c944f94b3f81822cfa90fc4f914a1278e90f89e3064e236a90fc31f065a237290ec5c30836486e2f1875b043d48664f3832b11c5485e3b1821ea42b3e7410f5213884a3e0a908c419174e27c276ec41f1db9483e2c981489e9f170c20d8f4e89ef168c27b520d86460ca44764c3387fa23ea2a2c5bf0a8930166198bc9021a3012811c0172045482e192831d11e548262db8eb68d6f164c35b520781ee3d82902c0f71ec508862e38199044145c635f91709b5712d40618daaa4073de46b28ba69e1717246a0882d0ef6087438382f703123c2a900c4331f5547fe18e829f05ed47f673f825123f7386c26e51f98b02363c0f951f784c61a4418951f5847e29627d0c5d5085e3e828f9c349237d47c60d48261075d47be70d8eb3041947b60b7821490cb108443251eb8b6e084a3b4c01b0ed2186a8f4c0c523cf05ac1065185882e461261ac039010130a600f801902111da63b4802302112e565ca82931851309e6138c3505162e52359c4eb09410d7e359835ea3cb0d24775c4211dd5478e0a18222a3c3164c71451df81b23d8a8e5c5b902d6472a6a6cd4d1d811ff62ea87fca3bb1b2476c505f8ba6417a3f5c03503d10d8e0fa83630fd541162089044a3b70f045624fd98b6e10440628fd8a3b310bc63a5041884641028ebc0df1f7940be213902e93b7054c4ed507f876e41fa237c5d308dd463e218918e89c33a7c1288e1b1bce3acc27051d5847e31e2520ca410439474e11f83b717cb2f9470d8c66a3a30bcc67551cf8f422e9a8e6c5d11fc1472e063820ea3930fec1fe8a34a38f362450e51b1a3622a6a035c49700d5470636d91c0a38b1b6c2868554a3871b6c36f8f08a3831b7c7bb512d9c0644b401446b18c961ac2432c75f0f2221928dfc29f08021c7a73dc40b1cf5403e33c900e90cb0d241dc886498271d743b0871f0f020d1c60982f4a30b0ed48c2401b8042006c0844a6787ae0d1c53382f4872f0ee41cb51bd883e3afa8ddc03d02fd1ad635a850f06bd455e21491569cab164472a50d3883a434a288c5110d6d37ce21190410dae06446f951b98dd21bac35b51b78df20d741fb51b5803e00440674d9f9a8220b46cf50418b8a4102865c3ff219546ce3a8917c93b7055c4ed51b1876a2aca8d7cd6522f946b61e191331d9d46ae2bd86e30de946a60c89198a34f0d641d651a58ae611ba8d1d1910f411eb636b87aca343063c0ee519f8b0207b28cec3dd07591fae101836b06ca1fac15d436388020d8a1b3c367057522c645887529ca700f472943638e9e)) (q (ReplayFast.packedGroup 6 0x11419a86970036060646e84f0808b0114254868f0a520c2a022c01b0026008434f818118d2011427841818d3e197c2d086770ce213c422e8c69081a1b246d486291fea06047958436808b0084338845d091a011425542fd8b3e16a427942c98ba2155a0c0c4f108ba103488684ab1e120d5c79a82c906fa0bf482c40218e1e13540f9816d0026008434b86870d1e1a4c0f88d510952129c255848b091e060482a8473074e1bcc360837b1bc22eb21d3c3a70615008600d84d5002607c4278806708ba13fc72a81f302da05840b88d51221a12ac24590550c5e1a640108e990902034c17e860b20b22b92010c4b508e6137c06680210116197430d8ff5220d18be34f862f09021af411a8e1c8d7b3ddc7e9910689ef166c27b464f802e003406646058c9e186a2ddca7b0ac629f2292cabf0ac62b0a288ca1b09cb158c50c44d78b861d3c3a88d410fe2087c08b85e289ab12a42478bb31c390e6e26b8cf6870b36742aa424b98362e8c5c9811f183d06060698e990a5231ea009c3850afa0e1400986970d26207c2ea801b0dd61ba42c481811c2a18120c0cb530492092c20685bb08ba123c1cd8ff306ee14440c080291bca02cc170439b881a16ec5a9838104961af21c2c013103e006c34b840d0d2616ec34385d503f612a4255848f094e13948a38a210de62d4c1258ff30d621be41ab83810a4a0e1426a82e107ce478c6f243859442103474c838505ba0e6c7664013903e10342ea801b1f02004c37586e90c5225e434c84f30b46414456dc4f1221a1264155823892f3207c00985d50036103437586291f024434279869f1e12168c1ab91b88027006c00947e392f2343c5e182931a010aae363824b0c7108e630d82ab2209004e2ea854f1f02443425484f30956122c24784bb00261b243f188ba808b19dc2068cf71d32120411c804515b530e62e08dbc9177168c2ca85328fc705d40b487e3105d207e00d88bb0d26175427984bb0a9e488c25586eb0cfa18c440f48bb8036175461c88ba991710141034c39a29a2f166c4834480273a645e286c10d8e186c0098480978b175440f4bb5a41620da573cdb30bc523a625e84ee9177006c34f83b10d161b0c185481f9a8e1da61f283db06fd1b0e7748f5d1b5d1af61ab8ff289cf05b40f9428b803e004406840cb899e2fa200dc01b019613ac7d240cb80361a4c34b828b081a16ec343868b09d61a3c06584e7185248b4872801d228e2d4c125876906ae0e04821818089cf006c34b828b0d261a1c34584eb081a16ec25484a50c0a1ba4375845b1442139c33685111c05032e00d869705161a4c27580cb0c0b12a425286eb1d322d4a2ddc2351be10e1620683848a4315fc25444e98dd648e2273c4a508b611cc30d428b80361a5c347870f061a48aa0bec41d1019035e57390e88037035c14586c900363b24290867909ce15f40be44e79c1a37a20bec0d70516006c0be8521066a197c2d08671058e0a9c2068239081a12a46f684e709d20f941f486c28a430cd41d8401b81ae006c34c857d1b52438c185401b81ae006c047c4b52039006e06b801b00c63e9200dc0d7051605f4387857d1b8e19749168ec91bd241c408481ff0046006c2068da91fea10dc5da808e85cb167c2d484ec85170a2c2dd80d70d9205f4145810501fe3b2470280d909a63e5430284b50b6a136c6a984df08b611fc33790490d7a0b942c085730a4e14840e083831cda368a172c4bf05ce1c246a88da90d9a0b9440f91c1119a0fa418842e585ca322a35ec431062245b435e8ff88c0b035c0be828b0d923b2470284d301b21c245e285611aa20ec46d486cd103e1b8c16285611176181464648bba0a60f941ed904e85171c3c1a2828a811f12a424680630dca04240478f34851705f4387828b0d3d207e76888bb0ace23a2136c407103d05f606b85d50d9209b47c9840d18720dfc1c1823b02fa19b261cc40d020603f411a82491c06412461c426d81ae1b247648e0504da3f7625a8dc084db035c38781070afa12a4255848d08f20d14083869f0c2e09b49154701881e1c0211cc235047241ca6f6c4a9094e018c2468dc71e6a37b27cfc50b1cd92b2e0fd8aca9f1310147ee4ae795ce0a341488b689d1341ac2224bb58ba23e4c2068dc71c163cd4892430b86162ed271cc3ff041137c611c82dc997b4864197922e974b18c433e42e599622e9465e8cbb023e0b9427e48c5918a15a448d428ba45a23fc791828a9a3717c410a4bc58b8217843f787f11a821d445e249a78a1e3a224ccc9a713320c9c4c949a7865a0c844d34bcb8c9e3dda5e4cf2d0ada3a4a5e2cfa3141125e64bc828d051e2f5a4bccbc90522346a1cec4231be20e724bbc97912ee159c55d49798ad2158c4bc4bc19782260c2b38ad0978315a42b18984977717042f087ef1a823e8c475426d89d2117403081071c0609b40d78d8681af035c2f884a90b121bac2528bbb081a2f0434c833514422f1425a84df09da0b342ea8383185238e25e2ce9909020dfc3018353207e2eb2510c04714412f06206869f18d218bc88f8e9920b12eee06b84a5176f39fc70e4613880a0ca47ef40d781ae184c19a88dd8a5244e2309c70f01ae0d142ddc303227116ae2e08f9e8a27103c0bb8513041a12ac01f86eb0705144e20781770082083206bc4e909ce175c91080d70b12) (q (ReplayFast.packedGroup 6 0xae6577863f15c201a43f480d68073132430f88210f6235fc40788050ca217e431f866915c20ae403487e915c500b6027802d15de2ba431d852f15c617cc56b8039104117ce33f8dd11b660bf2297c67f0cbe17ca016cb25005a14bc02740399afe00e2297c4c90c3e194c7f38665100900e64028e70805b00e402786530cbe2dc431384c90c422d7429782531cde0acc0168b008a5f18d424e8b8b009e2dc42648dd10b2e16942978b848c4319fc2f9c31b0d3d095602c8e8280632d845b28b6d00620954587427780022ca2027c001046a37445bb8b7d009e2dfc31882cf0c0a2d6413d8b4a809f013c1598b6f16fa188c13b8b630e622df213bcb810ca63f9c3338804809f00045bb8b7d1ba209dc57f862116fe17cc0278b828be72dbc26785f316c51cc6147829304fe2d645758ddd169517ce2f98293093a2baa310c6fb174917ce35c8b6f0b2e16945bd852f8a5e145c564427796fa374401f82531c360f8c1f78b6318e60a4c1478aeb16b238340988e04805b35ec016400180022caa027c63504a600e45b1829315d5000658480010992132c0278b8915da2c02027c04f1612000426484cb1ba20b3c5c48b031cde36cc31a8b0d0c4239b2027cb051d9900067668dd10f5e000457682cf16022da457e8af480033b3458488090d2e2c1c5c48b5d00022c2a001c27716990006313804f022e13f42f987c90f8e000c27a8d7f1b9e1cc400080e70bf20c743344b079d9a202434b8b05890616a42cf84ef15fb0c3457dcafb16860a3c5a24afb84f609fc5aa4af995f609ec57c48098f5e3b346e884830b52167c3528e3710122da45828db315f209fc57e4b05960a09fc5834b69890616a42cf8fa69013120c2d4859f160200fc1668d9d09dd1ebe7668b09090616a42cf88091c6e2da45c48b4d0c4e1ebc0164b699e1e2c22404cb0910123b346e882cf1e1e2d74585c27716160c345a6427784ee2da2787c63d1db3188c6b94809809e04444044b0996122dc2766c48305c92c266e8863d1d9a2c2473687bb10163b645ab82cf1ce22dca167c6fb0c620b3c33e4ed9851e2d82766c48316c209fc5a4830d05c939b60278e3e9c6f0c342774de19bc20b92706c2cd02620712702c16d01a500b60168f849c0320144018d7f1b9e0002310c6210c7a15726f8d173030937b65a6827d16d137a61468279168937462d4859709b62bb426c44df8b52165c56e8c1f09bd36d6570827b15c5181637d86f908ba18126d9c03f059a36760968df89b2711743584b4f84fe2d3a687c6df0aa92dd637d86f9046a116c31b861a8c43188c3108b7499ef1c2c78344878e1e3c42236c40b041900062648627090e00042364ce582aa22c489445b18b62388a646c41b0b8636f263dc18d1b7e0ee44594c55896a364a613c6791b55307e1668e7e8913190c2444c1b878210f260bd0691a612f3e2b18fc097972ed47834bc7978e145c5e74bc9881647aa3b4c5a30b2a14ba224c4070ed21122573c5c115cd2f0e2da852e976f08145d9c7dd0bbd2e8e72085de972b10bc82f4b93831a10846714b538e1e437a572c00f001a01f48fc4adb9c62087252fcecf1c623ee2510c3492351283e8d18442940b0d4c76c49a7847e31b24bcc403040d23765ca8c268a6f109c2d545338a6e1264299481f8b6e3cfa317c3ff0c5d088621082208e47102c88d46eb82c6424235ec40f1fad19c62048fb487e303fc86443e187e2168432f83e105c118a620f872286eb10041ba460b8b923d32289c05f18a913a62028fde85af158c509424b8846297a010c3ff0041022e0fe91b68027022c00983410f66004c045834105ae1a2c347824a85af022c0098341027a1a7c16b8e1c894f109c42e408b81161a5c009813b061a0c2a1c1c5c11b6a1782045c60b002619c409680ed01e603dc1a1833b0d320c6c04586290706103c7648513041a084c0b28591094e3e4c2744629976e13721c1c8dd0e1212a425285610dd61ba42bb8e7f0ed20e0c3148e011d2519c600984f10c160cec46e463988ba08dc5e5460b8d3e004c09e8aed1c390c06202820884d306b471b4181a10234c2045c18101160c3434b830a8303022c34b860a8117004c180833b0682060407980ed0b1207cc0b8816104d207cc0b081710115129e2538f9709550606009830106760602314c5c10bc21fbc3fd8d41105a1eac31c862919de411a31cd03519de3862317c405149918a65078ec11409182e09d801286030c04009869f027a35441cd84aa86ef05c4124837c8603004c375869f027603e4079813d15da0e0c3b481e517920c2a125cdaf0615022e5d68f7d03e62eb40b88f8c804344cc104401b82c2269a009c01b0042092c34b869909e2395400984991e1d004e00d824b0d2e13fc010869909e21c3c37486eb20a2117417e8e55002607e420782131fde305c314848d15b61264068808b0cba186c31c837707ee0d1418091388027006c125869709fe008434c84f10e1e1ba437590510026117418d85610e12182c317840d0c522b6a317c0d3171a339448f460b866a034c89c8b8d060235f42e08e930bc206243f787f11a821d445048d2f123d0e9e06f92128497008400d80130e1e0e9c12585610e1215dc47585c30bc21fbc6a0891f118e24a426ac41b1f710e9e2c4802086f7106c6e8404581be422a010c70f0042) (ReplayFast.packedGroup 6 0xe84265845d004e007422f8023108a214c434868f021221f427780df0ba22baa3d8c42f0e120e8426580031b02005401180d10c2a182433e8afc8c871c3c02342018402178a313c0f51cc5129e26585c10cfe2ed479484a70e0905f6385817c8997189c1d0c2cd07420bf633f868f05fa132c42e42fd874219fc21482fc8c4f000c32143a18c4e117400e801508b640c41d084a48c87211427c88a08c4f189c880858a8c4f0d0c2c54285a04e1352100c67f0fde20b41004253880e20aa028c5690c4d000e142870900a2117400e801508b6162c81884a507420d0c3528679002a1824129800318d90a16028845f08b6190c2dc923509b61a4c34a8d0d1a4e0a145768c6c8c87014433f845f08b6170442d880d0bc60f2421484230fe221a444687510412081c04a84db0b2216d46a7864280a301443d842e581ea0b9243bc33f0812357a3d8c67f0d1e21f4265c42705fb0e0c066c5612061014622d805109ba117c91a801500461c2417e80cd0b160cfc35242fd88b60144745870909ba025422f92350cfe162c1a1885b059a132a028c0510d2a1a4c57f405185fa014442d87b110ee20dc3b18869108a40bc347887c90ef170433f8f290e0a109c347885c85fb0b3402886950d26216c73d82fd0b171c2c44d42fd88b6117c32f867900a2216c2dc84db012a1a4c34a8e7b10e22114347887d11361074196858a84031c1420e84270d1e21da028c6950cf20bf4028867f10e210142e0845d08b612842b085e11eb60e0c3f88845084e1d4443e820901ea025409c40518bb6080481885890afa214c453911d00a10bf64348429206215dc2c4857d115e214c4538fb91c620bf2265c4cb15ff1c2c227889a899721a4794883110e21d4418044c9899613245f64afd88b62bee06588a095f3106422040cb9942032c65a4af580020b72579c07f02752bc600083f307c60cc416e45f9866217e2223c40b088d2bbe26a8d431efd2bae0df88af031e3052574c3ff19192b8e210819922611f063e087f495c308fc0024add86522e9a016cdb9087d000e016800295b3055c63d4ad78bbe1f74767475b8eb6177a410c42514bd206621291d6901f10cc0d28e9290171b242c09004901302fc09c47e9883210ea3eac23f0652333a3e3d17d0f771f5428f47b188be116c2dc80c109b51ebe06087008e6f38c48be47318b72030410a4717880e3be2358c5b91e711a462e992268cd301fc0f946679aca081a332c35308560ea2226c3430899190e453815510a518fe21383828a330624366855a89bf01fc273448989f2178a134c61108ba007422d889b0c7e229c2b4856310a622bc134826b111a0eec26f885b02da14646278c511896190c24487bb18a6202c73b451988ba15a44298563115e09a444683bb08b6146464844df8ac622bc2e0845d0ad2214c134888d07760ffc8bd87a1105a33dc36684de8c7f117422d84610d9239e47e485350b22216c0a581751a62214c3a78567105a22bc2aa86cd0c6f170467b462782aa2eda310c3311ae9181636586f68bfb10bc74e45f9885a375a2f9c3430fc917ae1a1844e81cf206439b80e68b3f1644222452f9c82147226fc45d08c23342235c57b1c4d01460aa845b1882117462182fd094a311c3a9806d0c7a188c3a581db0ca2014438b42fd82aa117c22d9129040a101404a8d8310e10b9621a8d46859f08c4119871e84f7106c13d42cd88ba117c2ea80f709dd0ae6203844c8507107421f427b878e10fa06bc4cd1949013e01a8d68808f102c78840398b9e17aa018c40b1fb500b61428003051233fa001cd190506342a000c0010006127c0008b75005a192c027402d805a00046d48e80805b000c000863708b61bec37c849b1bc2000474c84df15f62cc2001c0d7005a000c0008637046a2b745bc8b6b0c0a2d3c5c4402d8062120c37d800108b61be431b8de121ce00b46f48aee805b00b46da400380022dd431b85a90b3e08d40018031008e2bbc571827b09da192401c427b95c62bbc3028038808f000473f865f07e60f8c01882e1057209ec0008b751d02011c22d85a90b3e0fbc2d2823509de1a4402b812b011204240408da3177239640a442b985ca09ee24d80008063000426f8e990b52167c018827b0afa3ecc254427b8062000474084df1d32011c1f183ef0afa12a48ee8dcd04ef2c84598827f162d013e32282e48063000426f8e991d0218dc22d86fb0b520fd42cf8597046a1ac424c8da88007000c036800116ea1234254400380da000424c802d09be3e9474c400184ee000c2948069059a0004016c06d01ad000e0008ded00020a041498b4480030004594802d0062000a01cc27b15c100c60188b3508ba374437d86f9046a18c416786050c36191c01c40319ba208d40188b730c620b3c3028b5704f62d22018c63b009e188c32888051afe20846e88235166a2bb431882cf0c0a2be2001c02d1ba208d45c48631059e18140018b5c805b00b45988b2500ba00c429482b9059b1fa418182fc857300c432f869f0d1e14a201ccb5104f62d7a018c04f0992187c58b863f04fe127473e846b16ca145c018402d805a117402786fb0df208d45778af115d2187c32384c90c3618d4579803915ae0ae47388805100e20743de86650bfa14bc570827b15c60b3470d83610d7514be03487e9061a2b8c56c811709f9))))) (q (q (q (ReplayFast.packedGroup 6 0x3b2a336c23b0cd90fce1f988a09acb141c2b88b649ac717448a94d49a31e1e82693c16f2089346620d82689a230a9c807480ba1ba39fc405402d805a1782686c0c3219d342e1ed8faa99a333447bf4d059f460bb47944ae987fe106c2e18ae908820444831472781461c9a60bc3ff182d30e620e8c389677100c59d4c398e1630e25aac48b16a933fe245845e99ef122c27b472796de037c3934ce7868204e23e3c5030f8d33463d08d41105a3292667c5c31b7d32d618f843a994b3e8c8918f289943120c0c4854698c317043824c5f8142080a615c5690bc1128e33f84a305da0bac61547578eae3af2629c25b18c116c638985b098a31c2476b4c4fa0164552625c6d71dd5311e36b839696bb171c0c78b5c98871c7c7cd4c41880646b2617c5550aae1b340c48ef0984b08dc11d86e307552fb65f68237046a449a60ac0d91f452fb611a823717da08dc1388c2497db318c13f8c70872f0d241cb4bb9876a4792188c3150622229a5dbc56914a92ed62e8848b1c292e967ce821c96fb005c0068b7c972b106418f92029717106c193906500892e2627c8c8c970f063c2b38ce2970b03dc4174b83886a03d41114b818cfe13c25bfd04d09e2062433f90b496fb173c57f80ef04492dee39f812696f317545bbcd4721ee225a5bac50f03621562587c01f00322c3a5b9c5671f812dc66dc85e096df170c0224b6d814237dc7a44b6b87fe0284857830096d31c2c1664b598e162d625b2c48b0591147e2b185030bbe390428f4b63854e02cc07f8f2681cf039c342466787fe199c1414b619a8234ba5afc5071c512d7620d88b3916608723ddc7bb040d2d6620e85aa8f8f05743e349f9831e27e25abc07d00ee00a25aac8151c512d462ed8c6e969f1b8c0d690fc969b18f473b4b4b89f6376471f4b49811200f40014b459a8e21f61ed82128c1b18341a9860f0c0621f25a1c32d20763d2259ac6570c8e186a291c6ad0a461b2a39dc1210e760822598c475018e136a2d7c5830b5d2cae28185bf0a8d0fbe1f783e300020df43654b29833e06a405e4b258b86339c2ef400380063522018c00300612c860018b9495cb000c5724b1780063a22587c003247108e60018238961b000c5dc4b0b800647e2584c00320592c1e001906a960b000c8b84b0380063d4a580c00322592bfe0018e5895fb000c8e04afb8006470a57ac003221d2bae00190328c67000c31946d580061b52400c00310012b060018ede957b000c7f9497b800643b24bbc003213d19b6001866c916f000c71e48af8006380a453c00320ad2286001905a9137000c682489780063f6a449c0031fa522360018eec9107000c784487d80063fe2344c0030d1121ce0018ff490e3000c7b748698006363a430c0031eed21760018d9090b7000c77e45138006144a429c0031bc9186e001861a8053000c014484b86760c4a412c8251cd921162b683ad04c91fe61da917a8adf2d941b68b8683870ef48ab4143806e01640a181c30ade06120a2c1451ac60f6c22244d788360ffc104875109ae42a23f3c3c315dd1ec60aa82048e87000c21882a706a635746ad81ff07c245ac01490fb232d0fae1f583df06f91a5611f82be817b000c05880bc8d27000c05c87f88cfb31645d081cb187d18464bb86108c3300443a14611957a2b042b2897a8b170f04194844288c30c6c8c7445d865e110a001c0030b1240c2134c32d174d04be15381be804703d47b1401d86a6348a001c023000638442c588b6800704bc00e80030ac2008c134401d90a60074001856108ba11842b38883115e0fec1e185c1083a10fc3d0882d08be33dc43486cd1be9000e011889b000618444224615865a0ff46dd4611865e214c7fd87a90f3e3f2a304cfcb1b720a0a28cce750fe10b361fd82cc88bf35044168d2f0a3233da166c3c3087d06fe21a8eba819b3d3c70c82ed0705009e2e982e4803b008c44d4003825e0334166802310c210a4425800308ba009c00e845f1f5213c40df889701b2159c0c78fb91f06316c62f875f0dfa15f43928f8b11250336166845d000613c406c80230b1621a40668f4e85070ffc14144cb88563a4a251cc2f23a23442244c42f1b01008e76d802288b7170424443a18eaa1cf47b4421b880a44a2100c4291f71042638786f48047117422d8023021201fc2c484a28213000c22d820108ba04248ac87e68213008c10086090c32116c23085b9103e35643d840238402000c22e845b0fce0e84001845d040213c406c845f1c8e3ea470888b7003a008c08483392062132c43488af0436214a265c003094f1c24351421b831e158410d43a188ba000c278845b0256129217ec40b1e01080600186150c1219f4387869a83cf0fcc57a4003800604be70888b6819f04bc00240158a06055418b879a8007000c2c584cb0b820802001c68f0742170400184a70e1200542278845067e1c8c06740158742005442240cf90fa22844388dc310d1005600183a10046005406784cb003a116c0f381091b8a1a5457d41e7894e184417e801d085e17546a782271b3640c43848d81002a182417e8f2f04ae079c5d644a78cfe132c17e85c1094e44ec06686928f631b2c5a946938bba1fbc4168705084e108c43942fd8d260bf4391842f0d2e111a349c7b10742132c00180150046033c65c869315f90bf617e87b18f62) (ReplayFast.packedGroup 6 0x366240ec85d1bd5152e2e284230dae06442a583b906923bca402c59d09911aee0778de88bff102c2178b488bf7102c2178b0c8bef384445a41cb965a17142ff845308b217ec2fb84551bea36643e7851d0a36055c0e681cb0d7620744028bd30ca22f5424c849b17ad2f565ea849f1a492f4e22985fb0bee1944690845308aa345424e8bd2965b114c22a8b23965a2c9c24c8b229c1b10bc38a8e669c0b025426887bf1c95380e385843e9b0b0d0c6c2439984b60e62700c455195137ee42c8f1d111537de0c4919c9beb116422b85c50f35313622c8455189937b62e28d988bd316cc2f44d9988b211546cc4de981d221743584de5896a37ec28381ff03fa37840d584971dc13786434802908fe14c2228c199201211442a34ddd9b2637662a08fd4989b313474d479d8f3a14726ebc15f15f5374622c84570b8a3b1c7604d69832235a26e7c6b90a35372632f869a9aab0d4c6aa46b389160b245cb904d0a1a143c359897708f622826d7c14b012a462a6cccc4d0fb2151a2a5c45908aa1b5c2a54d9383ee116422b858f0eca08726b9c48b1c663ea268fc32721951b6620d85ff0bf620c43ae87a31faa087436c8f7e9a1f052c0f94d0580fe04d267dc07f03dd331e25c886896ff122c5bf4cc5847e0a52661c5d31dc1330603781e1878a078265bc4071bc532b61a98c7310e63a4a653c91f064a29ca64dc02f12551d3603781df0e9a04a2621c41d053e0ff46214bdb9a3e2f6c13e8cfa807f0a9c1ee835905ba370c01f8028991f35044168d049907116c63bc7dd1675316e20f825b064a0bd21cbcecf21420e5a626c45708b21e5a612c3fb02a644cc1014c1f88e215fc2da816f103e38d428580b5164212aa5f8c79f18552fb664b838b18b513263498e730125035e06b84c897cf057c34941458b9e2bf411340038baa12d42dc88a1028a0fa41f18227000611120a2c1f9028a16b25d4c3271b792df61fe8c3896f304c4156809282ff00a40bf8185016647aa5bbc41104252d5e36b8b588073161c01c4b4d825643ba5a4cbed16f12cd65f68b4896532fb45be4b2197da2d5a58acbed16512c465f68b348c1b2fb43064b0d97da2dda3a1cbed0e851a4e5f68692817b2fb405e400397da000a018cbed00612c2e5f68b2095cb2fb4572464997da192211ccbed04712c265f68b0c960f2fb45854b0597da2c22581cbed160d2c065f68b0495ff2fb46c94afd97da2c0a57dcbed16012bd65f68afe95db2fb457e4ac197da2bea55ecbed15e925ee5f68ac08c672fb431946d597da1b52400cbed10011b0e5f686c292ef2fb455e48b797da25ea457cbed12ed19ae5f6866a914f2fb445b48a197da22ba44dcbed114d225e5f6889a91272fb444b488d97da224a441cbed11051a265f6868890e72fb4439487197da21c2434cbed10d121865f6886090bb2fb442e485b97da216a408cbed1119144e5f685128c372fb430d402997da00a2401d01d0b4643fa39ac20d041e0f6c38ac591044d184e1e386128dcf0fec61c46238fde30aa30bc40f167d167e6df8d431a5513262648be68b0b08fc6114535815641f47bc4413818216e42ea80f716890c1e06090a281af032c26480d685ff330c13a8c8481ff20b46a085c901fe087213bcc8518f209d4661423b8312313211bc0a117e508d62c28dc8837b3504416915501ff3bd47ea40258d1e42ec11b8335067236243478303020a0bfc18380ff04ee08d40128b1516210096012823b119a0fdc29a8c250916141c2b985d10aaa3b842f886e7037a228471284128a6b185c34d40ff891603fa1c2ce7f008614d207fc10501fe15cc6c486570a0e17448e285551dc21b8c1c2859f160a186c23b85348b3f1a3c694438590d2366211bc68f0cae174411b838501f2167a1c2c5070ae60c4c3118d7d070a3b82311c5730dc610c431183148caf141c2b985d1092a343a329c57316bd188e1578b050de5167e347859e846f1a3c11b831301f2167e28385730ba2122c7148fa51dc217c435182550dce30621c2cd7d07090e8e35186570d490e7e1d1839f07ed14b611a8029055a214c7468dae89eb04fc0258714810b012c0428734851f167c113428999820a241478c8e851333043298cc119360a2427a428f851e326a27ac29317510a266ee8cc70c76326c1448c771f62331427a849f093a329c6568cb71c022d3227ac28918ee3ec46628ddd198e188c60f8e7f1fce32dc5f882b3100a133427a852c8c47329c2508cb70c46194e641827f1935188e3118ddd0a52331c173863b1ae619445f8880310221a143298cc519362bb41448c769b8b1b741ad83ac98ab142462a4dc3866a359a43ec2250446164443e4db98e1625f26dacecf0fba2dca6d1ce8109b936761ff8dba9b231b8c8c44d8f8d92437a6c1c3ff0f421e8c6a087511a5e073c1034b3d8e1a1a8a1f7c6f907dd2cae2b18b2a966316e459847e787f61f9a2b7c56f167935fe203911a94430ee451043ed861a0fb26bdc5c31b8534361a08d0c84ab00dc12a4b758ba62dd2587c011161d35d62158da687e70f9c1f941e787c6079a59ec0011679299e2138f0a86c710141b1439588460e521e8c3d114cd19ae0fd866a962f107c8434aeba0463faa560c43115d51b0e2e88ac08c93103c58b43ed8c921b0a11ccabd04710b561f682d49ad30fec8c248a18b02)) (q (ReplayFast.packedGroup 6 0xc42fb81f508b2115c2e0858e96b71b7c36d861a964f025432f8822916b175407b854e9147141c8e6480192ee200244fc6e3099521562178f63034a3aa422781e907ba0ce402b884516b515d62ba88549133106468f48558b6a37922fec50f0051149e21785d310aa17f2018ce11006222d2105c411017e08520bcc20b02f2149c59a889300c6330a42cc5d310e208aa426c507176a12d487f8b351b8111565d6830b068239fa229c471095500c642c803108a61152004c84d0ad20022426c84d0ace228a448c49709a1213e7a88fec88ab22942b4856310a222b42e0856108b2115422b848b169e222c211884f0a4620c45938796909f176c70047c1912215a442444d1816a031c01444538062114c43384d110a2159c45684551e96122c2ed8ca889a3114c4338fe511321c2c2e08f4b164622b2229c4d1115a159c428821107ba1bac7f288990e163d1404a83e307b617042db8fab0cd6210c8e58453113d13462b0808c88a7114c22b84f909a21f042f140098ac6213a003c009000e116422b81f708361e6c6c987a103360e2c21f4ba39a160842591c45908ae07dc7638b22900b1ac406085b92396057c4024b2d891a2182591c4291bb9223e44a856311211f3e04481eb217a00d401446d982da006c7928693035601cc0f5404180823d840b5815f060917fe22c845703ee1e5c36c452f9062148e38187050d9a19fc6b94091869230ba046c5d31d92141c2db81f9012230642228531041e1b141ed83e308f2148c113808d10e102462e9850702ce05e4293809110e200a42498cc28a4f174c28385b703f208946a38b4510e20fa471d4473a38a12841eac47312ed000e07e800280c320f427c888e8083069c7af8f610e6a0f941ed80ef088a483c3494031806222b442c80610bee17040208867085214bc42885f70b821f3c6c98709031a37ea020c45308aa174c02085fb0296229459185fe80c314bc2fb85c11132214438583d50a4e01844338881077a3554445452f8bee2cb4384852f10b200c44568ba311323f8c733844f008e17cc43385b9067e21ec421889f1af621ba5d1c52f113221640b7814b006217dc45685c11fc6229443381f70bfd2cb629785f710b200c44568b2d02d6057c5d18867034e2af25d1cb2d02de052c2e081f70bfe2292596c5c108b2115c44c8fe31cce219c2ca81f708521e5c4188b0b8e0a19fc7d4452f8bee1c2c2e08859006222b429783d519fa219a297c70b0b82052c0b788a508a6116429785e08a9b233425a86f9203a21842b884711ea901062e9845308aa17f4217846d0112089c58580411946153464f4855966a089a404d0f511411f3e22c845703ee170c3db47bf8e1e0cfc73d430381ee0d0440441cb834e15ec0b681ec8257143c0d881651cbd00c642c8031039604ac18144518b120422181ce1108a61164421889f116a13e42df8303029605bc4528ba30a390c0e70888b50b7e13e422984570606177c3f887bf09a20294437841104190c0e70888b50b7e13e422984571c0904ae018830302de3eec6ca82111e8a0f741ed80b9015a1f3c70888b510ce16fc228888b161a07a40958854961b067c0d4869290ab21bc4408e6915c11f3e375830515ea088a181c03106063844229845908aa21540a5816b02be219c45a88a50ffa147444587cf0fae1b5c2a2487d860a21f242ac867161a02e40568854961b342c106485595ea2e12181c03103ee171c18188a510aa37b423681890332222c17e813103d121560a585fe860717dc18187ef1f962262181c5c703ee116422b879a839700c470885b906063f1478980c104261ac41ee83db039622d2402c21307b60c141118b450346201457a430581de0c123fecf630a960c160748028839716fc0a5845308b2115445288990a3a1c2c3e781cb0fae1b3436b8547111606241d6430380621ff442a85f7108616fc228888b1a4e21bc7f28899065a0ff420d85b90e162e2c220887b0f421604218918f01fe348c181830504c20d6469984ff1bc11ff642a886702de08448e587fc90ab17dc2df885510ce210c6358d39110221bc200913b11162c3444c832d082e1c2c6dd4b0da396215e21788ae90ab17dc42a88a488a3116422a845090ab07dc2df88550d9a313242ac1f70b7e114c22c84570f361f3c28d86b920951ff67a283dd016a1bac57a802907b6160485e82228f3b10d444d82228bff114c22c84570f3900c601888508993152c21985b70446351c0d7859d0d26132440e454b81de3d721eac45908ae07dc3db41cb8b7e116422a8545189a1c941ea8f3a8063152c0c7803110aa064442b84330ff9018622c84570bc201843f783cf0f3500c62fb854b0396063c0c88031161a062459688630bfe221a596c70b0b7e149c5964b0d8312217c44285ff886631d2293c3fb0786018622c8457005a0f543db40318816063c0c48031088a16dc7068862806306240c78031081605e401e8863042610bc38a40318312063c0c880311cca219a018c18900c200c48ec886280c3062400c806300c2149c0c28665110d149e2298455193e149c655454b839617fc58688590e1222946fd8ec90a962202586c5ff0fbf17dc38588988bff072c2fb8859161a1f7c45288670bfe22623efc1cb114a17dc2df845508b2151c42c87df0f5610741668b2d9d922202586c5bf03ee) (q (ReplayFast.packedGroup 6 0x5ac062846c910b0cbc56148819c22031a43fc33910dd21ee1928a7c89eb1be46d64007800e13d2042c00701091c76003871c8017001c0054601800e18023ffc0070ffd1c8600387208e33001c38c487585522bf201ec411007921be34786a290d719e48c14827867e1f7a1e4c5830ded035e20483c88197035c06541238d821b1c4bb40d19f463a9c091404f809e03446fc8826897713c4279910d091e12ec580885d1175218e238857d095521462be9006818f031c56a43a188222d22160c3351a2108b619a82a7082210d40fd82c71e6a08b434483150622040407d88631ab5031e42883a10582031c4944867897a444a063cac3130a031c53e88490532295c432c32d16f9218e2cb8648818f107438585c1064e17544318a57174e1e843d4882d0f3e1c1422d8c2b0cfe2b34568854f020603f400180c71039218e38583271a722b3422d87fb0f563fea428c3a105822b0c4ef892907fe214453e884910bf0cbc61c4851883a1c2c5b58a570b820ffc1938899182e36ec566814b0ac22f0433c8802907b0d2476e43a187422b5236ad0f90da91c8e387883c874324a44c282c10e460ce41d089df109f1c3c73d43a190920a641d0484989f2429c56643a194ae02848ad8a9907423b3a391c2c110922a6453e8929130a10bc3878d810baa295c6a3832108021c8a424d1410581210e09482ed024520f619f82b88e4703642178d8114ae1c8c4ef80a100de1cea160c2c115a90c661de90288583286c1608929107a2b0c38585c3130a0c6452b833510920fe41ff83fb1086277c54c87ef03f235042978fc315612126153841b03862ac42188d9f108f0cbc750431995861c2c20d85c3130a0ff419681c3174e2ac43d087a30f4e1ea46a0882d0ea21dbc3cf91551f4618dc7948f491856062406c86cd0cfe277c56883191d92096454c806f078e3312421c3ff07f6277c54c8d391d922b345e084f90bbd20f63fb8928823b135c574810f023a48723fbc5c114362b0c53e870b17162dbc1ff83fd1a82277c52b87ef1a72116c56642c195aa24a416087f7143520ee4168fd50d9a35048aa8189075e0984691835909a11fde4c286431ada0ce44ef8a571e921d3c3aa8d410ede0a8c7d18ab101b23ad43478313153209641e2806f06563312160c98512520b0419f831b14361fdc53e8a57205e037c6bd806f0ec22b3439e8ff11aed0b064948a1b0fee170453e902f0eba35043ba87ef2202116c6158acd15a234e46bb84b51d92295c04a8a9906420a7c20082c10cbe40723fbc9850fca0cfc50d831b13be29f452b80df00de0284202873a8fbf19e435247c181be109403783251f791dae8c787ee8eb33cb413280651cc900f62d98eab088a00f40a2c433028a02243fb4745910600fa38ad0f51ab23c940b6859301662bd438a83e502922bea2ffc8651b7d00e638680388bef02d457a438f885207dc6a0882d071e1e521c2c24f1d3e0e12297c2a7086235743b58f3503ce098c441445982ce43fa22bc3df105509b6198826c87930cfc78040bb8d26479a018c57f19f500262b0884e800f00c40fa845708b217dc2e087df00123db43f887b70ac220c400388a507922f3c29188ac801302ec003cbd30eb200c4103814b000e14bc43340078012001c01885f708b2115c3ef81f50b821edc2b08fe303da22b40d28dd1111514be5e98759006217dc103814b001217043ef845908ae3db40fa87b70ac21d7462740bb806217dc22c84570fbe07d42e087b70ac23db441883c908061c0c44086cd1b51002642885f70062116422b87df03ea17043db856917a61d647678007017610a4211852f10c6002443f88870372227a297c03117a61d641e482070296001c2978717110114be211888a8177116422b85f700623db43ef87f116e622b401885f703ea1f7c22c84571eda17043db85610a5d0186364901e800f17dc2e087df0062116422b8f6d0fe207d43db85611062018400380bb10921f045b988950a0e3dd444284230a4502ee2fb85c10fbe00c422c84571eda07d43db8bd30eb21e8c1ff841d087e34c40ea8850800f01845e9875908b2115c2fb80311eda1e8c3ef81f50b821edc41d83ff083a10fc69881d5000e211a030c061017620ea003c5f708b2115c0188f6d106218dc3ef81f50b821edc1ff8b23000e1d142ff483b8bee17043ef803108b2115c7b681f50f6e15843ae883110be3ca45918fa322aa3f5433f889501b20624366884e817717dc018845908ae3db43ae80bb031234bc43340bb88b2115c2fb80310fbe17045e987591a62052c0fa87b70ac207b2030c0bb240202ec2fb85c10fbe00c422c84571eda1fc42f181f50f6e15845e98759106220ec41e80611e9221ac83384b50cf221d480e84270a46223a41dc5f70b821f7c018845908ae3db43f885e317a61d643d183ff083a38e4220811d108502ee05d85f70b821f7c018845908ae3db43f885e317a61d643d1886f07fe107421f8e39088204741dd883a90df17dc2e087df0062116422b8f6d03ea1edc2b08831110a108c6e88523112902ee2fb85c10fbe00c422c84571eda2f4c3ac88310baa2e1407b8fab082a1c1433f84f3097a2bd403c8fb7012a02ec71c830110d51c5e36487168fbf17dc3ef87090062116422b8f6d17a61d743ac85f310863d2443784891d8a219c5b7887a97a7) (ReplayFast.packedGroup 6 0x15a44934185808606142e085e10fde1fec6a087ab1776036468f857721ea24443718ba9037606cc584491192221b345d4818922aa23aa5d4c55b1a2a124c6068b76830b061473180430b8224442f086cd0ff61eac5d48d1f923e10745e9c8c7059a243a5d4c5771a3e2ea42088bd323c2085268fcb750ba61044115855b1ea234541f3849308b208540498b02830b3d9402188090aee244436681851c5124462d58b590846244222fc41102da006c22f4d158b263a3a1d9c3530765344633d86730c35341e20e8b6899fb12e442e488b91162f6a5bdcb7b0bc933de00090cc998b1074125c42704952f4e0bb8bd2975302cc5d44bd3836e06c45e94cc3892a1b7c2ad46cb8cee2b042ac850d0d961bb239fc5e50e7e04a2171c00105c530e62838b0116b611f45e14ba9818a21c222ec3c708b913de2ca8092859313dc1644a8f865e3efa3fcc1ad1d2117f61fd8ba88a1f0fec3fc41a18356068222fc21508b302cc22c42ab8ba238aa0bcc883055608e2021c0431e9615dc02181791986143c87a8d390852170c22f85fd1592174461585690fde3d3c1c18fe101b219fc27f45fd89f2116c3f787fb1a821eac6978cb103a2117222fc9810ba2170c27c845b243a1fbc06f895f08be3f845b184970bf9143e69c81850aee174421485c318723f843d087ef16d2116c6158a8e830b10442c9850f16ee11140628184987330e427c89809873170c61c85e29987010c7a58179008634e466187ef181f20b4794867f1faa1b346a0915503123e8c06c8c0e9953062482e4c0f891639220bcc04302f234e4607857b0b8632a454983fb09162d3c22f8aab0f421fe2654c5c308b630e667f87ee9613214c433802882f3010c2bd8d3902f23e8c06c8429157213e422d85d1101a1fbc33f8cf71fc105e66a087ef08b62ae2021c1791952010c69c8a1708b61fbc416841d0b8232b20bccca91422010e66281791eca104467e80c521ea08340218b091b123442584cd3908222c2461c4cfd998a33f46838cfd02f23d9455e8d1192d22a5c2e08c2b0ff61eac52e83271a562a12683c1791a7230e66838c391591341e1fd841d0b82341c685898098730fec20e84f908b630e43fd83270f560b344ad4d0b878615a40164d0787f6107427c845b18721fec19387ab059a257a584c2a7066a0b6a55ec5d30256202455e8b0907ce43dc4294cfd8ba610d46a382270362226a662c5c102f23d9469c8cc30fde20b455284231959330e2e0845b0bc22ad42b48974995b15dc2914ca99a72303c4428a11142e13e4501841d0b820fec1978dbc9947096c1c94c9f84b645ba0d0c1a10051313e0d0815f03d9303e87a8c0e989b214c1fb4c2f9c1606ac5cb4c0f82da006c79280b3005206ac2bd81ec82f310442db857316ee05e42224c0d81661922605c8a1036e2f4e438885310cd2c264338870901304ac4044ae98e16247a442cb23110102262bd8b231ec2069c87e8b751c4e018c2c9802901122dda440cf5f07ca3d840d380fd15f6375c798472b8b861cac5b7487b96de037c8554849806e37c23fbcdb119811ab66078c0b0dfa303231ccd07205d18ce25a86ad0c65142e743901d1006193c66343678eea0fec20c829f06ce46fa22cc0c50051066e0cd8387870e002a221c50b08b10e4603783c503bd090e49482430722110c52b8321114a29f2221c3911252090c6b6887a8723090c442892887170c6c3f2428f886a0a9c2088b23051e1e7444d8af5222a351a147c19d02be0a3a121cbd3071622044948ad504860e444528a5713be3d243a78d410e5210140fa8a7d053e109c5b783d9143644ec558834922822a621c8c2430816121c121888115aa0e2c52b892914fa109c15f8a1b03ee35ec06f8b6f159a1d743b08c6b0b7235dc3c08a991cce46fc0af834909a22c2455842bf885e0a863878f1484872b541c58a57110224a4561870b083a2e9c3d187a90ea21e7c7a4845b13be2b342218ad50e1610745d387a11a821fdc50d8fa301b2170441687050cfe1ea43cf845b159a13c48a980db1a5e012c0c482e70f461d447a489df1e0e19043d3876f0eea0ff445582a104862ac2150c43101fe371441d86391ded090e7e781930da20e3c1c882a10d0a204c3ff8719013e090c15f861f052d1fde4248b7c888717dc3fb438b97a60e2a11ac5b304690e2e1c58409090e110a393c4030411110e1c5833f15aa24a453e88771436170c5b784251a821d8c3f788372202110a26bc4f90e4d110e19f845b0e0a2b3433f870f22150e2e56a8929158630bc15383350532286c385838b08b62b3416089df15d2135a1c5c70b0b861fbc3fd8d41105a367c3d58d2f1e0e10c4221838b156130be56a892915861fdc53e841915aa22046178acd0cf234e44ef83ff0e16170460b84411b76052c3d087a30ac220b43a88705041219fc04a8e4709ba126c0f94c2f95aa24a427c8c2f15aa24a444084f918720fec38a8a98985f277c1ff8c3897af10c400e4bd580b2071a5e9cf0311012efe0b981ec96931e742cd815f1cb92c8e20891e8961310ac0d483d088eb22bc23a807d095522b6059859315f62bd40a448a586721f9244fc7210c011936133860f8c1e180c365864c8bef17548e585b9000620bc2fb8b44912b10340fd8353034a10cc7b1909d161232b2447ce311e91222e1498bbe910f)))) (q (q (ReplayFast.packedGroup 6 0x27ea584ca73127b2c2449e85c11806178a584c5c10bc61fbc6a0842715ce1b345e88ca922a9119e2338465113d24f60db893d1282216690e80d910b205f249ec1b7127a2036213880d1612301633f80d92175300e3fd87ab11d125d64ba8dbf15392f6e2e185e30fde35044be8dbf15492f460db8a1097971b8c82e4bc7868218120dbc577036d2eee2e084270bc62e5e3f78abd905a32b24d0c29f0ead23a61918ffa91c7106418f8ba691930ffc8bd45058a0a180243ec85b19cd21c62e9812b10fa02e4056830510e2089243ec5d3025605dc43e8871060a13da3abc40503ea0d243ab4177881e05dc10641b7891606da445c73d1fd113de6a383e709ee2d12442d0d922a1219e67780811c411b7e3178208836f06dc25446db98ce379c64845a1854e1b6a1f0c5a10dbe0f82021c86700860cfc302475b88461d6a2bacf2d0ae9219e387804290b319fc85d439d84b60e7240cd18d206d00ee01d84808aeb398c88c85748eb7109c47e435f86be31323a2c8df22fa232236dc2610db63e541fb46df8cbe3eb236dc35b04c61d122fcc2610bf11b2e590886903e515d673190bf10b1145e2e88574821b30145e386cb0a2e30dc0868c068d97300c0868c3084e3449c138827f204109c6638827119011ad65ed888b17a20a0467a42398b4e08e2348cfcf192d18c638786058ba215dc24586a30d4a4714345888288d7361c7968ee904ca3ccc860435d8b861d6c5b742e99036181202fcdfd00be42da170c27119090b6e170863105b5092e13081bb0a7108e62d286b507ed06162d48fa881a300a422c809280a30aa4433404380a22ba402140818806273a028c473010206142e08043157213e438480d1049608e46dc8a11139e028c0288abf004a1f0453942398b8207e40bd8db914222afc2148569164a177c0c687ef154a350444b8b9681a3174404081850b82010c55c84f90e122a340688a11139e2cec3a787511a821fc48aa8b6f0bbe06245398561066a1a3c01286cb0d3903460408a8d030a0344348804301022a3406881851422170455c84f90e1208e45b183350d1e15ec2e8869d0d962c8c0d042398af629cc24584a900da329c40c40d1830a02040218a110822170455c84f91b7208e455f85730b6e00946f7821314e6025422c80df01a2125c03684a8847313e44044185830a010c0408ab909f21c2411c9109049636e42e089cf014601444718abe849715ec36f4239808602040c282390ae6141c7ba8a8d053217041258ab9139e29cc5528b3b014607d420183490e9e1d543ca882d0e7a0d7423586cd0e0e0bc4174812486bb273c54685730a0e36e40a9848b16ca3e9462280371c2508e61ae85c1157e2ae44e780a300a20f544be41858102010c3848239030a22141aec4f9157106167ec88e913421b6c8c9835d07ca0612474c57322fd22164428abf151a17046dc880982ae15a43fb85de88f71d2c66041d78836075a11ccabd221210340628177042a23a411c8495101243aa11cc17908f608e2474c68b12ee11ec0bc41d7864e409c5b740818e16010a029c5731145010e2bb80430dbe014a021c0530102010c239857b03ad020602988e901012eae250803b09512e5e5b78a7290d70cd44354b6983fa229a5a7c977092a391236fcaf922121b7c37a4af98d8e1bda36fc6df0471075e57c869103ae2be62458013036f393c0db49a18cae08e2474d10911c7195c0bc8477047122e622d8a168fc30cbc22047b98b82178a395c32715f117d628385731ee913762b9846f0ae61b7c61c447988fe032426e42ff8b822f2a0bfc57902fd014e23982ff08f2010c02985f485ff11cc23c872b0af6122c25484a1169e01f474c848118f2180c4d082fe8e5711e424585770952128401d8e9918f2373417f44738aee11ca2b5c1831172312223cc0430ad615cc23c84730beb15cc2fa872b1e96238a395c5070ba21cac3f78fe114211cae22d8f4b14191ace27c872a8beb17d4348c0250ae61744245817f238a128423b89768beb17d47a588ea8beb15cc28385d10bea13e47a58a168beb10742e085e30fde1fc43fd8fe10ea21eac4a085f51882430c4fe44798ad615cc24581b708f212822fac93916d226ea2b5c0810af615ac239c5d1091611cc881456b808615ac04081d78af6174424584a9094201f40eb83350d2e05fa2b5c08107ab15ec0d386b2810315dc2e880430916471425484a1007606dc04081d707aa440a0ebce99090219dc0eb40818d2e02045cb805f09e1075e1d882df225e2eea0dbc48b0ba21acc43880fd11d106c66a0882d1f4617d479440538a0e15cc71486e316ca122c32b85150a761a440d881b7197e36246578d9b190a014c3dc87e10ad632740ea81d7189245e45d541fd83fa345a5ddce6109dd22e645c892697531044014845902d60852584c5c32435194e40a855e830b302c45b417f891630ba048d18f120d023620e87ef0ff63f3c3d58e02808702342bb8043012205fc48f841d11d6243c1fd8185087e0ed422f8916830b170467f87a082ff02342bb8043030a15dc366817f11d5117e2458b4e830b42e48f0845e82ff3b4406c8b7e81232214046c18502f63f642db8577008610440468def088a05fc24986530b8205ec28386e30ba23d2c47188e111be10741da8090811b06142bb808c830b010c0c28911918e) (ReplayFast.packedGroup 6 0x8ec47288d30086266c642803b0c1636244c6460b8b86106c18c8d19137e1e843d486e31a821e7c6978c2b0312182c4e848e592ea1c2c11d8a6112ea00ec0e68d89008623944f48a0d883a2daa4bacc4714c2010c069823b0076271c48c8a451e9202843a78d41192e25d46c48a0c92eb311c11d803b0b8625d437182890dfa1a3c5f74c97938e3d243a88d89001228325b0c70b192107361ff85c308362d842f0802d039a338a648c23b188e2ae2642c3fd07fe266a640c06f077e077a638c70f08af0ce42168f4308ae30c262ac32b19a5213e3a880088ad70ce4427423b807636242b5823b1281302e03a813a8ad715ac11d8db9181615aa626c9531ef224e2624c32d07fa2e222b5c23b188e2984021856b0b86178c4be87fb0f56231c68c8952988f229401d491186561a522b5c4f9118d08ee488823b0ad63032488ca610ad6244411d8c4709f2170c7f4855f0e71311e0218c398e162932605c4a300752f6e5428809155d244611d8a6115d215ae01d823b09471c2443f423b94c208ec3dc823b14c2010c3fa873d11d613e413dcfe913e108ee53085c3047617842f184f900760094488423b8b8615ac530804300761fbc3fa87fb1a821cf43d58dbf0476128c27c827b17b610741348a4284f71b8c27c915503123a4413d8bbb9fd22932251cd410852247c61984410636463c251423b8fde0ce4387840b105620b46a0823a918b10c46f1456b94c215ac46287b98f7213e447548c58ad6298402180d30fe22eec3a88a1114121c3c605456b94c200ec2e18c390bc230ac2f184f90ad623145b0802511a9231601d8025118915ae8ad870f004a15aa61cc5c30fde20b42148cac986f01b409b4c318d1e30be19d80f91e550b6e19d843103f2104415380bf1ace0b6c27a88830d12429213dce1f04f5309600085a0909710c419d884b1ed6098442e4c0d8e1628425e5c9911ef227c25ddc7fb0f5626445dbc3c705052e5e3a88f7914992d861ff8b971b063dfc3a781d116c12e5e69883ff1b0607547bf4a6192b200ea4c4c3fd1311296e7678f79146d08ee6528d7d047527d67678f7913c9256607c868f217524f63478f6b027204ec01a80d4917b107c12d91fe910b07d486d463188560a7c190842703ee40bc06f876118261e0420082f5152609646ba460f8ea2086a251c8eb0546245a23bc8fb146e254c4048a54875709648ff403b836e00ea084c6cd021100ee01d84a30e1218c423b88bd0756122c2bb84a91d0a22121d5c42b0dc63aa41ee840707560eb4307906e917b1c241a188bc8c631c2429d8ba5067a18121ccc3bf073117ee21391f2894718c453b8631130224f42e884a30c6200ec52d85610ad224944ac89f50bf62b2252dc4270b822e5c2f049f588ee284a4acc4270b822f2c817493d8076128c0218631124a29444eb870f008608de0698236894718c401d8fa10946256449e89f4894700ec7d08631142e00ec38783430c62128c4c085691e962b2230ecaf912ed128e21385c124260e0c2f080d90cfe1fbc25184f10c3a361a49ec70f0686296c49e8a6094b71c3c1a1842b0c3a094c6c2874f14b63b3c4d4493d831a42d4329c67f0d4518c6318865309f2241c318865309f2109c0db847711d6244449e463180760d0c31882b30e1e22f624585770d4a0e8c91246318ca613e4318804311da22f42138477036e23dc46d8569127918c601d83430c621c3c3028a288c6300ec7d08343084e18c44a989f108ee2edc49e46538ca6010c5dd890708b61fd439e8a291fd2257a605c80d17e5179647d85e50fe21d445afcf7911b120360528f868ca72eec4068653007520362bb880d0b86178c3f7882d1a82302c5af8c0d12aa10842914c0d8b8636fc2b48f4b14c52d7e2bb86e312be15a45af8a7a981715dc65846539f4227ea30ec42b10560f74691460b8ba246922ecc6772055168e2948652847720b46a085d10c1645547ea85a3047514661fe8a50839b073428c4485887e1e84416853b091611dc2bb84a11756120430e84850bb2148a068c85301a10bfe38582fe909b107470145718ae2213205dc0110175301e1e18c24980b05ac6eb451f8b7e147a23bc57308ed0de61bc8cf6904f1c3c41343c98e1a0f225e8c42b196d1be637c8c5493ef108c4fb46098e161822040c3fb01012e960218242969b015c5a6460d886218325b6c41b1749050e0f1814293ef06446234311886a0c4242cc40516d91d0e2068742807700ec42c85db0a76122c2bb847717561284240861d090900ee01d8577036e10746028bd10aee11dc20e85c1195a20dc41c879f0f5630ac47489f6980b15dc20e894117a3170c6568b7f106e036490b4bcb8ec620dc291464981da03cc32448f5808623d25adc3ff13ad23261ff802c91530f0c1fd802c8abb0ef446440098b8620c43ae87f11faa3ca48aa8fa30bc21b3433f818901b2002201dc48b0a7625f42bb84a908ee128401d861d090a15a455f44859956340c65d855d0909157e214855e902b2e4c55246538ba2194a2afc48b0ba23504416821f043a03640c490bb102a19fc454855e927b3e0c602838290b321643858a7310b21c2c49e4b0983122f2a49ec1b712fa284449e85610ad22afc23bc5070ba2122c71491c5094211dc5ad89771a5124f62128b25031a06245e58aa490b306dc49e8b0910b2)) (q (ReplayFast.packedGroup 6 0x27ea1f7ca5711c629f21ebcc7315490c3e5cb89ce85b723547bc88f6845b107c64841d3847628420e7c41d0599062e05f841121ea2ddc106854b0b2e05944298aca825f16fc2b38c030bc100de01b830f031600dc09781cf0ace3f2c0e9822d0f62159c7e587fb0f56107456e8353081e07e42b38fcb0ff61eac5ac86cd12ea236c2198b131b4e06bc0da88e911da0b444bd837f1df245842968378845b159c7e587fb0f56107456e85671f961fec3d58bb71195074e01b81cf0ace3f2c3fd87ab083a04bc0e98add0ace2d6436b8a4283a700dc0e785671f961fec3d5841d15ba04bc0e78975240227c20e7c12f031600dc01d8929045a074c207841d0b820b6c3d087a91a8220b43cf87051f9630ac33f84c307ae0c7c5588bc10b3e073c50d43d7947e294c6df81cf13d90b6e1eb8a5683a70b6c20e85c10f4220b4382867f0f461d440e98c2f14490b6e16d83d787fa12ec42642db947e15744cf422d831600dc01d822d05b61ea43cf8fcb0d7a2f0216dc41d15ba295a116c41d0b8233bc0e98a7d08620f1c1f7802d0f42158441686370d9a3d0c157897b0de5074e0e987a30ea2182c4ef41d391c6295a0a8c875162504be0c58037007605442b38b590dae0b6c48b856716b21b5c4ba8341025e074c534822d141504be2b38fcb0ff61eac20e83830cfe25d4474812e85b705442b3897505b63f2c3fd87ab11d223ac48381fb112d0b6e1a981510ace3f2c3fd87ab16b21b344ba834107ae0b6c80188e913f62c4c0d783050f950f5e1a08fcb0ff61eac20e83830cfe074c097c3c7050626bc097899083a7300c7e5415192520f5c0a881d30f4210742e0882d0e0a19fc261cc2f14f9074e26180bf0e022ac45e08a7d172608b450d415186820acc2e088e90f421e9c3d4882d0ede1e7c31b8fcb1856054405f8701178105461738361078e0c8c55889df17821b4412d86670d920d3c0e9815119d218ac14a44c387de12ee1de8ab087df0a0c4ef43d7883a17041eb83c707de1e843d4882d0f3e18dc3828fcb18561b3433f8561097602fc16d870114f112ee1a084bb1b52276225dc1cd143604bc53e43ef8506277c16d8a7c87af0d041e3837d8646321a0c5c03703160c3e22d827b8ff61eac22e41cfa40203dc4178def163d062e01b803b0316159c7e587fb0f5610745e980370076062c2b38fcb0ff61eac6838b590dae25d450192011509062e4948a9904f60c3c20e85c107860fec68390d3005a1e843d187a90cfe15842b48d41105a1dd43c486370c820df456885b703162ac46df8a1b01ee17545a280ad0975062e4558a570786480450d81f7043a062c0e783ef07f60ca411f916307ae0dca1f7c6610cc6130c3cc86a70a090df69048ad0861f2a6420e8c4113bd09ee2e085e30ff61eac6838a98806f09ec187803708b61fd439e84f917750c3e530827b123d00fe4798f7911a100de530827b06fa00ec121891f08b61fbc4168ec1154a00dc01d8243123e10440fc89750ace0d4c801909b007e10cc84e8873162606d40d7885308b22b2c2cb8b76807f07e444b845b0fea1cf427c89f3084e0e0c33f841100de0c944218b7b012a0364179820d16ee014463f8b0300d243aa01bc03b0486247c22d87ef105a3b04552803b192e10440fc8433006e0a9c19a803f09ea19dc44186891d6100de01d891f192e0e8421984f9082217546a3822721ee03f40d7851308b208346d280371972134c34c80ca807f0cd41538433082207e46e181e7016616841fb830f020200fa1d0c43307410df601d8a6104f6090c2e08c970ace17843f7882d1d82247c3f9874b19462a94124c43306a6426c20681fb213a21cc74981af036a06246d3806f03b6052c77c837d0d920fbc124852d1595328e5468c83139d325e4fa824299230efc6514c7383223202605c70f17e51796217872284f7298413d85e48f631fbc4168ec1122d09ee15f803b048625d42e085670bc21ec427c8c0b0fea1cf413d4c0b8f7e302a3d8c03b0486159c2e085e10fde20b476089170e2f102c78d46ad8fa21d442b3850302aa1ec47b684c70a3917965308c731922159c2e085e10fe2179427c88d90ea23de447d45e594c232442b38c730bca1c5c6488c7301a622942b385e5135e1c3c2e085e10fde20b421385370e0a1b3433f89a3014a1ab238bc5c10ace17843f7882d1d821fc43a880a314b6445c7ac87b10296290c38b8a5498e70cfc2048d5f18e5324601d8242944b28947bc89ac98e7170401d82430ace25d42f087f10ea2302c0698a0909f220345f44c0b8076090c20485c10ace17843f7882d1d8225d419f8f0114152fbe2b391a08e671c643994b678dae16aa460c225118204ca3e5c4331a8e088c2c887ca931f3e844c74b619d822a923e5c54b099206bc34987cb026600dc1074a61807617cc2e08a611586159c2f087ef105a3b049008aa494c32b0c4fac975142126360798c0a92eb10a45c348e586861c3c06b825313e9182e7bc8a56847710945c3403b847600ec4c04485912e09361fa874280772d8401d8e6b047629840218c910a3225d4648823b0076182c125841d0b82298402188e5078e10fc2428b6684971b8c21881f9081e18341a991091d22092c168861b036625ec639824d00520dfc156837892eb2aac0e18a1691cb0ff41fd8a2e8c1725d4385897514c2) (q (ReplayFast.packedGroup 6 0x47bc8ea8a3a8bff1c5c55c452d8a5a005401d89d7159a159c2c6c3c70c1114b62c6852d002a17fc55c87091afd182e091869a8bff132400a8ab9002a275c2b38a931d9e054c3a9874b0be63304492458d8a5a00542c685a1a2822ae22c7ca511e9224922c6c4c916e61fc43a8801513ae3b3c549455d855a00a2296c015142e14b426485010e12005455c915b07ae15260c782010ebe29dc55587910dae0e62296c015142e132400a89d70852297c5494501899200544ba8a16899300ec00a8acc89830f0c1fd843a850f0ff420c8cb4806f0a1c15d4015806e1c2c00a444982a622c21ebc4071d510c0e384804685872c0c10a42538686094a115c31d2279077618e8d44802b00dc01d8303002a0b0c11585c1158607745748c3909f2159c1eb41dd80760c0c00a82c3045607742608ac31d922afc55281910dae3e2c3928833208219fc033c0f7170a395427890231fde019c58141dd80760c0c00a82c30456170401b844903ba132412144d383221b5c3b344c98ace2a3457484f90bbe1fbc3c689f7154907762248303002a0b0c11580370076170461c8ac3151a10042b38aa503220ee44fb834908461b5c3c787930f2237cc3ed867f0a9216342fd872d14e60a740ee4449807600dc1818015058608ac56185670b8230e4260844915d1130690082c2872f03d419d87ca81d3152c26480e91126207442e83dd01721a4c57e8ee6845700dc384803b085e15ac2058d851afe3aa412191ef072e08aa1d5cd790ecd08ae2df83ab045613e448b890f120e0d3c23bc23f04b6318a115c5670b7e177c3f7878d0fae11dc1158bdb122d11de54b89f7155d0eae47d84f908ed0e5e205842f0b6e2f2481e8aeb04450b0e00a8303006e00ec1618397158630341d5818f0ace10a455286d70e3627e42808abf0afa3f221d5cac3181a170435e8abf0a06063c0fb85670e1210a41008b2513f21d7436687d10f2e1bbc2608dce872f00ec01b8303002a0b0c5618c0d04021d7c3a58a8d1872159c384823f078a2fbc0ab8abf0afa0e5a161c03b006e08142e084d3075607042f983ab22b60b0c27c88eb122e241c1a7818f0a0b0efc62943aba2b61c2421586bd1b0a159c16184f911d623ec4938907031e10a410091310ec21b3437e8781075635d2269c03b006e08142e087090bd6159c38482c309f223ac48788fb031e10a411f83c511660e5c0ab857d124d0e5e66c8e9f0ded0b0e2b385df0fde1fd46a0873d040227c47f488ea840b17cc1214015860600dc01d820505860052115c6d703223e2a0eec33b037d00562e089cf158630e42b380ab080a08243a887f10bbe13e457481dd0ea61f4c3a7870909a607d400a41dd81ee1754055840504121d4c3a5874f0f1a2a340a9856713ee2a9421981dd04550b0e01b803b1f42090c2b385bf01a610bc38482c3072e456c15c831b0a0a23644d189c509f202940c883bf0e99141628284f9069e23ec48b890701560efc12d8bfc8587450416145058bbe1fc43fa87510e7a3de447d80a31ecd0b0e16188d91346112627c83d78bbe222c3fa42c3885e07d452d874f0ea61d443a587f10bbe13e447d890f080a054c16181dd83120f140ee42c384463f344838427053e1e541a38c1d0751081618180370076081461c89cf15860b0c6064205806e00ec2e082050486159c28285df09f223ac46c88fb058745a410042058b821c241a183d70a5a456c15c825307ca10542ae89f1132227ec05586a30d4a0a7c32f8123080a101c2248381047a052c10287550eee0b0a2aec343040215743b186d712a21a8a296c3430e1214b42c786a5074644fa296c52d0e9e296c4c889bb138a1b5c2ff458f86861c242c7899111ca1d3c3518c71105a1bbc33f89fb0d9a109c383458f885208043b18837158e1a8a282c7ef0fe235043a8820117950f5e1a18a571436277c7bc84290e9e35044169155199e06245588f0108560f741d686cd0ca61c1a1adc23f17bd0c0e01d803706b6141456185670b82163c1818a8d03160f5c574418b882202fc1a0818b02ee083475b81650b220c14460430386062ba42b384f90bbe1fbc3c689f7154a0e844048abe8b1f159c4e7858f151a168448f83d789f2177c3f9874b04920f5a2d0c58f151a1c241a086a30cfe048c0a88aa5208220c4356919b157d054620681fb08660d4c77c916106fe427484d837910e605422c7c5671d9e2b5c0a9874f0ea613e43c6874b15d227dc2ea80f706822a94219822b031206d40d781db10b630da282c7090ce21efc06b842f04861c8c1cbc50509f22364487891708461b5c0c883968a0b159c2df85df0a0a1fcc4e2860b11b114162b385bf0bbe2b5c3f9890f0c162a121adc03b0b8200dc3848505082216842b38edb181a07dc0c7842904022c943ae87630eca13e43e8883715d202fc1a086a50d46482433b867f12ee2afc82087070a062a94366858f06b6130418b851b02961ae435b82148c171d2c63945a19db62b0a282c03b006e1c2428285a1139e303410084290eba297c35684d31519168601b87091dfd1576100875d0ea227143568ecf155e130c542452d9a821e341008a0b13ee280a289c763106e4102282c5c10bae031c56189df14360cf406b8429156236fc3ae87630ea220dc3518ecf0cfe2a6438386cd02461bba269cabf09871b248cd44bb91c6) (ReplayFast.packedGroup 6 0x2c4233ec18b025e18ee23982428c3316e42e984b51142208c44884ee8c03030c33c8da31a190a1620d8284899f350c26a44a5a11a348a1b9c0c102710d4620591ee858b094434e400d8686003214bc09503b90a1e6d586f91a210a060cf91a684cf0d2412d9009033242ca12fcefb06a204d20cdc58103dd04c604a8fdc801b2a6c0068ac4809303641e8400d868229641a08e1f00920cec006831b026229fc1e0823f053e066c3d187750c02077415e8987012a197c2098e8713c2276c33341318682387c024833b001a0c6c9008a7f053e106411f83c1156604c41a486290f0e0dcc0fa814b0d622782098ca7f1a6a2acc1a483948093012456240cf84be0bdc31d829680930f041a0800d14b208fc239800d0682296418d833b14fe012449e8a1d083a387c56a893113e6033a024c29f1c3e0c6c32f8048819f0a144c34049857a1dd43d18286801b0d040248a5915360034900831b06860cec2008ac50782066c3d18a7f15662c742fd404986862a6c8ed8acf15360d0452c8401001a0cec18d80491bce094470d8e691d5a04c4140404995360d0452c823f0e120cec024865f019e042c5d68529104a1a6c18688dc80930d0c1a08a59153608fc006833b0636012466e413194fe0a7c9008a7f084e2acc69a862915ee133c5a34049858a4804200823f04ce01245388aa3084e0a7c12d8b370c510126200823f083a34d459b8a7f13de2aca006c3430092003409883411cd2129454d91f519be2fd434c8683159d00361a1800d00932b141e08a9a801b0d0419d84a5153647d40248de7049e3acc756800d0d6a131425586e90aee1862006c00d002244dc3568e2d0cf9012619d8bad0a52042c66f8cdb175e31b44128cd70d322374024812d17ea1a0c5a544a586860d0454d8a59047e476c49883410676224c1288ead0949224e1a0833b14021ab45d68529112528064f98de7098927ce5d685292085224e1a1834106362b14254857713e5129638483410d362eb46f38e1b112612924f9c41d1c3e10ec3d08d41143a080456a49ef853e18a24f6c011001a071a140c28113da09fc1498bbc93db33e413e8bd8850334745e6828119e1186630c83ae904b2094636407b93de08fc500407580f601d4014482599b6209466b484589a63ae48204733855200a21d4c84507511916322861a862717242af40e581f21a24189404d809a1ccc072406b803601ac039885a80d702bc00d81a108d601ac42d496180fe04f2112c34100e105267b0801b060903be57a85930b22089c11283e501de0c14582814892a301e457a414f880a0a7c47187a1071e10143d087a31a821d447d191551c72081c02580a70136053a269c5c509a519862188660928f457c0f4493d9bce47ea330c0f90cc124ce1ac81631dcd24c673480ce91d333ac7998d128507459414143ab8b8a27dc36b819107551eee219854b04461eec09c48e58312230607b82229163343c10148338bf620c23ddc1af01791e0e1a9874106fe052c35c87ba8eff06643bf90088e5f0edc6b744db8a92238a23fc47f09b510f68b18b270575066e20e843c82b71e84471413f827e056c042414f829e066a396c7831c111c8614f88e31f32458a038c24100f201c221fcd49087d18a61a486290e5a1bf43c88edc8d5310cc80c46a7863e0ffc0fa83678ea20d9c101468398da133466e4601a402481c4198ab302662b521a8c0f3005109067d58b8507ce06740d18af510b63bea099c41d1a9902a658681f0813b06b48444071970a03dc0ce81a310b604ca005c3ff0d4d001e19183ff0b92107422087070f421e8c3d38e391a623504416876f013a02a48aa821f1e523f5409f804b000e1a0c34082f105e61c84005872f0e3e0e3c354860106a209041e080710529224e2758134911716047a2816f161a07b243ac5810cd1214e1e08c8690670eec559481d80e600a2273c07f0b12139a3edc58100fe3542035c0f300d508863ae82208f971b340c491308f7f01fc862416182c205c401442a985523bea2bcc57922a108ce11882330f291e661a8800a8f2725cc36b89848ecb0f04498474d865e4342391c3bb07822582289c513201114be206852e8cef19dc352471b92ee1a8a383c41d0e9e1d4464790a88dff3de48c7874e8da30d246254165881e3fbc0b2869304251ade90089468d5b38444c346a7a2fa0f0429546718dae2ee2331c0ab18463de2330c33b1279194e29480d917010d8e055836309d118c618f83b50692310a315d0151e0d17fe90089328b4303dc09c4549871e1e82296c9410a032614264d0d512e50e661de832323020e62224c3b908923b3a0bbc17706090e5e2b3842316cd062e0c5870b0e1214b400a803b15722b342b383972282456c2f98a170a9229dc492818f0852035c35e8a51159218c43669130872f00ec00a8acd0ace2a4c1cb842f0e2e36145558925032227dc22ec6ff19010e5e00a8a9300762b342b38a170bd6063c100892507231d7c3a58390831716842968015007613242808acd0ace2dcc5ac87fb0dae1eac555818b08ba24920c5c18b072e29444718a76899300542648b730ff61eac6838a928b4314b42ff8015007618ac4ba85a1142d18ae12185f3156d17fe00a803b159a2dcc3f7882d1d8217fc5438717150517fe5b987ef105a3b044ba85ff153a281c20587bf0e1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25f47a4874f105a042438148258b823d6c41247878d920542307c82d0f0d15c62b88d6484930134239860f0486109c4388fc1070614dc3f986d70e9619fc43e8c69067e247c552824912f921f68a08a4c90e3159c412c97d0fbf17944a9460f8fbe090c2df8bc11f823d6c3f889270c1e231a3efc1fb0baa11f412186c90fbe25f4463870f0642372413d47df8b7e159c7ad8537123e1b3438786ee86ef233423e8184839719fc45a404d809a072c52e40bb81ee17547d58b8507b606740d18693017613dc57d41cb8e160ddc02681cb0fbe10e407b9207240a2e140ce81a30fb621f43498e21136e20944d847df83960ddc1ff84190fb6025471c87510f46192a3edcfab07ce2e147db8efb12a10dde026864706ee01340e5841313750dde02683770c8f062c4b443778e1601340e58377083203dc2ea854f0cfe05041ff8181070625942b189668283175407b854f03f611f2026c04d0396191c0a0868b14fa1f6c17c85bb16ae29a2345c18b12bd05060a0803a8c8f072c03381cb06ee1a2a0b4c6470ace15a453c41479f3e05a40a38db68d171c2c0fd80f70baa450c33f847d0d1506d607b91430d0e048c2ea8e15086623040d781b5017a1f7c37986ef093a004a3efc88d20ea21ca345c41d17820e0a323c95b0ac6257223ec68b096a1be44bb886108fa452a1bbc1cb01ee2ed217cc43306a6406217bc981172a254a143c3fd063e3512026c70b009907561a087de809b01340e581d5048310347d5824107ca0dda0eac04d03960754143861703160522143c4191272062c2e081fb01ee17542a78e150cfe191c6308287106e2fc44ee41d5809a072c1ff81d50076062c4c29201104a25ca0eac0c301ee339a033c0f7170a06740d18066829324e44388ec9130626149008b8512e61e4c0c48892809b1c2c02641418af60522026c1cb009a0504077cd591e4a02e405680ee8283072c0a0804c829305240b88149034e01e40f54141a40e48140a08cef14ae209452141418832238c3d087a9105a1e7c07b85d5170a068c6308fcb0cfe158427984bd02c22bd403c81f280cf02f4682404d83960134438840f1d922cfc0a0867f10e248040334141831610640a0894f129a158c1c1404d8396013417b80f70baa07542a742f7831624e20eac9a30cfe050620c814111c501360858cef01ee01340ea818b12a507560858cef01ee013420c895301ee450c33f8cef030317041c190d318c207540c041418f4220b4630404d8832085c18f829f172a238c60b87a10f461dec3a88e390056026c0a0804d0cfe450c117c18b1301013617b82f9045e01320a0c1f502821e52498cd9d1b760ff446548dd8ac62eca256c9d1095a267245dc6d711273b0475c8f8a904b0c8c1dd8132895b13e4432438d8e16283213dc29f10b1072e13d81cb14ba1c2c483838d0e2a2e944d7832f083a0ffc2df90cb1b76305c53b85610ac6052c33c880314f50e36385890714520cb420e8ba70f461ea43a8879f1e92116c4d78c6b14ed072e13d81cb174a0e34256890e901f1b748ca44ad8e160c9c20c84ad1376209489d87ef21e22a12256c5bf2196367454985630cf212d480e8a96871b0e3413d81cb0e2a10e45748ba5083223641ff84ad0c6e20e43d5864b86461102256c6cd0dae203c48b438d8e1609ec0e58715174a010c206838d02ea16043648eef23ba281445d904b06ae1b9483b864b09d90e3619385bf08320e342b185371b3a1b3436b880f13890e364ee83ff0e561e8441686371d821b344078aae839712b448784ad08722ba413d838d02da072c2078fef048608442c88d4f18661064449831f11ee1ec45e748938b7e11046dd87a10ac620b433ecec112290e3619188fb04f60a7c20c8c3308821e8c3a887a10ef620b446c81f5172a170438286370e3e163c33f86cd2286203c06c838d122d12b6256870b0cfa10e4710872b0f521e7c13d882588b617dc549467d8872388439587a30ea226ec7a48a36895b12b413d458d8296405a256c4ad0486163433e840f042235642c88d4f0d32290c36b921f05fd1a6638585c1064e10641fe88e310ca36ec3d084f90ac620b47608aa68cfb1c2c2e08327083233bc3958dbd0f4213e44168ec10c6e1b344078aaa8b1b1c2c6358cef0e561e844168ec10c6e1b344078a43101e1cac3d1875118d63d244e244ad8e16170420c81cb19de1cac55e87a0875b03645da427b84f61c2c2eb88c712d2257c20c83270b82163421983531aaa031c33e89831782140c6ce85ab1b7624e436683cf07fa369c1d687b712a606bc03284ad20062284068467d9d921b2449c815116d6254a2c6c8c712e616344c0803b09f21e4c17f458d918e18ec76088390f562a3a13dc69904f610e4574841d031610cc2eb890f1aaa031c2b3858d0d7a249c5b985030fde175425a88248b1b163446c427b8d321c2c13d867d14b909ee2eb8d55018e09ec5b9489185ea03648a148258b7e20b43eb87050c6e19fc36684ed19423a4a34cc6990872245c574818b077a07ec2e0839704862e942e98c331632434c3d4867f0f3e12d4615818517d6249a3c3c5c10dd31a7438246b584861a7633f91028d331c2c34c8a5d14d209ec0c585c1072e30ac121806114f51a66385867c8d0715f436485b508e2407437684a10cde19d457f4619914218642a78e150cea) (ReplayFast.packedGroup 6 0x1c3c15c8a2905aa363c53d42d58be6241c7a4874f1a823e8c06c91550ea21fc438785c30a2a0b5453b84f90bbe15842dd8af9221205fe2e8897702fd0b560c4870f05aa29f40cc8a6909962d4c446860a85ab15ec884861d1c0d0ae64d782b1880e05b4150846d07ca3a8a129c6b908ce146a0cbc353081e05b47928b0d128d05ee0bd819714e61c2c0b48fc7135e01344fd841b10f2103408582b10d92281412942b19f8e26bc43c810b14f60ac48c68a7d179e04fe20d85c30fde1fc46a087511a5e087c09f8d30832f05a44058a730e1601340b4819713f605ec539841b135e28a42e182b1231a16ec1948d9c8563106c43c810b04a729a401587a107760dea09fc13f1c71065e539870b02f605a40c985bb14fa01344fd8a73083605b420790d519c629a40c48353128d064e2bd86d882f705a4026817b081a010c0c981750b021b248ee8ef906aa07b45ea8d50832701340c982b113f5064e0bd8ba50b7e010c2068169009a05b4822887913f629cc4838a7b0b7629dc0fb841b0a0613e42ef8b250fde1fc40cc8195032e350441687d114d2087c77c870b01b61ae47ea83830a361e6c32086cf0caa119a0bdc169009a064c2c086c913f605ec37b870904a505ee35e817b048629cc534870b21a90ac613d825394e6241c08e89ae832701344fd890714e628a41fe832d0e16106c2e18dbb171216ec2398a768057170c6a08fcf1a5e087c0108667032600aa123c55f0f4105a652e895f02d2013415889fb03161c24203847314fa063c100875d0ebe1d443a5872505aa0d0c12982b914d20f941f3851309a63b5433f8a7b0d421b2412342d583161c2448382d5135e113c7a4833f14510b562b384071ac20b54534835301ae41840a5806f03b50b562b38c80856301340b4895f13f6170c21482b1170e1fbc53e8c2b1e9629ea158cd41199e29a4215801c82d305a413dc70b14e500ae015808482d3257c026827b03163b24158847302d10ac60c58d3913f6170c0c58ec90bc20ac43fd87ab08362b7451442b194da10a44ba856914de0906120838284f727ec53981cd135d09067718f8283cb036470340c78fba3d22026c0c7009a450452e404d818e013453940c7818e3e84120416781d21aec0b382231a7e04d2063c1e5018e013476d8a8c83cb031c48781e504f60ac402680c7151a10bc38487e5223628dc4dd831b07ba0fe414f8f49014240643aa87590baa1ddc6a382bb01b208f439d806d17590ac615f824084f7090421780c705421c3c13d80d313762fcc05180a1145d09ee2ea81e5048210bc6a38227033a215c07e858916423dc2120c0c7009a2a32109c9bb1eb628da001c5d508161f0c001914c83cb01340638a8d10ee031c32391fd04e2078e2ea852907da39120eac7f1179d05c612d88e881df196c5e840c7818e05c406ac0ef01ee17547d58b850482019c1f283db0fb645ac06a8ea3097a078c0f284f300262be4091904e82e345040b841b58a46090a0b8c0c7009a06d42e081d502e2010c44a82b104862a945748abf0dae158c1098ab9014613e42ef87ef0fe21fd441687d70ea21cf48208f8b222e425c42142138e12084a0b8cae902e2090c384862f18720a7c7a480a106421d543a887770fe20aec11e90dd157e158c2ef84f91572084e43e90de82e31c2400d81a7221215ec661862f18722be430d829f1e92028419089770eaa09ec3bb865f0576197411e83e707d605c445b41d5809a031c0da81d50086090c158889504250ac62068175215a1b248ee9095210a0f941ab880084272a9455f86d70ac614da0eac04d123e2934213829f1e920c8442c874f0cbe20b41a2909918c106d68a089cf0e2a05b47928f8f0cda00d48624149a2ce1f62095c7ef105a2d82063c04d018e04ac7d081b51b7205240dac18b0c2e273a095c0c7009a06d43848d7f009a031c0da8db9009a031c0da89cf03161c240958ec91a7212d42ea82431ac216e420781fb157e075416a867f0d0e048c4228aa508663be4587837f11420de470a82b10dee12646e5412b9ac204aa0dac1b512fa06d40c589cf1ac204ac1218567084e062c1c1867f03ab358400191428257442409585d30c3106d620381d5127204240da842f088e101c2ea914d044e43dc07e8b0308da36cc3a08d5683ab0754239818a83ab090c2b3842703161c3c2d586cd10fa1bba0dac42f0da9042662385b91cce149c10940c7809a031c08487091afe36e43848d7f031607540a0862f157e44a43a7882d08e603dc2ea854f0cfe06d45619041154909260308ac28213031c0268109031609222f2cec112d509267d0897c8213031c0268427228205042eb88b50cfe0e0c2398610818f013408480c7031600ec12185bf118e062c01d8709084e36e44c0842f080e179427c80a30572254c180831b080a0a7c44287510cc60d1c3f8823d0bbe0dfc3648bc082a30c8413d40c7818e450448f40c78e120544202829f1e920284190827b0e9e1d5432f87d70eee0aec11e914112fa175c0638683157e134c552887d0d363ffc37786dd12ed05460a887df1b7105462eb8151018f11cc06341518e1209242f28683157e21f483c81510cfe2114552487d8d82048c438ce47165a1a6a412c783122d1a0e25a85d503f61a0a124d141187104260268249031600ec12188c7084e1704412856110e2)) (q (ReplayFast.packedGroup 6 0x22341d8407586c204bc8ad80611b7201841b0812f075a456c2e085e10fde25045eb894112a625f44b983fd011a3f2a030c361025e01d438481470ac2159c2b482490d92018442886ed048622346184249a2b605563858abe828f01d40a3870b06c204bc1d6915b1d92138c0a58709181a055455f8ac3043710a42a9415584961c2c2e1915b154a10840c683bf1165051e03a8709098601d43858361025e01d40a3824922b609840c785c30e12146c61c8abf02aa086c3a787530fae1f4c2bc876684c30d84097915b158509268ad8c390e161c248ad851b157e086c3a78d41199e2a941f986e30ddd051e1d68361025e456c606807586c204bc13085670ad2092403a8ec9055a170c20d8a5515a20ff41258319155d01d612482610ad2159c2b08361025e33bc15685c3039a106c18c84b90d92051c0308075048512e64e084b913b10ab62b48567075a0ab203ac093067601d2156ca1900c2286a124c2ad04c2159c2b4824889730fcc72b424984922afa130c361025e12e4290860d09c6106c2e185e116b23d3c67187fb0d9a03640c487ab1a662c0c1308add0c15183620d81cd19de070c4e2843106a6348c1e388288a4312e421482ad06c204bc5c985ab19c61b340c48e9115490ece2f087f10ea23d6c180891f012a0cec09c4261886209841d944b98b820eb41568a1113e210741fe83291b750ab61b0915b025d04ee347910281e3062c4a040eb883a36ea05ec7510fe230ac50c40b1831600ec290803081270ab407584b90162024a03ac075027604f407880bc8c17290c5c98952861709bc752830a8c0f03e45da46058ae2090a2aec55d17690c265da8309220515762e884b516d1031e06385de8a371c2c4e743f38c1a1b1c360897b07e621843448e948a1316d45e187690a1213620c0c41d030114262848860852345d43f8428d851a0a4464c42d185a225ea282c55d1b41112e3f887510fde20b47a48ec114850eb61b08d89025f001c0bd804d025e101c1d6844b0e123aa42f9894112e6066429d85050ec21d7c3c0879122020c6c12d8793118e037c58b444b875a04bc003817b009a17cc38784070a76113c754844b067e146c1f286c9209e1bbc301c6070c061b9228dc51b179e1fbc6a0882d0a0a3b0449d451b8a3624fa282d00916de230a1d6c12f080e0eb43848ea9009a05ec003853b038214141a7818f18ae316413f8c5c8a0b14ec0e08a0b0322282c1a7850488ff16d425a80f301da02f423f8028875b001c0bd823b075916ee86a8aae875b04bc2038f1b009a001c17bc397141504be1d6870b075a04bc003817b0b76181436490d512e61af449c83ff0e0e34c40a58ffd1df2103417b4605883214ec5e090d50c7e14dc7a78ce312e619fc36680d9031245141d745bb825e16360268940875b25f4097c00702f60134097870b0759154e7dc875d0fa216ea1d6c18b14220eb42a986790d9221422a9c18b1d9210947dc875d0ea229344e784050b1a081a1d6ca11084a04bc1d68abf1f721d743e889f9139e1b3438481550aa50eb60c58d391422062c1d6812e8b7727e42bcc6cd0aa50eb62078709084a3ee43b087810eba1f4455f8a4d13f21b341d6891f0e62052c2a9cf410a931ae437743ad884a037c37e83ac825f04bc0e945278a762f02290d0d512d9146e86a896e840b06c43f74007800e05fc10245199e26090a279c74f16bd05fe00385f302fd137e09d813900e602f20bfc3f5000e0134884857b0e1e2be40bf44db80fe07c225ec4b50ba23914599849509332184411446d95da1a6a1fac47300750eb61908e08861f01e440e4175966a07c2009c8611a59001e0bd804d075a004c1218ac302ea286c18783f50e1607240fb810b1156001c4ef43f5861e3f1c52b830f07fa0c7c1f7870b1c310fbe2b084de861f00544c24175875a004c566406b972a277a018c18b12fd004e1d6817b009a01ac385806b006205d4009830f0d6607dc20c803b039233bc8c68009059e0fbc00389a287df0a7c4718b950a922712187c6b30076064c1f788fb0b86091c471417582ea004e009804282eb00ec0ba8991172a27c20bac1930086278c908814f8f521e7c3dc406b806200ec2bd91090b8201ac3848c0d15f2053c0c98013139e109461c8f790e9e25dc6a08faf0d85053e0218ae91af630e2035c03114221acc035891f029e004e01d8341231a006c009414f861e0022035c6b30076064c48f403195721c2c55c803b0036285c23683f5231a00c40a7834100271814009807900e601ac399414f96b607dc20c803b039205d400482cf14a2053c5644175933626fc14f84da80631b240ba807f0062412c2a9852087eb11b47a583f488db170c20c803b03260fbc28c8b8b241a091c2204467884a170c2f08931191e1fba1fac5c3007607240218c851716234c49088f5107e053a1f7cfc717490eb60bd83ad08e62b0c3858ac304860fd43d789df039a0ffc4c28eef0e0e06c410487a1012a461c1f743f58b860fd44ef81cd07fe2614223856100fe410c009848d21be206c09183ea888f109406643f598d634e45e08b7107dd0fb614f831d1e3d0fae430869a86ef17441bb83f50a2d0eb6026847314350dfe6dd8d9d13110de606c81890af10d5e3d08d41075a087a16ac9f1014223aa15cc199164905ee52e816982d201340bd8edb13f6) (q (ReplayFast.packedGroup 6 0x19607080a706c20184032801b000e05a40f982d107de08c2168d0dd0d7a1c0411e809503260e3a118c5630a76249c8418d410f42238c29241f381c2029c1b0806100ca006c0b480070b7e14ec1d385e10ff61eac471891f032e0eca070c0e106c2006c003856307e60182070c36100c201940b6840f003605a421283a719c6062447d8f25128e02b405c81f306aa2072053c36100c20ac4032c2d106c2006c0b4800706fe08c41c483ad00ca158c053836100c2202c4ee40a786c2006c003856102d2109403085bf014e0c7c4718c170f42052c6a0821d031233ea053c3610036001c030853b10161492032c5bf0bc21fec3d588e3139e16fc2f087f10ea20a7c31786df014e109467181951f0603840328536875b0dfc1688361003605a40308007075a202c2b18425124e420c00e83211a82473c4e443ad874e119c48f423186c2006c0b4800705a20dfc030880b046210942df8ce30bc206643fd87ab11c62a921bfc2d106c2018400d800702d2101c1bf835323ba0eb42b185f313ba101c1b0806106a6477400e8926875b10ac1a98361000e16fc1d685e086ff0d8400d800706fe158c030880b0b750dfe1b0801b02d2109400383a719c606642f9891685a30d8400d8061000e0dfc16843f390162952168c2d107e60d8400d8169084a293467780cc87e70d4c1b080610036001c20391dd07e62f3c52a43f388560d4c1d6cd230fdd0b461b0801b02d2001c03082d106ff202c27142d1884a0b420c9c8e31f320a1a032c6cf07590076447908280370d84030880b1b120d84030801d081e05b400d813f06fe064c19d85c107e617842b0806503d90fce3f7882d07e3282c7608a1a86ff362400d836100c200741f883f306fe090c206844b979e2862206c13f0ff61eac3f7882d081a3b0447043f39b12006c4f843f19b12006c1b08061003a0ac450841f383e607a42b08c8887670e3c561401b86c2018400e801b1e1a356200dc01d06c20184158813f06fe090c00d838f04620ff42e185e11c320cb43d8438fa1aa2a921bfc36100c200740b6840f0af6013e34785d108e6122c0278d1a803700741b080610036090c09f90d51485006e1b08061003615ec2458bab114e2dfa168cce30332290a118c5630b7504fe0b6840f03f20d4c21882d11df1024e23087ee8057047420d802b04620e3a00ecd89012627c4049801d134623ec52a8d3d027e29320a3d18f148504fe43688fb05ce04fc07c8fcb179e15845bf8a568127051c049801d1b1223ac69e8a110652170420e837e828f024c00e814711b234f44e783fd07650eb62e185e10fe21fbc0fb8ce31f060b3c3ca804b0f31051e0498405028e0eb41d9c3291c310eb669e85c30bc21fbc6a08fa301b20eca0a3c0930b86178400e82e7124e21048ad813f123d024e049801d1b120d8403088eb1432158c2408a1a8127024c2b0801d11b227742b183ad13bd024e2b0801d07e2249c19d80930b761bfc0a38ac887e300742b085630896024e19d836100c2024c61881470dfe2b320a3c3f3028d024e03f9043098a0cec00d83f10926024c74c8d7d04dd120603f848b2085112e8ad836100c20b9c48f88411252106c1f8891700561d3c27984730b1d024e0498f7100510eb607c8b7e85cb174424584ee803b00741d685c305ca17843f78d4106c20184085844b085216ac8aa86cd03123a444cb8199048615ec5f6444b875a170c17285e10fde042c240824317ae170c22585e089030eb400e85c305ca17843f7836100c215ec1f88691148500761d685c305ca17843fd87ab1a323d6c3f78d410216120412189cf201210b400e89c489030b941d6836100c215ec1f885c31eb627142108ce303122fb42d542e58ac20eb4085836100c2120425c899d0ac6267c00d848b05ca12a2271c56314a912e608e915b149912061d6848122b6042c25c82430ac6277225cc9cf1a321e842e1855e89030eb48ad8f490e9e1d443f8811d021612040048242890335048048bcf17ae2a7a1d6c3ad22b636244c88f490ea21e8c508840d865a10745d343f18dc61fe21d6cd8913e10c668aa80851f450bde468841b15b90b9603e8b2107e2229c5da80d285b7203466689e8838f06645b6406593da41841f2835513da071c83090bd00ca1ed2145cf2518d60a2c8ae81c683472e0c0d1819d05ca167401180f5086a01e457a8b790a090ab6301848084c33b0454e424b85b62482124cbcf0a06390a01fc03f12310186097806100ea09241368db8849301841b0812f03820ccc24281c100c20d8409783ad054e103476a803b00ea14b20e0c1c100ea092a0e0c06106c204bc0e083350909070603a80610086092203ac18b00c201d4384836110d604ba03ac18b00c210341b0812f054e0eb413683351daa12145d280430ace070403a818f102a0f1c62c407580c20d8409782a70316103476a8ba5066a12141d682f680c301d4030818b04970d84097915b1b7101d6030807504961af41d6818b12820d4c1b0812f0862348c3a78c4d1301092e030818b007609261d6852c80eb018401d8bc106c204bc030803b075a17040c585e10fde20b44a0842919c63f540c486cd1d221402030c361025e01848ad8db900ea018412486c91d9211cc2b08361025e456c1d6894112fa24e4280811d118e0cec0a3424980ea11cc5e041478de6) (ReplayFast.packedGroup 6 0x100c47d885f0201105663b85e287df268c0f5c0210b7e0fbc0fa8f59082a10bc3f2870f0672446c02683dd203207aa0f9c91303e6240220ac5bf07de3d640fa83170042006c20a85e30fe21fec3a887ab007e088e6458223060110567ac890b121202ac7ab8e3887df0fbc2068865139d103601088d887e70cbc37343ef885e1f943878339223601341ee90190eb2271464f89ae862f008418b8048873b197c09a431783f6175425a86f908fa13b45968134856f429c02641a38e1e446c1ee842f0fca0ce44769019034623c20b1c163123d088e200841d16fa0adc42641eb922e07cc48341a38eb2327a0b1c287122d04d62bf850a8203006c5228c83145903ee11382230b36040407d886921fd04ce3ce816303d901e620c81ea804301242c080f70042290c01080790092160407b81330be62a92099c0490b0203dc6c4804d14d2238c3d186a7012a1f6a07bc02301ed01e602485811746362407b89c480430c5c0108133026a029c1da807914ad04d60248ba3240e267a010c067062e17040538423009216041ce81f50042362409a85fb10621c0c366917702d104d69038a7c804307d421183b500f218c40108f89012a29d407a81a302690e7618b80491746481c4ef431780922e8c1ce82e7009a3b0441c87ab062e143c7d08a4c862f3b04418804917460e74173804d0692107c20091bf062e07d41d6c5f3139d0e766c48a291b1226bc76088390f56029c28784011b1220c43a880490b02019c7d08a6b015601fc45842d18b0201fc22941eb863e3672099ca571fc62932095c3fb0265012602482bf073a07ac024812b06fe090a095c12b05a2362453d804d003644ec1d68a47147a387c1938132875b1a6455f439d825607ac493412b83d601241688d890256090c024837f9ec2069c2bd8881002300440b587cf0e6904ae89d804d073a0dfc09584f9057e2ae2095c04d06fe158c2e085dd057e04aa1ced13b0eb6241c47d891711763b040c48835105e1e0406c83ec86ff158c2e0801b083a387c1438dbb065a290a118cd4f034a08c42c8816b0fd6083a168c5f7009108c66a781a5169107ae05d804882d317cc561406b864e3672024c16903d601247f18d89009a100c03585c105a2291c5368f491eb6109c118874e85a3170420e838d14461cac19387a1046236ea035c1eb1b12013420180491fc607d40b4806b120623dc48d842711c60a7c31887a30e3e24541a384331f2101260f5816900d601246c4804d05a20dfc121842f2276320c52a85c11e923d6c3a78561105a3b0423a8aa686ff01342018a6d148e1704213829f1e9222143a78347069220b454f8703034a10cc75742d19b1201340f581f502d201ac4818929075a23da024c1eb02d201ac1ff82430b7e0b440268049083a0e341438a23147a1cac19381a508661e8460b8dbb044620b40a5856101fa18dc0f786cd05022c82024c2d1009a07ac1ff81f502d201ac481841d11ee238c18f829f06fe1e843ca81a508663d8c3bd804885a307ac0b4801b05a20e34518828720ce28f2168c16900d6006c486828720ce24520f5c16900d6267446a81eb1fc62724256841d04d2183c3d041eb82d2170400d89b513b207ac4e4842f1b1226ac2ea913b044e27040c483490dae0e720f5c16913b201ac46a899d003626d4256841d065a0a1c13489c10f420694416877b0c6e3184366867f075e096483389ab053e22420b4c06b02d21704053917d0e9e1d4441687f1179e17842b08d8904863f8c0d3848b0a46156c3718cc482d344ec0b481eb1fc6273a0f5c06b0b820b442f087ef105a090c76089c482d317546a785c11b12013420e83fb087201ac1f7899908821e8441681eb048605a42b0852287df10740f58243119e170428781690f4208c62b0882d0a4507ae2df856302d30fec21c8dbb005a26641da88ce81ef10cc118406ba40203dc6c4806b1f42481c0b440798b823d7c20a83e5034e3d8433388c902961584798807903d505a60fa804d00ce05a45568a5314f218c455d416983ea05a41438a3d14c62e5455342879d8234ec28740f79b1201340359201138203dc90389d881ef3b0441c87ab0a1e0fba035cd89009a01ac8be874f0ea220b43d187f100ce0a1c5e7804d07e603dc6a781a50b7a17842b084da87e7069c7b085c11e0e3f2c366856116ea07c403cc079060903de2878a6511c628fa035cfa11b12019c903920101ee272c4d6899f00d6274a0b4cd89240229b454f816921c10fbe7d089c8862f0c7c099c3b502650a1e7d0801b050e0c5c6c48fab240e480420a8ab7149229bc4d08aa0862f013458d8a88850f07d42df85630a06029c0ae9201170a062445d8a9d14723af43a787530ea21e6c3e987f1062e177207bc0a701ee3eac5c2841503120fbc3b987db012a22ec4cb89a5137a08fc14343ef905a1f5c6308b2b05a719fc16943ada2760dfe48a88330cf90d5611f81dc85a3158c1214231834a07c480c807906b21ff20f9c5fb21c105a652385fb153d03863f7882d1d8225ca053cd89009901960cc88ba80370d8400d800702d2013403280a701c207cc030880b09c907ce2df85e10ff61eac4718a1081c317cc1b0806110160d8400d800701c2158c032804d143103861b0806105620d8400d80070b7e029c032804d11d63d6c4c840a780ca0d8400d804d13e1)))) (q (q (ReplayFast.packedGroup 6 0x28a40718d630485051e4f580ff979e18ea046c091010a00843f78d4113e22dbc20d87fb0f561fbc00d8e1f14521104046831b028d0246042803f11f5021601f80ff048602142e1841b01220d5c68c40ff81fe071e60f802a81ff02140488d190f521e7c5e787a11a8240242e1841b1a5e06241fe8b8b005616e453d8aaf086203fc41d8dc504c612620b4c1c7122d02460158c1f0121040620d8e19019a3f2c18d876b120d024601f80910c7503ae60787a0812300fc04283fd0036106c487892702c62f3c2b187ef1c32033418d8090810b02140158021183e2862042c085007e0cb41fe8473048617042b180ea810b00fc266402d883a00b2024c873009100fe0158037967e0f7c358815f2396030477d8b2104bd00ae01580d9006e021418b81690042284417b803f04c2040217bd1910e9d09867a4803e82d300ac06c8037010a0c5c07c82f702d2170c00d826107dd0c5e010802b006e021418b8a1101b229341ad875d1f450d6e3a88f49123d0c5e042803700560bdc18b837708fe06d41d9431781b2006c7d1875d0ea20a0454642f7804200dc50842618e9e29cc6a0908a822b16243f14085939e00de1308085006e170c01580d90836087c6a087a106f6047408a801b078223ba130c037010a170c01580d90836087c6a087a107fe0ca4220403780420454042802b01b2006c01b826113d2279446d80a3167613e43aa873d197a0492130c021010a045401b802b00360bdc3a887a301b2098217bcf49141109862c588df13fa0cb427c87c4806f00844f88115010a008400d80370f461ea43a8879f1a6238e47a487450296025447385c10972178201bc021022a021401580d90036162c1ff88df01423d24134832d16861cec3aa83d30eee00da08ac0850056098408a42e59bce12aa130c5c301b2106c10f8d410f420dec1ff80f90782106c6a087a108820c8c0bd411588ea00840428115005603e44fd8b95142d045601089f10042021408a831705a2098425641b5833e24ca08ac0f90055021601580d9003602141e885c30836087c6a087a1022a232c4ca83fb0fc1045668c82f6810b00ac1e885c301b2106c10f8d410f4203e44d188e3135d00ae010801b097600ac04281b5022a279c4798a45145a093e2e184f90829045601084bb005602140da80d3003628442e1891f01423d645ee84f9022a2a1c03e824f06b506d601581b51499092e418875d0fe2038c2f041b5804200ac2e084b5010a12ec50881b51e923d6c3a78d41105a0b940718242836b12ec015891e810b273c015c021003606d4015811d010a0e344f48c8313c902160da802b023a008425d838d197a107408e801b13ca0ffc60b844102ba1e8c23389ea805706d425d84db0b86021400d802b11de092c2f0856116fe12dc494402b8976136c0da801b0056243a042c4db036a12ec47d83ff010900ae194802a810b0ca420d8e1908821e846a0882d036234bc31b85d10a8224a2015c41b0b860ffc0fa8e19182e1104015808489b7008425d88ea836b268c25d84db07a234643d08d411a5e20b419683fd0836170c6dd8561036a18da26dc4bb11b106d62a081b4849704743f787f11a821d446978d3122fa06240a5919f0495133601088ea844707d42f187f10ff61d443d5822285f70d2417d900882d329342c085c115723de43a787511a8220b445187f122aa3f542f0854102d112ee25d807f00362802176d21d191a0bb40be44bb86762bca18cc42904660c620d4c1a903dd12e62b0918a896f0f04141c3ff16da150414140858f421e8c0ac814d1a821d44697821f1c720b3c04244ad8f4612ea23ac02113e1119e3a881311c710e1e2948bb08413350441680e39bb24552015c02b07fe106c2e181f711c60c7c38387a1182e08246a0882d046605640a6809b1a5e087c381854101c60e1c2a8402b83ee18c4015443f8676106c55783c1087d00ae1ff850f00561e82230c3c10fa9114e19d8528838f0ed40e34193863e064c2668720881b1e842c543ef87de291c8be8a2c87df3de46458ab502ba2a1a1f1c01b146d0f460108990874b008418bc01b14050a068be8abe84c31d448be8a18840f0f047bf41f3812a1c9a024d1f108620a040144035a162362a010c0350042012412181a71ac907ae2c085b503f6174c0d385070aae38bc26e86fb096e0e920d1c349076a466201ac1a3009207ac010800f9e8a457410883dd0dd60f8c1ed85b70cd6003c01a8b0683d717dc0d1c04900360c5c0f581f3034613e44cd8a2f0baa081c080842f10ae43dc007807d160d081e2bf8287040e28ea0d1c021003623bc0d180490afe006c01088ef11e60a1c10388f083e707ac010831701a60fbc0fa840503e602847a484f9071a1d3c605877b105a09840d2843320ce3d8c53580d9084e0a7c19083d10f2907ce1f781f500420c5c069801b081a07cc0558c0a83e7242c21787e50e1e0ce488d81f307ba4062206c3ef00420c5c024840d0b023de43a7882d1d82081c48b440d8042012400d890b12321604143820712250fbe02483ef15ca215a1f7c31703d6012400d840d09f226cc4e3857f050e26fc103c1a51ec624cc07e81030d9507ae18b85bf003607ac1f78453146e100c2308c830bc61fbc3f8882d0ea23b041038a3b02961c3c42a44618042068a229c3ef03d60c5c010801b146e) (ReplayFast.packedGroup 6 0x1e8404542e180e21a2a16cc95d12ae0a1c4aa42d780e22502165c071008e25047d082cb1b1201c4023858d008e00ec5c29201034706240d142cb80e203c20d1c97312fa068c4c24175867a1624579817512c106f66a0882d037a3e8c3298f28855301fc579813d01b2025410f8e310e4d022e1fd83231ba901c62f9802b068201c4168807f098a2bcc4b082a90b1212a424684eb0d3e0b64165839b1106022c0da843685a30d04153868f01f23d0c2188f2a855325844c6885a84ff0ccc72842498ac6092213bc31f0e41097e20d843a849f10143314031807600c20f1c41f07d9071e85381e28213102c08441978c0247f20c5cfc7032d05fe29d817e8047008c17c41878566061a03ac1c900e904be1b0812e80c30d84030400786c2001a00ac4bf002902be05782a8808f07240c5402b830e011c01580211fca071c12f801b134627c447d824f146d09ae4d18b3b146d097e0c38a51008e09dc302826b0b86097c023818700363f7404a8a370e4e1d3c3a882091ba509de168804684d700840c389f084bf061c01580471fca268a0c3c02b08a21b34135818704be00ac22886cd0be6061c13580470afe3f947ea8831105a1d442798c8b060236bc2c7426b8056011c0c38fe504d62d4c22886c50d7e1b343878ed101be26bc34483390d4509ae0e3802b008e3f9446c421187be367a0c3c0210056011c7f281c7003615fc1c2899105aa01143878bfb08a2061c13b864f067215b20c3c8eb008a31520aecb211a9600a2023c04714aa011c0c381c702ba09ac015815d0816006c3878ea9090e47bc1088c9d18f209fc2b1824310320b8213fc5c30bc20e9c3f78fcf143d084647688f100ca0edc12d8211048509ae015840b003623bc3878ea9090e28ac0bd80650d6628cc2398a2e82bb0f8c0ae85630486268c8be8c0f0e9d05761f1802b04d6121c1fc815d134509ae2e185e10fe21d448be88cb074e264a130c40302b9084640c8cf4830f11d4023c0470056006c0c3840b0e1e47bc63c8207847e2a5a0c3c047038e00ac0108927143227747a4874f105a1a3422840478056006c2288b530b121c3c1748635030e102c0238ea90c06206413b418780562d4c2c4870f00360ba431684510d9a071c0108261040e090c135829108e6084434781868423034c108881901422ffc608827f18110a464c884731906285a135ca031376097e12f8f48840f006c010802b038e114436682610b7e158c7ad820684c323ac46c890f22fa097e81c874e848f0db41b5851e8423084406f8ed0842326a427c842915cd05760ae8084840f2f3c3f78d410056071c01089912012271446c83a7135e0ce48c741c78be600aa0bac07f02ea19a20c9ce692271053e2e18adb22f9038e4ee856313bd02162e182910bc100fe54290d5153100ae0428a4d005600fc04280210036284448f85c309f2178c3fa873d014a2a3411f832b0252162403682e518d900ae240802b010a00840718a1115862afc445838e81c71454042801b151a2b0c29280e3022f118c080c07f0989038e5e787f10fa2140c00d82490a3a0dbc1b886da813b01fc821858901c500fe042803f1571021604e81010b86021401f801b1c3e29441f18193048615ec08b814f0bc613e422f88f0822f106c2e183b50a1e2db43d081891a82045c10f4193810a040400d8e1f07c6170c0a785e104121e84103414f8036387c080808503260f8a04ec14f00fe027403f801b2086131424984911bce09ac5d641938ff61eac103414f805602140c9814f14ad064e0b78874829f0404042807f0b12106c0f8818909c6338a080c02113e202160a7841b0b8602142bd81010f4235046978169843e062408bc0d922a104062c5814f0202045c00d8c49121d053e080811700420e940a7858a805b170401641178202008401f8085142e170c49282471a3104062408084811b05a44874085810a0084015803f0b820234080841b1a321e846a0821f01b234bc0c4882d02de3ca433f819b09fe13c424d881e8203107413487a90f3e22e2046c0850216090c196802107fa00fc0468d1917121ea43cf8bcf1591023608582430b820cb41fe841d10ca36ec27c82d6810b021412184cd003602341fe890f02020824206408d8036058c4874085811a00ac10883db07fa006c445808503ee045c54c8ab10a1e18c43d08a7d0676403208bc0850056222c10883df07b643540668f4314d10216015802100360212046c5c1007e006c0468117159a0ff454c814714fa0bb411f8192828f0cec07c8af2822f0ff400d814721aa039c0668a97087e29ea066c41b07fa238c08b80cc81cf106c0fb8bcf0a06158c3f7879b019a3d3c1c18b5919c612bc258804b0c82039a0a3c3fd1592106c0fb8bcf0a06158c3f7879b088e3d3c1c18b59010e1904048411784121e82046c0210036023408ac44b1435021644583f1010a20e2071c11508a62ec2046c7fb010b1eac1fe8a03083a0ca460d4045847e280a01fc4730056307c01f8243010a008401f8045179e2afa022c91f0b8212fc3f787f11a8220b450881f7008a3e8c8aa8fd51e52036406d867f0c8202443cb85430119024632a86850ee2205a046ce07048502160e38021007e0214048808d028e106c00d8e1f01c6350442340e38b86178c2f0801b1c3e2e2c20d821f01b2045c22087a1105a)) (q (ReplayFast.packedGroup 6 0x90c2e886f9057105a60a782f905d200dc17088eb084a063c7dc875f0e96004c02383c503be01b4431414f85c200dc47584250b8209940a7817304862e942bd82f71a8205a410e417385c200dc475834705c209940a7803715d2236447584250b82035c06982f71a82087410f818901b211445a981730d72086c1764173836a00dc2c08ae90856371406b83610e1245fc439897709fe13c472a81ef02e6095c27887090d3619642948f2716422eb20f7c1ef093614c2132c03711b223ac21285c115d21c24174882100263b3c0a9824318f61d3c48b8d4108561b8c7548df70439053e01b88d905c223ac21285c10e1209942ed834f048646342bd85d1122e0d5c176917d029e1d3c0c48d410f1a087c06c835b0de234542ac85a70c650d6e366826686af15ec28b86570df62c042b7434f84ca176c01b8ae911b20d3c17687c706a31ae45a9434f806e2ba417088eb0e120cf41a3c09d122d0cf62c080d7066704d418bc88d0de9099601b82650c750ae623e84bc84cb00dc57484b511b20d8415c82ed10c637044138451026a01dc70d888d04ca32ca009c0470ad2004c2da82ec860f00dc574842f05c21c2488d83dd20321d6483f891685f70f144594013806e15842b4856705da090c80f84711eaa1afc0098b0085f30b8401b8ae906c21c2478a8fe50856245c326907e85ef00dc49284f311f50bb601b892685d300dc46342e1806e241a16cc5b723d90b465b780df084a1cb2165c925002a231a15cc5bf11ba45f2157c1f705f508b61a4819104590aa61a484210efd08b622e822c83af0fec1e181d684ef0cd46b8426f87f60f04197843a84cf0edc41e422587f60f043f4420f9c363acc107404180c231b42ed8c6f187615cc0c140378be6010401b822504ce00dc11280410e1246ac61842678c0e00ea020c26707ea1c2c0204167847e2d4463640418e12099c5e38267006e001c2bd8c39008203540cb8167047e2d42020c037000e035461c840114e60a7c133918d198a2ae4020851b03ea3de45528ebf0e9d010661c8037000e0354133918d198a01042e08c0d03ee074c3ae821d06f2087a133c037044b1c2c561422388420ae2098c5670261086e2b187c6813b0edc04e40378be600da0f0c973128225a40a4c3b70da102762128266806f0274030803701ab1c2c546403781aa00dc28d809d1b72011c2b381531d9e1d4c3a5886300da078206ac70b006e146c04e8db902aa159c03080470c02219c894874f1a822a340988aa5040230341e2843311ca339204ec70b0e1202746c7870902aa140c2b1807f0b12437c82186f5098a1ae424186cd08c605242a2409d806e146c06a8c0d151a02742df834108520aa204ecc39013a176c03f84c51bce269a04ec07f098a379c04e40d580ce03520b3c197134d035606a8a8d02ce08942c0821b0bb60e1404e421b8b022a3461c81a3870a269a0b3cab9006e146c0aa82251872051c5398427053e1d5c9028aa48263064422440f5934608fc4dd40378e1604c401b812f02ce3c4c54687090c0230e42008db90b72030429d81a301ea30340fb84291f721d743ba83071aa6197c0e9888d14e60a7c8df8347232625dc351831b047e0af20e9ca730bf62a920d1c131006e04bc0b38f13151a36e4384815502ae104c10d8c0c82cf04c401b812f0e12011c6dc834308163b6c4158351069e09ba01bc0370262139c03f8589098a410c0b38d951116379c6c38bac82cf17cc0aa8e990ac60e1a098c70900f30cec437404580f20114098807512ea280a098c0e7008a0ada07acb3f07b61ac40608166808b039c07a804501363c4c03c89f500f2039c07a804501360b0419d83610fce068c4f840458262039c07a8f1300f201140e98a72808b01e409880e701ea16e41b083fb0fce341c4fd87a31a721dd44f8831f053e011421e413185ca03d603c8db5075a01e46da85bf01ce0f0c1fd87e71322072c869407980e20b2c03c8c7100e2039c03c8f1300c224e44af81f50806109c3008953053e3e844a084c9085612943a780cda2fa1c9c098898280f301c4030896900e225f403c80cd01ce03d4160833b00e225044a982af0991068e0cb846081eb039c038895f060e34e432f8953047e09da066c079019a0cec03885bf01ce250449c84c9231e1d3c3f7917d0e4e25e42f08983012a052c25c40cd80e201e407a894112be03344a940f580e2018430080e680f30b9403c409b867603d41b9407980e2039c29d8079067603d45c187bb034501e603c834105d201c403080e7032e08fc63c8697116901e616882e900e201e449a895703ea4804170407985a20ba42df80e7097e01c4085841d050e17fc11182d911c601e43d087a3105a1a9c27e86370e0a026c3e4853d0d021e147b642d98a7601c490082d885d301c44a482870d6d0b4616880e685cb104c07342e192d620cc2f242d181861682073c5f301cd0b2e030896881f301c44be40e780e2011c4be8071008e2604038804700c225a4038804700762614038804705c20b2c86a82d105ca25cc16585c307f601c4023810b01ce0cec07c82afa31e103207cc4311e860abc34780f909fe0cec8fb84f11caa2534580884b0a650b9616882cb05c2011c038866109910b4616882e180e2011c4be80710076011c4c28071008e01844b482cb05c2022e1fd84470412) (q (ReplayFast.packedGroup 6 0xdc0c98ae8824b010428d803715d230e47a487550eee02840928ab909f216041b081a2824b04d432f89108103009412140418946003a009c70910dd003e020827b0102003c0208db9008e04940aa8157002634e428d4013801e00dc5d2856703be004a092c041010236e40a7804681031c2c01b800f174a16fc0218041002602046ca85251a722ae427c835d0bbe30343f7878d22762a9436b82668103010401b800f174a004c28d808103ea069c55c84f91676028c3a787551a821cf45b78c0d03a60c9409241d3905a03647b18aa5237a0bc482041a78082146c01b800f174a16fc3848427029e05548be821b0e9e1ae4416858920f23fdc376417390c640744018077198d053e007809d8cf2023a007c04104f6010461c800f0026027402080371b72011c213812902aa055c0a78c0d02e619d41a281c7061505ce02080370e120d14352414f9b7205540238321006e1c2416885530d69052688182428253011c093c86308e215f422184a100ba13446e08cfd2315003e385809d0082004c01b8127157213e40528d7b181a44ec552800f06fe04a2008cf611102069c008412982aa0d242e0829f0642100401b82430a4a177c3f787f10fea20b43ba873d20820aec09282f3048e0e52093c09d0082049c2fb8c0c824f004c1908041006e1c240fb8b6f05a21d7433f86fd03a6424c4468288813b010461c80410a360a7c0098321080202747a440b584561d52020c0b506c21c24020840b089e0cfc75491ef14521cbc5344041816a0104023895f006e05cc4fd8127174a035c0a48a68824f02d44d78041006e034c05a8a29047e004c1958041008e257c1b08f4901421d543a9873d0eee1e2c5a985890d723a7c1ba8bf917ee0a4c2ed8128816b049c15f80b4824f02d43848489008202d4023801302e6260449c8b3b20f608b205ac7091dfe010402383610e1202d409389531e2a3f94215864d04c9049e02080470026049c4c08d7b1281049e05a840b002601041b087091e2a3f9421591ef0c9a053c23b8a0a816b01040098037024e0c8405a8243007600dc0098041024e0c8405a824301a6463440c814f14160b6c12d83b717f9053e0fb8b6f1af61d742fd8aaa824f27c41b08b6f0eba1d441358a50816b100414f80b513220b6c2c28f48816b00746bd89d6808307bc0938a2900820afc0f7812706c2010420585b9029e004c01b80b502d2257a05ac1ef047e0d84020840b0b72053c3848fe51d52399c6bb8c670c9a057c05a8b21173907be69c8040824f01040018037024e18ea0f0c42b1825049e1b08041081616e40a780130e12049c0f0895303de27c20f0c013006e05a414f80130642100421380410b720d844a081e103ee420c06f823f0856304c3ae888d0eea0a5c411412786c2102c2dc814f1fca399c6bb8ea90c9a057c09384d082d308fc0378b9b21b200120a7ce1b1d660852093c0771759010609389af008200dc1038243024e2e940098fe3127210bc1b080f5078a0c94037814f0aea271412d829504ae05a43b6425795be39a459b4127808200dc10382431fc62e94009812704ae1d4c3a587550e7a28a44af80a102a633042ed8f68824f3f8c12b87550eee10bc11681530ea61d2c3aa873d078a0c940378cc103b2176c0c4914f024d08b6201895301420d52103c207135e01040b982071272159c00982af01ae08b2157c04102e6081c49c856706c200dc07a81c723fa0f146368bad19b2332466d849f093a365c6708cd51db22fd2116c22d1389081e4138207008205cc00982570ea61d2c157895e840f01040b98013104e109c12b87530e961d543bb8729040e0abc4a94207880607d41b08321053e02840a882bb07b2197c1b4821b011e081a157c1530327159c660417380260d8438484892236113c1ee83f906361aa43ac817301ea27141db819318cd05ce1b08173145229a405091d2855308fc5f2417382e6099683f8a4282e73d2414f809d81421612020c013006e02740b98243174a09944d783611452257c11f815323fa0102132c36104ca24e44c880f50b861f042ed91fd0aee31ba132c03704ae1d3c3aa87531a821cf43a58b6f1282054c03783251982176c16a812884af3d24767895282e705cc4fd89af0852297c4af4173802605cc49c899103df159c0c78391210505ce009836103de20840b980d703c107be4a081530ace077e767847b0ea505ce00e882112a5027601b809d0c7505a62fd89a2813b02744d7809d104e05a40b98a7a83731d443934169813a27ec00980370e1228a47a4874f1a82402419e8a68813b004c04e81691322420c3ae882703ee1c244d1832105a217ec228867f138a223434d4169904e05a450c817386a2086a0b4c01d21061cdc52a409d82d226440b980d7013a27120b9c01302d22644841875d03ee160401b8709134617ec19989c482d3209c2018013006e109c0b489f121061d8c41b81731486410415786d705de0aa20b9c0370e120cf20b4c39d02a104c643986f4802700dc009830705d2011c098863a829f06e40e3853882630ba401b8ae9008e000c46c8131122e035c1b091fd038e09c2009c2e1006e2ba438485c111d610940a782f905d2011c00985b902d20bb456c8157122e0bec2a9842b0312090c6e285390dc612f418685a282d3053c17c82e9008e16e40fc803702d2) (ReplayFast.packedGroup 6 0x1af4487408b800e022a077c1b508b22c840d4408780ca090a040c54d048501962b880808097012c0328a7b000e021c5d2824300560664040408782f603bc4d7406580ca012c2e18007084a2dbc1d38763106e021c0a887050cfe03fc0a480070a4e0e9a07fc00701be3b44366800713ba04742288abe810f158c12184730101019648389270096001c21480650056021c08982ca80cb10a42e18007174a2f3c03285630fde323c003891711b2035c6ce891e8097012c0aa80ff02ce29ec25f80dd048606662e1800712be064e61585d1040905fe0038d0a82cf031c0aa40ff809610a40aa85c3000e2dbc3b188370e0a19fc063812f01fe052400380df1da21b3421480df16de07dc0038a97130616ec69c81d714aa2afc2008321053e078207fcb6f1a821fbc00380fe82ab011c040824302a2257c003818700563b6c53d817b0852170c0fb800701ba140c2b187b71f06338c2d5838314e619540ca86d30d9e00ca0a8c0070102090c35983a70ac62b22025c04b085234e4043811388e624a2043c00700562e1c463404b800e241c165802b1db6249c003802b0822020412190d50852170c0fb8bcf0a06158c3f887b71f06338c29b83830fa2021c32a804b032a1b4c367811302da2494420891704a63be2089c007123e111c1fd890e821f0fec39540dd8852170c0fb80070ac6140c2d58f8307061edc36980db0121020e0038d27005500ce06d80dd000e116c3f884290b8607dc1fd8dbb005a0b3c08781130106204c38c87ff054a11a4122871f06ca00ca0a7c41b146e25a42678268827f001c487811d137504d60388968826301d454641258ae2277a077c0070ac60982034c0691271023604688ea81ab001c00b802a818f001c69c802a814f1d440ea4081800e00ec021802a80d3001c4be88c7023a2502027cba5005501066da88d8806f271459d8aaa801f001c78980e6800f001c020800f014e3032003c00701de13e402780370382176c0208709026a11cc261858921be1bd412181551036048c36683eb0dc22b8c040404f8082003c06a40078082003c01b80d50382001c0638243174a15ec034840f02da013a034c041006e03bc03480c7026a2e9461c80a501a62fa2063c0070082003c06a85c30262031c2ef8c390fde0cd46a084850249001e020800f01aa03bc0bd800702620d72034c04101de1c24034813f10d630e209fc0ef00d2010400780d5006e070438480c7048644242bd8af90d1211b437a40c7818e04c6020800f01aa1c242b184c302a9031e01b80ef0082003c06a81c10b86031c28d813f04460202034c0370082003c06a81c10b861c240bd800716de35043f78d8f00d20552077c041006e2ba2034c5630bbd010676d800f008204c4026812f02fe03bc01b8709029e27c4034800f008204c402680ef132204bc0bf870902f6054432f816708a22d4c36090770d35059e020870907ad04c620387091e2103be0208037038203bc76d82b081df059c09880ef134504c619f80d70082003c3848407006e0704788817f094e11445a986c120ed03be034800f0e120104203803703823c440bd8b6f000e363c0b3875f0e4a114436680ef148606647c58a5481df010401b80690382003c38484071e2205ec5a986c70b12114478081310636135c0778b6f0eba1d4401b858e81df1bec446869b0b3203ba0b3c069001e1c240208407006e0704788817b16de1d843c080df084a05fc003821705660c8414f801d05ea09640a78d8f13ba158c0b38c5b1389059e21586650f96369a0a7c40702da3cbc754828b03d20f948af406980d23b6c01b88fa80d300dc020915b025e0acc15888d9080a003c02688eb02f60a7c00384070e12363c17685030ac60c74034892509e6093c6a0823d20122092034c037001e01048ad804d11d604bc15982b111b2101400384070e12363c17685030ac605ec21285bf096a053c804821f043a245c06c81890f0619942658e7f0ada01a44468e4d09b1053e01b82ed0a06158c3ae87610ebe1d443c087251916052c0a789170332078c45e8b2b01b20b4a0a7c40505660d4c3c1915f1cfe1312020c00f02ce25a40238041056e064a020c00f02ce25a40238041104e28da020c00f0e12010443f817a8083003c0b38969008e053c01b832116de1d743a88f491376102c2dc806f0c76063c2b38b6f0ebe1d2c0204167801e1c240b3819310fe01320c9c00f1405059e00781671db628da0b3c00f0e120acc0b389bb08160a847f28487085619348f7827082cf053c0078f490e9e35045b7817b0672121c1ef868f182a3b0a0a7c00f006e243a020c87b226a076a00bc14f02be3014020801708b1053e59188af07ca104410688ad088901062ea816b02be301445084f680270a7c2008361068a096c1db823f0c522ce47568b40801f0104007814f1b72011c8538c0d0b861a3c00981550ad2055c01b8ae90e12202466087470e9235043ba886f061241e434d831b048630e432f869502223dea0a7c0410b12003c1b087090d1e21bc34d833504a2059c61c4125a01202063858aa4802704940098db902520202009c00f0026049461c823f06c216041c28081006e2ba4093813509f231b209ac70b15710496007830301031c2c040800f00270cd40094081801e00dc0208ae90a3630e47a487530e9604946dc81530102))))) (q (q (q (ReplayFast.packedGroup 6 0x11c0048413084e17040268567000e22a448f401d80aa025c0858009003a021c02681fb000e175438780e100ca090c0668c8301ae1be423e887081af1c3c08580d7046e252a06bc70f067e035c4b683250dae05c2070c055012e042c004804d019a020c0358982819b01540438938817b001c76d802a814f038449c4097803a00247d088c700ab001c0158edb003b029c00e8055012e001c004804d021e1e8c3a88087019a24e204bc007001201340538055021e1ea43cf845b003a260202ac97d003b029c043810b000e00ac5d28009084e1704026801d096a015408782870f421ea4416879f0e062f3c3668679038e025c80e8aae812f06941d74055803a12d4085800700562e94004804d0cf2273c035901d157d0076085800700562e9421385c10012013405e83fb064e043c3d087a30f5220b43a8879f0e0a1c0c22d8681003a36ec2a0853f0a7a275c0fa8c170e4e3db41198159029a025c088811b09661c7412e8054817b001c004804d139e320c55c40a7810e029c2138009009a001c05e88c7116a19fc63088310ea224e40a080e1a2fa260a05ec00701ce231a053c00700e200ac5d28009009a029c0b18f63034a06d408180fd10d22c840cd40a7800e01c40158ba511b2249c035c00700d5021e0438009017a0354001810b014e090c003898108b61c5c07040bd817a0024043810b084e1704026800701f2090c07883fb0e561e8441686e881f302f4093800901aa021c026800701e20fec39587a90f3e2f3c4c140f181aa25f205ec0870012035402685c112fa260427c801c814f3f8c08440878012001c2ea808b010e10bc8a6822721ee03f4463819d0052221c01540878012022c0038087174a0084463408b800e0b92043c009009a001c02281632276231a041c1b7048501ae053917c803b001c20c85fc801300244fd806b0012001c00e80e70ae2011450d406b80d60024003801d00e204bc04189911406170400380bd1d9d020e0358009000e0074038812f1406003c21385c11422021c50c406b80120074018c00705ad0026004817b000e020c018801d0012020c045806b135d022e21485c3135e05ec0078a73010e29ea041c009000e0074034c07112bd0026003801d00e204bc0348083000e022c02280f1000e073402284031d9e054c3a78751010a3504647800922aa2b0c0e883430e1e3422045c007008a022a041c01d00d2001c038812f0106001c038804501ce170c07c8a9903262a5a07cc00708063b3c0a980850ea200245e04083800e0114038808281e33d2c54c408b80e23d2c4c24083800e26144c1896923660022034c069000e00740738045024a001c03880e7008a24e42e189dd0326277a034c01d00d2020a043c3fb02fd020e2e18425000e0074038812f0106021c04580e71a7217440d887a111c6073c51b408b800e007402280e700e204bc69c8e1f15a205fc54c4087800e01c4041804501ce261469c85d112a606c40ad4083800e011400780831586170c00380e70ba22afc0d886228107001c00780f880d70074034c00701ce012e0608fdc803b00744fd8069025e012c00e800711d626444a08a031b6a0a441214069800e00ac0218ba50096007403488eb00d6001c04e802a80d7109c2df80071322045428887ef105a0fc406b806b142101a6003804b003a23ac0348991142e320c44c8a0314221c3c6c74069803a012c003802b174a23ac03487ef105a3b044c88a171416226406b8a1080d3001c22d8bcf1425012e043801d009601a40788083025e250450189f109c205a2043c01d00d203c431d801d009601a409780070a7625045018bc1143204540ab87f6810734e4078406980960074003802b174a109c03480831fca285c50884f9064e2b9c37386d714061af45054069800e00ac69c8007005610440218ba5084e170450c81150a22285c28187ef09f220b41f880d714220c9c6dd86e7079e280c3cd816d1df21d0435c86c11d3209240bc84c70e7e01b410c404b91d60076043808b003a05ec00389af12be00c67678db50ea2002453e401d81fe022c02585c3000e10945b786b30ec620dc382867f003a090c018854d096a381c5cc81ff20d900760038087011603fc86a8b6f1a821fbc0898b73003a01a44b980d712a5044e045800701fe1acc117804b010e037c49c8567096a15f480e8dc1184219e48a440ff920e021c045812f000e231c46c890f04763b3c42782428117021c003802b174a022c07f800721aa26bc534811d01ae29ca07fc08b000e00ac5d2808700961acc86a8007005603fc33c858102e503fe0038aab13ae035c08e8ab88117241c043808a81df170c003824a8117001c0158ba5084a435446c891701ae247c1ff844704121e8432540878096021c04581270d1502c669c80468117022c0418fe502f629dc53984f907e5022e003802b082216042db816f042a02cc5d290d501de23f2043c04b010e012c04580b1024e001c359802b045d02c6045804b024e001c01582ca8117012c003808b1fca035c07f86b31a7202c207fc08b01ae012c7f28d39000e011c86a88c28117012c0038d39008e022c46386b31301022e0038411084a170c16c809501162dbc35980df0ec243543c080ff064e2e2c507887b079a09f417a40ff88220b64059858102de03bc54e408b923e001c86a808b122e) (ReplayFast.packedGroup 6 0x15a43038a94801f000400e800700ea00ec00a800f009e38840018047013600b41de85c114062a5c0328a84803b0054007806a802b00cc01d800100ea280c00081c9003a005402d8003008e00ec03a8007058207e42a6814f0485007600a803b000201d402381f90006001c546840b06721534780803e802b016c0018001008e0b0401d8075000e020400a89ff13ca170420e85690c290056000807500762a5c02d80030002011c0e4801505ce037400e4081800200ec03a8a0300b60004023800300d6102c043801c80d700ec098800080cb000c00385691856024c70c405b8076000403a890e807700ec09480008077000c0008047214e001c00085c10076341c3d4879f1856286401d83fb00020f0c0238003000e170c20d8f7f242a1e8406c8d3300ca01ac060833b026e334402d885d0e620f6c10840658006000402382c1000e170c01d83c307f63dfc3d4879f1856106c90a80d90fce01d403580c1067604dc0328a53032e2b82035c03b000e000400180470fce007600e824280cb001c01d85c300020f0c1fd90d30cfe011c20d81e5242900ee0018001008e0074035803b0002003c001800704862884032856b14150196032803a80d701ac01d8001008e07e404580810a9a1462040c5670101022e035803b0002000c023840b010e146400ec1f90d1e0072043c0030672072400a82e7000e037478085ba81070f1463340818402063c1c8406b800636240008047096a00ec00785b90006001c598806b0a3215742bb848b0b4a0aac475406b807600040038975001e23aa027c0b1000100ee0008129000217040038abf0ad2055c61587f30e9600ec660891e8077000c0008047000e01143038ac280030004030896901020fec03585c10002013c085800712e60a1c1da824321a61a7401d408180d60004027810b000625f40408243027600ea040c00112e6000c00390d50ad62502035c06b010210742e08001009e042c00182e7000e254c13487a10f5220b43cf870508b619fc4c090a7096a3ea44a0824301ba260c000804f000e116c0938980810300044be806580060ce417e40339b12000a000c04f0066031c0328003000e00ac1478009000201dc27c8a1680ef10740038ae70dae282a000c0770006001c015828f054e104450181f9000101de03280090006001c015828f050e01ac505400182da1d0400088c480cb000c003802b051e01945084033818e013c0fb80090b7e000c003802b054e104417390d501de1f4419a80770102020c0be82ff243a178c019867f0c821b3c06c80db0fde0c546a0820907ca45542a1879b0caa02443428813150a22240b68dff0ffe0e042dd84651b9d020e03b8009000e435427c8aaa8067001c00490d503ee16fc0c3800305ce05f417f921d0bc6190436787ef1a8208245559155032a150c01986550f35020603b80070056000c0048d6d071d01de003802b00d7000c034c41103f22d8c3478335054e10c427a827704c6309444182dc80cb001c6b6802a809f0194027800700e2039c0018607130901960038045009f231c001800700560a3c4758009000e435400181f9005635b4027890f112e245a027c007000600ac1478009123e0fec2df8361009e0234003802b08220b64059858102de16dc0da8ba900ee06a2027c00907f6001c4938563009b0f0401640418ae22612010c3350a5d00762e88e07020a025a004c007005601c45d24003801201040018fa10105000e0208021008e00240fd800302820202001c0410042000c00e8009009a001c2e080d71eca33140708a73185631044d540418042000c06a4021803a0024003804100d2013c7d08ba500ca00844ae4069803a01a405e895e80d301040018009003a01a4043809d003a0024026800700d6320c53b406b800600744d74069800e01140664041803a00240038041009e3e845d2802112bd013e001801d0012013c0858ba5010d013e00e8069009d01060018009003a01344d7806b14f5000e0048041008e000c045801d009a001c53983fb078600b42b3808281af001c53789ad083a310206ac01d001201340038db5135d033600e8906810f001c0108943125e0e344ab4069800e01a2027c01d000e013c45f4041803a002406a895e803b0074023800903f61754066801d0082042c0438567048611cc0234087810e007400480470006010408584270b82013400385e1070614dc3f8867f0d9a1d443e88ecf029227740ab8f410e1e1522043c01d0082042c0438009009a001c06b80e18fe21fec3a887ab1d9e341c4e740cd8df211f40664087800e007404380410216002406bcb730105021e00e80470012175421385c103f6001c3f7882d0e0a19fc04386f9019b3914596808e810f170421380070fde20b4382867f0012013400e87fb0f56341c02385d5039207ec2eb854f0206025c3088086812f39142dc84b5030a07f424a85ad09a2143424c4087803a002402687fb0f56341c3f9874b00822afc02ac1571981010600e8047084e1704004804d000e12d402a80031f42010449488d91d9e1d3c4168b0a8083002400e804700aa000c7d080410099015600e8047084e1704004804d000e015404388b5028219fc6308831106e20e43a8879f0f563b3c6158d071391021e02a801d001201340418041800e010202ac01d008e00242098083003a)) (q (ReplayFast.packedGroup 6 0x371c2cb8d15035a10dc01b4019801e090c591857b082201440d090fd1ea234542228497003100ee6fe82e306bd00e65b2848b0952376c11c403787ee1abc37940358356018c87e40338002037c53f4031800246c2017c41103f205ac0af80190b520d7a00cc16b02be0342007c00f1e7a00aa007c23500022a6c00786430002003c004892b00322acc33891c68033000420e85c5046228740348a59078209bc3d08d41202203646b780011bce3acc7348e9f1c36406c56985890219003e0178f3d001e297400ac02f0e2200bc2d98039005e3cf4007853b002a006450180310e1200fa00ac033005e3cf40078a03151a388400a40198b0e204469b8b23016600640ae4033805e3cf4007890e80633c5c017c00f005b009c015c0011935009e0008a9a80430004017401387b640f2007c00f0042000453f800f00420004013800f00560c9c00b8a59083210e489d8ab3002604aa015c001057e2b12013c00f003a00862d98038803b0004495400f9e0a00040078a7e80370c9c20c90272105003e7828001001e10644958a1d210635043d0826e802b171c6288b8a801f000400780151da629fa00ac00f1da60004205892b143a037c0fb8edb14b21c3c7548ab30bf60882007c2350013000456240078b0200ea001c3db044d00060018d89000e003c00d8061000609b403880430012000419a8015003a28444758a0b00ee1b5c27c8b59142e0274288401d800e003c00d84850005005600780610012001c038801b000609b486a8015154a047448b4015866a0934010400180022644003800f0036000c19a80610012000486a80150cf2079c3a189c4802b001c00780610012435400d8003066a01c400083e100422712007c01d00563e84013802b002a001c00e80e7001e2a341ff81cb030100ae0078a030056001c00e80e70c0e000a015c007004e25d40078a98804f003c0038135003b170400e802b001e0004003802712d2011c10985670c750076007802d00062e94015800712d2191c4ba83970cf2280c5428af1003900b600a802b001e001c01680270062011c019811d071a0adc4f24033801e2a32018c963071a2512015c003000e00ac6b68007005600b6007800100062a3409f82991405009e007890e802b003c00089ba801f00b4003801501ce003c00180271d9e1d443d18607000e01146838c711585009e00380e700e200c401380408063001c07380710006181c5e0402d802a003c00380e700e2000449c85670ad200c44ef4015801e0054016863b0ac214ec5e084710942023c246866f16021422018c57113b900b600a802d000e011c4c08c83118d00b60238054802b001c015804b001e00b40188015000e00ac02180090ac6001c015800300660a1c08e809d155e419c2884033800e00ac04e8524802b00242b180070056000c01983310812357c2b18007124e23ac10480151fb900ce003802b0012000c4938163011e3f7433d8673019202dc0244031805a003c003802b000635b4003802b000600c46418ab9023a0a6450b40318012158c01884030b7e000c003802b054e247c0b181b5066a0f04141866721a623ac0a5867f034a066c03e83108063001c4938c83159100b601680070056000c19a8679076100b6007802d001200042b08003000e275c46c845b0fde1fc441682090ea23b044c8803b006d00b600780070056010c00080e2804f001c02240158e9e07ca007c003000e003c01680350b8200540fa84030bc21fbc3f887511d9e00cc19b802708460d241c187950cfe0a740df8030804f001c038893b008a009c4b840338b82001c2f087f10ea23b3c0388032802b00d40168007001e00040018015009a013c1cb805b004e264202dc001131d013e0008fa1131500d6016800f0216013c02d800700022e4c4ba80351385016e085804f000e01c402ac0011271013e2e181f700060b9c0038403010a17840ac814d0fde1fc402781b8805b001c00785c1005a1784003800305ce042c0fa84030fde1fc43a8872712f205640a6804f1d9e01c44a080450c4e2612027cd41063100b60078015005a3e840008990809b001c0388001000624b40228027126d00b6001800f002a0cdc2e08007231e1fbc2f040158b82001c0078071002a00b42f040358852001c12080e6806725f44b983b50c11003e0198035001e001c2e085e10fe21d447678003118e3d6c6b68952801f003c0198035000224e4023804b01ea1384041404b9ada000a01ac0bd006700cc01a804d0b82001c2f087f10ea23b3c4be4035806600540254033800e00240198fc10ff61eac0278035083a09ba01ac00f000e00ac01980091f821fc42c0804f19061d444bc814b0e4e02540018ab9066a19e416f8e810069013e48f804d87821822019c003000e00ac00780330b02012c19a83c1065e3402025c001139d00ee0d28bbf026500ce00088d8805b00040708934801f000400385c10bc21fc43a8800f1d9e029c003800f080602f402680070b8217843f887510502003e000800f13b900760fd8431054e102431083f7019202dc1ac889b0bf200a2007c00f0002001c2e085e10fe61d2c3f88751014e015446c400f800e003c003802b0002000c6b689ce802b0fec0008007005a0f0c3b2400f87f60132000c001008e003c0258014801f005401d800100ea011c001800f0ace) (q (ReplayFast.packedGroup 6 0x396052804281c70f1c86340d78ba203ca066c15f0199005617380148033042c00c408d86520c8c046407380e61eca06ac0090072022c20e861281a3103c161409d847e009a049d1b52375019e31c81dc80cb0efc540405f878e0f14032404980be10e4085804880bf03bc041841b09821e84019cd4100663e8a028cd41205d012605580e6802f3b9479e8016806300c403283ff00a900c61fd840300bd00960858048802301f4018806300a2008401383b700ce0044321870f085a0ce40448d8100720cac600401180fa024c01d84210042009c1db810b00120044197809d011201dc005802481270084013810b084622940048011065e0fec06a80890f421e8c005878d0ea201ec861808b03d601dc3d6818901f5019e028803100c6010c049806700fa008401383b701a200ec3ac8c7c81a3010c0498067064a01f420f8021004e0edc1a481f701be30b419f8039237e1df40f14067864a01f420f8021004e0edc1a4810b001200441fd808900160354071807b0f4216046a0878d07260624033902f0075019e366846f0dae01da028c051003a00c403180d11862139c021800900fa019c04983bb0646027403b881918f9019e03380411015019e0fd807d00123eac1ea8067170a0f941ed83e707d201dc3ed80d70dae024c1dd811719da33cc8b582ac81a30144004801d006200d403140518be60072024c0f100a20182018c049006201f4004803b01a20074015802702061b5c1978d6881a3012400480d101ca01dc084808900fa1b5c1ff8191082e30c41cc8042821301dc03e8009077a042419d800101263b2403d84d31af23a5a084c07d00ee0424764807b0d4619fc422410980ee01f400483bd004e0d241d58df300f619fc90482c508c200e2072c031036e00ea068c049006200ec384807d00120ef40db80770b8a1b5c8d483cb01a1012601880490e1201f401d8fa10056009c5108102809300c401d807d0092009c15f808903ea122401c80e5008617ec3c789f7020706dc03b40e5891200e40e48049004e0afc044833908ae007419581028093101c015842f089900c6024803100fa17ac00e8021004e0ee40c684210b921b4403b80e500de29040ab8025804a01ea072c07d031a10842f5801d0042009c1a483b905461d7c3c88093072500c602480e7006201f40c68047077a105c151875f1a821e443d0810908760f2c1ff83fd18960e4c044803900ee096405f83412212176407280928213011c084832900710426023807d06360c8c02182c70d4619fc3448513221201da018c0e7008e009c1fd807d069206341de841703ee172415180310eba1d7c6a080770f121c7c3c887a10726097c0848279148104260a5815302ae022403d85b71832082c35c82b50071039e03e8009003a00ac01383fb054635043d080d480931c3c024807d0e120024015802707f6070a024c70f0e12011c03e818d0b92012485a859f05d6039a082c1f507f60412058c3c500de02c2082c0a106cd040e0a980a1187a394c5f140ff866a363207dc581086a03ea055c009083a008401380a500c609bc3d08d41065e0f0c1fd810b050a45545848242814b00840138009014a0cd41978852814b002408580210032022401c80a10072009c1e082a8810700840134051814a020c0558050814b0294050805a81f317c4711404d883a109c02640f58982009a079c675169e2182078c0a3014a268a077c3270085039e61880428123050403d4087812e021c191809081c720f47b9822481c319dc38d40dd8e46385c4b140db8b2a17b206bc39f1e41035620b874c81a3107431540cd9652173c2d98be702d60c145a240c98836419480940c78b0e1bda05ec565017903067088038817b0f0c0ab8b5c816f0ce402140b1987e2e848b99178815f10cc57e8c74814f0c9c1ff81f501420d9c013409d81120ffc20b908f007501060ba804100fe02bc3df858902c2123c254400d81e605843df40018002003204dc0010d59025e00091208127000469a409180022412046c001144d022e0008ace811300044f0408780022472042c0011139020e000892281030004554407d80022aca03dc00115a501de0008ad480eb000450a4071800228d2035c001152101960008a8a80c700044c340618002293a02fc0011399016e00089d480ab00044dc40518002235a027c00109f501360008a708097101462f40498b92106c1de818d038636fc1e590b2808f00047088ac4808b0ffc295912a8087000453f4041806a0022018c001153600c43688ab2807f0a7c1b140359e0600040068a9b028e29fc1e0837c805f000400c892a8027003c1218f6100263d7a00cc011001e090c2bd802f0011004611a800f048615ec0088019001e090c0008039065a107401a857b0076117c018843b0f4235048aa8fa30312036401f902f14fd00fe347848b059100ee0008a1c8073000452c4029805200045254037800201ea01ac001239100a6000891d11f20c7c48240199db6005e00b800f04862c8c2bd8b63001e090c0d08c4f03e2229c014805d0d1e0b2200bc017003100be2e585e88033003c12180190dc610dc5608b23082215ec0fc802f006a06ac01c40359852371c01d402f9646003c121805103420064371857b03da07c4017805d2099006600782430af610440fc8089003230a402f803516ee) (ReplayFast.packedGroup 6 0x4a00ac003002700ac00e8013007601ec013808922fa1d3c6a0902f002202ac02140138012007400c803b003a01240314003800616bc00986170055004e0018413000616e469c820f057e16bc00984bf002e017c0938e1d22e6212472d84d100ba005200bc5af00e100566338c9519263264312863d002a1942009c2bf100a00ba001c2bf005a009400b85cf0b66004c06687ed088a02e40568af50005009601682bf004a02ec00e402d805a3844039802a806f0fec004402d9c2200440168067006e0afc0858057007a2f1202bc10b057e03145e2403780ce00dc062803d816602ba01bc09b057e00b401b810b00ce0714037402d80ce026c15f802d00ae000401e808080af3c1400e402d851a019c01680bf1b1200f4046806a807b02fc70d80b90b66051403a8e1c805b026c15f801d00ae016401e8ba1078e00b202cc2bf00b1019e708806680df01bc5cf4067857e019c00e8037013602142088b77041a1644004814b1b1206dc121804d01ea1e943a580e303120644113843300f9021615f8067178a0afc033801d006e026c040c05f190d01d65a682291ad6050c22240599b1223fa02bc05700b2095487787ec80af173c6b5822700ae0f6c8794073a4020042038c2bf003a009404d406b857e011a027c04f0111019e2d0800180ce160c00040679c1e0002032c3fb0509016e2e886e3091641742bb81bb03662d542aa869301da164c068403380ca10740198089007200ec015800107fe016c1948d490881016e02188e3037a1e82019c03300b60196900802a80c3480400e405b81120ffc013841d00b6480400e87cd020e19e4021808f0e5646bc03d405b8116310404d804120ce007444c80428067022402d8061007600cc00e80010082030c09c80d900a7009c03185c90786014a019c03b083a02241ff832f08821e84055803280c300ec04483ff00560104061827f0086018c3839129184e01ea02dc05b00761074044804308620a9c0308f43003901861ff832f0d1e03fc22080d92345016e01d808907fe022c44c85c90e0e007471c800100820254031813901b20f1c02940558646010a029cccb06f5014601d8aef00ed013e0a98082803f01cc027801f01da137a027c161009e067c58a830f0279013e1a9894707b60ea2025c0d70d49001600287e4808b31140498be8806f3624085831b012e23fc2c18b3d0e1a0f2437a86770746039a016c0dd1c2e0192011c38b0045003e0078242804b008400c4023821602940434015809e201a002c343000a007438985ef068600142c1801c800b00342d88004801b0d0c016833f000a00e4200823f016e00340ee87790e5200541808088801b02540508d770111001600291411c220cfc006802301e20d0c06983390182009c11f8044800b0cfc012804b00a600dc00280511d49014e012833f001a008c078834301a6014c0658e7f17bd014e012833f001a008c1a1833901e2034c5c6922d1e462f7a028c63500a21c4c06340518e260d0c61a805d00a500de3898339068600da025c025067e003401180f10686034c19c802b008b2f7c7568e6917c100de78c90d8804b00341a18339067e008c06980f1004a1c4c01b80450096014486c8055093a17ba02ac71300a7036c6ef40518b9a2e4413a8b8f01b614a471b404b8e260ce41a1804b172209d45c7852901f1012e86c84f1093a179a022cf37004900de389806f1e32026a012c33f001a008c18d80b7004200dc21280df004a09cc02289a300e22cec028874e808b0a7c11f82f500aa40943be4025867e008401b8023016e037c00680f106360484028873880473b4c00ac7170021003670880150136003419f834306360184042829f00de109c01182bf00ea07dc06f902f00561d743b0806b0eea46fc39e876f0f020f1411f8401057a0d2c1a68121019e0a6c14a8e090c3e027c04c825d0089008e030802500b610140418153047e02d40254015801a0cfc708802100c201ac14f823f08020054012805b03ba07d43b991bd010244ec0338074802b01ac19f806106720d0c205801523de090c22f808108d611da006ce11016d000619d80230116032421c8011001a00041a0805301de0242029c0c9008610640298023011600440068001063600ec90188e301121e840c58d4101361354607807681930d0c0234053868200e2011c3430002014c011803b01920cec021402380460042064c341007200040298c6b0112011c00688e30f461d4471c8095080a0c6c079807701920364682805281e7011c00683410072238c3d085d10361014e00083430c2e011c0318053001a0c6c04483c7207644aa048c047008600e45ca808880a70d0c04880010682040403d81b70076003418d80530f42026c7fd800881230034000834106360d0c19d80110122480402380f30203202c03d40f399de013422087a11a8201dc01d820100c502460008ec900f50116340889e801b0cec1a1800106820c6c023804300221064006802300c60f1c0778089008a024406a40ef8866152c0b28591044e351c0d7812d02ed003600087090686011c07783c700c603ec07980ed001903ee09190de81e70cec278852900fe115408040ef80760cec0088043068200e414f8343008e10641fe831b08761e846a08a671f4619fc17980d909e214a463e40e78d561912027c7bd009d)))) (q (q (ReplayFast.packedGroup 4 0x6a007c38900c6012401d800300f9002e6c8800a800f00e4194809d18c9000e0018fa1000600ac013801d057e44ec04d804f0161000e0078013000e026c00180d50111004e853800f0072004c00e804d0012001c01580151fa21e8c0148027008604140018088802b009c1e1806280270504009400f800e004c3c3800f003a3624074809b00120224026802702a634c43a887a300aa1302007c0130866003c33c85d50f9a089c07e847915f9003e00480130f0e001c04d810b002610cc2ea829907420134044804f0106089c69883c303121d4c3a8874b0f4607642608119023e0112003d067000e004c2c080f70bea003c044801d002a025405191870115005602680130b0203dc01585f5001e00c4044801d004606940138009002a1e8c3d387510e7a080c0a5819b00da477c09040158026160407b826f0039001e009858101ee00ac2fa800f011200740118007009a005401380390012010c01f808a802b001c00985f50b0203dc0078089003a00ac0fd80390012010c05387a311c61c242ea847d062e424a003c00700270184085800b001b00343f2400b8056009c004800b00c601ec0088013003a0f0c0ab8015011245f47b2875304861d2c2b2900080170044015807b004e005c015801d00320224026801d0046002c0044017a0ce) (ReplayFast.packedGroup 3 0x3840258039011a13a404540138006007400080551879003e00180350039002e001800f00c6002400e8047002200ec2e4800b0e1200cc02d86bd00ee01ec100818f0a0615943af90b50e4a19fc2a3848309e217c4324400b8006007400780110002004c070800a80271b7436086ee8017002c01c400f8022000c00e8047031600cc3848003003a010401c80790086000400f8003011600740c58089000214d407d8b2e801b000c0318027001200ec20e801d0002014c7a38c068017011c0318003003a000419483c7190d002600180730039000e00680090022008400780190062000c085800b0486009c01d80e50782)) (q (ReplayFast.packedGroup 2 0x1a3c03482c5000d004e004803b09820c4c3d0400f8006002c013801d008e0f0c01b80090076000403b805100ca02f4384807b00f2203c070808c801b000c00e800b004e011c20e800900760224007806307860034384801300ee01e402a80648027000c013808900c6054c1e1801d000225640098183101e) (q (ReplayFast.packedGroup 1 0x34003800100fe16240548960800f018c007800b004e011c004803b083a001c07582cc800f000c00e8047083a002c013800d001e004c000870900aa) (ReplayFast.packedGroup 0 0x1c2200140088003003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33274 : (runProg 6 (evenMask 217) (s33274,get4 s33274 0) p33274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h46 h62 h63 h80 h84 h92 h100 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u120 (R u103 (R u100 Z2062 100) 103) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z671,Z5242,Z671,Z671⟩,⟨(R u29 Z1505 29),(R Z6971 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2505 49)⟩,⟨⟨(R Z188 u84 84),(R (R Z4463 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z999 20),Z5587,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1763,(R (R (R Z7417 u16 16) u80 80) u116 116),Z1763,Z1763⟩,(R u63 Z2802 63)⟩,⟨⟨Z343,Z4817,Z343,Z343⟩,⟨Z1179,(R Z6080 u116 116),Z1179,Z1179⟩,⟨Z2083,(R Z7636 u92 92),Z2083,Z2083⟩,(R u63 (R Z3233 u61 61) 63)⟩,⟨⟨Z507,(R (R Z5027 u62 62) u126 126),Z507,Z507⟩,⟨(R Z1356 u92 92),(R Z6616 u104 104),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u124 Z2284 124),Z3540⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z750,Z5420,Z750,Z750⟩,⟨(R u29 Z1565 29),(R (R Z7075 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2524 49)⟩,⟨⟨Z261,(R (R Z4616 u62 62) u126 126),Z261,Z261⟩,⟨(R u29 Z1051 29),Z5657,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R u120 (R Z2890 u104 104) 120)⟩,⟨⟨(R Z374 u16 16),Z4869,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1204,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1204,Z1204⟩,⟨Z2164,(R Z7748 u116 116),Z2164,Z2164⟩,Z3325⟩,⟨⟨Z542,Z5097,Z542,Z542⟩,⟨Z1401,(R (R (R Z6782 u16 16) u80 80) u92 92),Z1401,Z1401⟩,(R u109 Z2321 109),Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4041 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z898 20),Z5449,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R Z1630 u16 16),(R (R Z7192 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u49 Z2586 49)⟩,⟨⟨Z288,Z4738,Z288,Z288⟩,⟨Z1119,Z5738,Z1119,Z1119⟩,⟨Z1925,(R (R (R Z7477 u16 16) u80 80) u116 116),Z1925,Z1925⟩,(R u124 Z2976 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z4935 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u120 Z1243 120),Z6401,(R u120 Z1243 120),(R u120 Z1243 120)⟩,Z2199,Z3422⟩,⟨⟨Z561,Z5131,Z561,Z561⟩,⟨(R u20 Z1424 20),(R Z6818 u92 92),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u63 (R u45 Z2385 45) 63),Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4212,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,Z5523,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7321 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2744⟩,⟨⟨Z314,Z4772,Z314,Z314⟩,⟨Z1145,Z5980,Z1145,Z1145⟩,⟨Z1975,(R Z7533 u116 116),Z1975,Z1975⟩,(R u124 Z3034 124)⟩,⟨⟨Z488,Z4979,Z488,Z488⟩,⟨Z1307,(R Z6496 u92 92),Z1307,Z1307⟩,Z2242,Z3464⟩,⟨⟨(R Z591 u16 16),(R (R Z5185 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2458 u16 16) u46 46),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3797,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z5253,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1528 93),(R Z6991 u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2509 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4505 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1004 20),Z5602,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1789 u36 36),(R (R (R Z7426 u16 16) u80 80) u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u120 Z2817 120)⟩,⟨⟨Z347,Z4827,Z347,Z347⟩,⟨Z1184,Z6132,Z1184,Z1184⟩,⟨(R u109 Z2115 109),(R Z7642 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3264⟩,⟨⟨Z512,Z5058,Z512,Z512⟩,⟨Z1360,(R Z6656 u116 116),Z1360,Z1360⟩,(R u124 (R u100 Z2288 100) 124),Z3564⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z774 u80 80),(R (R Z5429 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z7089 u116 116),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2529 49)⟩,⟨⟨Z265,Z4675,Z265,Z265⟩,⟨(R u93 Z1076 93),Z5675,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R Z7453 u16 16) u80 80) u104 104),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z379 u16 16),(R (R Z4892 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u20 Z1212 20),(R (R Z6316 u16 16) u80 80),(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2179,Z3337⟩,⟨⟨Z546,Z5106,Z546,Z546⟩,⟨(R Z1407 u92 92),(R (R Z6791 u16 16) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2325 109),Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4079,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,Z5458,Z926,Z926⟩,⟨(R Z1654 u92 92),(R (R Z7201 u16 16) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u113 Z2614 113)⟩,⟨⟨Z292,Z4751,Z292,Z292⟩,⟨Z1128,(R (R Z5800 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1936,(R Z7490 u92 92),Z1936,Z1936⟩,(R u124 Z2988 124)⟩,⟨⟨Z455,Z4955,Z455,Z455⟩,⟨(R u29 Z1255 29),Z6412,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2212,Z3433⟩,⟨⟨Z565,Z5141,Z565,Z565⟩,⟨(R u29 Z1468 29),(R Z6832 u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u63 (R u45 Z2398 45) 63),Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4248 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z985 u84 84),(R (R Z5530 u62 62) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1731,(R (R Z7401 u16 16) u80 80),Z1731,Z1731⟩,(R Z2757 u56 56)⟩,⟨⟨Z328,Z4778,Z328,Z328⟩,⟨Z1152,Z5992,Z1152,Z1152⟩,⟨(R u103 Z2021 103),Z7575,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 Z3084 124)⟩,⟨⟨Z495,(R (R Z4989 u62 62) u126 126),Z495,Z495⟩,⟨Z1316,(R (R Z6512 u92 92) u116 116),Z1316,Z1316⟩,Z2255,Z3493⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5213,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1492 93),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2483 u80 80) u104 104),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z720 u80 80),(R (R Z5266 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),(R Z7026 u116 116),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2513 113)⟩,⟨⟨(R u65 Z233 65),Z4527,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1008 20),Z5620,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u100 Z1799 100),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u103 Z2832 103)⟩,⟨⟨Z357,Z4838,Z357,Z357⟩,⟨Z1196,(R (R Z6294 u16 16) u80 80),Z1196,Z1196⟩,⟨(R u109 Z2128 109),Z7684,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z522,(R (R Z5071 u62 62) u126 126),Z522,Z522⟩,⟨Z1380,(R Z6725 u116 116),Z1380,Z1380⟩,(R u109 Z2313 109),Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5436,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),(R Z7118 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2555 113)⟩,⟨⟨Z277,(R (R Z4701 u62 62) u126 126),Z277,Z277⟩,⟨Z1091,(R (R Z5696 u62 62) u126 126),Z1091,Z1091⟩,⟨(R u45 Z1880 45),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u113 Z2933 113)⟩,⟨⟨Z391,Z4908,Z391,Z391⟩,⟨Z1229,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1229,Z1229⟩,Z2184,Z3382⟩,⟨⟨Z551,Z5115,Z551,Z551⟩,⟨(R Z1411 u92 92),Z6799,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2357 109),Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4115 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z931 u84 84),(R (R Z5479 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z7239 u92 92),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,⟨⟨Z296,Z4757,Z296,Z296⟩,⟨Z1135,(R (R Z5841 u62 62) u126 126),Z1135,Z1135⟩,⟨(R Z1946 u46 46),Z7503,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u63 Z3012 63)⟩,⟨⟨Z470,Z4961,Z470,Z470⟩,⟨Z1278,Z6436,Z1278,Z1278⟩,Z2232,Z3452⟩,⟨⟨Z575,Z5158,Z575,Z575⟩,⟨(R u29 Z1473 29),(R Z6838 u92 92),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3708⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4364 u62 62) u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z991 20),Z5537,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1749 100),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u120 Z2764 120)⟩,⟨⟨Z332,Z4801,Z332,Z332⟩,⟨Z1164,Z6016,Z1164,Z1164⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7583 u92 92),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u124 (R Z3101 u92 92) 124)⟩,⟨⟨Z499,Z4996,Z499,Z499⟩,⟨Z1327,(R Z6548 u116 116),Z1327,Z1327⟩,(R u100 Z2270 100),Z3519⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5220 u62 62) u126 126),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1496 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R Z2487 u80 80) u104 104),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z745 u16 16),(R (R Z5296 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2518 113)⟩,⟨⟨Z250,(R (R Z4547 u62 62) u126 126),Z250,Z250⟩,⟨(R u20 Z1014 20),(R (R Z5641 u62 62) u126 126),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u100 Z1846 100),(R (R (R (R Z7438 u16 16) u80 80) u92 92) u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u120 Z2881 120)⟩,⟨⟨Z365,Z4850,Z365,Z365⟩,⟨Z1200,(R (R Z6302 u16 16) u80 80),Z1200,Z1200⟩,⟨Z2151,(R (R (R Z7706 u92 92) u104 104) u116 116),Z2151,Z2151⟩,Z3319⟩,⟨⟨Z531,Z5091,Z531,Z531⟩,⟨Z1384,(R Z6742 u116 116),Z1384,Z1384⟩,(R u109 Z2317 109),Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5443,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R Z7127 u92 92),Z1606,Z1606⟩,(R Z2574 u116 116)⟩,⟨⟨Z284,Z4733,Z284,Z284⟩,⟨Z1111,(R (R Z5723 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u109 Z1906 109),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2946⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4919 u62 62) u126 126),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u120 Z1236 120),Z6353,(R u120 Z1236 120),(R u120 Z1236 120)⟩,Z2188,Z3392⟩,⟨⟨Z557,Z5122,Z557,Z557⟩,⟨Z1416,Z6811,Z1416,Z1416⟩,(R u109 Z2364 109),Z3647⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4183 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R (R Z5501 u62 62) u126 126),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2714 113)⟩,⟨⟨Z300,(R (R Z4766 u62 62) u126 126),Z300,Z300⟩,⟨Z1141,Z5960,Z1141,Z1141⟩,⟨(R Z1971 u104 104),(R Z7515 u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z3023 u60 60)⟩,⟨⟨Z476,Z4970,Z476,Z476⟩,⟨(R u93 Z1292 93),(R Z6464 u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2238,Z3458⟩,⟨⟨(R Z586 u16 16),Z5172,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6869 u116 116),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,Z2440,Z3718⟩⟩,⟨⟨⟨Z178,(R (R Z4413 u62 62) u126 126),Z178,Z178⟩,⟨(R u20 Z995 20),Z5566,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u100 Z1753 100),(R (R Z7410 u16 16) u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u120 Z2776 120)⟩,⟨⟨(R u103 Z336 103),Z4808,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1172,Z6052,Z1172,Z1172⟩,⟨Z2045,(R Z7618 u116 116),Z2045,Z2045⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z503,Z5006,Z503,Z503⟩,⟨Z1350,Z6584,Z1350,Z1350⟩,(R u100 Z2277 100),Z3533⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5230,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,(R Z6953 u116 116),Z1500,Z1500⟩,(R u49 Z2495 49),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z692 u16 16),(R (R Z5245 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),(R Z6982 u92 92),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2506 113)⟩,⟨⟨Z194,(R (R Z4464 u62 62) u126 126),Z194,Z194⟩,⟨(R u20 Z1000 20),Z5589,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1765,(R (R Z7421 u16 16) u80 80),Z1765,Z1765⟩,(R u63 Z2805 63)⟩,⟨⟨(R u103 Z344 103),Z4819,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1180,Z6084,Z1180,Z1180⟩,⟨(R u45 Z2084 45),(R (R Z7637 u92 92) u116 116),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z508,(R (R Z5040 u62 62) u126 126),Z508,Z508⟩,⟨(R Z1357 u92 92),(R Z6620 u104 104),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u124 (R u100 Z2285 100) 124),Z3542⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3857,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z771 u80 80),Z5424,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2525 49)⟩,⟨⟨Z262,Z4651,Z262,Z262⟩,⟨(R u29 Z1057 29),Z5658,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z7446 u16 16) u80 80),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R u120 (R (R Z2891 u104 104) u116 116) 120)⟩,⟨⟨(R Z375 u16 16),Z4871,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u20 Z1206 20),(R (R Z6309 u16 16) u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2170,(R Z7754 u116 116),Z2170,Z2170⟩,Z3330⟩,⟨⟨Z543,(R (R Z5100 u62 62) u126 126),Z543,Z543⟩,⟨Z1403,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1403,Z1403⟩,(R u109 Z2322 109),Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4043 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z902,(R (R Z5452 u62 62) u126 126),Z902,Z902⟩,⟨(R Z1631 u16 16),(R (R Z7193 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u49 Z2591 49)⟩,⟨⟨Z289,Z4739,Z289,Z289⟩,⟨Z1120,(R (R Z5741 u62 62) u126 126),Z1120,Z1120⟩,⟨Z1927,(R (R (R Z7478 u16 16) u80 80) u116 116),Z1927,Z1927⟩,Z2982⟩,⟨⟨(R u65 Z434 65),Z4952,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 Z1247 120),Z6404,(R u120 Z1247 120),(R u120 Z1247 120)⟩,Z2205,Z3427⟩,⟨⟨Z562,Z5132,Z562,Z562⟩,⟨Z1425,Z6822,Z1425,Z1425⟩,(R u45 Z2386 45),Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4227,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,Z5525,Z980,Z980⟩,⟨Z1712,(R (R Z7398 u16 16) u80 80),Z1712,Z1712⟩,Z2753⟩,⟨⟨Z317,Z4773,Z317,Z317⟩,⟨Z1146,Z5984,Z1146,Z1146⟩,⟨(R Z1976 u104 104),(R Z7546 u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u124 Z3035 124)⟩,⟨⟨Z489,Z4980,Z489,Z489⟩,⟨Z1309,(R (R Z6504 u92 92) u104 104),Z1309,Z1309⟩,Z2243,Z3465⟩,⟨⟨Z593,Z5208,Z593,Z593⟩,⟨(R u93 Z1488 93),(R (R Z6934 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2459 u16 16) u46 46),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z714,(R (R Z5256 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1529 93),(R Z7012 u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2510 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4507 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1005 20),Z5603,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 (R u100 Z1796 100) 103),(R (R Z7427 u16 16) u80 80),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,(R u120 (R u103 Z2819 103) 120)⟩,⟨⟨Z353,Z4829,Z353,Z353⟩,⟨Z1191,(R Z6148 u116 116),Z1191,Z1191⟩,⟨(R u109 Z2116 109),(R (R Z7661 u104 104) u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u63 Z3274 63)⟩,⟨⟨Z513,Z5061,Z513,Z513⟩,⟨Z1370,(R Z6664 u116 116),Z1370,Z1370⟩,(R u45 Z2306 45),Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z776,Z5431,Z776,Z776⟩,⟨(R u93 Z1580 93),Z7106,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2531 49)⟩,⟨⟨Z267,(R (R Z4685 u62 62) u126 126),Z267,Z267⟩,⟨(R u93 Z1077 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z7454 u16 16) u80 80),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u113 Z2921 113)⟩,⟨⟨Z380,(R (R Z4896 u62 62) u126 126),Z380,Z380⟩,⟨(R u20 Z1213 20),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u20 Z1213 20),(R u20 Z1213 20)⟩,Z2180,Z3339⟩,⟨⟨Z547,Z5108,Z547,Z547⟩,⟨(R Z1408 u92 92),(R (R Z6792 u16 16) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2326 109),Z3619⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4080,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z927,Z5459,Z927,Z927⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z7216 u92 92),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2615 113)⟩,⟨⟨Z293,Z4753,Z293,Z293⟩,⟨Z1131,Z5802,Z1131,Z1131⟩,⟨Z1937,Z7494,Z1937,Z1937⟩,(R Z2997 u126 126)⟩,⟨⟨Z459,Z4957,Z459,Z459⟩,⟨(R u29 Z1260 29),(R Z6420 u104 104),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2215,Z3434⟩,⟨⟨Z567,Z5142,Z567,Z567⟩,⟨(R u29 Z1469 29),(R (R Z6833 u92 92) u116 116),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2409 109),Z3691⟩⟩,⟨⟨⟨Z139,Z4327,Z139,Z139⟩,⟨(R Z986 u84 84),Z5533,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1733 u36 36),(R (R Z7402 u16 16) u80 80),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨Z329,(R (R Z4782 u62 62) u126 126),Z329,Z329⟩,⟨Z1155,(R Z6000 u104 104),Z1155,Z1155⟩,⟨(R u103 Z2022 103),Z7577,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3090 124)⟩,⟨⟨Z496,Z4991,Z496,Z496⟩,⟨Z1321,(R Z6516 u92 92),Z1321,Z1321⟩,(R (R Z2266 u36 36) u60 60),Z3508⟩,⟨⟨(R Z613 u80 80),Z5215,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2484 u80 80),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z721 u80 80),Z5278,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z7053 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2515 113)⟩,⟨⟨Z244,Z4528,Z244,Z244⟩,⟨(R u20 Z1009 20),(R (R Z5623 u62 62) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u100 Z1800 100),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u120 Z2868 120)⟩,⟨⟨Z359,Z4840,Z359,Z359⟩,⟨Z1197,(R (R Z6296 u16 16) u80 80),Z1197,Z1197⟩,⟨Z2133,Z7687,Z2133,Z2133⟩,(R u120 Z3310 120)⟩,⟨⟨Z524,Z5088,Z524,Z524⟩,⟨Z1381,(R (R Z6733 u16 16) u80 80),Z1381,Z1381⟩,(R u109 Z2314 109),Z3578⟩⟩,⟨⟨⟨Z61,Z3883,Z61,Z61⟩,⟨(R u49 (R u1 Z850 1) 49),Z5437,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),(R Z7121 u92 92),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2556 113)⟩,⟨⟨Z281,(R (R Z4702 u62 62) u126 126),Z281,Z281⟩,⟨Z1095,(R (R Z5700 u62 62) u126 126),Z1095,Z1095⟩,⟨(R Z1894 u39 39),(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z400 u80 80),Z4909,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1230,(R (R Z6330 u16 16) u80 80),Z1230,Z1230⟩,Z2185,Z3384⟩,⟨⟨Z554,Z5118,Z554,Z554⟩,⟨Z1412,(R Z6800 u116 116),Z1412,Z1412⟩,(R u109 Z2359 109),Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4116 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z932 u84 84),Z5488,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7242 u92 92) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2682 49)⟩,⟨⟨Z297,Z4759,Z297,Z297⟩,⟨Z1137,(R (R Z5845 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1967,Z7511,Z1967,Z1967⟩,(R u63 Z3016 63)⟩,⟨⟨Z471,(R (R Z4964 u62 62) u126 126),Z471,Z471⟩,⟨(R u93 Z1281 93),(R Z6450 u92 92),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2235,Z3454⟩,⟨⟨Z580,Z5159,Z580,Z580⟩,⟨(R u29 Z1474 29),(R Z6842 u116 116),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2421 109),Z3710⟩⟩,⟨⟨⟨Z172,Z4376,Z172,Z172⟩,⟨(R u20 Z992 20),(R (R Z5540 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1750 100),(R (R Z7406 u16 16) u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2770⟩,⟨⟨(R u103 Z333 103),Z4802,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1167,Z6020,Z1167,Z1167⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7586 u92 92),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u124 (R (R Z3102 u92 92) u116 116) 124)⟩,⟨⟨Z500,(R (R Z5000 u62 62) u126 126),Z500,Z500⟩,⟨Z1328,Z6552,Z1328,Z1328⟩,(R u124 Z2271 124),Z3527⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5224,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1497 93),(R (R Z6945 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2490 49),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z746 u16 16),(R (R Z5301 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z7070 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2521 113)⟩,⟨⟨Z255,(R (R Z4548 u62 62) u126 126),Z255,Z255⟩,⟨(R u20 Z1015 20),(R (R Z5645 u62 62) u126 126),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u100 Z1848 100),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u120 (R (R Z2887 u104 104) u116 116) 120)⟩,⟨⟨Z366,Z4852,Z366,Z366⟩,⟨Z1201,(R (R Z6304 u16 16) u80 80),Z1201,Z1201⟩,⟨(R Z2157 u46 46),(R (R Z7712 u92 92) u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3320⟩,⟨⟨Z536,Z5093,Z536,Z536⟩,⟨Z1385,(R (R Z6779 u16 16) u80 80),Z1385,Z1385⟩,(R u109 Z2318 109),Z3594⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4003,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5445,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1627 u16 16),(R (R Z7188 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2576 49)⟩,⟨⟨Z285,Z4734,Z285,Z285⟩,⟨Z1116,Z5732,Z1116,Z1116⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4925,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u120 Z1237 120),(R Z6358 u92 92),(R u120 Z1237 120),(R u120 Z1237 120)⟩,Z2189,Z3393⟩,⟨⟨Z558,(R (R Z5125 u62 62) u126 126),Z558,Z558⟩,⟨(R u20 Z1418 20),(R Z6812 u116 116),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R Z2381 u126 126),Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4184 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z941 20),Z5512,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7300 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2720 113)⟩,⟨⟨Z302,Z4769,Z302,Z302⟩,⟨Z1142,(R (R Z5970 u16 16) u80 80),Z1142,Z1142⟩,⟨(R Z1972 u104 104),(R (R Z7516 u92 92) u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u124 Z3028 124)⟩,⟨⟨Z477,Z4972,Z477,Z477⟩,⟨(R u93 Z1293 93),(R Z6470 u116 116),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2239,Z3460⟩,⟨⟨(R Z587 u16 16),Z5173,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1484 93),(R Z6873 u116 116),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2452,Z3719⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4415 u62 62) u126 126),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u20 Z996 20),(R (R Z5570 u62 62) u126 126),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u100 Z1754 100),(R (R Z7411 u16 16) u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2779⟩,⟨⟨Z340,(R (R Z4811 u62 62) u126 126),Z340,Z340⟩,⟨Z1173,Z6056,Z1173,Z1173⟩,⟨(R (R (R Z2051 u36 36) u39 39) u56 56),(R Z7622 u116 116),(R (R (R Z2051 u36 36) u39 39) u56 56),(R (R (R Z2051 u36 36) u39 39) u56 56)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z504,Z5007,Z504,Z504⟩,⟨Z1353,(R Z6604 u104 104),Z1353,Z1353⟩,(R u124 Z2278 124),Z3536⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5233 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z6958,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2497 49),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z5247,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1508 29),(R Z6985 u92 92),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2507 113)⟩,⟨⟨(R u1 Z195 1),Z4471,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1002 20),(R (R Z5596 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z7422 u16 16) u80 80),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R u103 Z345 103),Z4821,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1181,Z6120,Z1181,Z1181⟩,⟨Z2107,(R Z7639 u92 92),Z2107,Z2107⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z509,(R (R Z5045 u62 62) u126 126),Z509,Z509⟩,⟨Z1358,(R Z6632 u116 116),Z1358,Z1358⟩,(R u100 Z2286 100),Z3559⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z772 u80 80),Z5425,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z7080 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2526 49)⟩,⟨⟨Z263,(R (R Z4667 u62 62) u126 126),Z263,Z263⟩,⟨Z1065,(R (R Z5661 u62 62) u126 126),Z1065,Z1065⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z7448 u16 16) u80 80),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R u120 (R (R Z2892 u104 104) u116 116) 120)⟩,⟨⟨(R Z377 u16 16),(R (R Z4874 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u20 Z1207 20),(R (R Z6312 u16 16) u80 80),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2171,(R Z7776 u116 116),Z2171,Z2171⟩,Z3333⟩,⟨⟨Z544,Z5103,Z544,Z544⟩,⟨Z1404,(R (R Z6786 u16 16) u80 80),Z1404,Z1404⟩,(R u109 Z2323 109),Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4044 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z903,Z5455,Z903,Z903⟩,⟨(R Z1632 u16 16),(R (R (R Z7194 u16 16) u80 80) u104 104),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2612 113)⟩,⟨⟨Z290,Z4740,Z290,Z290⟩,⟨Z1121,(R (R Z5745 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1928,(R (R Z7481 u16 16) u80 80),Z1928,Z1928⟩,(R u124 Z2986 124)⟩,⟨⟨(R u65 Z441 65),Z4953,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1248 u84 84),(R Z6408 u92 92),(R Z1248 u84 84),(R Z1248 u84 84)⟩,Z2210,Z3430⟩,⟨⟨Z563,(R (R Z5136 u62 62) u126 126),Z563,Z563⟩,⟨(R u20 Z1427 20),(R Z6823 u116 116),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u63 (R u45 Z2394 45) 63),Z3675⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4235,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z983 u84 84),Z5526,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1729,(R (R Z7399 u16 16) u80 80),Z1729,Z1729⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨(R Z322 u39 39),Z4775,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1147,(R Z5986 u92 92),Z1147,Z1147⟩,⟨(R u103 Z2015 103),(R Z7567 u92 92),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z3051 u127 127)⟩,⟨⟨Z491,Z4984,Z491,Z491⟩,⟨Z1310,(R Z6508 u92 92),Z1310,Z1310⟩,Z2246,Z3467⟩,⟨⟨Z595,Z5209,Z595,Z595⟩,⟨(R u93 Z1489 93),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2461 u16 16) u46 46),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z718 u80 80),Z5259,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),(R Z7014 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4508 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1006 20),(R (R Z5606 u62 62) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u103 (R u100 Z1797 100) 103),(R (R (R Z7428 u16 16) u80 80) u116 116),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,(R u120 Z2820 120)⟩,⟨⟨Z354,Z4831,Z354,Z354⟩,⟨Z1193,Z6152,Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R Z7666 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z518,Z5064,Z518,Z518⟩,⟨Z1375,(R (R Z6716 u16 16) u80 80),Z1375,Z1375⟩,(R u45 Z2308 45),Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5432,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R Z7107 u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2553 113)⟩,⟨⟨Z275,(R (R Z4687 u62 62) u126 126),Z275,Z275⟩,⟨(R u93 Z1082 93),Z5687,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R (R Z7459 u16 16) u80 80),Z1871,Z1871⟩,(R u113 Z2927 113)⟩,⟨⟨Z382,Z4904,Z382,Z382⟩,⟨Z1215,(R (R Z6321 u16 16) u80 80),Z1215,Z1215⟩,Z2182,Z3347⟩,⟨⟨Z548,Z5109,Z548,Z548⟩,⟨(R Z1409 u92 92),Z6793,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2328 109),Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4095,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z929,(R (R Z5462 u62 62) u126 126),Z929,Z929⟩,⟨(R Z1656 u80 80),(R Z7227 u92 92),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2616 113)⟩,⟨⟨Z294,Z4755,Z294,Z294⟩,⟨Z1133,(R (R Z5805 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1940,(R Z7495 u116 116),Z1940,Z1940⟩,Z2999⟩,⟨⟨Z465,Z4959,Z465,Z465⟩,⟨(R u29 Z1261 29),(R Z6428 u116 116),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2224,Z3436⟩,⟨⟨Z568,Z5143,Z568,Z568⟩,⟨(R u29 Z1470 29),(R Z6834 u92 92),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3704⟩⟩,⟨⟨⟨Z141,(R (R Z4361 u62 62) u126 126),Z141,Z141⟩,⟨Z988,Z5535,Z988,Z988⟩,⟨(R Z1735 u36 36),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨(R u103 Z330 103),Z4799,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1158,(R Z6006 u116 116),Z1158,Z1158⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7578 u92 92),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨Z497,Z4993,Z497,Z497⟩,⟨Z1322,(R Z6524 u92 92),Z1322,Z1322⟩,(R (R Z2267 u36 36) u60 60),Z3509⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5216,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1494 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2485 u80 80) u104 104),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z722,Z5280,Z722,Z722⟩,⟨Z1553,(R Z7060 u104 104),Z1553,Z1553⟩,(R u113 Z2516 113)⟩,⟨⟨Z247,Z4531,Z247,Z247⟩,⟨(R u20 Z1010 20),Z5632,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u103 Z1808 103),(R (R (R (R Z7436 u16 16) u80 80) u92 92) u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u120 Z2870 120)⟩,⟨⟨Z360,Z4842,Z360,Z360⟩,⟨Z1198,(R (R Z6298 u16 16) u80 80),Z1198,Z1198⟩,⟨Z2136,(R Z7688 u92 92),Z2136,Z2136⟩,Z3317⟩,⟨⟨Z525,Z5089,Z525,Z525⟩,⟨Z1382,Z6734,Z1382,Z1382⟩,(R u109 Z2315 109),Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5438,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z7122 u92 92) u116 116),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2557 113)⟩,⟨⟨Z282,(R (R Z4703 u62 62) u126 126),Z282,Z282⟩,⟨Z1096,Z5718,Z1096,Z1096⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4910,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u120 Z1231 120),(R (R Z6332 u16 16) u80 80),(R u120 Z1231 120),(R u120 Z1231 120)⟩,Z2186,Z3385⟩,⟨⟨Z555,Z5120,Z555,Z555⟩,⟨Z1414,Z6806,Z1414,Z1414⟩,(R u109 Z2360 109),Z3644⟩⟩,⟨⟨⟨Z113,Z4123,Z113,Z113⟩,⟨(R Z933 u84 84),(R (R Z5492 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7293 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2693 49)⟩,⟨⟨Z298,Z4761,Z298,Z298⟩,⟨Z1139,(R (R Z5855 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1968,(R Z7512 u92 92),Z1968,Z1968⟩,(R u63 Z3017 63)⟩,⟨⟨Z472,Z4967,Z472,Z472⟩,⟨(R u93 Z1286 93),(R Z6452 u92 92),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2236,Z3455⟩,⟨⟨Z581,Z5160,Z581,Z581⟩,⟨(R u29 Z1475 29),(R Z6850 u116 116),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3715⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4379,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u20 Z993 20),Z5553,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z1751 100),(R (R Z7407 u16 16) u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u120 Z2772 120)⟩,⟨⟨Z334,Z4804,Z334,Z334⟩,⟨Z1169,Z6032,Z1169,Z1169⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7587 u92 92),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u124 (R (R Z3103 u92 92) u116 116) 124)⟩,⟨⟨Z501,Z5003,Z501,Z501⟩,⟨Z1329,Z6560,Z1329,Z1329⟩,Z2272,Z3528⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5226,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),(R Z6948 u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2491 49),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3843,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z747 u16 16),(R (R Z5305 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,Z2522⟩,⟨⟨Z256,Z4601,Z256,Z256⟩,⟨Z1042,Z5654,Z1042,Z1042⟩,⟨(R u100 Z1853 100),(R (R (R Z7443 u16 16) u80 80) u92 92),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u120 (R Z2888 u116 116) 120)⟩,⟨⟨Z369,Z4854,Z369,Z369⟩,⟨(R u20 Z1202 20),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2158 u46 46),(R (R Z7718 u92 92) u116 116),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3321⟩,⟨⟨Z539,Z5095,Z539,Z539⟩,⟨Z1386,(R (R Z6780 u16 16) u80 80),Z1386,Z1386⟩,(R u109 Z2319 109),Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4007,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,Z5447,Z883,Z883⟩,⟨Z1628,(R (R Z7190 u16 16) u80 80),Z1628,Z1628⟩,(R u49 Z2578 49)⟩,⟨⟨Z286,Z4736,Z286,Z286⟩,⟨Z1117,Z5733,Z1117,Z1117⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7470 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2971 u62 62)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4926,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1241,Z6376,Z1241,Z1241⟩,Z2192,Z3395⟩,⟨⟨Z559,Z5127,Z559,Z559⟩,⟨Z1419,Z6813,Z1419,Z1419⟩,Z2382,Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4200,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z942 20),(R (R Z5519 u62 62) u126 126),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2731⟩,⟨⟨Z305,Z4770,Z305,Z305⟩,⟨Z1143,Z5974,Z1143,Z1143⟩,⟨(R Z1973 u104 104),(R Z7517 u92 92),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u124 Z3029 124)⟩,⟨⟨Z478,Z4973,Z478,Z478⟩,⟨(R u93 Z1299 93),(R Z6472 u116 116),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2240,Z3462⟩,⟨⟨(R Z588 u16 16),(R (R Z5176 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2456 u46 46),Z3722⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4416 u62 62) u126 126),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u20 Z997 20),(R (R Z5575 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1755,(R (R (R Z7412 u16 16) u80 80) u92 92),Z1755,Z1755⟩,(R Z2785 u126 126)⟩,⟨⟨(R u103 Z341 103),Z4814,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1175,(R Z6060 u92 92),Z1175,Z1175⟩,⟨(R (R (R Z2053 u36 36) u39 39) u56 56),(R Z7633 u92 92),(R (R (R Z2053 u36 36) u39 39) u56 56),(R (R (R Z2053 u36 36) u39 39) u56 56)⟩,(R u63 Z3216 63)⟩,⟨⟨Z505,(R (R Z5010 u62 62) u126 126),Z505,Z505⟩,⟨(R Z1354 u92 92),(R (R Z6608 u104 104) u116 116),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u124 (R u100 Z2282 100) 124),Z3538⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5238,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R Z6960 u92 92),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2499 49),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3795,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z5249,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1527 93),(R Z6989 u92 92),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2508 113)⟩,⟨⟨(R u1 Z207 1),Z4487,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u20 Z1003 20),Z5599,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R (R Z7423 u16 16) u80 80) u92 92),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R u120 (R u103 Z2816 103) 120)⟩,⟨⟨(R u103 Z346 103),(R (R Z4824 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1182,(R Z6128 u92 92),Z1182,Z1182⟩,⟨(R u109 Z2110 109),(R Z7641 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z511,(R (R Z5049 u62 62) u126 126),Z511,Z511⟩,⟨(R Z1359 u92 92),Z6644,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u124 Z2287 124),Z3563⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z773 u80 80),Z5426,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z7084 u92 92),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2528 49)⟩,⟨⟨Z264,(R (R Z4668 u62 62) u126 126),Z264,Z264⟩,⟨(R u93 Z1070 93),Z5673,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z7451 u16 16) u80 80),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u49 Z2907 49)⟩,⟨⟨(R Z378 u16 16),(R (R Z4887 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1209,(R (R Z6313 u16 16) u80 80),Z1209,Z1209⟩,⟨Z2177,(R (R Z7807 u104 104) u116 116),Z2177,Z2177⟩,Z3335⟩,⟨⟨Z545,Z5104,Z545,Z545⟩,⟨Z1406,(R (R (R Z6787 u16 16) u80 80) u116 116),Z1406,Z1406⟩,(R u109 Z2324 109),Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,Z5457,Z908,Z908⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z7196 u16 16) u80 80) u116 116),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u113 Z2613 113)⟩,⟨⟨Z291,(R (R Z4749 u62 62) u126 126),Z291,Z291⟩,⟨Z1124,Z5797,Z1124,Z1124⟩,⟨Z1931,(R (R Z7484 u16 16) u80 80),Z1931,Z1931⟩,(R u124 Z2987 124)⟩,⟨⟨(R u65 Z447 65),Z4954,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,Z6409,Z1254,Z1254⟩,Z2211,Z3432⟩,⟨⟨Z564,Z5139,Z564,Z564⟩,⟨(R u20 Z1430 20),(R Z6829 u92 92),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u45 Z2395 45),Z3689⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4247 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z984 u84 84),Z5527,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1730,(R (R (R Z7400 u16 16) u80 80) u92 92),Z1730,Z1730⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨(R Z323 u39 39),Z4777,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1148,(R Z5988 u92 92),Z1148,Z1148⟩,⟨(R u103 Z2016 103),(R Z7572 u116 116),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 Z3079 124)⟩,⟨⟨Z492,Z4985,Z492,Z492⟩,⟨Z1315,(R (R Z6510 u92 92) u116 116),Z1315,Z1315⟩,Z2249,Z3489⟩,⟨⟨Z600,Z5211,Z600,Z600⟩,⟨(R u93 Z1490 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2482 u104 104),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z719 u80 80),Z5262,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),(R Z7015 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u65 Z232 65),Z4519,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1007 20),Z5618,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u103 (R u100 Z1798 100) 103),(R (R Z7432 u16 16) u80 80),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,(R u120 (R u103 Z2823 103) 120)⟩,⟨⟨Z356,(R (R Z4836 u62 62) u126 126),Z356,Z356⟩,⟨Z1195,(R Z6192 u92 92),Z1195,Z1195⟩,⟨(R u109 Z2122 109),(R Z7667 u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z519,Z5067,Z519,Z519⟩,⟨Z1376,Z6718,Z1376,Z1376⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5434,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z7117,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2554 113)⟩,⟨⟨Z276,(R (R Z4688 u62 62) u126 126),Z276,Z276⟩,⟨(R u93 Z1083 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1879 45),(R (R Z7460 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u113 Z2928 113)⟩,⟨⟨Z385,Z4907,Z385,Z385⟩,⟨(R u20 Z1218 20),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u20 Z1218 20),(R u20 Z1218 20)⟩,Z2183,Z3351⟩,⟨⟨Z550,(R (R Z5113 u62 62) u126 126),Z550,Z550⟩,⟨(R Z1410 u92 92),(R Z6795 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2356 109),Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4099,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z930 u84 84),Z5476,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z7238 u92 92),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u113 Z2617 113)⟩,⟨⟨Z295,Z4756,Z295,Z295⟩,⟨Z1134,(R (R Z5809 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1943,(R Z7501 u92 92),Z1943,Z1943⟩,(R u63 Z3011 63)⟩,⟨⟨Z466,Z4960,Z466,Z466⟩,⟨(R u29 Z1267 29),Z6432,(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2229,Z3451⟩,⟨⟨Z569,(R (R Z5146 u62 62) u126 126),Z569,Z569⟩,⟨(R u29 Z1471 29),(R Z6836 u92 92),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u109 Z2412 109),Z3707⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4363 u62 62) u126 126),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z990 20),Z5536,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1736 u36 36),(R (R Z7404 u16 16) u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u120 Z2763 120)⟩,⟨⟨Z331,Z4800,Z331,Z331⟩,⟨Z1161,(R Z6008 u116 116),Z1161,Z1161⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7582 u92 92) u116 116),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩,⟨⟨Z498,Z4995,Z498,Z498⟩,⟨Z1323,(R Z6540 u104 104),Z1323,Z1323⟩,Z2269,Z3512⟩,⟨⟨(R Z615 u92 92),Z5217,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1495 93),(R (R Z6942 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2486 u80 80) u104 104),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z724,(R (R Z5283 u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1554 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2517 113)⟩,⟨⟨Z249,Z4532,Z249,Z249⟩,⟨(R u20 Z1011 20),(R (R Z5636 u62 62) u126 126),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u103 Z1809 103),(R (R (R Z7437 u16 16) u80 80) u92 92),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u120 Z2875 120)⟩,⟨⟨Z363,(R (R Z4847 u62 62) u126 126),Z363,Z363⟩,⟨Z1199,(R (R Z6300 u16 16) u80 80),Z1199,Z1199⟩,⟨Z2150,(R Z7692 u92 92),Z2150,Z2150⟩,Z3318⟩,⟨⟨Z530,Z5090,Z530,Z530⟩,⟨Z1383,(R Z6737 u92 92),Z1383,Z1383⟩,(R u109 Z2316 109),Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5441 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1604 u127 127),(R Z7125 u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2558 113)⟩,⟨⟨Z283,(R (R Z4704 u62 62) u126 126),Z283,Z283⟩,⟨Z1098,Z5719,Z1098,Z1098⟩,⟨(R u109 Z1905 109),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2942⟩,⟨⟨(R Z402 u104 104),Z4915,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1235,Z6349,Z1235,Z1235⟩,Z2187,Z3390⟩,⟨⟨Z556,Z5121,Z556,Z556⟩,⟨(R u20 Z1415 20),(R Z6807 u92 92),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2362 109),Z3645⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4143,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,(R (R Z5497 u62 62) u126 126),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7294 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2708 113)⟩,⟨⟨Z299,Z4763,Z299,Z299⟩,⟨Z1140,Z5956,Z1140,Z1140⟩,⟨Z1969,(R Z7513 u92 92),Z1969,Z1969⟩,(R u63 Z3018 63)⟩,⟨⟨Z475,Z4968,Z475,Z475⟩,⟨(R u93 Z1287 93),Z6456,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2237,Z3456⟩,⟨⟨Z585,(R (R Z5163 u62 62) u126 126),Z585,Z585⟩,⟨(R u29 Z1477 29),(R Z6863 u116 116),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2435,Z3716⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4380,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u20 Z994 20),(R (R Z5557 u62 62) u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u100 Z1752 100),(R (R Z7409 u16 16) u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u120 Z2773 120)⟩,⟨⟨(R u103 Z335 103),Z4806,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1170,Z6049,Z1170,Z1170⟩,⟨(R u103 Z2029 103),(R Z7612 u116 116),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u124 (R (R Z3104 u92 92) u116 116) 124)⟩,⟨⟨Z502,Z5005,Z502,Z502⟩,⟨Z1341,(R Z6572 u104 104),Z1341,Z1341⟩,(R u124 (R u100 Z2276 100) 124),Z3531⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5228,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z6952,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2493 49),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z5419,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2523 49)⟩,⟨⟨Z259,(R (R Z4615 u62 62) u126 126),Z259,Z259⟩,⟨(R u29 Z1044 29),Z5656,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1859 100),(R (R Z7444 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u120 (R (R Z2889 u104 104) u116 116) 120)⟩,⟨⟨Z372,(R (R Z4857 u62 62) u126 126),Z372,Z372⟩,⟨Z1203,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1203,Z1203⟩,⟨(R Z2159 u46 46),(R (R Z7722 u92 92) u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3323⟩,⟨⟨Z541,Z5096,Z541,Z541⟩,⟨Z1400,(R (R Z6781 u16 16) u80 80),Z1400,Z1400⟩,(R u109 Z2320 109),Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4013,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z894 20),Z5448,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1629 u16 16),(R (R (R Z7191 u16 16) u80 80) u92 92),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2579 49)⟩,⟨⟨Z287,Z4737,Z287,Z287⟩,⟨Z1118,(R (R Z5736 u62 62) u126 126),Z1118,Z1118⟩,⟨Z1924,(R (R Z7473 u16 16) u80 80),Z1924,Z1924⟩,(R u124 Z2975 124)⟩,⟨⟨(R u1 Z408 1),Z4930,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u120 Z1242 120),(R Z6378 u116 116),(R u120 Z1242 120),(R u120 Z1242 120)⟩,Z2197,Z3399⟩,⟨⟨Z560,Z5129,Z560,Z560⟩,⟨(R u20 Z1421 20),Z6817,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u45 Z2383 45),Z3665⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4211,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z943 20),Z5521,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7303 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2734⟩,⟨⟨Z308,Z4771,Z308,Z308⟩,⟨Z1144,Z5977,Z1144,Z1144⟩,⟨(R Z1974 u104 104),(R Z7521 u92 92),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u124 Z3033 124)⟩,⟨⟨Z486,(R (R Z4977 u62 62) u126 126),Z486,Z486⟩,⟨Z1304,Z6480,Z1304,Z1304⟩,Z2241,Z3463⟩,⟨⟨(R Z590 u16 16),(R (R Z5181 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2457 u16 16) u46 46),Z3724⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4443,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u20 Z998 20),(R (R Z5579 u62 62) u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1756,(R (R (R Z7415 u16 16) u80 80) u104 104),Z1756,Z1756⟩,Z2787⟩,⟨⟨(R u103 Z342 103),Z4815,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1177,(R Z6072 u104 104),Z1177,Z1177⟩,⟨(R (R (R Z2055 u36 36) u39 39) u56 56),(R (R Z7635 u92 92) u104 104),(R (R (R Z2055 u36 36) u39 39) u56 56),(R (R (R Z2055 u36 36) u39 39) u56 56)⟩,(R u63 Z3219 63)⟩,⟨⟨Z506,Z5023,Z506,Z506⟩,⟨(R Z1355 u92 92),(R Z6612 u104 104),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u100 Z2283 100),Z3539⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5240,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z6970,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2502 49),Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33274 ok33274)
