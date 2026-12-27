import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s27779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 57349) (lf 57349)) (node (lf 12416508041) (lf 100067101294636) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614601) (lf 8560172030501967134728) (lf 114912455614601) (lf 114912455614601)) (lf 16577781959)) (node (node (lf 13490135177) (lf 900805692213452828) (lf 13490135177) (lf 13490135177)) (node (lf 12282405043) (lf 116561118134336) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 1098992668220751892) (lf 15101206733) (lf 15101206733)) (lf 70926084186217)) (node (node (lf 99516339626131) (lf 963882483530252364) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719513) (lf 16845553686) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101239497) (lf 15570960488) (lf 15101239497) (lf 15101239497)) (lf 8657952863)) (node (node (lf 1269907) (lf 94568469331996) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 1130531062973005892) (lf 12819292335) (lf 12819292335)) (lf 193522637217884) (lf 3326245))) (node (node (node (lf 1597579) (lf 3260777) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 8264961095818015064110) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 13959790604) (lf 13758980235) (lf 13758980235)) (lf 1974505)) (node (node (lf 42334217805837) (lf 954849988058832926) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 8855446078252865290324) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 936857584211116054) (lf 16309182611) (lf 16309182611)) (lf 16175145169)) (node (node (lf 1237015) (lf 6346382606463792283672) (lf 1237015) (lf 1237015)) (node (lf 499739) (lf 12349300792) (lf 499739) (lf 499739)) (node (lf 679963) (lf 140753461313646) (lf 679963) (lf 679963)) (lf 3195139)) (node (node (lf 10551960965571011592206) (lf 7527136358968959959068) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 138005085552756) (lf 581699) (lf 581699)) (lf 1990885) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 7379562419573154644020) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 91268994875406) (lf 130306155323589) (lf 130306155323589)) (lf 13429734148748914294828)) (node (node (lf 3154239499) (lf 11678277678) (lf 3154239499) (lf 3154239499)) (node (lf 1499191) (lf 138002669043720) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 135250937036836) (lf 14295802005) (lf 14295802005)) (lf 16443662517)) (node (node (lf 118208171532435) (lf 7084360455804573614104) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 16846274670) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 1044949475108126776) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 1400995) (lf 131951865233436) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 936830095480487944) (lf 125908377247941) (lf 125908377247941)) (lf 7047258181) (lf 3522881))) (node (node (node (lf 4765048839) (lf 702645109250031640) (lf 4765048839) (lf 4765048839)) (node (lf 12953444525) (lf 7527136373262611120182) (lf 12953444525) (lf 12953444525)) (node (lf 16040730823) (lf 101165002326036) (lf 16040730823) (lf 16040730823)) (lf 62129856929839)) (node (node (lf 1543675923) (lf 954868685058244672) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1130494775464869902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038151) (lf 134152767569976) (lf 14967038151) (lf 14967038151)) (lf 17249001717)) (node (node (lf 1261038683667218452) (lf 8855392002071987912728) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12685058205) (lf 138002669289510) (lf 12685058205) (lf 12685058205)) (node (lf 794719) (lf 1062963874557165638) (lf 794719) (lf 794719)) (lf 3391773)) (node (node (lf 1368103) (lf 8265042151815214858270) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 13959757832) (lf 15503794375) (lf 15503794375)) (lf 1892455) (lf 3375437)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908901) (lf 105564659515436) (lf 1908901) (lf 1908901)) (node (lf 14027399365) (lf 1044949471886901256) (lf 14027399365) (lf 14027399365)) (lf 1908841)) (node (node (lf 9597722763) (lf 10940022812) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 112163608428616) (lf 16308953267) (lf 16308953267)) (node (lf 16175079633) (lf 107762206408726) (lf 16175079633) (lf 16175079633)) (lf 132507192107241)) (node (node (lf 99516339658901) (lf 14227767363) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 1130512368188047382) (lf 12953526453) (lf 12953526453)) (node (lf 1745049) (lf 16510484598) (lf 1745049) (lf 1745049)) (lf 1720439936224313406)) (node (node (lf 10478164980977407000588) (lf 95667980976156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 1153059506470518852) (lf 1581121) (lf 1581121)) (lf 17248821469) (lf 3309863))) (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 105564793733166) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 134149814779916) (lf 1679437) (lf 1679437)) (lf 7449960523)) (node (node (lf 112711552835723) (lf 13087522846) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593222676) (lf 131955757547606) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262509879364) (lf 1098992668354969622) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7986913395)) (node (node (lf 47832447000599) (lf 8264843990133075312664) (lf 47832447000599) (lf 47832447000599)) (node (lf 417835) (lf 16845930564) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 9445561718239270469668) (lf 1810635) (lf 1810635)) (lf 3293443)) (node (node (lf 855771350710796430) (lf 105563585773596) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 1130537662458789992) (lf 1630403) (lf 1630403)) (lf 1990887) (lf 3277113))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 11142112669538808283150) (lf 105565196386356) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306960629957) (lf 13959806990) (lf 130306960629957) (lf 130306960629957)) (lf 132507057823949)) (node (node (lf 9961448981879698046982) (lf 954862087988478004) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339772698647) (lf 1130537656016338952) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 108862791794726) (lf 134704470204565) (lf 134704470204565)) (lf 1103514964915290292)) (node (node (lf 118209782210711) (lf 98966247473176) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 16510050422) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 9445777902016500924472) (lf 6241820749) (lf 6241820749)) (lf 3440913)) (node (node (lf 55528894341157) (lf 6715398556030482104350) (lf 55528894341157) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 6789077433839769534472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852564549) (lf 3162439))) (node (node (node (lf 10134610055) (lf 900803493190197272) (lf 10134610055) (lf 10134610055)) (node (lf 16174817455) (lf 8855337975369133785142) (lf 16174817455) (lf 16174817455)) (node (lf 16040730767) (lf 127553281785876) (lf 16040730767) (lf 16040730767)) (lf 7449927727)) (node (node (lf 14161207443) (lf 12886237248) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 9932333076) (lf 1515577) (lf 1515577)) (node (lf 16577650839) (lf 13960249412) (lf 16577650839) (lf 16577650839)) (lf 2023657)) (node (node (lf 10268893333) (lf 123155503644696) (lf 10268893333) (lf 10268893333)) (node (lf 4362592303) (lf 1130537658029604902) (lf 4362592303) (lf 4362592303)) (node (lf 778271) (lf 1153049061915361384) (lf 778271) (lf 778271)) (lf 3522845)) (node (node (lf 10847144912192639614982) (lf 112160789856286) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 134149546344456) (lf 1646665) (lf 1646665)) (lf 7047274535) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 1908873) (lf 8265096202707324796972) (lf 1908873) (lf 1908873)) (node (lf 14027399305) (lf 9003074032256896827400) (lf 14027399305) (lf 14027399305)) (lf 1621353597059760200)) (node (node (lf 13624270987) (lf 783715955963707422) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 131954818023496) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 129752439291926) (lf 1728595) (lf 1728595)) (lf 132507192074449)) (node (node (lf 99516339626117) (lf 14362894422) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515701) (lf 1130534358420930582) (lf 1515701) (lf 1515701)) (node (lf 1008923978503880856) (lf 134155988795496) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 8657838145)) (node (node (lf 103914386137229) (lf 7822230220953321111580) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441222253865320508) (lf 1130534361642156102) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 876645) (lf 3440941))) (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 116559910174766) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249052438445024641036) (lf 936856484028383244) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1941613)) (node (node (lf 112711552966797) (lf 11543273516) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996881045) (lf 1130485978969063432) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509764628) (lf 91270471270436) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16309182643)) (node (node (lf 84023517546404981246148614) (lf 6420241640352802766872) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548459) (lf 1704091) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 8707908129171172032550) (lf 1827019) (lf 1827019)) (lf 3449251)) (node (node (lf 8191210140077751713934) (lf 8265060165114212745244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 1153059509154873452) (lf 46734412161093) (lf 46734412161093)) (lf 1925315) (lf 3506491))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 8265060178308352278580) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707800064226900869260) (lf 134149948997646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1080994218402152652)) (node (node (lf 11745222791) (lf 900819985864613942) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258023) (lf 1130494775330652172) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 134151559610406) (lf 65426780905495) (lf 65426780905495)) (lf 7986798679)) (node (node (lf 7896026202252887867526) (lf 100065759117336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575901) (lf 17181925504) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 8560181070686570725444) (lf 15101305037) (lf 15101305037)) (lf 3277077)) (node (node (lf 12148121765) (lf 98966650126366) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 8707538817509052563464) (lf 1630279) (lf 1630279)) (lf 15638241477) (lf 3375433))) (node (node (node (lf 13355901063) (lf 1008889885857701912) (lf 13355901063) (lf 13355901063)) (node (lf 1974465) (lf 116560447045686) (lf 1974465) (lf 1974465)) (node (lf 16040648847) (lf 140747421515796) (lf 16040648847) (lf 16040648847)) (lf 16175194287)) (node (node (lf 29139004497941) (lf 954873077803057219) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 1130494775867523092) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 135253084520516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007225)) (node (node (lf 12416393365) (lf 6715326497336932417564) (lf 12416393365) (lf 12416393365)) (node (lf 4228309023) (lf 138002669436984) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 9003074085033454960744) (lf 14967038111) (lf 14967038111)) (lf 3473695)) (node (node (lf 100617059360903) (lf 131951999451166) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 7305658325498614562824) (lf 57729259970569) (lf 57729259970569)) (lf 7986798663) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 7181033515) (lf 131952938975276) (lf 7181033515) (lf 7181033515)) (node (lf 5167996939) (lf 90169349013516) (lf 5167996939) (lf 5167996939)) (lf 1908967)) (node (node (lf 5167489029) (lf 864780749256523806) (lf 5167489029) (lf 5167489029)) (node (lf 33538930286629) (lf 123158993305676) (lf 33538930286629) (lf 33538930286629)) (node (lf 16309199059) (lf 936839992024809494) (lf 16309199059) (lf 16309199059)) (lf 16175177961)) (node (node (lf 7822122132367603810436) (lf 15033983072) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515673) (lf 11007123492) (lf 1515673) (lf 1515673)) (node (lf 761883) (lf 134156257230956) (lf 761883) (lf 761883)) (lf 17248821441)) (node (node (lf 990895282651873420) (lf 7084369465202851627036) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17248559293) (lf 127557308317723) (lf 17248559293) (lf 17248559293)) (lf 942147) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 15906218149) (lf 7896026217641687826484) (lf 15906218149) (lf 15906218149)) (node (lf 114912724082885) (lf 9445795892225754628108) (lf 114912724082885) (lf 114912724082885)) (lf 62129722466349)) (node (node (lf 918828892453707914) (lf 918829992434565166) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424759956) (lf 1130494775062216712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 127554355527716) (lf 117112149942421) (lf 117112149942421)) (lf 64328208916533)) (node (node (lf 118208171548823) (lf 7084333434206809341976) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564843) (lf 16846225512) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 9076680890955053170744) (lf 2056403) (lf 2056403)) (lf 3178761)) (node (node (lf 352291) (lf 8855392004271011168284) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 76974940848136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8929278100447367282850) (lf 3408193))) (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (node (lf 16040452239) (lf 116560312827956) (lf 16040452239) (lf 16040452239)) (node (lf 14027415751) (lf 1062963870799069198) (lf 14027415751) (lf 14027415751)) (lf 1067481769849749676)) (node (node (lf 149534520999944) (lf 12214362166) (lf 149534520999944) (lf 149534520999944)) (node (lf 101717107859607) (lf 1130533258238197772) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 108863999754296) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16577880247)) (node (node (lf 13745439023113) (lf 8855337958876459368472) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 1130537657895387172) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 1107999870696734788) (lf 14832738461) (lf 14832738461)) (lf 3424537)) (node (node (lf 99517413499013) (lf 100066161770526) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 91268592222216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16443547845) (lf 3195211))) (node (node (node (lf 4899020807) (lf 711654507528044572) (lf 4899020807) (lf 4899020807)) (node (lf 3557187603) (lf 8855337980866691924032) (lf 3557187603) (lf 3557187603)) (node (lf 1071978771065159822) (lf 9076680871163843870740) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1974385)) (node (node (lf 46732801187861) (lf 13423108168) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 1130534358286712852) (lf 12416639157) (lf 12416639157)) (node (lf 1843415) (lf 129755660517446) (lf 1843415) (lf 1843415)) (lf 1153056760913526968)) (node (node (lf 221203) (lf 6420241642551826022428) (lf 221203) (lf 221203)) (node (lf 516127) (lf 1130537659237564472) (lf 516127) (lf 516127)) (lf 193520556818524) (lf 3195173)) (node (node (lf 15637733541) (lf 8855247897879028072492) (lf 15637733541) (lf 15637733541)) (node (lf 13490512069) (lf 936849886690082824) (lf 13490512069) (lf 13490512069)) (lf 15638257831) (lf 3539287))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 15637733513) (lf 7822284272944942678060) (lf 15637733513) (lf 15637733513)) (node (lf 15638012103) (lf 8707745983091911983112) (lf 15638012103) (lf 15638012103)) (lf 16577781927)) (node (node (lf 900803497552822404) (lf 900827138327379996) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12148170899) (lf 117660629778496) (lf 12148170899) (lf 12148170899)) (node (lf 16174948557) (lf 8707908119275567382548) (lf 16174948557) (lf 16174948557)) (lf 1657395039200723052)) (node (node (lf 117108525670547) (lf 13691543628) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 1130494776001740822) (lf 12953526455) (lf 12953526455)) (node (lf 1843413) (lf 15839395948) (lf 1843413) (lf 1843413)) (lf 1720445434319454270)) (node (node (lf 1269899) (lf 7527055294175667142684) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 1130533261996294212) (lf 12819292319) (lf 12819292319)) (lf 15101321425) (lf 3162407))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 15772016811) (lf 100067235512366) (lf 15772016811) (lf 15772016811)) (node (lf 1925323) (lf 127552744914956) (lf 1925323) (lf 1925323)) (lf 16175145161)) (node (node (lf 81000834017453136196747268) (lf 963877533244899358) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93089501971846011145191444) (lf 123159530176596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 1044949472826425366) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17248952529)) (node (node (lf 30238650343447) (lf 6420169582758764707864) (lf 30238650343447) (lf 30238650343447)) (node (lf 516147) (lf 16845832248) (lf 516147) (lf 516147)) (node (lf 12765570287955020955674) (lf 135256305746036) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3219847)) (node (node (lf 10551960982613777399830) (lf 7822284264148849655836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 138005219770486) (lf 614467) (lf 614467)) (lf 1876163) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3342709) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810471) (lf 7527136372163099492404) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 101164599672846) (lf 114912724033677) (lf 114912724033677)) (lf 132507057873101)) (node (node (lf 2080497671) (lf 13087653934) (lf 2080497671) (lf 2080497671)) (node (lf 31339772796967) (lf 1130531058946473992) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416725) (lf 140748495257636) (lf 16443416725) (lf 16443416725)) (lf 16443547861)) (node (node (lf 118209782145171) (lf 7379508360984463310872) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 16375832692) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 1062963873617641528) (lf 6510321749) (lf 6510321749)) (lf 3326223)) (node (node (lf 1466531) (lf 7527046288075924013086) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 8707529810309797806088) (lf 117111747289221) (lf 117111747289221)) (lf 7047258149) (lf 3547567))) (node (node (node (lf 9597689991) (lf 810731500307120152) (lf 9597689991) (lf 9597689991)) (node (lf 16174669997) (lf 8855301946572114755638) (lf 16174669997) (lf 16174669997)) (node (lf 14027382927) (lf 107762072190996) (lf 14027382927) (lf 14027382927)) (lf 7584211047)) (node (node (lf 5570224147) (lf 963875884313002048) (lf 5570224147) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 138002669092878) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038103) (lf 135252279214136) (lf 14967038103) (lf 14967038103)) (lf 16577896681)) (node (node (lf 1261038683667218440) (lf 116558433779736) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12684992669) (lf 1130531060959739942) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 1107999870830952518) (lf 6510338079) (lf 6510338079)) (lf 3440925)) (node (node (lf 10846928735012479320070) (lf 109961766567966) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503909063) (lf 127552476479496) (lf 15503909063) (lf 15503909063)) (lf 7449944167) (lf 3391821)))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 15637717129) (lf 109962706092076) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035269) (lf 1107999866670202888) (lf 128107132035269) (lf 128107132035269)) (lf 13282160193960349040712)) (node (node (lf 11476770955) (lf 10469531676) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 116561655005256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178579145) (lf 108861718052886) (lf 132505178579145) (lf 132505178579145)) (lf 141303419363565)) (node (node (lf 117108525703317) (lf 14228676692) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288703129) (lf 138002669158422) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843401) (lf 17181573248) (lf 1843401) (lf 1843401)) (lf 2105473)) (node (node (lf 10478164998020038606868) (lf 7084360458003596869660) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187619047702584) (lf 138002669551686) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 17248821457) (lf 3326247))) (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 8265042160611307880494) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 135249326424076) (lf 42336231399437) (lf 42336231399437)) (lf 13355938164705535279146)) (node (node (lf 95118293049477) (lf 783720904101576748) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740181) (lf 131956428636256) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544200348022960848916) (lf 1107999867609726998) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 13651122103080490516530)) (node (node (lf 47830836371475) (lf 85772107743256) (lf 47830836371475) (lf 47830836371475)) (node (lf 11584834534455200006170) (lf 13288128539) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056413) (lf 8707908128071660404772) (lf 2056413) (lf 2056413)) (lf 3318163)) (node (node (lf 999886538786652302) (lf 7822320292945868685340) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663171) (lf 1130538761970434152) (lf 1663171) (lf 1663171)) (lf 1892547) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852390) (lf 7822320306140008218676) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121509793800333) (lf 127552879132686) (lf 121509793800333) (lf 121509793800333)) (lf 132507057823917)) (node (node (lf 10671480971) (lf 12080930868) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508519) (lf 1130538755527983112) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 13960003622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543)) (node (node (lf 118209782145159) (lf 7084369463003828371480) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548349) (lf 16846340214) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 9445795916415010439224) (lf 6241820701) (lf 6241820701)) (lf 3457297)) (node (node (lf 10773348927599370608674) (lf 7379481342685233922078) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412634141899923931268) (lf 7305586267904576503816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852564517) (lf 3260743))) (node (node (node (lf 11208351879) (lf 900827138058944536) (lf 11208351879) (lf 11208351879)) (node (lf 1581229) (lf 109963377180726) (lf 1581229) (lf 1581229)) (node (lf 16040681671) (lf 129752305074196) (lf 16040681671) (lf 16040681671)) (lf 13503521126143666995246)) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 10403086356) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 127556503011396) (lf 118211661586583) (lf 118211661586583)) (lf 2023609)) (node (node (lf 10268893321) (lf 131951596797976) (lf 10268893321) (lf 10268893321)) (node (lf 4362592287) (lf 1130538757541249062) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 1071986467645800556) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 12282355879) (lf 116558836432926) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 135249057988616) (lf 57729259987013) (lf 57729259987013)) (lf 7986864231) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 1044936279761125512) (lf 116559775957036) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8560226109437932765320) (lf 9445795890026731372552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1621357445551800392)) (node (node (lf 7453250302387237781643) (lf 810737553727979550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 8265096220299510841420) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167571) (lf 135249997512726) (lf 5839167571) (lf 5839167571)) (lf 141303419363537)) (node (node (lf 117108525670533) (lf 15033172003) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622745) (lf 1130537656955863062) (lf 12416622745) (lf 12416622745)) (node (lf 778333) (lf 135255500439656) (lf 778333) (lf 778333)) (lf 70926084087873)) (node (node (lf 846763051944411276) (lf 7896017197248293535772) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441222253865320504) (lf 1130537660177088582) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 827459) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 117659421818926) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12249124496039062568972) (lf 1071971069919608844) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 62129722712141)) (node (node (lf 774704907278172292) (lf 13087637548) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322458773) (lf 10402988040) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916741) (lf 101166076067876) (lf 14295916741) (lf 14295916741)) (lf 9224480056519836713138)) (node (node (lf 87421443301523) (lf 6641602569237720039448) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 2056400) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 7305793459875714990136) (lf 2056415) (lf 2056415)) (lf 3482023)) (node (node (lf 1335331) (lf 112160655638556) (lf 1335331) (lf 1335331)) (node (lf 46734143692805) (lf 1130537662861443182) (lf 46734143692805) (lf 46734143692805)) (lf 1925283) (lf 3522875))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1543577607) (lf 1543577607)) (node (lf 11745419407) (lf 112162266251316) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898132620) (lf 135249460641806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1080994218402152620)) (node (node (lf 11745353871) (lf 900827140072210486) (lf 11745353871) (lf 11745353871)) (node (lf 65424633159703) (lf 828739301008433164) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672326) (lf 135251071254566) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 7986798647)) (node (node (lf 7896026205551489900678) (lf 7822284261949826400280) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094074925) (lf 1130504672546062372) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 9445624786226239815748) (lf 15101304989) (lf 15101304989)) (lf 3162391)) (node (node (lf 15369347237) (lf 7084369466302363254814) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 9076473698983914684424) (lf 56630687899719) (lf 56630687899719)) (lf 15638241445) (lf 3424585))) (node (node (node (lf 13356032135) (lf 10939990040) (lf 13356032135) (lf 13356032135)) (node (lf 131954281660588) (lf 117659958689846) (lf 131954281660588) (lf 131954281660588)) (node (lf 1071978771065159878) (lf 936849887495389204) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16040943791)) (node (node (lf 46731190542357) (lf 954873085252239432) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405154423445291032) (lf 1130504671472320532) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101255893) (lf 140750642741316) (lf 15101255893) (lf 15101255893)) (lf 2105577)) (node (node (lf 828746454143238280) (lf 7084261378811794538524) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516151) (lf 1130531062167699512) (lf 516151) (lf 516151)) (lf 1826975) (lf 3490079)) (node (node (lf 127005875364007) (lf 7895990184446622285868) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477220814650114056) (lf 8707610875103090622472) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 7986798631) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 8264952088618760306734) (lf 11745468587) (lf 11745468587)) (node (lf 12175328511995280900106) (lf 91268860657676) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16175145189)) (node (node (lf 3020136461) (lf 864777994370547742) (lf 3020136461) (lf 3020136461)) (node (lf 31339638464533) (lf 131955086458956) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 936849887629606934) (lf 14295916691) (lf 14295916691)) (lf 17248952557)) (node (node (lf 7822230220957885309074) (lf 16107462768) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516157) (lf 16845668388) (lf 516157) (lf 516157)) (node (lf 778315) (lf 135255768875116) (lf 778315) (lf 778315)) (lf 141303419248833)) (node (node (lf 8117414155484147122316) (lf 7822239228152575868956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 138004280246376) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 106994141370981130044981282) (lf 3506479))) (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (node (lf 15906218125) (lf 8264961099116549947444) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082829) (lf 82472901722126) (lf 114912724082829) (lf 114912724082829)) (lf 59930162339885)) (node (node (lf 918828892453707908) (lf 954870335063883822) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002839869819446395028) (lf 1130504670667014152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832804037) (lf 129753378816036) (lf 14832804037) (lf 14832804037)) (lf 1675403390463279156)) (node (node (lf 100615582834823) (lf 7822203197156533583896) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564827) (lf 15838961772) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 936857586492817464) (lf 2056395) (lf 2056395)) (lf 3211529)) (node (node (lf 417827) (lf 116558702215196) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 78074452492296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1876069) (lf 3440961))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 131403384938639) (lf 117659824472116) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730827) (lf 8707908115977032499214) (lf 16040730827) (lf 16040730827)) (lf 1080994217999302828)) (node (node (lf 18253725708) (lf 13087719478) (lf 18253725708) (lf 18253725708)) (node (lf 135801968320663) (lf 1130538755796418572) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134471) (lf 13960151096) (lf 14430134471) (lf 14430134471)) (lf 16577781943)) (node (node (lf 31337759301653) (lf 109961363914776) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559213) (lf 1130504672680280102) (lf 12953559213) (lf 12953559213)) (node (lf 1008927826794610844) (lf 1153035866970521668) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3490073)) (node (node (lf 125906229502117) (lf 7896071241543333707806) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 101164197019656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16443547813) (lf 3244363))) (node (node (node (lf 4899151881) (lf 783715955829489692) (lf 4899151881) (lf 4899151881)) (node (lf 7717953587) (lf 109964048269376) (lf 7717953587) (lf 7717953587)) (node (lf 1071978771065127054) (lf 936857584076898324) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 62129856946281)) (node (node (lf 83418980840614172431630340) (lf 13422362691) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107974297) (lf 1130537656821645332) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101255833) (lf 130855172161606) (lf 15101255833) (lf 15101255833)) (lf 2056435)) (node (node (lf 221195) (lf 6715389547731715719196) (lf 221195) (lf 221195)) (node (lf 12953575607) (lf 1130538758749208632) (lf 12953575607) (lf 12953575607)) (lf 1585337444088922204) (lf 3227941)) (node (node (lf 1515687) (lf 98967589650476) (lf 1515687) (lf 1515687)) (node (lf 128106595147973) (lf 8560117987306438590472) (lf 128106595147973) (lf 128106595147973)) (lf 16577847527) (lf 3359067))))) (node (node (node (node (node (lf 286727) (lf 3375457) (lf 286727) (lf 286727)) (node (lf 1515685) (lf 7896071249239915102252) (lf 1515685) (lf 1515685)) (node (lf 13490512009) (lf 936857583271591944) (lf 13490512009) (lf 13490512009)) (lf 15503777959)) (node (node (lf 1006739467) (lf 918823944650850332) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 123158187999296) (lf 16308936883) (lf 16308936883)) (node (lf 15101206729) (lf 91269531746326) (lf 15101206729) (lf 15101206729)) (lf 1657395039200723048)) (node (node (lf 117110136283283) (lf 13690830915) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515703) (lf 1130504671606538262) (lf 1515703) (lf 1515703)) (node (lf 15101239449) (lf 15973613678) (lf 15101239449) (lf 15101239449)) (lf 1720445434319323198)) (node (node (lf 1286173) (lf 7822203199355556839452) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 1130534361507938372) (lf 12819226783) (lf 12819226783)) (lf 17248821471) (lf 3211559))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 7896071250339426730030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663115) (lf 129751768203276) (lf 1663115) (lf 1663115)) (lf 1908937)) (node (node (lf 95118293049483) (lf 10940039198) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337380) (lf 131955623329876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1062963871335940118) (lf 1744981) (lf 1744981)) (lf 9445818464107210014928)) (node (node (lf 47830836387863) (lf 7084252369413516525592) (lf 47830836387863) (lf 47830836387863)) (node (lf 516139) (lf 13153894427) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 140753863966836) (lf 1827037) (lf 1827037)) (lf 3227907)) (node (node (lf 10551960982613777399822) (lf 7896071240443822080028) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 1130533264412213352) (lf 680003) (lf 680003)) (lf 1876131) (lf 3506487))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 34637770711055) (lf 7822284277342989189172) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301325) (lf 107761669537806) (lf 121510062301325) (lf 121510062301325)) (lf 132507057873069)) (node (node (lf 3154239495) (lf 900818886352986164) (lf 3154239495) (lf 3154239495)) (node (lf 31339772796951) (lf 1130533257969762312) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206597) (lf 101166210285606) (lf 134705007206597) (lf 134705007206597)) (lf 16443547829)) (node (node (lf 100615985488007) (lf 7896017195049270280216) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056363) (lf 16846323828) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 1098992670636671032) (lf 6510321741) (lf 6510321741)) (lf 3375377)) (node (node (lf 1351717) (lf 7822194193255813709854) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 82472499068936) (lf 125907840311429) (lf 125907840311429)) (lf 7852630117) (lf 3195205))) (node (node (node (lf 10134560903) (lf 819738699561877528) (lf 10134560903) (lf 10134560903)) (node (lf 1581231) (lf 105565330604086) (lf 1581231) (lf 1581231)) (node (lf 16040845521) (lf 108861583835156) (lf 16040845521) (lf 16040845521)) (lf 7584210991)) (node (node (lf 10134659219) (lf 1008911876090257472) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1130531059349127182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650887) (lf 140749837434936) (lf 16577650887) (lf 16577650887)) (lf 2023669)) (node (node (lf 1261038683667202056) (lf 8265105198911463276568) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564735) (lf 1130533259983028262) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 1153035867104739398) (lf 778327) (lf 778327)) (lf 3473693)) (node (node (lf 10847144912193109418018) (lf 7822338308443889827870) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14430036103) (lf 129751499767816) (lf 14430036103) (lf 14430036103)) (lf 7986815079) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 1515657) (lf 8265060173910305767468) (lf 1515657) (lf 1515657)) (node (lf 15638012101) (lf 1153035862943989768) (lf 15638012101) (lf 15638012101)) (lf 1621357445551800420)) (node (node (lf 13624254603) (lf 13087506460) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 117661166649416) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 13959872534) (lf 132506252353741) (lf 132506252353741)) (lf 132507192107217)) (node (node (lf 99516071190661) (lf 14362632278) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526453) (lf 1130531059885998102) (lf 12953526453) (lf 12953526453)) (node (lf 1843353) (lf 129757942218856) (lf 1843353) (lf 1843353)) (lf 8657969249)) (node (node (lf 10478164998020038606860) (lf 7379508363183486566428) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806492703664705601592) (lf 1130531063107223622) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1153045214564942032) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (node (lf 11068316684945203691532) (lf 109962840309806) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551661581) (lf 140746884644876) (lf 59928551661581) (lf 59928551661581)) (lf 16040960235)) (node (node (lf 112710479093893) (lf 1080958479508570156) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517816152213) (lf 1130481580922486792) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879316) (lf 1153035863883513878) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16443662547)) (node (node (lf 47830836371463) (lf 6641539518842936737816) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564861) (lf 13288824902) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 9445561719338782097446) (lf 1810587) (lf 1810587)) (lf 3326211)) (node (node (lf 999903581552459926) (lf 109961632350236) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1728707) (lf 1130534364192292972) (lf 1728707) (lf 1728707)) (lf 1892515) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 11142328842320922066958) (lf 109963242962996) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898132676) (lf 129751902421006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057627309)) (node (node (lf 11745222795) (lf 12080144436) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508503) (lf 1130484879725854732) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 129753513033766) (lf 1761367) (lf 1761367)) (lf 7986896983)) (node (node (lf 7895918115861830975622) (lf 8264961083723387158552) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 17180917787) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 9445804923614265196600) (lf 6241755165) (lf 6241755165)) (lf 3490065)) (node (node (lf 10773348923200854310916) (lf 95668115193886) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 936831194992132104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 6778560549) (lf 3293511))) (node (node (node (lf 13355835527) (lf 918823944382414872) (lf 13355835527) (lf 13355835527)) (node (lf 1974445) (lf 7896125297933001785398) (lf 1974445) (lf 1974445)) (node (lf 13624729743) (lf 134150351650836) (lf 13624729743) (lf 13624729743)) (lf 16175194347)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 16845537300) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164759) (lf 129755526299716) (lf 135804116164759) (lf 135804116164759)) (lf 2105589)) (node (node (lf 12416393367) (lf 6346391615862070296604) (lf 12416393367) (lf 12416393367)) (node (lf 532543) (lf 1130511270958104632) (lf 532543) (lf 532543)) (node (lf 15101321375) (lf 1099008065410072684) (lf 15101321375) (lf 15101321375)) (lf 3408159)) (node (node (lf 12282290311) (lf 117658348077086) (lf 12282290311) (lf 12282290311)) (node (lf 40136939708425) (lf 140746616209416) (lf 40136939708425) (lf 40136939708425)) (lf 7449927751) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 117659287601196) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9445804897225986129928) (lf 1663051) (lf 1663051)) (lf 1621357445551784008)) (node (node (lf 1155085) (lf 810734798842003486) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 116561923440716) (lf 29140480991253) (lf 29140480991253)) (node (lf 7718215763) (lf 140747555733526) (lf 7718215763) (lf 7718215763)) (lf 17248952559)) (node (node (lf 117110136348821) (lf 15033720928) (lf 117110136348821) (lf 117110136348821)) (node (lf 1581241) (lf 1130538756467507222) (lf 1581241) (lf 1581241)) (node (lf 761939) (lf 140753058660456) (lf 761939) (lf 761939)) (lf 17248952545)) (node (node (lf 990878240020267148) (lf 8264952078723155656732) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441222253865304120) (lf 1130538759688732742) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 942183) (lf 3506477))) (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 123156980039726) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12249124504285601153036) (lf 1107999866938638348) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 59930564993069)) (node (node (lf 918820095354028164) (lf 810743601377476654) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 6936804533563976614036) (lf 16845438984) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916693) (lf 108862657576996) (lf 14295916693) (lf 14295916693)) (lf 2007157)) (node (node (lf 87421443301511) (lf 6715389545532692463640) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056381) (lf 15570108443) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 936856486981173304) (lf 1826971) (lf 1826971)) (lf 3514795)) (node (node (lf 303139) (lf 7896161312436369653788) (lf 303139) (lf 303139)) (node (lf 55531042086981) (lf 1130538762373087342) (lf 55531042086981) (lf 55531042086981)) (lf 1990851) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 16040452263) (lf 7896161325630509187124) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 140747018862606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8855504637150434525356)) (node (node (lf 783713206178758790) (lf 954863182198366262) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855654) (lf 1130504670935449612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12617996332616565440534) (lf 140748629475366) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 7986667575)) (node (node (lf 7896026205551422750854) (lf 105563317338136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 1130512369127571492) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1044949475913433156) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 12148056197) (lf 7527091324072197799966) (lf 12148056197) (lf 12148056197)) (node (lf 47833655336967) (lf 9445408580458776805384) (lf 47833655336967) (lf 47833655336967)) (lf 15906676933) (lf 3457353))) (node (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 999913480043151502) (lf 7305793440084505690132) (lf 999913480043151502) (lf 999913480043151502)) (lf 16040911023)) (node (node (lf 46732801155093) (lf 963880284506996808) (lf 46732801155093) (lf 46732801155093)) (node (lf 1405158271937331224) (lf 1130512368053829652) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14430150857) (lf 13960265798) (lf 14430150857) (lf 14430150857)) (lf 2105529)) (node (node (lf 237595) (lf 7526983236581629083676) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 1130533261190987832) (lf 4228243487) (lf 4228243487)) (lf 1843297) (lf 3522847)) (node (node (lf 8486322024707295297670) (lf 95669054717996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532526851584983048) (lf 7231952413996934955016) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 6912794663) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 98967723868206) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 101164465455116) (lf 1679563) (lf 1679563)) (lf 1908965)) (node (node (lf 5167620109) (lf 900827138461597726) (lf 5167620109) (lf 5167620109)) (node (lf 64325255864357) (lf 8265105231896812109908) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 936856484699471894) (lf 16309215443) (lf 16309215443)) (lf 16175177937)) (node (node (lf 7822230218758660702340) (lf 16107044931) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499763) (lf 16845684774) (lf 499763) (lf 499763)) (node (lf 778267) (lf 140753327095916) (lf 778267) (lf 778267)) (lf 141303352131776)) (node (node (lf 1302559) (lf 8264961085922410414108) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 138004548681836) (lf 1597507) (lf 1597507)) (lf 1892581) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3178869) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 8855256909476329340980) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 936831195394785294) (lf 112713566560397) (lf 112713566560397)) (lf 13429734148749317144652)) (node (node (lf 1171471) (lf 963865988708352046) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 1130511267736879112) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803989) (lf 130852890460196) (lf 14832803989) (lf 14832803989)) (lf 13724904574675183108148)) (node (node (lf 118207768879239) (lf 95667712540696) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056383) (lf 16846258284) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 8560181064089500958776) (lf 1663131) (lf 1663131)) (lf 3293449)) (node (node (lf 1351843) (lf 117658213859356) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 8707502788712033533960) (lf 117111747322053) (lf 117111747322053)) (lf 7315726437) (lf 3473729))) (node (node (node (lf 2617434119) (lf 117660831105059) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 123157382692916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415695) (lf 82473304375316) (lf 14027415695) (lf 14027415695)) (lf 1957999)) (node (node (lf 18253725704) (lf 900825489529700416) (lf 18253725704) (lf 18253725704)) (node (lf 7010591510958326464662) (lf 10403037198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650899) (lf 127555697705016) (lf 16577650899) (lf 16577650899)) (lf 16577650871)) (node (node (lf 31337759301641) (lf 7822338305145354944536) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559197) (lf 1130511269750145062) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 8707908145663846449220) (lf 1826911) (lf 1826911)) (lf 3522841)) (node (node (lf 125906229436549) (lf 8855301933377975222302) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504384708614) (lf 107761266884616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15369543845) (lf 3293515))) (node (node (node (lf 9740205143286557491204) (lf 819740898585133084) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3691405331) (lf 7822338327135587500096) (lf 3691405331) (lf 3691405331)) (node (lf 1071978770662473870) (lf 1044949472692207636) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 70926084202605)) (node (node (lf 86321931657363) (lf 13423370312) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639157) (lf 1130538756333289492) (lf 12416639157) (lf 12416639157)) (node (lf 1761481) (lf 135253218738246) (lf 1761481) (lf 1761481)) (lf 2056427)) (node (node (lf 1286299) (lf 7822194192156302082076) (lf 1286299) (lf 1286299)) (node (lf 12953575599) (lf 1130512371275055172) (lf 12953575599) (lf 12953575599)) (lf 1585337444088922204) (lf 3260709)) (node (node (lf 1368201) (lf 7084369473998944649260) (lf 1368201) (lf 1368201)) (node (lf 110514274869385) (lf 9445561702846107680776) (lf 110514274869385) (lf 110514274869385)) (lf 16040911047) (lf 3391835))))) (node (node (node (node (node (lf 548871) (lf 3408225) (lf 548871) (lf 548871)) (node (lf 1351817) (lf 8855301941074556616748) (lf 1351817) (lf 1351817)) (node (lf 128106595147913) (lf 8560181037701221892104) (lf 128106595147913) (lf 128106595147913)) (lf 9076870068535266164902)) (node (node (lf 5033517067) (lf 918820090991370268) (lf 5033517067) (lf 5033517067)) (node (lf 12282388627) (lf 131954281152576) (lf 12282388627) (lf 12282388627)) (node (lf 16174948553) (lf 101165136543766) (lf 16174948553) (lf 16174948553)) (lf 1657395039200706664)) (node (node (lf 86321931657349) (lf 13691805772) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639129) (lf 1130511268676403222) (lf 12416639129) (lf 12416639129)) (node (lf 1745097) (lf 16376266868) (lf 1745097) (lf 1745097)) (lf 1720445433782452286)) (node (node (lf 10478020865789331144716) (lf 7895990175650529263644) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864796144030826654) (lf 1130538759554515012) (lf 864796144030826654) (lf 864796144030826654)) (lf 15101305041) (lf 3260711))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 8265006131814288850990) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 130851279847436) (lf 15772246155) (lf 15772246155)) (lf 7449976939)) (node (node (lf 112710479093899) (lf 10603749406) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337364) (lf 123159664394326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1071971070590697494) (lf 64327135043605) (lf 64327135043605)) (lf 1990771)) (node (node (lf 47830433718279) (lf 7379400274593406222360) (lf 47830433718279) (lf 47830433718279)) (node (lf 516123) (lf 13154607172) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 140753998184566) (lf 1810643) (lf 1810643)) (lf 3285391)) (node (node (lf 86441664369572064459407374) (lf 8265006121918684200988) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 1130534363923857512) (lf 1614019) (lf 1614019)) (lf 1925351) (lf 3178809))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 8265006135112823734324) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 108861181181966) (lf 130306155323533) (lf 130306155323533)) (lf 130307900154029)) (node (node (lf 3154370575) (lf 918833290969448500) (lf 3154370575) (lf 3154370575)) (node (lf 65424767508531) (lf 1130534357481406472) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510330671253) (lf 107763280150566) (lf 121510330671253) (lf 121510330671253)) (lf 16443416757)) (node (node (lf 118208171532423) (lf 8264952076524132401176) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056347) (lf 16509747227) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 1153035866165215288) (lf 6510321693) (lf 6510321693)) (lf 3408145)) (node (node (lf 29140078338053) (lf 94568603549726) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670172896167502018) (lf 6124994647185017716744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315693605) (lf 3293509))) (node (node (node (lf 13355786375) (lf 864780748853870616) (lf 13355786375) (lf 13355786375)) (node (lf 1974447) (lf 8265042165009354391606) (lf 1974447) (lf 1974447)) (node (lf 14966988943) (lf 13959856148) (lf 14966988943) (lf 14966988943)) (lf 7449960495)) (node (node (lf 14161191059) (lf 12885426211) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1130485979774369812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430036119) (lf 108864805060676) (lf 14430036119) (lf 14430036119)) (lf 2105591)) (node (node (lf 84122774184073) (lf 117657945423896) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592311) (lf 1130534359494672422) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1108013065641574504) (lf 6376054815) (lf 6376054815)) (lf 3490077)) (node (node (lf 10847144907794593103878) (lf 7896125284738862252062) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 130851011411976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7047274567) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 1908921) (lf 112161729380396) (lf 1908921) (lf 1908921)) (node (lf 13490495625) (lf 8781713103371979554824) (lf 13490495625) (lf 13490495625)) (lf 13282160193960349040712)) (node (node (lf 11476787339) (lf 774708756708950046) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 123158724870216) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069898653896) (lf 127553416003606) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16175194349)) (node (node (lf 117110136316053) (lf 14362001475) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 1130533258909286422) (lf 12416622745) (lf 12416622745)) (node (lf 1646745) (lf 130857453863016) (lf 1646745) (lf 1646745)) (lf 8657969217)) (node (node (lf 85837127663780156267462668) (lf 7527082315773431414812) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601592) (lf 1130533262130511942) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 843877) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 112161863598126) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12249124504285601153092) (lf 9445561705045130936332) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 9224444023324234301610)) (node (node (lf 112711552835717) (lf 11544059948) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447573) (lf 1130484879457419272) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308434414017740820) (lf 8707908120375079010326) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577880275)) (node (node (lf 47832447049751) (lf 86871619387416) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548467) (lf 16845946950) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1062963872409681958) (lf 1827027) (lf 1827027)) (lf 3350935)) (node (node (lf 999903581552459918) (lf 7822338307344378200092) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 1130537662727225452) (lf 1613893) (lf 1613893)) (lf 1990891) (lf 3473723))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 7822338320538517733428) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8117504253868195217548) (lf 130851414065166) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130307497500845)) (node (node (lf 10671480967) (lf 864791188510081078) (lf 10671480967) (lf 10671480967)) (node (lf 30239992635415) (lf 16845471756) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 130853024677926) (lf 65426781003799) (lf 65426781003799)) (lf 7986896951)) (node (node (lf 7896026205551489900690) (lf 8855256894083166552088) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575917) (lf 17181139072) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 936857587298123844) (lf 15101305045) (lf 15101305045)) (lf 3522833)) (node (node (lf 10773348927598900822020) (lf 8264952079822667284510) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 8559964864919107715080) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443580645) (lf 3342663))) (node (node (node (lf 11208417415) (lf 918817891968114712) (lf 11208417415) (lf 11208417415)) (node (lf 16174817453) (lf 112162400469046) (lf 16174817453) (lf 16174817453)) (node (lf 14966907023) (lf 135249863294996) (lf 14966907023) (lf 14966907023)) (lf 16175194343)) (node (node (lf 29139004465171) (lf 918844280247222339) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953558553) (lf 1130493676355878932) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 130855037943876) (lf 135804116066455) (lf 135804116066455)) (lf 2007273)) (node (node (lf 10268876937) (lf 6420178592157042720796) (lf 10268876937) (lf 10268876937)) (node (lf 4228309039) (lf 1130512370469748792) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 8781713156148537688168) (lf 1827031) (lf 1827031)) (lf 3440927)) (node (node (lf 15503646887) (lf 123155906297886) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 8707601867903835865096) (lf 57729259986953) (lf 57729259986953)) (lf 7449927719) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 123156845821996) (lf 3154485291) (lf 3154485291)) (node (lf 7181279307) (lf 7231790286609372577804) (lf 7181279307) (lf 7181279307)) (lf 132506789404873)) (node (node (lf 3020005381) (lf 819741998096760862) (lf 3020005381) (lf 3020005381)) (node (lf 64324987412517) (lf 117661435084876) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 7305658333195195957270) (lf 14430150867) (lf 14430150867)) (lf 16175194321)) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526425) (lf 1153059503383511062) (lf 12953526425) (lf 12953526425)) (node (lf 761931) (lf 130857722298476) (lf 761931) (lf 761931)) (lf 17248952513)) (node (node (lf 990895282651873428) (lf 98966515908636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17248559295) (lf 1153059506604736582) (lf 17248559295) (lf 17248559295)) (lf 843843) (lf 3359023))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 11611185293) (lf 131953073193006) (lf 11611185293) (lf 11611185293)) (node (lf 12249124504285601103884) (lf 1153035863212425228) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 62129722662989)) (node (node (lf 918828891447050372) (lf 878307492130979886) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 1130493675550572552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 13959987236) (lf 134704470319301) (lf 134704470319301)) (lf 64329148440629)) (node (node (lf 100615985504407) (lf 94568200896536) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564851) (lf 15570526312) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 8560172056890246201400) (lf 1728715) (lf 1728715)) (lf 3547567)) (node (node (lf 319523) (lf 8265096193911231774748) (lf 319523) (lf 319523)) (node (lf 46734412128261) (lf 1130538762775740532) (lf 46734412128261) (lf 46734412128261)) (lf 1990819) (lf 3375425))) (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (node (lf 16040583343) (lf 8265096207105371308084) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898083468) (lf 9445561706144642564110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1080994218401956012)) (node (node (lf 1006739465) (lf 12215148598) (lf 1006739465) (lf 1006739465)) (node (lf 93696104730989123407855638) (lf 1130531059214909452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672278) (lf 107764488110136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16577880279)) (node (node (lf 1253401) (lf 7822320290746845429784) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 1130533259848810532) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1062963874422947908) (lf 14832803997) (lf 14832803997)) (lf 3408153)) (node (node (lf 15369412773) (lf 8264961087021922041886) (lf 15369412773) (lf 15369412773)) (node (lf 12027736550504451858498) (lf 90169080578056) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 15906676901) (lf 3539273))) (node (node (node (lf 1677795335) (lf 13087473688) (lf 1677795335) (lf 1677795335)) (node (lf 3691421747) (lf 131953610063926) (lf 3691421747) (lf 3691421747)) (node (lf 1071971074081079438) (lf 936856484565254164) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1080995317913796782)) (node (node (lf 29139004465157) (lf 13422362659) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288719541) (lf 1130533258775068692) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761493) (lf 127556637229126) (lf 1761493) (lf 1761493)) (lf 1908921)) (node (node (lf 253979) (lf 86871887822876) (lf 253979) (lf 253979)) (node (lf 516143) (lf 1130534360702631992) (lf 516143) (lf 516143)) (lf 1585337444088922204) (lf 3178789)) (node (node (lf 1368229) (lf 8264952087519248678956) (lf 1368229) (lf 1368229)) (node (lf 114912455614661) (lf 7305739390291907379208) (lf 114912455614661) (lf 114912455614661)) (lf 15638257863) (lf 3490135)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 7084369475098456277038) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 108861046964236) (lf 15772262603) (lf 15772262603)) (lf 16175145161)) (node (node (lf 5167751181) (lf 918821190502998046) (lf 5167751181) (lf 5167751181)) (node (lf 64325255864341) (lf 117661971955796) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 8707745990788493377558) (lf 14430134419) (lf 14430134419)) (lf 17248952553)) (node (node (lf 7822230220957885309060) (lf 16107724912) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499755) (lf 12348489755) (lf 499755) (lf 499755)) (node (lf 680011) (lf 135255903092846) (lf 680011) (lf 680011)) (lf 3187075)) (node (node (lf 10551816850382935736334) (lf 100066027552796) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 565315) (lf 138004682899566) (lf 565315) (lf 565315)) (lf 1925349) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 100067638165556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 90169483231246) (lf 121510062301381) (lf 121510062301381)) (lf 13429734148749316948012)) (node (node (lf 2080497675) (lf 11677319203) (lf 2080497675) (lf 2080497675)) (node (lf 9002857885867424645268) (lf 1130512367248523272) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416773) (lf 134151425392676) (lf 16443416773) (lf 16443416773)) (lf 16443662549)) (node (node (lf 100615985488019) (lf 6715425574329711493144) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 15973179502) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 9445624779629170049080) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326217)) (node (node (lf 1368227) (lf 123155772080156) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 81372987424776) (lf 125907840344261) (lf 125907840344261)) (lf 7852597349) (lf 3506497))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (node (lf 1433773) (lf 131953475846196) (lf 1433773) (lf 1433773)) (node (lf 14966988999) (lf 936831195797438484) (lf 14966988999) (lf 14966988999)) (lf 7584211051)) (node (node (lf 18253709320) (lf 918839888039215168) (lf 18253709320) (lf 18253709320)) (node (lf 9076653869361651925158) (lf 16845488142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134423) (lf 129754720993336) (lf 14430134423) (lf 14430134423)) (lf 1112522164304265398)) (node (node (lf 31337759285257) (lf 112160387203096) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 1130512369261789222) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 1044949476047650886) (lf 6510338135) (lf 6510338135)) (lf 3375389)) (node (node (lf 8412526040113556504708) (lf 105563719991326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 108860778528776) (lf 14430052551) (lf 14430052551)) (lf 9003074085041038983332) (lf 3342667))) (node (node (node (lf 10268778629) (lf 864780749122306076) (lf 10268778629) (lf 10268778629)) (node (lf 7717969971) (lf 112163071557696) (lf 7717969971) (lf 7717969971)) (node (lf 14027432137) (lf 1062963871201722388) (lf 14027432137) (lf 14027432137)) (lf 70926084202601)) (node (node (lf 99516071190675) (lf 954875276826345539) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526455) (lf 10403102742) (lf 12953526455) (lf 12953526455)) (node (lf 1761433) (lf 140750776959046) (lf 1761433) (lf 1761433)) (lf 8658018415)) (node (node (lf 1302683) (lf 8264916049926136627228) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 138002669535300) (lf 12953575583) (lf 12953575583)) (lf 193522637217886) (lf 3309861)) (node (node (lf 1908903) (lf 7822239236948668891180) (lf 1908903) (lf 1908903)) (node (lf 14027399367) (lf 936856483759947784) (lf 14027399367) (lf 14027399367)) (lf 16040911015) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p27779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f271cc5e900ba07a2417c1b701c2056c16481e902621e1c3aac82f0ea90afe0ea811705770afc19782ba9c6f122471ac56b0b1938ce5248153869a0d3c4fd414f82a6005c0a74e31977e2fa41508bd69c5f0dac716c5630a2d38ae20e84748cb700740538daa8caf196c2cf86568f2720e43c94e29832a03946d5409188f611cc04880d49c4f179c3084e25842e093a711c5dd03bd12e625c853e9c4317fc31686769c3f02240594e1d8196009a70dc38105b93866072814c9c2f16742cf86769b3b36741274e158c221c7e38f881c839b06d401a822b0399384e072811c8f0318440da822b006a1e02708c08901a9383e2b7853e9c1b022405b4db782fe36dc29f4e0b837e07d630181f49c13149429484729c0f216c3d9c32b0f861eca42ac2d710aa1e8e42387a2835f0e140d7419982fa0662702c4990d6520fe425883e9c07070410e80269c0306dc6ffc2cb03d137f639c871f8e3e1f241ec4dfb803216e26fcc5f507b30e841ec425784ae19da6fbc3a100c20f6a6fac281069137ce02581189be3368439c4def81d2137c2514ded896637123bcc77910961cea6f5cda1103937365bc829b15f51fae42387ea9b8b0e9c2078da780820f32683c5b90df61abc29f43b9873e0ee260bc0350076305a664c8490f91312e0da81cc8d5b1bec3564c47883a113a356c6ad0a7d30ee14d85c3006e073a3d3c2f30f0621243d34add81ca046205dc1390ae206c205cc0b9001a02ea3d4c3831b4d1d660bb83710246068a28bc57d072210de406880f0f7d06b60bf81ac886710cc28b84368e4f150c2bb472389ae1cc43b7411f950a1c3c555411b8236003c08f472180960f22262c0090e461c8221dc08d087602da16cc57d0e0e01e66c68804809f211c3ac40078ba20f1a002c05300aa015c028807900ee001c16c8cf5188e322c6648253009e178400242f58b860732002c1ff19ee001400081f703f632d466c85c305e9013e02781ff19ee06fc002800103f607d466c81f705b632d467e85c30bca0bd6308881f10421c8c39387790f52073417a822704560e2467c869d04e50b66029805105b232342318c3a85b3015c02882d9098a31246e68d04898b0b64028846308c2313a16cc07900aa01440278005000213146248ccb04a607fc6e58d0105b207dc2f18cdb196e170c6e2861119d2207c3918779039e0a3414d829d18ce341c072804b099205a408e44c580aa01442628add03fe118c62544c580f201540288add0752013c3028463098a311627383e6898b0fdc6228dc503ee30fa25bc4b7098a14fa6f4c5e30cfe184a6f1c2890691375e2aa84529ba70a0416f4c85990a0352663c04b0239321600e814c9883212440e4adf82fa375a2fcc82f0f51001e029805500a2013c16085f9000e30ec64282531b9517e6160807900aa015c028804f000a000467a8c471992094c0df81f50b3a169c2f085ff0bf207dc67d8cf7196a170c6e286111ba6207c3918779039a089c1158de319f1001e02a8051000e332c56ec463188113ae21f853e800f0b04028804f1b96001c1298c48800f013c1608dcb0c0a0ea403c805500a237a466383f707ce15bc27784eb08b2118c2308c5303fe099c12f8adf15ba313c625853f087e001c62685d50cb537a6160804f1b9601e4028825504a607fc0fb8c4f1896371461f4de7874e06f402680269bcb125c29f4de388821a7432a44498baa11241e34de18aaa14fa420cddd0c211cae39588409bbf116422f84eb0a7d37766ed881e9027177402683ca800f17ac00380050b7a189c308881d0e3e204c367859a9bb7212c3bc4dd984ce123a6e2c5e30b8200140008dc50c22027c3c0c825039a1cbe39787808127060c0494dd78a7e0cd40cd4dd58aa21074240844e9b9f1c3450c47378eea15f439b88108ed7373c3b54cc7988a094c6634dd399ce372c6634dd1837e07d26c0c5531b01373e42888048207044c0818026832f155c0cb4dcd88d211c467a41af8ae605fc06981ae9b9305f46e44dcb837e18140fa4741908a1d026e2c5e31b89371e0be8dc68ea320bc3a847c590961f123f8c8510fe11fde3b088068f1f21343c747f5901e1fda398c7310fe91e963fb880f0f4937262ac8dc786ba06626c1c5591b05371600380010b820ee43088dc38f8a212c40f484f8c5a194a41bc683109e214441947338e6620da6e0c2e7067e09726dfc0ad033136f60e081c3069136a61b38da89b771ee43b0c84d0ec11d363df80db0e6b1cd43a64db9869e282a6dbc0e903591e76426879c9b6b0eac1d6853e9b67124c26b4db18502086c1af83489b5f0d846d6c109072936ae0cc819506c204726d4c27705ad369e0bf8137035936962ec83cc9b471ddc6d0c8490f050e3642d838d0f831cdc3e04d9f8e3e204c2cd4d9d8e0e215c3ccc8390f311e5e42887969b3703940134d9982fe06ba6cbc1d5042536560bb836b072206946c9c7b71b2321443b54d8f90b21dce40787729b1b21444274d8b865e0b7a6c4c59b103a21244094d878722361642788510f6d360e0be80b11b030d8c0cc4d7f86d235f61a881750722026c3df818d1af71cd43b34d7982ea026c0c680db1aef1d844268746832f05f40858196872b05f40cb4393872a0c6c1c94d7582ea151c1a8818a8b0305dc2b1836b034515fe2c085130afd35ce17783670725) (q (ReplayFast.packedGroup 6 0x383a77cc5551d493bde7688776908330ec2e188409deb376c0e7477d8ae606b23a8c7510ef93b361648ecc9de70424778c3611ddf15641ca47a18bd23b3a22bc7a105ad1146228852908ad3bb6292847284b7096c2ff8dd09dd7009c09f80d4897b0e0c17044b5897a12d23d6c7930f593ba62bd87db100d3b9e0728cc69dcb0a0415a4223844616e2297c52f0a6e11e2771c3d108ed3b862d386509dbf022c1124edd9b86182a76dc37f10953b662ac8ebc9daf1d846ba4e6380ba398a76ac62d0d1e19da769c81d1da333246fc4ecf8b821842766c5c103d13b2e08280ea9d9316fc3084ec78b920eea762c12907b53b0e40e8da11ce9209626083cc8e871d0c4124ec18ba20f2a75fc5310b193af61ae83949d770dfc0d44eb9870606a2730c2c91cc1185614180ea8c2715640ca458f8c2a163c3094eb78ada06aa75ac5d51d4913262648da49d67019c42244218842024a6e0c3811b813ac62b981aa9d5f1ca43c44e9f801e39fe03288509ca317a40f34e478b82183a722c5fd07cd39062ea83ca9c7f03944284e298c3a1ba437786b30b7137c6032816b010536fe21280269b5715b46cc4da98aa606526bcc56b1c5521460a68151109b0e0c425c5731b31211e30283e6908b17dc1f344c79b6a131a41dc0691c8120e62f48e3e905301546f8482787de391240dc17d1c5120660be8daa902f0d5c6bc48158bd23a7a2f6c5ed10291e9e02a87a6901f0e9c728480d80aa20a23e6c0610f99200e1d08e469003018473f42f5836a0bd20c5c1750315067e0bb819e834b05dc0d247ff8ab236fa0e5c1b50395073e0da81ce831b05d40c6418f82ea063a0c3c175030d06260ba81888f870bac6d441a782ee069a0d1c177034506860bb81a083c706dc0f143db87420f6a0f3c1b703cd07960db81e487bb0e841ee47758f861dd23b4c7c30ed11d763e1875c8e9f1f0c3a747b5901e20323adc80f0eb51cb63da872c8e871ed43a147af90061eba394c8030e511f9641c87e48fab20e43ea474b90721d2a3e9c8470fa51f6e42687da8e4b213439247e3909a1f8a315c8510c551f7642887dc8f3f21443cf47d9908a1f623d8c84b0f611aae41d86aa8c57209c315459b9036166a3fec8190b351fee40b859a8a47200429147df8ffe148a3eec7fb0a451f6e3fe852288371f7c20d47d98fb6106a3d8c7d908351ebe3ee841a86571ec419547ad8f5e0caa392c7ad0655002639280088e531ca4004472d8e5a0022733c5af0ca521260be88489c7b01c471e4e2380c2399a702c1bd1c4537be37d8e04839b171c0e643ad875a37ba6fcc0611bf1305e01b8c16817705fc05d4721874e1c82224c3a70891001e1d380069b0305f46c040eb830203aa359c6fb0d6508960e08224832705f40c9419582fa06520cdc17d0335077e0de81de87930e9c1e443cf874e0f3a317c6fd0c5d0f9e1d483e68517070c14544a3875a128a0d5c17f035506c60bf81b0835305fc0d443cb874e0f2a1e3c3a7078d3a0e3008e829b9701cc6e54813874e204a728c44307950f5e2f383a11ca20f5a756c133004d3aae182814e83d317a40db8e9d03d13aa629484789883007405942e5880a0ea427282e48f07179c3c18c411c4d36c61c08db08ecf1d9c195880f0f611f2640385788f171ed43c54783836e0e843c187c903d20f6c16084cd02a13a9e21084529d4b10742294ea39bd6183a750c5e70e3d0b662b082d89d3f37fc74ecdeb0c213a6e2e085e71c293a6629b84f09d2f15cc74ac41d08e5196e2ac865a9d2712a4748c8070fd321343f44e8f837e084a746cdbb0715131e356853f01d2128a25cc4c709713a2e0db824703cd0eee1cf83ba9ceb06dc0f44e63836e17a473a4815836e20541238e629bfb179c6fe41f580de06fc16d81f49d13179c1ec4e87819a009a622c071188912d625a853e9d0b11bc29f4e83875201c427783e6905f0174417482982be0a7c3d3447b909620a223bc4770a6211ea35ec5c9094e1af23d3c2cb0f4e37fa416c845105939962e88e649d031e2c35e87b5108539962608e648f5721443d5832a9cff0b247334e7d82de39ee01f80829cc301847308e669cf31b741714e7780c237fc730ce610f150f361d383cc9093155c0ca475390921d4a73ac2c903d10aae15782ab06911cfe02b873f00f9395e20e84789bff06dc6ff4c458bee0ea42018c448f9b0e841698e471cce395c3e6444b889610f429f48158bda0f623e3c84b102a166a395c72b0f8d39ce0db80551bff17cc6ff4e718c5a1952737c39f00620eea732c3a71cc939b63b0876c9cd7088c1a44e69836e17cc16981e89ccb012c7324e67836e17d40f44e65881a0f32731c7cd1cae079a39fc73f1cc31ed43e78df89cbf20743084e5d90461842724ce490f1538e6164829f0f4e38e272dc00b0036176425f83cc9cb3130408c4e5790061e2272ac5310899394e2d7867689c716f430844df89c6137c29f4e518c22393e664881c9b4f0ea41fe8da69c9b176425f8dc49b4b0e9c6d2400380a604c4001807c9c970b4c71c4e498f6a20943064e478be213441ed4e459c4e015c411807d0e7b200c39e42e58c02019c1f342e385c60cdc1724e43807a383261dc1b5187538e60db8e389c83054400780829c7f06dc16581e91bd6184a71ec5b50b52311271dc00b029937c60db81e71be2) (ReplayFast.packedGroup 6 0x3c4a3ecc3a30fb11ec61d187b088370e8c20d47af87461eba71cc15b1c7141361ab8fd6a08f15a48264f4786e63d1a817c56b208d3f9e2a8902e9e1300ec7844183808a060a79bc0611e6d3b1e0388fe6807300e47634f4b8aae3d2a412c04b10493c660388f189007017c401505986fe36aa3ffc17d0ffd40fe1ae8196908f15cc81f423d8bae08f2039c073108d38160268e04a0af0dfc7e35055833613246aa50538a8a15f27ebc54d1fad41462a68e8d1fad413e1ca81990112040a7f8c281022a3fc2826c3790e09412e0f58e1a9e8f15947a350498db21b6c7ea5047883a120423c5045869e0e2a6c4c6391b11410e2a58d5ea08315a46c88d8d03460b3438250298a9a40a281fc38501a606c281ec711207715842bd4eb59d6a113a81cc55f0a8e15ea75cc1491d711c8e39181a285a3363438387030a3a0b443d55037834a2fc406e50358ace04940d150338af601e43825031826e0e0c16e502f883a12042294e0b80d6382a813d02708f140b602584b91ed140ae2418ea4a05302740c650279c2201b4239502586ce085c1c5832b20470b0c124423d808a08f40ef5021883a14fc21f8478a03f00bc2e188269ca3015472843bb807617341dd501d8aaa107424b415580e23a0c0aa501b8542073a7f6c5d51fd9406610282b882ab139c0aa4ea39d46079a80bc47f1c55405616481e8830705f40c1823d016517b603085eca02700ec2e68c4a9bf7006c6fd4f018b9a3c02808c7770ea604c2807c5c1077105b61fb816ca01b0fdc22088129cb3012c72c472b8e561af2805c25308f92cde0c08183166d40262d3865281f7172c15080fa8ef31de461d4feb8bb23faa803cda318950f661f683d8a00b14f40be852d030602e405980470899400e2b481a4a003364c1c74fff8f720e2a7fec7930f7939660c0817d1cb12cde2d185a5004d2c9e59b8b269ff70ea42394ff981e62baa7fbc18103060e9c02080269feb16cc32c4ff38dba0b827f5c4091fd52cb659383ed16593fc617e82b89fa301247e84fef8c4a23f27f6c40908823fae25f83c69fd306040be8049023105b62ea816c9fcf06040bf84e702993f962f286109fc71754204816d88820f2a0aac18106760d040bf814d02aa05b416f4fe18cf618323bfc77f03992cde59683eb166d3f7e21683f107711dfe3bf873d1e693f762b182349fb70ea423e4fd986d60e3a0d0c12503413f5e050818c9fab190c32485b88f471e8c3dd4fd38a8e3d320a3c141028e009a7e8c2b31f553f3e1d383ab0899362631d86351b113f361c18571029206b27e5c5471abd3f261c1813703513f1e2b8813903593eee20e8fbb08993f162a38d5f1f871fdc2be4fc18ed615fa7dfc57f01b63ef63a788109f77176426483cd1f7302b40cd42358e6e0692118c235063e08c27dbcd8d1b220de47cd81a50cba3ed605e847c9d3315bc74c847c9ce3120c72b4d5f86ae026c0c64d55883a1152604cd5518120fb46af468d8d1a39c27d9c1ed05c536266c4860e9f63124c2564faf82120aea7d6c34f1ef93eae2ed81de9f5315bc1f2847c9f2f0d847cb4fa780da0f9a7d2c1eb05c53e8e2a98dae9f430f947154f9f862e3e02185c35906160e6a7cece83108e0b7a7cdc3790ad21c1a7ccc42501253e5e08481929ca716a47294f958d5e128a7c9c35907353e467c5824e9f1f0df47c6c30d07353e2e3b9879a9f130d747a94f8786b23cf27c2c7171ea53e0e2a98e369f030d741cd4f7f87a211f27bec21704653dee2a98f729ef310742264f778cba1c1a325c1f11c35191632586450b713dd61b687049ee71c5471b4f578fea135a41ac8370d06146c7ab88349ee30a047b7c1d105693db633287069ed70a0415c45318a62114a7b4c5d507993d9e365812105c53d960f682dc9ec71e9416b4f618aa60e523f7c7690fdd3d7e08482b89ebb074415b4f5b87c616e27acc665106d19462d086508e37154c38d4837906e1c1a7abc7e308691c6e38d8e369eab15b43d44e078daa09dc7034f5386f60c0c1cd49cb86ee0de44e54f5186f21c147a7cd8f03493d36078818a9e9704541ca4e079c0e1c227a4c5531d793d1e36a87049e8b09dc3d547f58fea21623abc7610ead19462d786509e87048436582e09e83154c6e34f3f8aa6066279ec37b06020e6a79dc09f018e3ce60d28c9781b62fc63a587709797325c5e5806100be2f1a5e5cc9717e201745e54c9780a6015402b8c969d67101c7594d9b80d2366a79bc5f503cd096e035825a9e6b001403e4ec7894e3b1a799c031104d3cc62ee8409101d3cbe2f486109e5b1edc1c84f178bba3c5a795c5711b313ca63f984d29e4f011c1e4482587f22092792c5bf1e4700b40af88269e43177402683ce9e3f00c403e4f1d8a7e3c6e07384a29e33139c1fc88469e2f01341e64f1588b2138627084db0a7d03ee07d81ce9cbb1cf472e4f13848e3942788c15900f93c3e26087209e1b12ec259845d08ce14fa785c5d10816203a264c04b0991203e023880e9d0b11b47424f07853a3c1a784c5cd07713c1e2e581ce9e0b107c317475185020b8207dc75101f53c0e2f781e69dbb3b741dc4f0180720a6c0e74eff80ba0b2473a4e1580c217a42e083eb1c291f7e3f587de9c1f00ec1f58e0f039d3bf677a881e9df70a041c082e09c1f376c40f8e2687af170c1eb4497892e))) (q (q (ReplayFast.packedGroup 6 0xd9c177838e84470d7c1b6826d023e25fc14081d105f20adc15a80ed137e0d441c886c70f722a8c3b0822292ff02ec136811f0e3a25a453a82ef06223392494ca9313dd19060a8828301ca0ad231fc39307220d4449482ef1339164614182b68a4319947c8451d866e0a0c70e8d98867f197486542c5891e351a121ce8d030d088e2a5818a833f19042c8863e8183090c38140bb86da245448c80bb02fa0d8408482c5142e0d3c8708313033e0a047af82b50d8a1b040e280c1146a0e040f986fd0b4e088a060c21701821e34116419f81760b1450b834f14ea0cfc08f862104ce29d450b834f06da28d410b851d13de05dc54980c7033d147650b8a35042e29d41898361021243841a7836d1b5a3d2c29285291546147482284ff154e14843a2878d045a071415a83371b32209e05e80da84b7372c12d84728a431fc46c68a17042e0db42b286d509261c2432e8521017a06ac23e812107a21362290c7f10f2e092416484d68a3b085c1a7836d02ae1edc3dc87bd0fe21e3c3a58fad045a171c0e282b504ea0cdc3928fc71b3206b428e8521166a2ba455380bd024200dc36a80d9104e136219fc36d21c90b1618980bb02120d847b882c4858f0a046d883810dfa07ca162c313017604241b08a7504da2aac08f81d1056a0cdc19f8283058a097c51a42c59232245433290e30e8a20cc3418631047e025405280ab01b6009c05e80c713de04d40d440bb86da26fc1a8831301760b14163811f07221edc84f8d911b1a27bc2b4904703461b2c0908fa48e0315bc03942c784ce02ea162c0bb137e0d441b68a7504ce047c87240bb937e3dbc50b809b06260d441b68a35042e02ec14080c10ebe1e345089043045a436c55140c19b221e5c54990bf13dd02ee1b689bf1ede28d450b835102ea29d406080bb13de421c54980c7214d02ee1b689bf1afe285c10b831306a20cb485580bb15460b0e363810f057502ee50b8217137e0d440ba836d20861d7c3b08d7b0f2e1fc43d587b9204a25fc05e82c3058a0b1c05d824b154e1c046d950ab8136071411687950a1235ec13ed043154503061b689bf142e085c04d831306a205d448b8913215625fc86b90d90ebe1d946bd87970f561d2c3c9902504fa09fc1618fad045a0304062824b0b8e19a433387fd0e5200bc06f50d7813605d486b822d038a0ad415d82750d8e1eac551875f2085435e0ba878d0f2a1eac6bd827520860ae43638aa2a157026c0ba87b70f721eac3b0878f04ea2844855822c9edf3dbc86b826d0e3a047c86050d79ede0c4c4df835106da29d486b90e7023e0e443db8d8d1e8e2a9c09c89ef20823392873c2631edd435e7b790bb84c61c727b7c35f062626fc1a88919122a0db451a90d7050242dc85d89ef15261db43b090d91edd435e4df835106da435c1c8826d023d435e53a87b71b1a09b408f90d6a1cb0e443db90e39b1a435e7a390d6a1c3025404f819b21bf156454c4133826638720cfc19f214f429c3b850dd8d8a075c15d4d7f942e085c04d835106260e446bf87b90a961d843c78aa3142208b486dc6c721894366076810f0316152c55150d789fe2a9a7fecffd1f5943568509028a1a7075415a50d183aa0aea867c1c5056d2846076810f0316061c2a5809b1421421e8438a75137e28d450b89ef06a2085c0cfc0c7033d25fe1c5904506a225fa866c3512051432e05e8e70a193411c863cd8f03453d0e8238f430345430e2b98671218543160e282baa187034c73842cf83860b3a09cc139108d43065a78b511b6114c62928530a17f0e0c818813703c2092405e81a8a17b15046d750bb82fe0e0c09b82e120d642e637e821f069142de1af81db0d8a0ada0cfc1771b221e5c0cf87aaa16b15bc7384a938ad22a4a168c2d1049542ce0d58ead826a3ab2847c0b1211d3a1e04a8e86a1631ad482d50af8c421a9270ec0cf1c39090e194824305a942b61ba81a49d0f0d84084908e81a303447434fb982223ee2855c1c5056941ee063837520f542a63c98764a14f1dcc3cc87b720494296708800b1c19428e0808111004d42866dd8390a13f04dc42343bd8aaa0ef284ecd930721426e0a381ac9fd30ae415b8fe9069142662ac9078a12f0cfc19882b69fb70eac7ed5095835a36dc0a85093850a1aca395c72b00711d6e3ad87bea123108c31742cf8506009a0cfc249059e067a847c5590335401608080268a7b14b429e900508a5422e1ca908b0331088e6de8223069142360228e1ea10f0da4843508b808602da844c199072a010c706508786ce2882842c28506912a4e06381a4936f26dc8148a92a1070d246de821f0b713fee1d58ffaa10340043ac507f803a05421dec3bd089941f60478224a09f155c8274f05843e3c1283dc567034941e623f8ea4a0ef0e0c1a44f4b86c23d2a83ac12f0ace068a839c537089941c61af81150162066a837c65d049541b61df85de83e716e483581f305bd41ae36c86db0b7141a612787970f6d419e336866f0b71419614084bca0c70d841ca50618ade11e279dc3751e75417e1bb8f588eff00d43bf4e0f8b9a383a74dc3eb1d35196e006865a9fe31b1c7f84f6d86ee3db275ac41d1d6941762af8db29fcb16fc7f2501b8b96406a1ecc05707b106862b381a09ea315a47a84f5f86c23d7a7a6c3551e993cd60158f34a0b70d7c7ae4f1380aa) (ReplayFast.packedGroup 6 0x418a88ec1bd03860ada883c09f01b5437e81286db04fe0d840be8085146a245448c8a17042e0ddc2b98717150a02ec4b48f4b1546441c54c855909061ffc32d906321be040470e802700e238aa883c70b010a285c1a783910f721fa43c7809f0a9208b40e2910714ea0a047e682b7056a2a9c889c6b501da3ec2883c2ef0d46336a7adc47908ee108c7ad4b3587062cd286fc1011c3a06aa868ca350ef70ddc3bd89eea16b02f432e90b49e8715a41bc8d911b1a3d0a862c2b50bb60ae2775c6cb09e11e461c182de8db73bac8128a350f22021413990d1017609fc7d6837706c2245448c8a170a3a085c1a786db056e0ae41c58b1f02021ee48628e1d040e310c06b8bdaa1a33bac542451d8ae614727d6c36102220aec02281928db725a448c89150ae60d841778a750c420a047f886f9056e0ae436e86db0db201240eb81010a2216e48338e1d090e108c23c479580e205423c8c0851dd609cc51a827f1e9602147759025142e449c1b08915123225a455190d10d8a2a1448c891506ee1ad40428a99013e15242b9911d21be42bc31886591f5a108c3c887950f1e11e43f587350f7202f482280d905de057c53a8fb11f9a2a9a868c5590ffe43441ca50df8a92121c547807b0762037c3a387e30fd210c428f84a8a1a3040489240a38706028a83bc28120ed409681289eea18b1e3c8628724a04b021451a837704fe285c06383611526325c04a809f21be06620d0cd9103413bae138827f06c243ec0428521942e28d44f78aab042e0ddc063852115252fc65f880d89bcf0db41c84c2781723092472d0a9046509fe13f89be85a30ddc3cb82d08f1b0434868427f810a309c1c4827311ca02148848c27146a0e2405d836906a2021450b82170f1a364448c891502ea0a3454987ab13de09d40bf8573204a0cb419a8d9921b206b405e80cb04fe357c826827d030e150454c901d01da10742419095057636dc7758de7008a311a77cc4831df1309e8838a848f1b0d5c3af878d030e309c116502586ae0adc15c81c501da4092060c36f1b1a1e7c06087aaa21b041415c50cf842e08b2862c275219e08b2812d10d030d309e07690c4936f011c70f4929842e0d5c0ba87250eda24a2472c9bf2226021450b8a3511ca26dc13948e581360d5c0ba828d04fe1b1c13e427f86ee085c3af87650ec235ec3cb87ab0e961e4c3dc824f049206ec06c8233045a19a433380550b8e00bc0e787771b4239d413f902511ca367a4dbc0bd2226449c51a80c713de15cc6cc832d066e3ac436389b7037a004456e82b4936f1b1c05e8085142e28d406389ef0ae636641b2833d1d6205fc04d8357223e26dc61387610f720e44542511f8ae6120c88f83a91c55309e36380b90ab636d488e8c27048e1bfc60d81f51855449e05d8a84a24b387488f512386ee1994127512186fe366288cc5550899444e4df9107946a441c885821701362aac1bb86652226093c3cb910ea227444c88c4c39955602e432b8a990c7230e288fc573223a39c2889c37f2225447636286c120cd446e2b98e70a20f441c88c41b18ae205240d8510786fe441a88cca35010a0ddc88489ef222f031c64b9002a22b15cc3d45113817a212a4dbc357208626da888cd8d1b59443e3a280daa047408c549510da15208b2811c76d0ee21c943cc9022a217021450b5109942e026c4df510786b21c5c1cd4fb58fc61d2c21a80db082a3ed2882cdbb071d440e2478d0aa203124c391c5670e4520d61bb866510691d5e3ab8164a1fb152c87e4135826a3ac287fc54b06a243f6079818aa1f70dfc1cd45ff8bfe19da864c6cb0242432287cc09d031143de0528092a1cb43943b750f5824a2f12879ce1d1d6143c61f084768daf127436b86c1212543be32290910b7143b636a812917a5431e1bc8569218e3e6a875ccd505963392874c3eb1809439e14082dca1cb013c0b150e387622f72870c57321b1436e0948c92a1b306b40348d98a1af0d7c08880ab0325432e6c68f46a17f38740d450ab8a4a14a423e50a7883a11f2843c3df20e315bc2394fc7807a020a7c8c55720e13dc600680d49ecb128c29f4d8f8ace0de47a3812f218d0f5e1ba83d69a7f0ab41a441338ae606b40998d989a5b0d7c0ec8111056934a603281508ef70f5c55547418e160e6a213c00f02a10216042826b1509088e1f48610810b0c4404241cb8c121a12042c38904da047c1c4825f146a0da41368aab1232245405d8969044605f41af808505de29d4140905b216e1b040e5838313de0f5e3328a931b1e3e6a0e5d0b90b7241ac0f782de814705147b24085871209b455583930f6e1e5c12f8a3506d2074448c8915017625a4111835f01460a0482d90b7056a1b040888101010a01d403d8a8f0c4a084c0f081ed03de380c01385b9014a109c04980bd0cca0942051c38904da0e4c3db8d8d04be074405d896914ea021403a807b151e18941098dcb0e3a3d1c6948d4907ae34fa042c38904da0e4c3de874b03a2088c0c28227051a3dc45fe8d29042207f46a48d2d0b8617a40e5877b1bb61d0440f861107d2037c06e8d47010a00d4247842901453dc61c4826d0e393dbe10c8d9e9b5b15947b64d7f824236ca16ac7970f3e092c37f82d4966b1b740a482e095d304840d64a118ad21d624cec0b10ab23a92163c281216e36c437d82c692ff)) (q (ReplayFast.packedGroup 6 0x28d40428a5d0a420e2408f83930cca1ef439981cb054b18c434141cb8a420d341c4811f06da0e4c3db8d8d0cca1c0c7b685130f7a1ccc3dc879d018209cc1b181b1039608141528a7505a21b4c36781b9042a086411f8095153220d4399874b122e2a644b4863701be1a146cf807b1cbd0a963db8363016208fc10a82d114e9072e1138d4b055229d413b81cb05490aa61b1908f016203b40e582a8836314840428a5d0712047c182836d069a0e443db90d1070606c451a42a58d96352437c85e50d6a0a9c152803705ea376c40f84e307d20b12154cc2f0ab2352c3658d490df216f42f286b520aa0aa41f48780a21f44f47e341359c3a04d40135109893e03ac1a1853e9a0f180468345218a4209c454248558e121b2c42a50d5842e0d4c3924a67882239f24a6c94d00f6299a864c305209542a6006801d02393dbe27e848e8a4303047b78521150937061c081eb06f215a482590c905bd213e427862d1b81148613582650a413f5e35686c89edf2a147a2c35d06fe3abe18a839a9d53195c68e8b4d9532285c31c8aaa840308045f64aa1860a0b7a3d1c2eb0f45215e00f801901a90ca6194827510ae092216bc2ed05ad2a761b78f448ef70de489d46b385120b7a31fc5251d51100620080828943128435941398dce1bb435940c18182097c09c43258aca44aa060ca351542030409c826d0712047c3bd427d86a24352060ca35064a030438e826d027103065508eaf04fa0c9409c80c104da18fa438c2eb14e918fe13e8085137e297408f835107221ee43b087b71b1a452428484ff1539030609c826d023e18fc3db8139044e26fc042835114ba2d340428f2d19ca08340fd8205041e2fb466a8cc31a2a06dc02a85e9005e170c62587771bb6368440f8e750c2209dc060807b0f561b3c4388f6e95430c945424a9d954236b454e4f2d94ba25a41788a849d5f28d40428a5d064a0ddc09c826d023e0c144df838306aa2a140d88f2c90ab0ca413a88549b83167433b432584d604e207bc12901ed093614382e083630ddc3cb8d8d1556370433281b1029202f419281e1049937065558dad154d275e1d089d69b2b04940b04c398e9a0e4a510c36d0ad21c3c6ca8391017a1edc6c88d8d0346411c7cd81210d9619746e047ad89061a922fbc5f70b710a4614d82910f5a08b2128c35304a124a67be90a91fad09f61bb8373144104e609c9109137e285c13e914f13de021452e8375042e0d5c54989290eda1d843c78187139f0a54116427d827227bc4e78273150a0dac50b89bf06ae442408f871d0ad20e445a78c3916a236543db87b9017a36446c687610346411c7cd827d02421b2c32e901d154e04bc53a8def83d637024e7c13913de44244e7914a93af01847578f36939f031c413d10f1b22185a125c9cf05d6275a09cc24b221226fc50b8139150a0d5c0ba808514ba0db44138a7504ee0bac6f787b70f56085c8a74827950a0db41ab8175010a29748a6904505e225a4413914f84ce28d2413c08514ba085c413878f0e5a1c92413c13707061d1c41381a88273285c12589bf221204e28a6c357010a29743dc876104fa061c078850912d104e65558a8506ae021452e811f06da40943db87b91b1a1d846af81870a2603c47b68969146a427c09c8a749bdf0d9c822424b937e44241258a751bde452c50b808514ba0d540ba8217229a415c5538e0786de19942b28e06a29b0dbc50b821714ba09dc1aa817512d203c43b38186849726fc884824aa297099451a424b862a285c1328a35049637be1388aaa84a31d7c3b287ab0f261cb2125c217010a29741aa817506fe1994125875f221e061c05e80f11f9225a2125c3771b1a1e5c3d5824b04ea078459a825105bd215616f81e104951cb6194828f045903de1b986d510aa3d1a077c0ef01ee1cb23e1c6b50df11afe14486bf1bdd0c961718e7904a31b2c55385650e1109361288325049904e608f8f4702722a9a3d1c7c30f460e2a8a4c3550a9603e40c5514786ce0e3a83ac37120e9451602280430569450e0798bbea033406415e4427a27a109c05b51418016046289fc2b900920ada89ec015001602da89cc021002602ca801c56906f2068a7f9c3792081185e1bc900284ff121c30b83e10825021613f81af010902ee03d80dc810b021417e9138810b09fc89c8381050244f454280bb12d227bc1b58085142e3fcc3db902504ce047a7f9c569150a0dac6c8903503463fcc5535139a27a2a1405d896913de0dac0428a17069e29d41779139071544f6132827e9fe704847f9513b871e44e66c98a10a26f195c68e51358442029c210513386ce0e2a898c4470cad44be0a2864a83bb04440ee82ba9e9f3e6c1bc85691e9d44b62eb8652a2571b54384512985021b1436081f29cd71bf473546738ce619d42dc5127a23e387a892c145027e009a842c6fb2109447e0218045057537962aa8de4a21714a4212908a84ff0c4413f51079ffa40927dcc55906c23ee286fc49f0a7d434e1b0811121a541be6c29025869e0e42802c09f0c72152441a485783c20b723cdc1e120dd1cd63b7804f02c11b6e7a5836102fa156477987ff0cb6401213fca3504fe1b6c385902521be1c741bf83612216085c2b981ad1b3202f4065891512322aac1bb8665049e1e6c3cc873510ae441c6d68a99154e1ffc0a35005a00a) (ReplayFast.packedGroup 6 0x1c41f34bf7802a002c0594bf58ac63f0a53ecf170425281623b90f107f2272410f49fd97ea0fac5fb49db9a6e0fb469e49c98d8a076c2ef421f8b72087c87744238ac2145a087c3510a2d041634a800d020a1a8c23b41058dea108c27b86c7001a15cc738810f020a27243518478939314dc29489c8820b04140388eb0939344c426549838b3a0f9a087c50708450416087810510a23ac2211c573001a15d418886950d3e1a8c23c853708461b9c3769093035e15cc23c842508ee3f6c2ad8e8f0426365c0eb8f5b21661442211c57308f2108c29b8fdb21e21b9c3769093130606f40eb85b8930715cc4c149a19cbe21624c1cd99129b0cdc19682b68ab7372c75c807288df15fc21b83928697007400780b6857f10b461041d981ce0462006c695001906861b682d8801b09b40064117875214cc29d8472801b099c00686c70e2e045c188870b1e96449c34d8ef91e9602f4895850909ee068423789c6822f0c4400685730d8e0afc08b86a31ff5045e1af81d9056e0aec0e181170a3907661af80cf019606f40ec8e1d059e443215fc6a3001a1b1c1888f4b224e0afc2aa869b20550afe2b98ffb001a1b1c1888f4b0e2e033c06580d3017a1c2c34f8e8f057e0b3c70e849b020a3b2c15c9125028e0d2c2ad462f82fe41da006c26d0019128678b823708a10e1e8518394821b0d440c6408f8a8a150c53e400d811e0034189869b0d46128420e83870c5e13fc37682bb224e0434228902b079a38242ce8fa68c5f0d842ac8fbb1f5d156e2bf88110f8220146c6855b08df15fc40887c108de3efa2adcde713fa3d1c502446f813611ba28cc5431215003604784a1083a120c34d869f0622156c133800c870f3c5c8a5908d08a1003629e894d001a0e1c0358e1101aa114432d83cd023243721c3c213070e14622adc41d0ae6034c0678ffb08e63a3c36d85191b963f3403945199b2e084c70f8f1708a11286351808f06220ab431086790d36099c28c90a50941146618885730a320c4415684a08a3302e470683612216434c6cb84730502372a25ec0571d3512866828be1184233a46808d03005610b41f885e31c8e370c807446f813e260c4d0836920490f3e1a78de6870f3c5c8a542ad90260f1c39085d90575044608883c8850717441e6408f84da188c243870b04e21a6c133808f1c12104c1d383110a1e13f437386ed09420ab42508e1f20f23c841e782bb0426167408c8add00d6374414184bd12990ab670480bd06c211bc8318199011238348a6841d019e01ac23983870426336c299855d055a3fa410a85190ab616be2a18a808ab744ec4e489d30daa276a28cc36d0ab614642a189eb142628c4538834f2045156e89d8517069e271a250c1d500960aea237c281056e07dc1718069190904e66c99024811f099c34d82710c46121c38583d1075211b4237806d07c20f7c188850f07f21b9c37681391b96365c10981bd03ae023c70f84510aea023c2ad909b017a44ec59882850b5e277c70e84a10b721bf43178339212916be83f9032811f453404780cb21220e1c2d741398dda1b9c188870b050232140df81f7212e0adc15d85df21220cb41a5836101da16e4170909b0272048424890330ac215ec40288070fe21d8426a818b134940ce2b0836d0a2d321616f82e3070632124fec9fd14c2027c7df4f518a8e15142a189ae939315848198f5106ee0dcc4e445af8b5e16e27b2c561206504461b08111008e064a142c28306860a147b2514d86c20b3c15c82b7037a428a8a5c559089944ee1bc8fdc9d1f06f4747513190260aea49cc09d12d906862b18fdd046a0dd42bd8a25127206844024ecb85063b2a7fac5a51fe944ae2a3854513650036006800b01a9420e1af9082a1a31fa4254509b8a8e150c4dd508f996608ac66f50858baa0f1a83fc351069e260283ecc491842035c5f050558ed6068a39bc5630e6e068a4bac09f013625d2820c05d202903fe08680ff1c393e4e1f385a909453dc62a289e89e5b0d3c4574ea98a8a29fa72fc7b50af926763268483133939461f384728b5f0d840be85af20fa4212703c3751fb937ee1b49025138d35362a28543152908d62b1836b0469352e3da857e9a9301ec1f94d478abe134a62bc01520fd069e2b3812f034d30be8268dbb204924a6050863912512ff61ba90348e6b049439a903495d309dc86a487190ae21c42dc4a938b72004c0ef4a2180c63dc404149f7862243724b2c0ab020e064a3d1c3670f45253600e801701a921c66fd802101a920d60d7827285a3156408382d08f030e347a346378ae62ba2184c2171c0d0a461848f9284a315c484d418f82ea0944148818e8a430d8c847432586fe1df2125c3730649072e063903683630ddc54940c1839606c429080850182097c1c4811f06da054c1c887b7035e092c8208a74818314841c4811f039606c412f83930f6e363455586371d520904060817d0ab2339418c820d040a083c5f68cc31a2a2d4466a85e90b8639446d0881d0c220fa403d83ef129a33fc7a3841d09c2259231bc25f04aa094c0fd81ff03fa353462b8d4917fa035c33d8d47185e44c46a542d1815a0652154c34d069e27da0e5c08514ba14840d88aab03d60d3451081af13dd06c60d8852103960c641548085058b21c452e42a98712047c67241cb8a420e240428f2d1556)))) (q (q (q (ReplayFast.packedGroup 6 0x2d745af900d16c90bce40e8821104636842fc873d1ce62c0c02982cd02ba0bcc583828d1c0a2d72278c0030f0e0d0c19e82dd147209b42788b670d2e2d82278ca391006179402a8e73107236841f483f107de207430685bb09e20a343d3815d16221a5c58544f18dfa1bec0de84f11c0a2a4c2fe8b849473200c5588ad90b7a2c3c51c8b6495b31794306881d1b4229a47398b0916cd29a65348055102929a658182cd02ba29a4287894e9007179433c8ab115b22d945818b670b7a014c0ae8b090c2220744118cc90e7a200c5838ada96130fc41f78adb8f9a2d7a56cc6791562179402a8dff1b42207451c8b11161e138c1f883ef0f9a2c22558c6fd15b528e602a8dff1b4220743c4873d0bca05743d3828d1472205403e8f3509c616ec01481df047208dc56c4a3982ba1e9c14680551bfe1e2439e8b0707d20fbc27887cd170a3c5c85284bf15f238e45d947cd8bfa424485044f18d9614cc29c84f116fa3c5c25284c1097e28e23c3c209040e2b0c55c8ab10bd21e1c5c68b13158e17f455f87cd09a22c5a5c6ce4b1b42207402e85e9040e20e430683e90b8216fc55e8ac9162b12fc78b4b138dfa19e433d8ac515b708e489647879c96368440e85e9040e1bf437d81bd21222af42e090610c1a2afc56083a90b72175c562867b08c22b1a001c20906860cf416e82070df6000c3c3819f15951e1e37d878716d6067e300819e8f0f01543c385e10c022eac58a8e6302ba1e246d0873d103a2c1c5c38adb07d23c5c26084bf21592c1e1f88f1e8f0f01541d486fd0df606f484885b90b761e1c583819f202a2c52583c6fb160d1e1e37d8787160f067c5d547878df60fc45c3819f89ca1b7a001c20906860cf416e82070df6067c848800321de437483e86df211a13343c3880187de0fc45be4787840e2c5c55f400397961e1c0018ac315723b3455e40038f0e000c58947878df62c3458a8b09160e423436f84cd07b6393c83040038592057400188011cc62e32001c6fb0f0e1e243aa873d000601f426680310dbe2e1a589cb6316062d7c5ae815d0b823cca0cfc207179608242f0819f16c62ae45818b5f16d60fbc589873d10463b243728b68962705741f78f3500fa2b440188b5d1e622d820cfc5e1040e2f2c104819f0bf62eac5658b15172a0fbc731815d0f12368439e881d15b73cd403e8ec915b600b45db82371fa22bf20cfc5e1040e2f2c1048343067a0b74303819f05922ac45868b0907de3a845894b9799923a22573c15f09822b9a58bc3e9040e2b0c55883eb105e2af455786e189823c5a0cfc5e11cea368440e87870bf21e1423d859d0412081c37e819f16263984120825f04ce194c37090f915862b1c56288298b7a3f82370c5e1040e1b8456184e315891b862ce85e102ba20a458b82f2833f16742f08207171a2c2455f8b9102ba0bcc146819f1bd23b245cb86e11725067e55f83e907e22e2c5be804d1c0a3f8c1e58227171e10a433d819e9cc3178473a8da1103a1e2439e87870bf2167410482071626398433c826d21e243e456190610c1a2af456085bd009a3f8c56250f9840e05741f782f320fa0a3470250f1840e163c561815d05e601f458bc28d0052077a589cab1161a2c441f78de91d922c5c3708b129cc343c41f48e60a1e3288c8788ac7174e0fbc53550f18cca29da877cacb172a0fb45c350dd95722d7c1f68b5ca1672d6c5828b6f0f9a2dea856cafd1c722eda51cd0ad16062d7c5788b69059a134414f8a38a15b0b2c8568b1315ce2c242df829f0d523a0471150ada15a13445c98e3915e942b61658a72a14b177441250a188c22dfa84bc60109de1b7a849cb6708c22d8241dc40509ce05ac41d50918dfa1bec0de83a70bba16e2846c5e70bd22d7a83ecb8d17020fb456150798b0e138283bc7111ee941862e083eb1c4d41461ae8192a047017c26883dc8e570a7c3954ea38bd23a8a80dc66505b13fc62b6837f0359378620e8de09fd30d0419d82dc9fb7018c0414df78bea37da6a2ccb71a8a3f4e1508c729aeb42846ba4fbb8aaa11527dbc70d151d3ebe00b91409f4f06247cec7f70af13d6e2a1855f1f623b2e748857884a30dfc1284e5f82460dc439b40f784ee03da714c6830e66202a708c4370afd381e1aa818a9b870ddc7b2478d8a9a43e232dc17d0cb5069e1b881a6861f0c3c3c64dbf86ba43ea642c3611fe1287e01b901a940b0d547e9478380c21e0a4b9c5691f6d23d630c8e2891a70d5c828489d80e23e7234fc373143d177e2738c208abb168c2d886588a5f151c44642c3865a0b82082c8f511a6363c44e408b86260b0a006c70b0aea003408286950d361a8c23b863f0e2e381c37686f50dce022c20e8e7120563de4830855d223e0fe428880731e9636fc15d823717ee02cc00e814d05c615fc29788110f8241fc6f3452f92e63f14504408b801a1a54351852f0aea1a6c23b8e070dce1bb484986f5075218fc34f8dc306c23d2c0cc90631f5a44740808c850a220f8450283f9016e022c84885b903ae177a6e1c00d0d46370a703c00d0d2a1a8c31f84770d3e1a6c37a85090a1e13fc0398e0714fa3de2703c695001a1a8c31f8daf1b8709b405c907c9b7f130488c4d97897e0ae269ec0c71c0d26961b59034933301bc70c4973933226946c789729a6f031c8564c85875241841f28dbe9843) (ReplayFast.packedGroup 6 0x33242f383d8805b015c016815f00f9077e5978ab507da2ca20eac801157e0fac55e41d3965e0fbc55a400383ee000a030c05302ba2c1a01cc4e90df6180c16d86de8007081401c800316710136283811c807318640de85d30056013459186fd0df60cf41a190910b7200e45af86e905be2e5416588da807300e41f68fee807300e43748b86807300e45ae404d80062c8c10381bd1586174c30c86fd0df616e402686e91595013655c8039867a0d0c36582cb05be236a015c6fd0df60ea42fb40039646000c103802b00722ae455e8e15157e013402d8aad040e01820cfc045046e3832030c463158101361038e15157e17a437d804d103a36846ff8e7515960b0484b404d840e385455f80710b8217a4273804d1596205430683e916263914563404d84463a0a01cc02b0072015c74d83ef0bce0134030858e809b0fbc02b8ea0807300ac5918003037a00e45ae8b7d00aa17a40268e731b4220745bf8461170a20a45c1869d15610186271867915622e0a026cb7d0df62e1c02684ef0c023a0c2dd86df07d20b040f440398b820fc401c87c5103e184479785e32126423201cc0031646067c0e983f10b8239bc25280390e7a208c3088f2f0b2a2da40ea872b15e100e60018b23033e074c1f881df00c20acc5b4803915e10ace1f885c10df601540f48b070582057c84b8af483bf17041f88e6f094a000c591819f03a603940ea805503d22c1c1608157165e139c3ca41d581ca012437e853b068e14cc29581bd16be2dac1d48e831a0e143c0eb811c83a70fc42e0833d06861b2c2f282df0c22207c40e87c51b4239cc5af8b6900e200e457884e701ca05a40a8419f87e2170401886fd0df6176c0cf85e50c22207c40e88230f8a368439e8e6f077239cc25284290d9207540e882b30cb22bc45b2815f03a601f456880511c1a2b820cfc5db07e2170437e853b0df60d1c299852b037a067c1d485b91a0e1784308881f10461f1439e8e6f00c2129415986c8833f1b945ca406196d62bf402a815f160d013637e853b068e14cc2958b8716fa0ea4683402b809a01841f780570056067c5b484bf1e2e10245b0419fa122178438f8ec88057018402690911646000c0cf85fb0dca42442f083350686077c80c8e0504da08e411b83db00560fdc0ab82f287ef0fbc39f402b805600b456643db97663c9457c42f387de0bcc5d08afb175e10240af867b12b1077e1f780e502d2130478b8409173e2e842f685bf15c601a43c1419f809a01841f790910bc22c8c0cf81df176e0bce7698ec883bf12fc78b84091745067e1f78e7680c301341038b231572018425f819f1e2d01860309091040e0cd41a18ac90b7e067c78b84a509822abc80c829f1c0a09b40ef8acb1bfe1aa474041df8bf62b1c5898a5e833f1024560404da12217741d3820716461bf429d83470a660cf42958343037a013455c8abf1a0e17f416f8acb158e0b2c5898207066a0d0c85283f9155e3c5c25f8ac920320a7c702826d14790136026819f171e2ac434e8b8a833f013459185330bba06f41d3852b0dfa14ec1a38d07066a0d0c85283f91e2e12fc80c8e0504722d940cf8d1a809b18242ee804d074e1bf429d8347066a14cc2958343037a18c40ef8d07214a0fe478b83cb097e4064702826d04d608dc7f3871d0df1077e2de8b2303be42442f08b5f05e62e541ed881f08f642442fd8b910c4e18f421488130a0e3c821edd0910bc216f41798b950bf620a45c842f39c9239ca0efd0910cf22ac40ef8b5f171e01542de867b172217ec5ca881507d23c5c26084bf15ea20345c941dfa12217741d386fd0a760d1c299852b037a341c2fe81df176a19ec68d41dfa12217f40ef8bad16ce16f402a881507d23c5c85284bf15f220345d941df875e19ec2fc8b9d07ee3c5c85284bf033f2bdc4068bae8007081c37d833d06860b74104800315762d6c5b98b050bd2077c5bd82f309e22db476783db033e2dba1edc5e900aa20744118da119921cf471183db02522c1a278c207157608245b982f300aa1bf429d83470a6614ac0de83a70bba341c5b78ea1212217ec5bb804d040e2aec1048b7305e613c43728b7889e317a42df860f16e219ec7f18b7485e70fc41f78b6d16de180484841df840e000c55d8b5b00aa2c141048b73066a0d0c72587891b421cf440e81df05e60fa41f883ef16da2dbc8528e051b2e3c5a179cfe516f23f44579802d1e21077e104800316e62d6c5828e4b1b4220743c287c50bd2081c55d8239046e2dd456a81d303be0fbc5b787cd10522dda0efc5bd16b62c147258da1103a1b2c2f490b30c1e1f3433d8b7683a700ac2de8fde8007082410386fd0df606f400186cb0f0e0bcc5b18b0d00aa39cc0ae87850f121cf43038b81073e00c403e907d07522e6c3d3828d1006077c0e984f10b71077e2f981b71f56077c5d485bb0bae1aa45d287c70c4e11845d34803808a2b5c06b846315c9181e1048b6302ba1b2c84884f11c0a0a343d344f1841208dc56b80d715ca2e6c23184690c0d0bce001878706860cf416e84f105e62ac44018b0316ca0b340ae85bd0cf629a44a783e907e22d742848f1690070bcc2f287871ce6368440e882915622cf2179c5e50f0e19e413682f30b1e18341f483f107de16f42fc86ff10062dfc3518b8890073c5c702828d0f4e057457345f996c2)) (q (ReplayFast.packedGroup 6 0x1c2c6da858d02fa104428181df0a160c6c47985bb1ff221aa058c0b107ee2462058c02111da0db405888b30a5f384481240b18162097c46140b186da158441088390a3214bc32a80b114d2247c3188f5890430db416c866504da247a38fced7100d19661a682f1071d17b617e8f428bcb1b744ed45958e3a16522dac02111d916c62c38e088b5714ac299858c8b471c3480d455d86f211f67e09034888f1c34145402586f6009217bc2f71ba50eae2b08f6c85170ddc80d402184d60082112ccd31a3e091c62941179f7a15e2010c0210bae246444688b3020b151c6af85611f3903561ab90fc804b0bdc3a84021888e045c2418117088e121c2ae8105022e1c5c0098021016e00942eb82590752006c1d585110ade11f413480d4804b0d7401280130f0e047482841178bca09940098105004a157401080b720a204741ae908b0a4a111c32c828b022e16c42d585a3003616d4112887106fe18bc0d684fd02a10a2e2eb848e820b04142ab835d0042422a0eac3792069041622385571e9605f408b8db506ba00942da85ed1ea60a2c38f84831ea611fc2b781d50b2a041238fc35d02fa045c2d8802106fe0d2413282248bdb155c0be81171b6a1c2c2eb891909ee09942b985ec8823006c009841101051a4660f8cb5045633e232cc25907520084855908a8abb111c2eb855d04e2181e287848e8abb15742f2c5e504ca045c2eb8919104215cc2b785ed8afe20146c88a388bcb175c48c82710bd91576223865904e244e42eb8919074e143c2f6848f1aaa15042b08577100e1d84441888c889b158c7e2444784b20ea422384771d2e006c01080d504d2111c2d885a307560e9c226825907523822223c4470aba340a223c271120d07562eb85e4822f14cc29585d7022e075437986a10bca1c7a0eac607022e14ac1d583a703aa196422a8447227119662d885a30d3a194a223c52b1b8e111c59e41d5822e181c23f83ab074e181c295863108aa44e419a801b03aa39f41ca41d5874e0ea40ea46078bae09c42d885a30cb2000c1d483a70bca241c5c78b5717062ec437986f50dda2e945ba8baf053a383a08bc259022d175e12c83a90756175c2c38eec8baf175c2c1850d0a16181c338c8fd03bf0ea41d381df10ee36d22ebc2590bad0c6e01280130a1a140c08c41d583aa23f215fc7150b19096618d89190a16096438a86710ad623f418d8919057e154c0be8db50b1a09641d4801b00260e9c348808303a9176e1c181ac857f0c6c48c82bf0aa2096424685db0d1638da349cf9b0e0e159445146718636143448c431b863620e451e8abf0ac219c215fc021002602d412c8693074e1a3c15f4a3d8d260c6c12c826f0026008405b85b10b46196451e46718ce215f20d0c711034119c612c865d100a3634338473f86e60b62395c73f14091a4e34b82588d133e74826431b84b20c6c1388abe863710a412c867907520eac1d3831b0d122b0c8a5868b15590c6e32e83ab074e1584349888d0a8e0b642be831b06f20dcc40388a911b61d840c6818b012a113c29285550f521caa349c2590d26122c2ca88fc955b356c6b28d69155a17042f38e471dba20740008b969587120c12c4abf8e2223b245bc36d220d19c6383836d06ee19c445b4abd86d64092483c91f116618e44834a6987560e9c7dd4a3d874e0afe15f8906947329a4454446586d20e4215fcce9057e340a226c6530899096648f85ab0b6219dc23283a9075609642d585b10cee119451e865d1472246255cce290afd28e63868a3884b315ac12c847495633cbc6f581e4955b0ea41d38d5b1aca0fac6b4446588ca2ab4242858707520e9c47e8ab11b6a077c00d80130a1a020a558c3a9074e2c9c108887787520e9c43b41d583aa41f2556c5ab0b6219dc0d789190cba179451cca390afd2a4e7e1904c92530d5c4944a39900a363451c4a69922241ec4614a3d87520eac2b980d308e928e67cd88a893fb0dac1a883909053151c41449db860a3e924acc54706a238ba2cac3a70b2a33ca4a7c3ef17fd1a261d583a70d221a248a54757a1fa03cc3ab47e58fca202a485c76b134910de21b838e91073f2c4594877965a2aca41cc545120d20a62bc87f714091dae3b58578904305f42ac8db4902b1b9427e814d05c5072e1ba81ca901b0e0c09b87508fdf4524256c7ef0959200e40189db17f519561d583a70c9a19523d3c3590f4d200e4fe83ef07e234ca400c3ed17c51f366dd818a8f4f0a0417b82b88f130a0417b837b05b91e1e1bf8f8c8b2b0ea467f859507d6345239fc7f70afd1cae48580f310ed1c7e5a88b4f1b6919562ac80b108a918f62b090768c3303cc7d3460f8c723092303c01b0026020a301c37f1e5517ee2f188288bf33a4425545f18be2408a2fbc1ff041225346e945ed8e1a247a2f2c91f0e1a24622edc5511f9d175e2b58ffa8ba715ac29f45bb82fa142c4414595875216543798cfe8b2b16541f686f317da1ba437786f71a4e3494672820b0406330c66a90eb0076388c6d18f068b2b0e9c3798cf289e30fc487444ef837206ec39243f787ee2cc45998d0b0b1216146da447b8ec61fac25543f78b162d3c2c585830b0e2d446da43db9d2e21c21ecc59d0b4e1952179c05305e50ee66d08cc91d8a39d21a3c5c30c1d0bce017815d00f90ace1ae904e846f015c7444223903a) (ReplayFast.packedGroup 6 0x14663508e8e812f06f404b80950022006428c80831d061a44436822b17ae21cc03d88f890db0ba40df81bd1976333471187851bb63c1c68c86ef1d1d14660e08519038606f4442886d0691221658c822b167521b604d809f012a1a6484c88888f070044011855910311a66442886d06c20d7446382f111bd160655b82e9074e06fc0e182dd05d216043c186991d1d1e0e2d985a50ca5160604b809f0b66169400880190106194c1f481bf0032008c0de86790c461a746658cb71a02170c2f48edd19d21e0c1fe8cf48a3316cc2d281bd1636194c1158b3c874f0cb41bd8381157e035c13981bf002200640de8679074e32c45eb8cb70422020c34e869719720fa465d858119790e9e11581bf002200640de83a701062aec10943a78cf206fc1f486230a3233346868d030b860e9c34b8d168a3319e434e868f1996340428c8d04957f0e0c1c0885706f606f461f822b189a09cc34e8c48956f026c55b888895772ad45598be51b7a1a641bd838104e52ade04f82e9012a06fc0e181bd12061564557819904260cb43748aa0955f06fc0e185590c2606640b38aad865a0b72534c37b06ba36f216bc27705ad28f60f58dd2947328e45e68c9b02be317a51cca39178205746394a3982b605645fc40b5802a002c05a49458ade0f7c80b493fa002068a17dc28105f60ae2496c36b213a34da48fc3851b5524662a28e2e9223049439b4907870a21da480c3b107e523f67de80dc91eb15ac240858c91870d742a98f3f11860e52479c5730b73366486c85b891db157c39348e5803a005c3d848db9a52003c6f848c39fe218b482c48bb8ac634da459c09b11ca3f2a454c7110cb1228e3888870819b086c05280cd1f3122360b2875b071d220e40f881d1bb6368462580011ce921de2b68dab002606b2256c4ad031521c61b68f648fdf152c07c87ee90d70494880485d805e01548038e7487ef0a6c1fb462d8112010c00945a79b320cb40cc41f38b4e0bf414085a90b3a07ca0c6c62d0bfa0d1a06cc0d91aee06323cac5691071038e240817d083a15ac2a8850b09f2143401c80e30a7e36ac7158eb101d20e0c3ca483986f236446c686170e0e02f432e902e9057124c2af84d49043158c82a85788b9317241cf9013039e1adc6c440138026366a159c013056509460098250870f004c1c347b1802645323bdc0132105087e009821e859f004c16740ff802603fa36dc01321451a4e0099124826b004c09a468b80263ab2339c01321e519c600991288cab004c339464580261b6a302c01320cd175e00990be8267004c099451d80261472068c01301a116ee0098e1c858f004c16345b98026413a2d8c01320911656009864483e7004c0f94477802641aa0a3c013028d10be0098fd48207004c0814411802623d21cec0131c050d1e00985b8804f004c013407d8bd201542e1802f068e39d41ce807d05da3bf4797439d8b8639721a3c5e90b863a7211bc5e9068d05a6072816909ce1e540388e1907063c6411b825985fa374a11bc4c102d23b9a0e9c4c1198d00e612c803916a21bb40018343066a0adc19e86e705be2c7458d8b23169610bc1658a3e807307f412c85bb03a62d4423b85b10dda10441ce8039046d0e760018343066a0ad40b98b0112862ad40ac8aec846f000c11b8b6f16aa2e4c5ca8af50b2a3f9211bc39d0006389c40f881d1bb6332411b8ab7157630ec55745bb96a209640018335068607f42dd85c58dda0ada2ddcb5104b211dc2dd85c50dda16c40018b2f16362ca42178e0e8b8b16c419e8343009613041e6859d0b8a331c00b80e51ba21b9c17045c58006055c5978b1b203e2ad20e9cb5104b211dc2d881fd03a516ee5a882590b6214ec2998255201516d602083c88b630d0c03984e5067a18142ef82e11b9613e413282670e3916566ee8c3a8b0316f41d345198b860e9a262c2eb228d10be2178b2288ef2ce43798b50889f0bbc3bd442f853a2d12208c00308222d4c5ac829f15dd10466e6829d05422bca1fbc15b127e24b409789448753020c01f819a874f091c02d8ea2852f0a5c86a87b8873b000c2e185bf16b10c6e345884e84b31bd45a841df807e01940b3808281c7004c2a9856b0196038c19e8335035a1ffc6cd839481c7004c240841d0aa605f42b5853f01c602b470e818981ce36dc196839481c7154c0be8453089e40b46d440b181e6062204cc453205a311a02ccc8717b605646304033801e38ea010c2fb1df5004e009850f11fa00cc2eb89190b6a1c440108594806700cc05888a88067175c48c85b50e2215fc4028d9106da15840bb81a50b0206c405f80590a8600ca02cc0130a12099c45d403380b202f42eb89190b6a1c44058801309fe0db42bf88051b1a1a4c31e85eb100e1fa43f186790ac209641d4839d03be217423b848312020ec401987dd085e10c40718627013219ac4168008806717ac28f8629095612a433580e10d5220ac3e384c50b8a00cc21941df8bae24642da87110162004c27f836d0afe20146c686930c7a17ac33c856107520e9c24984d11dd218a4335882b0f620ec46a986a31a9d02c60588509002502c600980210bae246427f8561157e14642bd8805122236347a3911511b5006e1408f42802700840588013157e2462009c01b0026077c29585330a16020c33841df84b20ea42b585b10162))) (q (q (ReplayFast.packedGroup 6 0x324a07dc21117d601540da85d116922d2c1d085f51a121a84785840b185611a468f86f719c603ec68d85c704560734313885d0eee367c16082c919921a9c649846708ba0f741e584cd0f0e11041e383ad09d511061e18505091d03ee20584411e1a001a034c21117d600bc2e8800b00d2324c2068e651cb60f346378d23094a056407080fa90f73b4467e486d88c633f242bc4631a1121062308d08902b118468f47ef9e0e1bbc69142898db20a241704499893237821e5c3cb079a10fc21c87a3896614fa3c8c53f09c2160c2884787801e002c0a842cd81c20b340ad81308f071c444aa472d940a1fdc81c44a185fa1282058c54b01611c961ac878681ef0bb407b46e38ac63cea34cc70d07551a4600788e485ef0dec17b46718c8e3c120c7c357031d0b561b982d48653436484a432386460ca2184c3530611109e62b842689430e04338438786c20e1a10fc605043d0a161a08284847308e4250468f869a1e8a18ec31d0e590b1e17e82c682233d2c088451d838614722e2c10b0a4113d627a8039203910de21b857a84af095c2e2868f016e3482347c25706fe0df446088a510ae031c62745c5872e0cb438e8165062206f40e185c4816f02dc47442578b6616b412b465386a235d2309c36d0c25188e1aa90288c271c4421145cb89660eb22c7c34d1231160645d8519818e325a274c3510a9a062a1a4c665218d001627c8004847f1a7411f41c18382070c59f8b4106910af615e86f10569129e37586e50575079624987ee83230be451e4005802200640b281e505d21434002835f121a21cc457856505de235c0c886cb09161c3c48d86211d1e142c041448b86da41bc38241e58a1a05942d685b709161b7c17e8165000a0d7c457888902ca00141af8011003e026c0f2448b82ca008c00c819102a2235c48688730daa436a0c8c1bf05fa064417144078ac61d621edc351220a43fa1d3c3d10242135216ec5610e0d0b5e04d8186852f2514251423786d2145a0f4c55111e906460df80190046070c0a6879102a1059628585a50022143428183cd004604742db86c90032020c47c816500f621ca0b2c1bd17ba2efc7188be9094e232205bc70f1235020636a82d6809b01ec0b240358e4a3ffa002c0110046070c0de82b7056a1b1c08c4001837e004400c81c3037a007c1608005060a00d435a8191009a020416e80b7056e1ec415d83590166059c60c8c1b0106172c1f48001042209cc61182410bd22ac2000c3e90b9619e43118c230b1e07a440f80011de902de02688ca812f02f44284081809a064403a80350d6a0c1400281bd07060e044a68893012e22d45f881b0809b064401a8305000a06f4146823701020a5c02681bf0022008c0e184f5023a0e9c19682df09d20b72026c1bd000a0c1401a8297032208dc00f8011016e11fc0598559010216cc2d685a5037e006401185b70386103c2028f79009a0e9c196865305ba099c34783db10a101360088081051a008c026429798320a7460e4237832200446f88305037e070c0c880110032020c8188035000a16b40d981bd05ba386c1bd8857046e0a5c06380bf115639e41f388bd080e0a740e38cc5190e336409589d6880f00440de801f080d0a5e0de8305006a06fc0e18e1b05ba0dec1b280050022007c447889911220a5c14e8407983232dc05b848304e50a5e6598b1f052e411211bcc43053a30fa0f2c0b31839064618281bd037e084c0e1862103ca09cc1c0819083cb06fc0e1837b03231ba416f4035860a06fc0de819106f60e0401a82130c4209ca01ac1e5060a08dc01a43a78022007c0598eef016d08de0df80110dca37c417141e5860a00d40c8837b07060e040df801900460794040881483cb06fc0de82130c4609ca0c8c035037e0c140e186e505bd00d600f8011060a00640028c2901661ec45a28035037e33440de8cbf19c22d0c0e081c3058208dc13981e50c420e0c8188e8f1a220d2404185e903220fa44208c6c846f06f465f8b45168607040e1838106920644636829b119507960df8cd1037a32fc42b827318a219e4310805b1a22170c2f48ec30c19025e44980c7116900d60be8a68800b00d40f2819d10ae001404d809f012e02540088019060a310c66d80d7018e2f6c45c887b046e2abc0414237813e11fc45c41e5914a05fc2b987a9000a026c04b8095046e07944444237837a3fd4182908e83cb10742d985a50ab2184c3c18199066a12e462384550906194a01ac005012e06bc13288a511d20d3c1b5838b0f6e36441b581c30ad2068c09090c8800b0c1404b8005115600d41c1888f10ae031c6214035800a06fc04b8cc5037a32cc2d985a503860b0416f82dd006a1ddc6ed8da1103e388c66c8e8303ca194c1d341e587d219e4311823719b900d601a8c4b05ea172c66e86e319c100160de8097196606fc66285b30b4a070c16082410702412c16f80050f0a376c0e6848b19bd001671181e503c633642f480051d0633742038bda8917099c3294097812e22ba1d3c8ab115a0fa42d985ad037e06f416086250cee199468b8cbd199e343c2e385e91106184204bc2e9037e07040e181bd0582027c04d8ab7074e0b7c16e8581110a025c28c869104562c6c1a48699091632da348c1c103862cf41a486990916340a28cc0110032020c348822b0a32340a348c1bd196e) (ReplayFast.packedGroup 6 0x99c13688c1115e091c115874d2049001600880051ef6007a008c50d00aa226443380110032008c28584f901062374471814d00f643d202ac0610aa6007c2b68055057d0186286887f10ce004400c80230a16020c46e850300f604648a188e080ab122400fc91b003e16cc2d685a50b6e070c05b805500c222940bf81af118219dc3328b411a42095c3bd81650e39018602a801f016e0f5c12f88c080af04847754055803e02dc47481bf04e622bc79681af114a2af42b480010f6e235c6c88d8d1fe6113c8018f7510e60b4c18c8cc4803f015448a826b04ca015c386839906ba007a02ac05506ba099402bc5b30b5a230433b866504ae070202ac88900aa1c2c132826b118222bc49481e91205015638c826b003f2224008801f115e02cc04d8c2c80a70eb429f40518ada123415f403b9ece411a01bc71111d100be7648ddd1e0d00b60178d13005a33c401b83f117d600ec0288ce3006e00b4678802f1a2634241f58cfd00ae0fc45f5805302d605bc6498c6f18761ddc6d08eff01c1014e0288ce3006e0fa40168cf1005e344c68483eb19fa015c1f88beb00ce07f46698e7d010631bc0078c3b0eee368477f8c9309ce118c4284051805e344c0168cf1006e0fc40f340379a1201441ff802d19e200dc5f5802f00c2344a028c05100d23422028cd09006e2fac40e8da100fa33f4028805508c611840fd805280fb00b4678803717d600bc25e8d1280c312f467e40519a12338c0168cf1006e2fac0178d1300d2207441182231b4233f439e8061192611842318c5300a2014c273807280d300b4678802f1a261704713861119fa015e0178d130bc6205202ac05507b900de07080370077081c6604037805e344c01d881f006d00ee0168cf1007600bc68987c51bb6403c17a8429044e015c03486571a3501a60178d13005a33c42e0803b1bb6073c17a87c50776403c2f481b700ea0e7c0344057805e344c0168cf10076376c17a85c1039e1f141dd900f0bd206dc03a839f00ae346c034cd89085a172424a827b0d561d3c06f40578d3a342201bc02d0f4233c2018c16b11b500be017821117d500be017820f19c500be10481ff19a601540168cf10062173401780370e761ce43e28ddb1992404c0e78f07051e0a64684805708c637e467e40579a46173c113802d19e23c2421483bb199236840ff8cd30b9a06dc1cf8b4718a6014c3468d1b045218d42308cfd0bea3cdc6fb8d9f048a124c3d986aa80a7334c68f82251e0500de0168cf1005e00c41798c93188a33f40ff8cd31dee1fba017c1ff19a601540168cf100620fb467e8d09188a118c64986ef0592348c78387771b42078c2308224805b00b40178e651a2500be220802d0096132469185bf006e014c5f58057198200bc7838ddb103e01a47b48d1b0bf6347c07d8e2700f903ee1f7807d908233f2034c4c10059015e370802c80a707f401684c91a4600dc2df8cd309823c5c6608057208201f46498beb02ce014a02bc02d09823c5c6608cd3006e1324691805717d60fbc0178cfd1e0e05a43bb8c931b42398a02bccd3005a130401b816f00a6324c73187851bb6015a029c04b079a1694072806500a6009a02bc02d09823c5c660804b1ed2346c39081cd087630aa01bc02d006e1b84660403799c600dc1ee405380961c8432d8adc806f338c1068beb00aa17a4029802d00962d245a5817109821c847b48d1b1a1200dc2218439087e039c0728c2b0f22324c0e6877f19fa0ee43bb4053805a2d245a5820d17d60fbc67e8d0902e2130401b872101ce10e421f8790806f012c26081d30e4204641578443087e0662016c05319fa015c0988c9302da00dc67180691a2631bc0168d231e4638e40708bea805b015c0298cfd006e338c0348d1318de393425f8beb1e2e0fbc01687791981015e0298cfd006e338c0348d1318de0fa42078beb00ae03ea098c13102db01a468985c30b7e330458a8d22826300dc67180691a2631bc0298cfd1e462fac0208df080a72d245a583f900a6330478b88130966378422f8d0880a70fe401b8ce300d2344c637805317d601047268d231be2324c71c80e183fa334a029c1f7006e338c0348d1300a6334c0b6807c80a700dc6718c6f02be01a46898c3b0eee1d4c1fc8b4916963c6438080731926133426d805301c204c442b8d090582118422c90791b9640846ec41f7806e338c0348d1318de179c2f485e319fa334c68f83f903ee3c6403981fd04aa330464984cd17d6372c61d805302b203841609010806f01a468983fb07ba31bc1028cc1081608345f58037008e30ac3788d23143e1ddc06b8d0918a63b444364037840a3304205820d17d600dc69185d9097e0f34220c4091a1100de02a8c6f143e1ddc6848409006e21ea21dc4431a11102e1028cc102da079e1068bea82db0fa40348d1303c201541f78cfd1a1200dc0238461185605b43bb8da10816079a0b6cc6f143e07346918fed1a3500de5a48b4b02da346c01b8227045630ac40784430b3a3c9c89e843b097613841f3403780d2344c637803703c20bd43bb8da103ce1184205c46304490fee2f483dd83f6334a07dcdfd005901a60348d0904222fac6298f0b01ae30aa034c0fb00d2082207dc0fb0413082466040fb98de03ec0ff8cd281f703ec67e83fb108a11c42668d1f0bde083c671882f09ce)) (q (ReplayFast.packedGroup 6 0x157c21688a712123bcc2a18d83119a22c41a9911511b2122c47583670e22145a245c2d108cf0dfc099442d880624240bb85430abe0e941d187db0f910bce1cf83a50746150c21642c9860e0b060f5800480db01b443a42bf874a0e8c0bb8ee880db0b04092806d10f204a443e83830c6d044e1d283a30af6044c40283210fb901b620182c1057e0494094806d08ce048416488a107e62352164c71105920bca233c1211136233c1f9c3830ef90c9e2338de085930e7c1d0836d0cb21ef43ea8d490a0e23ea0e9c34d05e2044e1d283a3086e0c9c774406d86ba0494090806d072a155c1f988a080db0484092806d06ba044c02188a103320dfc01d406d82420494094806d1d76229a036c12100da074c19288a080db048400b806d00d60b2408e878911a90b261cf83a10982339a160c2bf0582122c445870b121212847a582c91199122e160845f88061c4447542c1857e100c44582c108be2424453840d11d5119e24d816488bf0afc48484030abe0e841d284d511161fe43e0836d0cb20bce7a588cc85830e841d2855f09aa1cc440487f90eba1dd40bb82c105e6150444581a306ca23ac75e835d01da058417487410afd110603e884888231c7406042c98aca0dcc36a812905920bb413b8f62881b0d741bf800083cf0d741bf81e6880705cc48b42bf82e6245c20184a5099a0afa201c5430aca12942668599073e0e942cb859307420e8c24582f30fce12ac25480f502b60564774870d0d7620fc40f840308220fa430583f9081e1034603441182e61442202c0671306369a201c1730a22165c2c983e90c160e7c1d084031a661bdc6a84403880a100c60042bf82e60e7c1d08b2b057e2c921ffc7170e490fce1bf803b1d790e6604a84310fc61f221c7c711071d0afe1fc851084ab03e425541738732117c1cf83a507fe159415f81750a96122c3f381730882119c25584a902421b5407680f90d6a3fc444b87a7112905ce1ff856508be0afc2a5817504aa1db4245875f08220e642858379206a05cc4349075229223447c388c482e70afc1bc83ff0aca117c2a5817504aa1db481a848b0fce1f440c28399073e0e941d083f30882119c2558075024204bc36580ed092a0c5c0b942bf882207a415f83ff07320e7c1d1890511163d040f18095114e10c40bb848b0fc10afe1ff856508220e6422f854903d2221c0f1889f06f20afc286886e8943222c7c488d8892b0e6422f886110ca03e4012886289170e941d185650fb9119e1d283a108cd11de2a98e34857f049415f81a288bf140c48444418aca0bca217c41f00c1104638c8399873223aa179c3a507420bca1eecf930a7d0eee03d888c87330e6428684f908810e662b5850d07ba142c1dd88ef10de01ec281845f085e23fc3eb809507321d3c44380dd0aa602f42d343bb8a1a142c20e855102fe15ac20880390a7e038c285850308ee122c1dd886088ef11dc478448b8902154403d842f012a375475a8ded17c11046240870b05a6104223dc56b108e034c81782250cea177a0fdc3631b0202941ca80ab03f511de440839910d1119e12a8f2888bf0e7c1d08d48888321d448782c1114d10ee1e483c70016260a216c7df09550f7628184f90a1a10a4285839f074a0e841d1843b085a21d448483dd121e22c403d85490aca36041f98f270fa22c943ee443b813e142c43a88fb085f01ec1cf83a101be0fcc3e98748885b142c47d42c18ace0b02208c50307b9102e07e813487ff13e448743fb86a20bc47468f4c87bb222c1ddc909073221d21dcc1290d1d0e661cf83a5070f152c079847b21fd0d1e07680f520c6233217ac28116690bce12a87f309a90b4e2b685530b190b261d283a10daa1362163c177074a0e8c291877503450b064d282bf8ede1cc41d283a1024a1352159c4af0a2a12c2157c28105fa43140818750806b0db410b834f00690a6604e85191a6d09ee11487f70c45095e3e08d7284ab0e8c1d287da84a312046bc42458ada06f40d6422b8d8201820c4c573083a15640b28189067a0cd40d68013072906260be81890a7d08a62a2903a844f0d3c3094225890238aa111c3630331087e36a88a2841f15ac2408e9484130824107892701f2255a107c0f101ea26aa104c98d128603cc5254001800223ca102c0010c590636000818c83f7000448341f7800221da0f9c00103e5079e00085b881c7000407141e38002230a009c0010025074e00082b2839b0004128402b800200aa0e1c001070d0706000821e81ff000407f41bf80021b6a0dec0010d2504d60008134836700043454195800219ca0b7c001094105b6000865482d700043224169800218120b3c0010bad04ce000813281a300040684165800216ea0a3c001058d04c600085b0823300042ca4103800211da07dc0011fed03860008146816f0004217407d8002040a034c001082101860008346804f0004013405d80ba39a202ac193032a0cb401dc525035900de1a6861280470ddc6ce401f8eb2364c6b94019842e448a008c6310f5900166c68d910ad200ec0d14001800209c400f4001803e23a4000870b002100064748005122a217c00f8679037e06cc0de803719aa330c68585610d421a7434b8d151a3a34842f485c30c1a189c136881f0f8e22bc000848b0d9e235a008c6a30d361a540df81bd06da332c6818cb71a0a) (ReplayFast.packedGroup 6 0x9b417944038a122a7a179c40304c22a9c1798d83137a151c55484471465076e30e864f0d8a076a201c2f3154e2a0c6c1851887f738441c842f3952e09ac553854515522a0c38982f313da24642b18235069a414c0638a5b100a204451987c107260ba47f98a7306030e0400d42f389b21514223425b8b42399a0d9c36312c904ee1bd830102760c8a09ac1891b9101fe18b90fb0e2e181c1ae831721f60dfc88a857302663664083807f2112414429480450de6096c10940eb814a149c09a81b301d50b463d785d6855f16fc2eb42a58ae60b442ac81131d62100c2d340ff86be05fc140813707063f2485c80ff055d08967368fca81b31494844400581b200141338aa8800b0bcc54181e701b2001411289ed06d61c3c2b488390f6e40942cc4225835e0362086c0b30b65036606c800503d2079a06cc1e70e2a1c2c2578a330a020da4002896703ce043415285b1091a0b4c4de83510ada154420e85970a06142c54f8a8d0a9601ec1fd875701b2296c17482ef017a0a14539902f044a028c72245b18e1e2aa2152c10d14661404002896703ce0da424082d3137a0d441c887b90ec243fc2818a9e821b1404519800503ce1c5438583691552038c4de835107221ee43de87610e66199422f8513021a02541528fe68b2f025404d902b0c9a2852280ca8305e7079c24a800583ce259c1798a83152e00144de90cd013a16c43b2400585e62a0c002870b03ce1c3c7c18aa885e72a5c4b381e705e627b4280852384ca28ca280c0c703621db43b887610e9614047a08095104d0bce0d78a9703ce078c4de8a3304d628544948271155100162918a8305e627b41b589670b2e15a400f8a7304be00122fac6cb1bdd165e4f68a330ad212bc496834f04da2852179c1e712ce2a5c2918a8309b20bcc4de85530b2e3dcc554459785e626f42fa8597142917d61b18d81048a02545398d730f7a16c63a585930a162a32291ca9703ce259c2d885230be917e605c86570c1d148e54b82691552098450a86390a4517d64f68a33095e06c43b687710ec21d2c38d8501937a02740588593153e140454645b192ce079c0f185b11379178e335882d0bc517a637d8de283f703ac01340ef8aa607ea036c06d01dd179e0368d88801301b400445e380da1fea2ebc06d0ff9173e03687c68b3701b42cd45c980da367a2dfc06d0e51087610e81bc8b7731040a645b9896637822dbc07b206d16ce7f38f691ba916c638c87250a06046c63885ad81e203cc52a45a58d821b140b4459380f6037a291c71904c244da258cf270e4236a2115c3610489079e0f38aa680030d8c00041e78a46079c2588a830456164c55445a3884a43da218c095075e10c22cbc639013e22da2c9c5931466165c2ccc25f1429165e1b68713204a16563df87b50215164e2b0871308be111c2a18545069a0d3c54f8a9714b63e4450a422b950608ac4b3444186d2085c834904484570db438885610ae608ac50a90250f6e1efc6c687b50e0e08a4393865d152e2a7c73880cf0196044c056844084571c441b6856102fe0d8c4ce8a970a8a08a428b880510220d346c687c114b63dd46b983930d9629cc1748383050242dc6e9905b217207bc115452383ce2a0c28cc9bd09d7151c1b687110ac2043a0f3c1e7154d05ae870816a83cf12c41388aa903ce13660d78a3283cf0ddc2d185470a8615cc4de81e7153d12c62588aa689ab0bbc84044b193da158c2588a8312ce135438882670e3a2d3c5a88959003e26f453984d91b62360c52d858f152d1366541836b000b285481281eb060a00143db44d58ac227b45418a330e2224b445d84af06a20d3c6c889bd142a20144ce8229152d12c6553826504e212c225ec123104112ee402857e89631294257c9ed14660f5c55444a58e1a2aa2250c02513320bda122c5531e7e0e540218089870609140448daa8077435c6d78f970212149c05281b300760cdc0758134893f003c25144958e3207a2245cd8d1eee40ba22fc36d1b0e3db2201c0a703650e9630f884487470a0417c8dc087432014829439f8e323d4a0edc1db20d90d1e2ec83c680db100c2b0834700da151c1d283a302ea3ba21ccc6c70f4d0d1e201845f00da1c341a3891d0ed23f2c13788b0868f01b4201854702ea0e941d185610a450bce1b4827c858f0f7c20e847f20e10b061bf85710916180a15fc47f0779074e81282c10f6d07361f28189814e02b4013411381960622036c06d121e222c089835d080615840e688a702ee074c4828559072a03b417984f71211074e1bc849f10ea100c2b0854507320b1c3858123094107361cf83a10ae20dfc0e681e70c0606b40768909040a0bcc6e48b25092a2caa089c49f0806158444588eb10ea1c441a389050a8a0afc0e98113114e233417482ef05ea23621a3c7110ac20d1c484849b82fa13d21a3c559068e126a24fc06d09fe243a24dc39f074a150c2fc8726839b15c41cf83a10c060dfc8288089035a073402384e719cd12561fc8720891708140d6442da1ae05921ccc3a5074605dc2b18ee882e7127c0a081010c29042e389857e80db222c036842d02e60e7c1d28905122e157c2a2839901da042c4848ecb09550e660b989170a8a157c1cf83a3073215e440387e30862027c458836303250e660b989170a8a157c1cf83a3073110b603685090806))))) (q (q (q (ReplayFast.packedGroup 6 0xed669e869c855f0edc1da82ae8d3f3aa42b1857d100a36444aa875914c91a762d389de8d373aa426e85610afa202c3a584fd12aa1a2e53f8a090d1629ea34bcea914fe26a4504856115251a4e2238a868b4f3f342d3468d8a8a150c4ae465381e6194a345c09f0b2519d61a891468ce703cc522460581c206b228dc5930a8a1d1c3a587e3101610d428d85788b4f169c339856112aa181433a4677900e3ed44054605813e151408b85930c0919d62d38a7e8ce7137450445a78e2213742d385450452089c408893704ae28022d3c4dd141e089c19cc4f71a9907ee6cc833903f6169a338ce170319198e6598e0519ad184e0a986128cb30de44104655853a3f4a30cc5470c31193e2928e548c8f151c4c446458ade06b40a081648c6f15d47db8a908c5b1c34552461d82ba2efa30dc59d1dc102d605a8fc68c1f15144af414b83e2052c73c45f18a76421c01c4093804e046404945278a8a28ba26fc44713e11376135805c888b0d544d4405d84da01721fdc71107f50eae45d85630ed501761d5805d07f71c3454343ab8e22017627b805c8157111468a405d84be09b402e80ab059f426c54384471451034606b80d083b7149c83941c182d20f8c21f416d96a22d3c80e405d80ba0d44088c36d07f501762bf805d0156137408881c10dae2014167898907560b1c0ed816c859f15bc1318d8d1b220b3c4b743ab8072070440887c1100a15d44c4871d169e36c41c989771fe6267a0e0c8051b2222ec4bb411189fa01742b886d7100a363405581af06da1584383865d0756270432684831ce210fc06783e3022213fc06681c10106174400686a489bb13f4055857f09ba137c1318989100a36440d8897689bf15d438e820889bb15fc40887c100ba02ac17a899f1ae613fc49543ab87562622238c547135111161f58cfe815f0f0c0578450887f1074241847280bb09b402e433f9b223634167c617067e3e6a166c0411c8108262ba910280bb13dc27f805c8403080410483eb1001082667b83f117bd08066738ceb07de2f72054c1650151044630780af08c611c42288671078a018206bc18121bd017e3c58e7480bb13f401c80ab023615d42b784cd0222107438e8d0b18e22d3c10482cf192a035c67f805d1a4e1ba426e8d150a7e0fac21f8cf280bb017c2f887cb0f9e1d543c582cd19ca1bdc68a805d07de080466a40d7969e107401c84cd09c213942308463088a00b46908c55185a17ac06b8bed041a07f4672882f19a90b3e5a7803909ce137c67f843f19e60fac1f68d1504222fb2054c2cf0152009a1c7c36d100a20447f987c1071d0bd617e82f48c2b0464111461185020b9a307c64f0c8e0182167c2cf004d11561b688a8883f107c22a460d91fa15fa303c0031a7d13c660484f1129e353a262c36d06ee1a7a216c57f1f7a037a210c59d0d910b3e1ce842083f714a404941c9869a131208cc0a50391033608c81c10c362722055c4f70c0e02ac1bc84ff0ac6360c0be8d4d0c1a435c27e8737046a15ec7b282d9024202f4063880b0d9619743ea80cd1cbe3a641e881fb145e051c53741fb83f6051c538842d14d507ee518842d145903361bc82d90cba3d943658235018e02f439b81211d3224f41f284db019a06fc16781fa8c1b360c6a683790ac613f439b82350af63d9416c8121017a202c40886cb0cba1f543e08e9907a218344548a5306f222a452c842d149918364a4858f12bd181e27b80ab1b06023c81d88051b2222ec2d1c25f145110060338400885b0ec46a440ab815619e46c181118aea10b2055c5a309fe02ac6c181111e9624bc4f4836d0a8a40ec40887c10cb22742088cd83125e27a46c186071b0627c44e889eb09fa04444f183b119e61a8c67446078bae0db42b082ed869a0bb22d1c4ff0156277a216c71d1ede342a055c0ab09ee3f3421690d70b461832216c0ab0c0e13dc7e6842d0c1b252452c85610e4e20443e08d73147d181e27b85a39b06353401b42ed85e210da055c2ed09ee360c1b185a30156435c0c98a43148a250401f804b09fa290403d90e28b470bb46c184f7085a1834522442d8ae205cc21681950c0e168a306c5711486250427e83c9148201ec1d88bdd0c17020c6f880630355181e19c90d907390bb627b8fcd1b06353481d8809009e25545408a6501ea0bb4026860589fa29ea2ebc5430a8a27922e4c70d13e116fe386896a8b47168c070442d82e610b203cc5610d3201e43934599802e002c08e4597936e3de2291cc3718661bfc61a424385e203c4121451987161d6c02642798b9220720bcc01707cd00d60bc8279006910ce2a283b10af21f9421944af8f1e0d341b48217139e43520e4c0ab004d071e0e381c9055d032606486630e861842201c09f0c7208ca195c6af01d2128a179c2fd1df50016002850d02770bcc0028aa7080612bc09d8269142a26f47e5875f1b2235ec1ab81751466085c1bb88bb065627b488a8a7304ee0ffc52d413b880612bc1348403000a12bc55382f3142a28cc1bb850113da05dc37180c711762a5c3b687711de615646e4879914b63af486a80fd04ee062409d8a728a030dfc26cc7171f3d12be201800505e628545538aa9094a148c2b08665042e1a6482f802310a618e40638761152e27b47e582a51379100e1798a15000a2a0c55382270a86100a179c0050a1a) (q (ReplayFast.packedGroup 6 0x1445186d5088e09b453b4209800a15142938209050205f445186cb05fa051c85b89cd050234b41b0817d0706419485c8dd3027e05141ce85e903de0182104c22910221f0440287970a8a228c365836d08ca111c18f839305d2082413689f084130a046968361070641946e9813f028a07841ce82490c5e02f429d8092812f01dc11488070ec2433402e80050a8a228c36a86cb044e149c058820912f625b4140838305fa06440518aa120ca25e40f0813f045220443e088050f2e0db4232831f012e0922104c0770452201c3b090cd00ba00142a288a30daa267c03b8229100e1d8486685450162085445186cb0411085611488070ec243342a2844704da2702104c1911311045e10e9064816301dc2a2861300ee017400280b1064208a440887c108aa151445186d5147e201c3b090cd132e149c4e887e90ac20e4c0008a5909263ba442680bd1f7e1834215815f095502c603b822910221f0422a846504be287203bc209022e151402e8077000a077411489df100a05fc6c68f4714ca0a041c180b105fa0d8434982b91451082608b820900ba01dc002854503ba08a44ef8a490d26201c5438a0901ee0d4c514878f0c722994201838515720854069865d03d6097208bc2cf022e0d8402e8077000a08a44028d8d1e8e05f4104854503ba277c532838305020bf42d182b99cd644bc0b7913f05720adc34e87b08b4715140ee89df045220146c68f4714ca3d2c140880b0e961fc451483771b860b64365865d20ca048409f8a810d16434c415848702ca3b8a08bc05d00ee001410485611492099c5148229100a36347a3880714ca202c3a5878f0a8a0ddc6e186cd0da2282404f8353042e239c34583050c4208cc08b84870bce2e646a0831d863a4352167c20900ee1a5a104c07704da168c2a2869280030e0c00040b18aea1c741048507035e0b3a03bc0b100ed0e6636a8f56816309ac05881af04e20e62291c0cb03790e662a283990ac2148a1ccca19088e27d2058c05d000a15140ee80b113e2111c13289cc83af075c08140b18a8a017400281dd0ac215ec4028d8d1e8e1b6c4ec40778d3e09ac05c80b10732195c03b89808a4715cc370439984d602e413489890e2e15142b0857b10161d2c4038761100a36341bb8dc30e0e1b2c32e8981013e1b142438522816315142b0857b100a36347a388070ec2027439d878d1f8a02c40768a010732284a34fc05d00091a1e7a58a808bcb1ad47d844239e8e29920eec3791221052e1ba891080bb1a1c02e85e506da137435084f71a9a108a0a1c6dd070205f41b082fd03e60a0436b82f3029639ac030814302de43140ee8027056e1a7611082b08d0f1c442f2443786a2151c2b1836b0af610dc34e87368bcb01741188a7e886b0dac1a784d481931c3454d4077813e1c04612405d80ba06bc0648077125d032621a80770b7e10d403b80c90f05170e49b904d125510d603b843509ba158c2a285750afa20143a7865712d61aac681443580ee032426e85450ac610662be895510221f0455e893680ef106403b82310e811066118807700ba151438883791042048409185e514c909063888a088463099402e40c984d2017203bc74d0d3e01742a285610afa202c399874b100e1f8c3c7824113e21d5404f86390462037c2c9843501b61a0c34385c300ee1064064475589ba271a3a6c5630a8a15f4402869f00ba15d4132871d0e991d4e0f582128e9f1abc247474d8d5e082234fc2290d3e137402e88110f8209a44e38747879e277a34fc5450ac615ec2b184dd00ba20144088d910f821d6413487470d3e0db48128a008e8f1b743a390028e930e046fa47478242276a3a1c7110e1a27723a0c71113bd1cf638689c08e773d3482689fa8e733f0c502473181ae009a19cc70d146d017619c805c8e0318e44e046db86ba3e1202ec05d0e1a1c0436d8a9a8e5305d43b38d5e8e3f1dac0d8470180ba1b6c26e85610e1a25ac50c809f022e13f45484677804a046a08bc1170b250f7e344893681770ddc574405d87be28bc19c83df12be158402e856f07be15ec405874b09fa19dc8908a89017a02ea33bc3df1a7a27a228dc7270fee03521efc5450db61c0438f809f127a28dc31c851b145a08a440587330ade0f7c33b86828e3f1c0426e89f48e031b6c02e84dd0a8a15842238d3d13e215c450c86e18a8a15f4405874b013e1a9a36dc27100b91b166af809f1256164c4d646bb813e24e2357c3df00ad1aae31c89368a6f18e44e340579b1a36442b789732006411c29b80568cef197433b46a781b602f489046a1869e283a34ec15b0e3d1a6e3df87b52079024e1ce80928ce30604884446f8e2611ba22fc70f08bd102e083840a8c0f394c33842b18562181a24cc6fb093101462a8805081030dcc040411f87f6047a222c34d0889101626e800487fb0ff42024191870206420f9c38103e519d61b5893e810304a404045a786ae22ca293c56712150ede2a38578876b0d444d9408f85de19d202ec05d0e2228a402e87110b4e3aa41d589de80bb169c047869b127a273451784f70a4e21c436581a10cba0dac2b1857d100a36440d18235024220443e0880b0faa02f4518805d13ea0d3c7ec815d09fa3a641db8a2c811f0ce404785a70ac215f440887c1079e34f41da43b787a224021dac05d138d023e1da84f7011d) (ReplayFast.packedGroup 6 0xe0c17e828105ea079c12b89630a86124c0878f650a2e24ac3658321069e374c1708ee9126e04fc03784151a5a059404942579e961b1c49581170a8e35f449b41cd92a2073402e860f0446228a0e6c1cd1e8e216c3e083cf04da24da0e6c005080a13f449b8039203a258c2a18226823f07341c4857504ae047c0e682570aea297c51b82f506d2079c2af810f138232141b08aa50a861c9c28b8807069e1fa404b8a18821f151c08742578e22095c50e857f10221f04232826d02a5095e03b857505ea079c18f857f100a0e0c17e8d8d0c7a1b2c6e9836d0abe1c1c32e82f50ae6120c20e847304ae01cc249850714610c7e17e857f100a20446c687970f82119418f83690abe0e0c383863d0cba1b2c6e981e1074f092405e911a84af157c6c687f10e0e18f432e86cb08e60e9c3a841cd839a0e242ba8a77023e15fc12b8810839b1c4422b418d890605940e68e711c5619240c644578afe20443e08d73079e09b450041cd8ab215c420e81652056073423a436f84ee0dbc86a845688a302f4191442f88a2375c1e0842e8bcf179c3fa824a8beb3c5402b40098fb200222f3c5650bcd16b61978aac8a77159404086d5025214ea256c54b05023b9415b80ed0d6a12b2257c761095e061a20bcf8b1c4909562498254871b0db43c041a78eda069a0ddc4170cc218cc10c862a837306e40dd87aa866315c4302422392a21b544b340a5844609c40524223814a09b4052826704450a6619882212115088e4b480a512be24f44aa89371ef6088c05c8369042e24ac24488d301420ba44a485030a16258c4ad82ad076230c2050c54d0142063c46940f9871a3dd2077c92512a603e44a040a592d203bc0524223813e027449040ef8e3225ac4af82230cae24dc355809f053224bc077826512790a660f18c268447257c130893d01de24bc0f190590e4a24ac05e8949013a036c6bb862281df15a40638299104e24ac04a8f40814b17a42d6896b12be25544b480a501de24bc1228363106903be1b6856907ae24f407789370d56027c8128837104e1edc32e80bd1b2236348019047024217d2077c3d70c2502964a889550cb224bc41a80ef127a19940528d8d1b5a18ba052c5530446029404a87450f6e20cc06f80db03920e4c3428075017a252417486091d6e07440e1868980de084a32cc9511b1e18be27c80048b5b17a42d6461384be24f22f4c96b0e1e25522d6c95f12aa24ac1b6827c8a4f24bc28fc96709c7363c4a8440d825204944ea43b5876a263c07a89ae876b03c40798a4e834315841b986d5073214547b2407780ee0ed428f8a9b081a3aa46a6912b1e960684529440d8a3e3534895840d09c5147e2718077076a032402e8a97073a20146c68a9b0d3206bc51744e380ee0ed4064805d0a3e3dc42ae8a96876b017403b84e3152e353428a8513076a149c53f87110b5a294c6428a6f07333d1c09483988b5b1c442d1ce1108a9149e2718077076a14546a68527081a27a2293c05d00ee2a5c09281d506f2364439187b70daa29bc6428a5308aa149a271c4e30e2201dc293c27114fd138e29383b500ee01742718361152e0e74451880710221b543f487c114de321454a80970bd1138e03b84e3073a20443e0845514a5149e1da807700ba2a5c1ce88051b1a3d1c293827114c1149e36d8a7e876b44ac29387110a4e01dc02e89b3152e0ed41ce88110f8225fc40387611e9a43fc2d18a6f14a616b42f4c3cf141d16b608b86c71529168e21b89e88a4f44ac2d1852700ee16b453f870b0e4916b627180771366157c4148a528b47149c03b85a307fe29fa2d1c4e3073a201c3b0807713663d345294527a256147e03b89e90862138e02e8077152d132e178834d071502c61a78369071501de03b871100ee02c41fd84cb00ee138c3858f4489c701dc38680770162132c02e84a50abe2704135870b0e4a15142bc88070ec220a482689f8899702c403b85c900ba132c25244d786b23d4a119c129024a274a058c0770a8a0174136852709c609c42b085a3150615e440288070fe21f8c11983610a8a299409486d520ba135c540851f09221b1c08a80b084670c443108c850706099c54084930a8a15e4405874b100e1e3c40287f10f2e090404f823306421a2c3ee857301b6121c20a80bd08ea06a41e881211055168e02e82710ac2168c2d680048bcf04a436a8db28b5b15145248579100a1e7c0408a648b4701dc13682710ac215141208a4906a615e4402880710161e5c3c7874b0c420c1413382338482027c3858a290d160ddc10b8487045a037c11981c500ea18c4109879b0d4914ee3d28db289c709c402e80770a8a138c002452784da01dc1388561135209042a28688822f0d7c0bf838305fa0a047b5913f056e42e485b82b10206045a271c4310e81132e2a28431824a1962201c12913b10e762af857a85f3138c2de8278859f1b2c26b42b98b5a264c07a89b4843b28144e042158296277a104c2f107250686178846e8163155c0cd84310995025e14082f903a20ad4889905a80ef01dc2a2805d0162001445182270daa025c1048a0100ba01dc05880970412001411488110f8220143f885450342197445186cb044e149c1c982e90502271c642906521a615cc5098121027e06f40b2882b084a3dfa104c545000a228c36a8209042a097c51142158a8a))) (q (q (ReplayFast.packedGroup 6 0xec3a0803b13da13dc01d89df080a06540d2869a8563151c4bb42af87be0012142c5431549087e497865312ed06962a189ea832b0f3c4e3416b94122554540851b135104b60978820812f2874012c097007604b40b5826f02d606542a389cd080a0ce4012419582d6273419c81a5032a10120d2c989207e28c20cac543004b0de46c787371eca04843658025144505ae13889cd032a0ce42b1816a832b26242b18ef3021240fc8288a2f146227d451b80950c7210cc2878a2c82d73f144fa412d812e142401d812d032a2732096c16b080a157c1af80970076042429088bf139a28a4518808b145e05dc1b584930af220844028807025e04ac0968d911b1a1fa451181a505f61c4405f86b5208e0b6425487dd0bd61b3431482ae82d7025c284816a832b04145148959131105ae01d89cd145227d41a7871106d6022c71641178a8e150c4c24097943a025c08b82710671045e49e803b012e273418684bb1b22101c511837b0035025e04b81058e2228a204bc93d0076025c08280771b0627342b180771e96022c2bd811710221f041b5902513e9045e045837903ba289416c90b51fb9025e01d8097020b273451484371311025e03b8d8304e5022e2a18a308077022c01d8097143a05ac51440978076287408281950076147449e833902e60d6410f84050afe201c3f489890a8e068451181170d8e025c518421f9312151c81d88070ec23f2c4fa4195807604141ff8a1c820b00ec0458a28807700ec08281e7032a15fa0f3c70d14bd06564028d8d0d32297a0b9c57306ba1ffc0899120820b022c01d8271149103fe40388ec807704140b58105011605cc1fd81e709ba001407f803b0a8e111c0ca8a6283cf0fec01d85610a8e111c7e28a0682e70414045803b0ac205cc1368241032f3f2c3b08807076d05ce0458105007605cc26e800501fe151c53281958daa370a0b9c08b0c0a282201dc03b02d70dfc18584670dda0c3a01dc9a91de63e5c27f803b0696001408490630a4a1ea41b081971502124c7798a7f1d520c4c53286d5043e1ad40b9833702d606b20b9c313043e1ad42498ef31d523e5c1b09145032a05ae287812114f641741d890d10fe5059e4028d8d08450416082808b02d61c2c392808b020a05ac3c1808b020a05ac4d4807707f605cc7a58483133a10742b980051f7215641b0817f15020b04142865d0cda16942f38a6507060bf47b58691056e059c0b282b1028a38ac76f8e4507f2311a0b9cfb902e60fea0b5c16b12aa05ac03b89a91f72079c0b9800506ee01dc0d08a65190a16bc16c865d05833ee4089911a83cf05ac4d480770aea0b040f383df89ba09ca160cfb903420b042a18a65190a2a02160c377088e370c16c8a770d9619741c182fd04b2419429183de833f150c34341738dae05cc0c6c571031905ae1ac830d02d624ac11882c106fe0d642b99121035a436406581bf20a2067c772864082d70dfc03b816b04e215fc4028d8d0d3227021efc41d0ae611e4853847f0ab50b061bf816a846308c413ac5591d7a0b040cc41058bca041402e80050abe01dc2df85470f06257c13783de820b09d4082826d0c2509d62ba85bf04ea10140f3862b1b9d09d61fd8359061a1c341bb85470cb20d5c10b8fcb01361ca43b2876304ea1e4c3f5822d038a0adc15a86b50d8e03b47d88aa48cb30fec319c26b1b9d18ae7e587650e96026c2a3881701be02f403d89450c6d184e1ff82408bcb184c31586050c660ddc2b08547000a0b646e1857b0cca1b54403896b0fd22a9450c8a7701e6179408b46338c0a0ddc2a3800505b2370c33286d5143229dc36381168c5f111c4b5462b89ba151c22386051431184e045862b0c5e09b4309462f800a157c7e2462b81161374302861387fe2822302c5611f89169e03b89488a3b01dc49e44ad89fe01721e0c66f083a12640b480b70782446223ac71312d511be1a790ce88af3d44113897c863f134467f421f9ebe3eb428e41d1842e169a054c5092135024e389810e8117024c0548a1d0e22087c01d840506be0c4c4c4854706a20db40e8808b1462124c7b284ad0daa288a10fc71113ea0db481287b90f7e1d843da8fcb045226247798a2e8153024c0548405043e0c7a20ac6d90d7d0c7e3888369082a265c18f9115100a432c51f44158abe043a10fc711012602a401d8405062614242af83692136370c08786cb0daa20344cf40a981521c4410f83891c6611943df87b501260c7e11482a514a5087e1c48e3308ca1ee43b089971f9627ea054c09309fe0014054831f06c2065c6d78d4d0a4a1ea41c9821f14010e4e388856106d20d3c28b431f8e2215841b4907f046f44ac28b40a98e220c4c779907f08ca1edc6c68f470c7a1b2c4068a010626203423287b90ec23bcc7e5899e8127024c054893d1292073420284dd046e183c22342378ae6157c389841d063e08dc2be8351102224ac3e085590a423e441c980ed12c60a1417490b11eb50c7e2a3854312563e444b141cd8ac2117c08fc34f126d02a604987130152287408f8a1d0e260e2471982568153024c0e6871300ee15841b6831f080a0684237810f14460ba44c482811f721484051810101510c7e33c838904e5095e7088464839b19e41c4871304e6047e202857f22222012049c11f12d61c440bf8575129224f41b48561039a) (ReplayFast.packedGroup 6 0x24bc49b895512a20d3c1c7903c82df150c4b1414b8e222a02047c0d1011e05bc388828d00f2067c1348f4b1de203b4385874103222a0454185af06f2052a0c8c1430e2209a454082af14c905be047871101a20a3403c826908e205bc0c884f708622a0a0c8c28d00f20344047816f04d209043888269079e426c2b18a811f3a03520b7c19f01a20a3403c82690e82023e0eb808f02de0a3403c81f11e9606441d1843483230a3403c808f03ae07c4778836b0ac615ec45182350e6e204436580bd02421f0489a81bf03222af423341f1886e41fc22783a3133d075e047816f03e23d2c2d78e5f03ad07c60b78471011e0de40b7828d00f2397c7b287370d9604841798a6483af3bc40808fb906f20a3403c87371fba3d9409080bd0d9644d40138a6503230e040f88610811f067c0478f4b034a15840cf816f051a01e42bd88110f82277c4e388a3069e1b2c4bf8190811f05bc0cf89df12ee0ac42b0819f051a01e42bd88110f82228c04786cb032306444ec416f81a20a34134807881a3067c068816f00ee0ffc34f855f0c1e1064497416f81a201dc2df80d1033e1a7c0b5855f051a01e41be807712be11341d0416b80ee24ba068c0d107f603440b5870b06c20a347c7807881a305ac23a8f4b01a2101c14589630a863bc40808fb906c205f44b3824f051a01e41c0828105fa39ac0b783f9056e088401381f103ae096221ac5630a8616bc509843514e111d6068840705160014146807906fa12ec226c30d1b2241d400d89508517101c0b580d11f720a3403c84f70ab2258c2a1828a880f101c002855d01a1101e0b580d11f720a3403c84f7028611342a18a711f82101a226c55905170de416c8fdd0cba02f420e856f058e3ea489a80390e6103460b5819f01a23d2c0d289df138e0d3c81940d1833e24bc0b58fb9033e0a3403c80d113da157c2bf88050fe211f44f6837d061a0d840be8281190a39ac4f5816f0f4e0fe434884a10442009c3658d7f0c9503460cf8fb90ab20a3403c81430516276439f865d083a15bc163803901a2035c89a8fa9004d05ae146807902d61c2c0e183fa82d7113425e816b08fe0de425484d5135211d44de44d58a8e10dc0ee8a82897b11fc0b5819f13da25dc4ef855f02db0db4087416b82da158c23f828d00f20de40b589a9130241fc26a8abd133e1edc10fc381050217b20b5c16d0ac611fc21b84f702d505b623f819f13be15d41b6871d043e05b44f5444d926e067c497844d125512a650a89810a8e244223fc28d04ca01e223ec10b13d911d64d28d931579093e127836b06e2252a233ca011cbe24da15fc41d057d10ce27a8004855f0dc415740d18ade107406844238e2229ea1fcc2810e92000c15b43cf8e2226a21cec1a9035a387c298430b8a62011c32742c19cd605ba10ac15b0c3907364038761100a36342a38d5f1e8e28020e1c3591f1d067e14681af00f1047e2af89a11b5901e603c811f033e09c42df419f80f209c401d8097001a01e408f830d0abe24bc0e1837b05023d0c40288ed033e32140ca857c8387138c497419f87ae25820cac5471255047e01d8079012e003408f82710b92031c1ba90350ee21e641358dcf1c4a1bfc09283750e4614541d5411f801a025c08f837508f9047e03c803b012e0d6408f8f850616321415881c2823f00ec006810b8342276203cc10b0e22042c03c800d012e047c0ca8d8f12a232144ac892a832b258c2a18d3c823f01e401d892e8217255403cc03b012e003403c810b0e22047a0a5d0350ede013c3b687e90329047e4ef811f1e9611c41d5411f93be0dd4085811f150240d43b7804f0eda1fa443589a90d9616bc38580f30295047e03b8d8313be047c085419590d61b2c0a5c4cd0aea36547d882e90d6a1be430f8510823f0dd481a87710f322a04504886b06ea031c37f8e248217042c1b4847d02963d2c158839d10221f04136811e8297042c03b81a5073a201c40887610f82047c6c189eb21fe25da08fc1950217277c0a5819f08e101e600680970076047c08583ff12aa01e41b4855f0273043c495407987fe3d2c4b5807912c5042e1fd81cd0272085421b89a51b222704402810a842b157c1b4810f12ed073609c8471042904e66c18076823f003404b803b023e25540e6896a823f047c1fd82c10a8e0ac4238898106ea04e44d242c182960b0208fc3f9023e3d2c1fd83ce823f047c1ffc47512a9047e1fc837512aa047c7a58962823f157c2a1811f0a2d0f3e1ba90351b2220143db814b11da16bc1e78a1287f31d0c1608f4b03490b061ce88110f8237ec4ef424f8abe15ec39b8811025e1f044a58abd12690036006800481930324779873c801b13fc160800d012e09c412743df816e40aa1a5c5631f8234da127c4dd00ba0dd42b183df0b7e34dc0638dcf0ee2085c3cc824f0cba0d2a1efc4f71a7a0f5c142434b858e16dc31b433f8b920c2e4f8807913d50b060068097007609c426f828b89ee06920e1c28b13e1003600284ad000a0b0404b800d0e22070a157c5430979070e27b85630b5e1c7a006c2c106160034202907f09ee426c717400d855e00ec27b84fd09fe120c2b785590cb6070c1f28e2b14420034685430b855e0b0418584710ade158c2bd830f867e2012185c09706ea13dc2d7848309fe15bc2ac8fdd0cb6070c05e8fa08583)) (q (ReplayFast.packedGroup 6 0x41e2b9810701fa102c0b281fa825706240cc41058e222992026c267009903763888a7e809b09b4138804d0209036e17582c8809b09c4120871101b6085c09b817d04e20a34385878300ee15642b080dd029616bc241841d07561d042b981690c62190c324804d0846187c27e80050a7629940818fd7060a1be2026c0f506a60a2c0958807101202543c787e9009e311c117804d075e0a74159416984e21e0c03b841d090615842ac870b215e3a948a58095015a029c095842309fa0efc00281690a7629941c181bd060a0a22095c28b1f7a164a06ec3770ac201dc0be8507084601ec0e58741090615cc13a8e571d2e02f41e884f701ba00143a2874b0f2e1fc44058e250af21bfc28a8d4681b71c44138818f14fe3aa404f86e30e824454532850909fe052c13b8561042e0d4c0028579100a201c4058d8d0f1e1d2c125822d01b6091c09582d4831f04dc138818f054a1d020c7c2710e1605dc45d82dd0eda197437f82a1090642bc098802c826f09c41208271079e085c1a98271026e0ddc38885471abe026c0e887290ebe1d940c786311b221e4c45d822d052a1e0c3a082c300ee120c2b98383060a07c46cc8c1d040a318209bc271048209c41e7821706a60ddc38882710a8e357c394875f04ee36443cb88bb0e82299418c8383026e11447e4430b8fee0bca180cbf71f8d0bce2af857885bb22ec0638375082d0196032814c85930d3489942c38f06299412083cf088a09dc10b81750ece2812096c37102590b0619782c2856f049420140ef81de0abc33942b18e222922157c0f101ea268a150ca2901762992145c5430af109d624183c084d30dac1c542598aca0e62112c573044908c61ae8230849f0d7413a42358c1e0292113c0971435023e0ab808e80f30a3403c400d851a003203bc15700ed08960bf8326844310241e541678e26145a004c5090011008613289f48013008413881670012008455283d704ca28c20b3c00900fe27aa095c29d05363d6a004c50f004209c427f80210a8601fc00d80050ac208940b38d3d00120994516400980420c5c2a182211a7a23b44028d9102ee363424983b10766099451b88bf0c2e400c7cd8ee9017e030c095865f0011059e010807f02cd08964e88d3d04ca025a0b3c26502cd088647688070fd2124c00d80d109560a7c1508662825f18a433587af106100862bf82250ac220140108d91200634dc514822109fe04ba112c07f0042277a110c37905910086284807f022208841128563004215ea112c22513890886088807f138e0dac40887c10036054c1c84111869e04420e4c0d70311059e19f89cc823f151469e407f8a12089c0d781c90aea047c1ae807e823f064408f8227035e28c401d801b222a059c50189ff02a608820b3cd4d07262a0208fc1c9035e064488a82350ac2150c2bb880502ce36341bf8f4709b2288c08f8a76846b15842a1801b06da054c28b4227854a07260e482350c0a284a0e4c23512fa072482b89a32136089a0e4c2350ac225f40e489a306fe06bc4c282170ae6366405e80230cca09c44dc41c9846a26d42b0897d0036264422b836d039240944cd87b7026e0c1c6c687970c7a0b74365865d05c6078484f89851eda085c1d389b8846b08d42b0802522921d844038726846b445411a824f20ae26a2127c5430ac215ec4028d8d000a3d1c4cf42358ac206bc01d836d0a860d3428b41c99e8e36140e442258a8640f2110c2eb071907c60d6830b073902a64028d8d1e8e2542012c1af0075006e01280a9051a006c01d805d1ee23bcc1584025804a0a3400d81f1015200342af803b0af620443e08746804b02a4146801b0076009413884de83e302a4146801b0076271a054c05d015242f40f8421f9b1e2992054c05d015207c6146801b1a7a00920d2d0bd2135067e112907a825f2a0c0978a648037017428481af00ba006c0cf81cd034a13fc2b0857b100a36340ebc9d91e8e27b20dfc1a52075067e02e801b037e067c0e68daf0a8205bc50a8a0100ba36bc2a0836b025e1cda0e6c10906c205f4140838105820bea0dfc01b033e001402e90bd0ac609942be88051b2241d41d18a6482df0d3c71740218a86284a00dc01b02de158c84d857b100a364402e81bf06f23d9480186cb024200844bd812f032106fe0b78563213615ec402805d0626067c00283010ac607342bd401b82de158c84d857b10221f0455e8fc5100a364402e8313033e00144d4907506fa006c4cf419f89fe01720b7c1af12ee01740b78fc50abe064627f800482df06bc4e3410b8d7625d44e140d18a8623b42498e9280bb0344047805d051a01e4130878281a3017414680790aea09ac068814721762d3a068c08f00ba13740c8408f80ba09b4047847f07f5023e02e826d00ba0a3403c826b0aea1c74860857500ba09ac38e819f01a2023c2668125029e3252068c19f0216023e202805d80ba03440478077051a01e4134878280bb023c0b7805d190a067c03b892f05fa0a04146807907023d0c3af85c312bd0176047807700ba06460cf852682df023c03b868d051a01e4047805d033e158403b857b100a363449783790e6e411c09086cb05e6147a047c0d1051a01e4134808f0f060344047819f051a01e4134816f1e9606540c8416f811e03440b7828d00f2067c13481918ac215ec402892f043e) (ReplayFast.packedGroup 6 0x1dc0b98561009a00ec006808b14520db41764075809a24f4012804d0ac2017c03f84050a1201d203fc00d00fe24c47e2892280eb017c02681170ac20094006857d100a36347a38075222a288a03ac04d004a00ec4918075127501e62b0836d0239017e026802501fe24f2026c04d00ee009401d817f001a15cc02f8173019a120c06784990aaa13d413a80051ce210fc39680bd00f202dc1f080dc819f017c02680cd004a01dc0b9909b0ae60ddc2b0803b001a15ec16c8dc3100e197436587610fd239c421f8a05017a033c0688005058e037600689ad00f61832068d09b001a03dc4cf84cd137603d47d88717074a0c0c3e140cd801a15fc0268077004a017c0b9803b100a201c6c687610d32087202fc04d00be009401d800d0afe201c40887610f82281422a89a880db120c2b9817f1d2e0f94066405f801a15fc02680770ab200942b983770ac200ec0bf800d100a20446c687c10e0e115432e805f093201b424180a99ce210fc03c80b707c200e411280ad0786311a03ccf79057e0f0c054405f8ac20ddc00688051b1a1c1c32e8025009a01dc2b9817f00f2267473880cf019a017c00240cd887e120c2ac841d0be2035c1f1853f031212741ef405f8ac20ddc00688051b1a1c1c32e804d00ee00942b9843f07a239c405e803b10221f0422a86670cd21c1440387e90fe21e5c07b86cd0b5e239c5408a0901ea20ac7d88217024e1ae4124805f0b3501e64028d8d004a00ec02688110f821154036c699150d0136036804d0ac2033403c826f001a3f1449b407980da01e449540cd80da01e40ca862e81870034061406d80da013205fc0d11255013602680bf001a158403c8377027102fe4aa804d80f20034012803b019a037420e800d001210140128573007605fc02684830c9a26a403a8a8104ea0ef405f404d801a0024026869281bb00341bb8561004a00ec06e834d046d03760068025007626a413d8a7e81a345244b140bf815e446c054c039044901d6006807480f3009405f80ff02e608d42238079000a00344af896b04521b6c05440bf804a00ec00680bf019b0d3412b40bf81fe255203cd057046101d606e914880db00341358008804b00944e6806d00f201d4012800d12ee24bc39589d080db0034004840500ea009403683770abe00344bb826f021e277a03ac06d04e2009403a80bf001a271c08889de817f360c0b54075804a01b40068009080a0ddc03a812d207e3dc44ef8f65006e1b544e88c8513b101d600680091b060034004836309ba10141bb85610bae27ac0df89e9092620146c681d7060e09bc4ef8517006e0c844e887dd02120bec77286b50d823c8406880cd076210ac4f1842d00ea09fa04bc62704f1009607e80bf004a025c0068989127a151c5fa8a04817f142405f40fd817e00340be80250a1203f4099893c81fb0014061c4f5095902fe03680c3004a28c42148679017e00142b1800d0e4e15bc18740c380ee12b400280c3127a003433c800904de28c404b80bf023e28a2061c00d1a9a34f2036c0c300da27c2061c06d139a003434c8d4b10b101b6012806d146d02fe1bc856302ee00342a184931eca3f7416c8ee90da202fc097406d804a0414006806d080a001407e80c30a8e04aa061c563001a15f44038761018604ae24d898881fb00342b1808b0afa201c3b080c31312158c04b837901160474514835d0ab200342be880505b219747ee80bd083a15bc3578fa90072035c09540c3801a002404b8a051f8a24c2036c025020a04cc07e893d085204b4323800d06f2025c2b181770afa3d947ee82d9100a201c06180bf0cbe364480184cf0fba106c036898881fb04cc0068379004a025c08284290ac605dc045857d1eca3f7416c8805100e030c05f865f1b22400c26787dd083601b44c480fd127901b63b083551c0e13bc0364133801a1572096c00d0b8a0022082c105145e01dc49e800d012e002408f826b1451047e006858e823b0d340b34105801a047c1eb8a9a812725dc04989f081ff0034075800881fb00346c1800881bb1d8407f40c981ce0472026cea90b5e171423840258696003600680c9009a00943a0400d81920fec064804d056201740c8800d01920414099400d8192003406e8545009a03f2006c0c9001a04b4099c263048104b600680c9009a0ac402e8191020b032402682b100ba158c0cb83cf039a142408281a502590036064804d0ac6025c45d8d91100a00341208d83076e0f3a006c0c9009a0ac4006809700ba067c2c08e87079d03f61d58096819303f4138870b01921c942e440c984d603f4138870b1b9e070c07e827100ba01340068097033e1b8c06440fd84e2079c026c04d07f60134319804d02661c2c18a8dbf0b92099419c837511761dc43cc80c7042e09240f082dd06a61db43c7856301fa16fc0e5807500f618dc3128213038a08bc33e8507050a0eaa099c04d0266013439e80fd0b7e09ac6e7809b140a1d943a5807703a218c42c98637057e18b42b086188267099419c40fd809a1c2c18b80fd207e3e7c6df862d06fa172419c856311763644402828a81fb0994026870b0e7a151c18b80fd20ae43ec252835b1b9e0c2c7e540fd809a17242b18547067234dc3b68d910ec220147e58dcf05e61012075c0eb01fa102c0838015023103ae0d98133066e0d8c0c980eb0729)))) (q (q (q (ReplayFast.packedGroup 6 0x52a046c021025a09ac1388265012628bc32b86391676052c1ae8f411e92154c8458b3d1a0602342b58485145a3c3c25a8ced076228c2049c19d01263d047a4856b090210740f490270e16197418d8e171e9e452c05e882504a1024e2a8819d0ad6120420e81191fce04dc29e8f7917ee409c12880471c2e394c2fe80b30126007429f813907ce37941e64139857e0a5a08cc379023215a409c80bd1e71052e08c85f9145d04e620e84810ad604e2010c26b004104e6128860708f104de24085510b2e3f9a09acbf71c8a0942099c59d201104be2a88f78825b09c41328a368233262404d89f481b301645e2815f18b900f629b89e880532bac559815915fd004e135837f0026180c3228029007e00f482840298026078c1279057001209c408e865709fa2f9403d8054802700140068029064a315c13580d906ba05cc2b984270026064a06cc029000a00341bf835d0f0e1ffc75d80d9035900a61bf877d000a003409f814510a20014006813f028a04d400481e30052414408c8e4306061b6c08e8657005f337c5f2815f18d500a61bf835d06060e6c38b826b0052051409f813503c6195c08e8d028053051409f813503c609ac36d811d0cae123c0b2846907d200a401f804900360c0c312821305b61bb468d8d191a2e32ec6868cdf0bd600ba009c37f2242004c0d6412b870606f43be411f86a205d404d84af00450296274811080130024052411d80122d3208bc009122504460048a98821f00244df4109801228ea083c00914e904160048aa281ff00244f040fd80122942075c009128d03760048a5681a3002452340cf801225a2066c0091419030e00489a6818300244d840bf8012265205dc009144d02c60048a2a81530d5c16b40938df61bf4030408f80ce0f9a045c009146902160048aaa80ff154c831407d801227ba03cc009142d01de2218f2680eb0024154405f9ffa02c202ec00d0321015e004841080ab0024547404d8012031c51a404580120b12006c50d008a0994006404580120034133841080771c3c1b681d2801b143400680378022008e0048a5c80230024042400d8a1a002451a850d001a0a94004800d002203ac50b8a99013e445453a82eb0daa0c64011810715a60154090836e804700241c484110c420c6488a8a7505d6008c7218e0d008a011c2878213151e372c40140239d620484347401180122a1481f837f0a022a8c7cf8aab0e1603ac50b9005054a2a62006c0231ef6002451a800d1ef6008a006c009001a0da4011834d13de05dc2b380c7125a41ec385876d0ee236443c787990f6e0e2c310826d142e085c86a8e25006e0a3c32e809f045e004454c40238012008c2868a34804700341a6850d001227bc2b3800901821c2c496400d80120034011803b0e3628d201dc00d00461c6c004835d13de031c0bb826f142e1c5c79e8a750176069a011c03b004607a400687190047002401d8d830aca2aac4f78a35142e03040638665042e1c2c011403b8a1a00240068565155627bc51a80c10cca0de4385883704d62d3201bc78f063900960048a8480370024060400d801214345424009804a06bc006800900360094131800d0012006c02e802504c2013401d855f00ae00dc4ec89df06e6024a01bc00d0012006c02e802504c2015c01b803b09d6087a02bc025001a002400d821b04c20d7c2ba871d169e2d443a4403780ae003400480370035015e0268977001a002400d805d004a098402685750076363c38e90c1133d00de131802480130024012800d006e015c2b08fc504c227ea02bc037001213ac5244037801201344cb400980ea00342b08009006e05b42a38561001a15ec4038761140a255201bc009009a003402b80370b46065202bc04d13510026284804d213600342b0857b100e1d8402b8a05001202fa02bc04d213600dc026802504ca26a2026c05f00ae01e4026808f00ee05f400689d1026613d452d405780f2013403b808f001a015c6c189d114b227ec2a1816e80af01e4026808f14922744099805714b501e6006804d0b4601d403c4057801a12ec2b7804d00ee10742ac800d0d5e015c01c83e501ae04d203cc02504ce013403b817d001a01f403c8a65034210ca03ec04d00ee05f40068079086601e42b0804d00ee009400681330afe277c40287f10702156420e80d30ae6211c89a8121028a04fc03e818903362b7c0f58305065e124416782de80f3017c2b0804d00ee15640be800d0aea1c742d789df16a215f40ee8d0b100a17d4002404d809a01fc1b68009001a14bc49b404d804a098c004807f00f225ac006800900ba0db42ca804c80ff002403a895480f3360c004823500ba01d44aa85a700f225aa03ac26500490136812804d0721017e0d7802480130034004825f004901361a68932807700342028008804b0134012803b02fe003402f807500ee022c00284f5022e158439c807e811701d402f80cc80ff017c026898880bf022c012857302fe003402f80770906156403f8275093202a2045c025009a05fc006856100ea01dc04580cf09ea030c20289871f8a27ca061c02500ea022c02680c2819f0134012803b022e033c4038761140a2622067c00d0af903360268025018700ec006872d1311022e03a8077004a00ec0bf800d02e601fc061800501ee09cc012804d0002288a03fc02500ea) (ReplayFast.packedGroup 6 0x125400f409b8266096c36f401f81a2015400f809b1ef629e2068c0550e362a4404dc05501361c6402c409b803e29ec068832d1e7e004c1be809a81a319e42a9817d00b20d740098f491e823e040b8809b04c2422c14c865701ae2cf415585032151026e04a8a2d1396445c4f1405994f6007e00f8d910f6e007c3b887990eda1d8402c89e301a2282c1b68055157a038c51680c71c4a140c37f80f9151626b402e895b09f221ac002401f80b2278c00f8a910362099c516405980aa0344505836d0246411402c8a6b05de14344ad4059803e2a440688a0b00aa048c02c89ad01f21d943c9875f0f2e363404d817506da411417487151b720e0c7aa826712b628b42658f7d042e293431887ab05ea00142448565215e197442a405981a2282c1b6904500aa01744ad84cb05de0164526412380aa007c548871501a2282c3dc876101f23e0c4d640f980aa410c09640e3803e099c54840d1803e09b454840c3890204dc7528135205d007e00f80c3135a038c3dc87610f6e363406883510e1e00e402a856b083a278c0bf847b145a117c6d68513000a062c6f284ff151603cc4ad40e386a21c3c6f340d18e1e03443db89fc81a31c3c3ca80548187007c387836d00aa030c4f183d7145a1e5412f87b7204a282a061c0550e1e038a00fc0c3135a2a2402a805d00121c3c00f89e301a229ac1c1822b048a36ac5268363017a0bc4505809f1871034647b870f06da35cc3db87bd1b1a1ccc0d78a2d0cca06ec38186850d061b4c36782f881871c3c1b6827d151101fe27c805480b308ac535404d80b2085406c403b80760e24075403b806e0dac26587b71b22013430b401f86d6007c004805d135a1c3c13e401f86d615a438783d7003e09f45168a6b135a00ec526834d05e219d407c81210d96276a01dc17d0cf2050c17e8147007601fa00fc569003d02fe06180d106a202fa061c34d06aa030a06dc0850246033c13880110046041c012805d021e036c3dc876122921424082414184da01e2066c05b1b420382060c19301820332091c1490246041c012807d0022008c0a086d50771052613880848283011409d4123810a09c4083802500220bbc011834d142236443db8268822705d41a6809b095d0426645815918c903f6091840d14d903be2a8841d0ba503ae13380568183027c04d80c081c317bc74540dd81de0abc4c540d7951218e450540bb94be03c40b340998132303c33f8c12813319ec3408c148127153c24b406d9a6a34ec1f68bf8808b026427f8045001213f40498013002213dc02a826d00d901d61b68377017501b6012836d00460094178807501ea0412022c099012615c40bf841d0ab2120c036870b008a14fc06b849d01ba42ba022c0930ab2107404c80450ae214e437d8adf014e02b407086710319035e04c866f0cda120c0498559083a15c40bf80d701d614fa036c0990906024c2ac841d09fa15c40bf803900da035c29f866d0cde03ae24e80b700c206440c640998226024a022c0930026015c02282e909fa03ac1b2833d09fe004427b859901da024c0098099001201541368074813315c40bf841d0ab2120c0e4809880eb009403a8518808b03f40758385070604246e584ff002213dc2cc84fd1cf6084c049811304da3f441b280ed0026139437c870b0d2a01b4004802500aa01d402283ba8227004c02b40fd8126004c07e41098126004c02b862109fe004427b84fd01d60cb40498571028206ac08487ff022504262cc8e7b0e4204220a0c14103be331c084c20100a903ae27e80eb009600fc04980130ae206b42738055040203f6310805681d713fc00884f721520cc206ec649038202da049c10f012609ac0a4409389fe004404980950046033c012836d02d1024e27f8fcd0292024c00880dd0036044432680cf004a3be4022836d02d9037627f8fcd035e024c008817f0e16052c07e80eb044e042406884f506d20bbc1ed80dc8297024c08883550e1606bc27f817f09ea033c0828025011603c40c741498292026c03c414980f2024c08881490cf2006c38584ff02fe13d4067810520861d7c3b287970e96164c02a8945017a034c00c808a829313fc0678357002206540a4801b14be1c2c07881870ec21ee4104814a8293004401190c306ae05d407881870ebe1d843cb87b9032e0dfc045821706ee1eac54e81071d72052417f8450832f3f3408380db0049065604981108327027404f8980812713fc2b880371f9a10a40048107021e0d54311809d0eca1d843a587b901261a9c0124191878a076a0c7c54b0f9a11920b9cc9102e62f920bbcec7005105ce0ac8c6a82df323c0ac8c6882db0d441c587b90ec243fc0824123881a048c4f3416b8a523afa0b4c3510485059e52f80f5137103e61b680f882cb0d741cf414b810a1c645434139837a0934013412d8a062a2a08ac50d00a901fe50c8079142a159403f898120fe04544e3845f13ea1c3c1b6827d0722283c069848b0f6d04562b2845f13ea1c3c6c783a3140101fe50a870f00fe01e47d189371e96284c2498259140208ac1d189c680ff01e4096811500fd04b67d18a15126e27d46d6812d10b2271c3b98bfc825b0d841228a15142627d450086650bcd046638c872481270d9c177838a811b15a41bc90e503450086132808b011a0084096826b04e209944e684950026)) (q (ReplayFast.packedGroup 6 0x21140058ec080030034138800d0002006c067807d0076009200dc00d0a120172000c001003d003602280cf00ae006c0068397004201d43be807c801b015c00680370116043a01bc05704d6047432b81850182309a006c037051a015c006810f024209ac0588085004213fc0028061069201f2030c175006e02140ce8061061201e2006c35d207e0032030c08700f9011602b8061006e011400280b100fa03dc043c001020d0116022807d00ae018604280b107ae02f2009c061010e3d0404a80a3000a004c04f802080270234043808b01aa028c7a48f4100c2004c04d8165000a053c05084030e322f52050c26b0086028204dc271010e022c04680a304d603540028f4100c20d74009870b1ea6035c18a89d9013607a4887409b88062f2405380a521da026c5e8868113e1029e37481ff17a60b2c5e340a588062f3a051c4f9010d02868878fdb032a020a04fc0c717e241ea046c50b010d022e286808680c30184043c2710042042c03ac0b107ae0212030c06102920352030c50b00f500366e48ed90ffe029c0728e13004e04f4006405f89260e1a027cfaf1cf900d6092808c80471bdc5ed4011991e04b46444001810e000427b813b0026043c13880210162021488a819f1b5a06944298761015209ac03c4001835e01d405f8011001200940008057010e13dc08b8079011604ec088834f0aca00d41c88c2f01a21edc08786d10d9a36347a587070c420c140118667013e0bc402f863b0b9e207c2fd8cdc806b015c04384f7027615940008079035e022c10b8025069e00440888075017e00241c1870b009e3d2c31083050146008c822809f006a1edc3dc87bd00be36343c7874b0c6218d4237806102861c24220817b0da21b3406280e280c31974352848700f6037a027c079042e044408780a1006d004602b90c3004a000405f8057010e13dc1c18075000a00440a98621014a0e443dc87bb009e02b408785070046033c06882f10d96058c0308121060a105417182e103de07b414380b703121a8c21740af9f8e0ea2056c079023e022a052c057000201e403a8025017e004405190450f721c2c043817f0046022c089810f00c215cc241813104ea1a92051c02305e2033a030c621060a155c20a86f90d8612fc2618061065e0a1c0cd80ad0312029c0a280a480c30e0c05182df05c207bc09f8061016e062420f40a59f6603fa000c057010e0e0c000864d0ae6213424181ad019602bc0de4001804a02fc02b8009010e098c0008075021e069401b80a50ec21ee426540bf8a12021e04380bf00ad03462b2836d1b0e3dd205fd115008a021c0cf8005020a004c042810f006e0d5405890fd0ebe36346d680bd84ca022a043c27100bb0044011802500ba033c08280eb003e099c182808700ea0504178834d07161eec02787b90f3a1edc3cb80f5070600d410b8045000a05840908127035202f422083230cd2199c15382a30f561adc0bd80e2810f099c045405d8cf2036c008810500460c1c0d88075002201740878175017e152c8a4875f0ec61d843f881b90fd61ee4310802507220e2c38584ff000a124c04585650fba079435a86b90d6e0a4c28786f90f561b2c043821909a6034408a82d08363427c075c01103aa01f40828023021e45243af8d91036203ac04541d5804a017403e803b019d06ce03981b28207040c17341a5834a043a0e9c5511d4d07462c5810c839b34d45fc81391a81072e02a8ce8839304d4650416d8aa205b47f385b30266002c1f3820e838f2f94676813519f107165f68cf3026a33fa0e1c5c70b9a355a0e0c13717c106fe5f38cfb026e04d46878cef0a060a0a0c7c18f17c103c64dd80f101e729640798996837735842ef8ca4813b0f1c2ec815700f616d479385dd076a046c5dc8e31013a265a0dac2fd0bed06ce3c48e8305ed069e66c8cd7025a33720d2c0f1006d058e03d81628347350469a812d1a75068635686f8821b33d4674812d1a01007600e800f0219067e06a80ce832f0a6c640419580ce0942006c00d000906466ac8d63026a302a0c7cd01027233a20c5c18b17ba2f8c0968bde830f0b940c3418d978a13445ef418b831633ac09a8cf6831704dc09c8ce6830f01cc171417189fe10ea0b6c84f1d4905a62d88a8282cf140c2858f68829700cc5fb85ba8293003427d8004828f17f461041439b1a1e5c42a87aa81a3153402a8254817302e4068401987ea006209cc3f1003104de1f78018826b0fb400c412d87d60062091c3d5003104561e980188217004c03e40ff870604e2070c05b01c103e6276832a81c706d40e3403f8aa636a401f8818816302c404240dd8a06161c2c18f1c81af004c27c8165029d01ee03d801881ab125400440d18cae042c612803d807a27c2036c06d003102ae00c80ab19e502ce2ea8dc481631c2c33c801a8103055c06e407f98ae1e1c0594059882613c400c40558762006200fc67901b5006602c80551516006400f89ad022a256c06a826b1415015628180548033020400c8a4d00aa1d7c6c880b103aa04644f140198ebe364403f8019010207545464081822a256a00cc11512b6278c138805500fe0014548871920b202f43af879f0f2e02045358f5306b606bc5058019145902c603f8a8c803f007c02c801301fe0344042801b0e160f5c13280b081a309c402c401f80b2) (ReplayFast.packedGroup 6 0x1acc19440f1816e01f4058801f013e02e406380a90066053c1e481150dd2062a068c09f016201f408284d7029d031e0fe80f28173027c03e801f01b60344103826b221e031c05c80f101da0d6415e8337052103c604f80b700fa007c0cf80db01a209ac88780c701e202e2068c013013e01f4058819f009a02dc08d800509ae007c192807b056e2f12057c0d106ba166405740b9803e01f413580b7009e02c4002807d064a09c40cf80a118ba049405c40f58b5a3d4a079c08b017e37c40188033022a03e409640a980723b1c05440f181e60a3407a80f082af369437c4155810e01740808145018904be0978c7c813b0024156809d18cd052606d8106828b011c21e83cd166e16840294107801200be0178be081d3041c22480e8828714fc0a0c4c701f21be2097c12f18f5032e78c8e3d0876055406583ad01020174742407780ee359a09ccbcd194604e464e413f850201cc44e90e6827704dc651412d82fe3b6c22e811c822335a46b28137181903a601980a5013503862688c04819f082c15d40bb8102026a017cc6702be336a006cd03001a2f9401780ce816b00e404580bf1e1e012c26084430872088408e85a10176039c05a84a2819f33e409b8d0c805f00bc00681c68147002405185e8805f174404a8e65016e01f437b83c7005e028c0cf85e91a3903362e880a1078d02f604580bf0a7e04b42e585a1078d02ee02580e710320762054c08b00e204ec0a9815701d100365f2800d075e00ac03d807d0011024e3798044805702040508f78801b2cec0a0802b001a0284088841d015a02042dc84e1027900360a0800d00572e945c185d1005500360a08b3b0126116467680cf1676050c409846308c201cc21d800d027e02f2049c093019a05046ae8c45193e01f4004815d0dee350a049c0ad02822cec05d80a90126001c68040a9967610ec05487a28177204c0a0846d08d602ec039843b001a12fc78780bd9a56316c6b78d311ae2320c0708da3143d02ee066814107c6177c05e8f0f0176001c6418159195d05060a080cd819a300a0a1c347015a116425b413f815a116425c40cd819a139c09f8f0f02e602ea09fc0cd09b62b1459d80ee819b2b1459d813f00e62fcc5628b3b10263c3c21d8bef178602a425f84b3015a3a14608853f177a287c2358777019a303a0a0cb3b19da050c0a280730282204c787843b015212fc259815318fe05640a44153815a116408e414987a22cec5ce8d2f196e35b40dd8e85143e17f462c87771ad636847894141967605020a2c14309ce05140508d02828b3c3c0b94143967602ec0508b9d0286136c0774143967602ec0a0c0a1173a04fe09e84b301dd04f602180ef008e0f342d0859d02f2128a05dc009017605c209dc08b017e38f422c80a1023a002405d83ac8267103c2da407780ee358a098c05500bd04be09b8bc0825b02a405f84b30239049e1d6811c824331a4632812d18c5047e1828786823b14fc01cc335007104660bb8008822f045c63e403f88023f1c007803e81d303a408c410b814e042a08cc4631bbe2142085c1190c360b3405886f3011e042a08cc095016e1bcc842818e822f31ec0968c76822b3d4c1bd8d8a822719540cb400183a60002088c12f0001043e0df800082170744000410782ce000200ec01d0001035e06b8000807f00fc00040dd81ba0002049c093000103be0778000820b0464000410382d60002080c4b100010226044800081ff16cc00040f785a60002075c20f0001038e128800080a3014400040df83ee000206dc1e90001035648f800081a33d2400040cfa0f20002065d02f0001032679f8000818f3d0400040c59b520002061cdd5000103062c28000817f160c00040bd89e6000205dc505000102de2818000816b13ec00040b189f20002056c56b000102a62a78000814f1c5400040a58ada0002051c48d000102862408000813f1c64000409b8b1a000204ac58b000102362c480008117161c00040878aa60002040c551000101f6286800080f3356460581391acd01de09b8c0a80d3000420e84810aa215ac0b680c317ee213c0998e5080873f9c0004039800201dc03480430a1a140c08d801f0072162c0018345067a3abc03c848d001202d411f8aed00fa0ed203cc11b0bd22bb4040870f017501de000850d003e162c19e80771d5e01e401c40778002143400f848d00ee0022042c489000101f60c98ace80d30004021858b00060cf41a18f8d057a000428685031f5e142c01c8a6700d201e62f4807780f62ad2034c0010b1614ac71b40438002162c19e80691f46142c01c80751f1a3e0c0008fa30a560e5408084f900f2142c01c8199008601dc0b44079800214cc19e8245035a43640a840778072009403d80771be22ad203ac00101aa01d2034c0010a060004285806880ef04945804069800214cc19e852b03320e54021858b0292384c0d6859901da1bf41a286fb068613e4002806900e6211472283e708c61224240825d0b3a180400486c902061be4174801300720094262873480d30004295819900ee0e540a4859914ce01a40c54075801212342f440698dfa0d0c29c806880c314fc25a80c880bb000401c870b0b55015e7b08000808b38d4000403b88ee000201bcc9d194204b4651402593be1c3c4f840219b02000200fc50b0001006e36c86b2801b))) (q (q (ReplayFast.packedGroup 6 0x10c003c023003e000403e800900221ba4003806d032205740704007804601f4004812900321bbc008801f016e082c02780cf196e001c51f404380fa0024092801b07e6007c05b804313d5006601186f3002201f4004801f016202dc07b8005024a27ac00c804380aa27a200cc0230de6004407b807d001202c40028125003627a400086e90162001437980f7016e04944f58129003e152400c89d8807700ec2688d3302b631d201dcd3902b631e200cc4930c120b8c160803b09561fb43ea820300da06440ae84d1003100ee0768056804b02c4002807d003600940098009025202942ed8a64804b01f40048013004a04944ef4025802602c454140238022000400f810c8023021400980b1000a025400d807d0012000400f8011024a008c0c581a70156056c0908a6700c63ac401240238162001403e800900221ba401684d119b205741088bde8023006c000801f1912322c09a801104222f1200dc07d0162008c000801f0076006c0c586e9005a02540e2804308ba116c71f800b0dfe043a021c03b010a008c000801f0036062c37780e50072022c05f807d002602c405b804302fa047406e86b1008e1664428814d0c2a034c1394047a0b63eb41b09089103644f471f40438076008c000801f0036062c37786e901ca02c403e80b71f5e046c0da81508047008c03e801f0002002401d801b03161bbc0588005018e057c5f48bdf17ba048c374802d0d520a7c35e88430e5e20f46d0807d0012057c7808dff17ae07e45ec4023803e000401d801b0316335c66c81350045006e00f80b100fa37c400780331cfe05fc00d845d0072022c05f8095016202dc0a0811c803702c403e801f1be200cc0bf800f1cfe00c41c1808b017e02dc101801b08ba049a01dc001003e03a403e8009003e01ec5f0403782763282003c1131a89000602d801f016201f405b8001016a001c01b80a10075010618f8c94807700242da804c806f00e404580bf00660f341e485a10872014a003c0010072022c05f809500b6007c05880b7000e0e0c0d6884b006e00ec21c8142807700e422e80bc806f007c05b80cc800f000400f80b7019a01f400f8001017e001c020860a800f000404a801f016e3c5c058807d0426001c01b8eb10f0e07d40ab4037812a382c07c86f8800f094c06a4001816e01f4058801f00b600ec0308001014a001c01b8f1700d6011c020878700de02740d68051070a03ac0218e21042501ae05b807d0162007c01d800100ba00dc1e683c900a203fc04080a5087a0ca41c28e1701d50186052805d1e2e012c2648721079a3da42d080611e36112a030c0811d4e037c196894d0192046a000c03b014a001c01b801f00fa02dc000804b00c1001e00f80b70de602ec00340618002010402380a5070606b486c81551e2e0274109875303de10742398ed5008500067b483c902560224000403b816e007c035806f079a1684080805d00b602c403e803b0dce03040488017010603fc01b801f016e01bc14180771b4a01f4058805b00ba04041e685a101221a4400b8087087a0514030805714720b04111409180de021c40c84a3089500ee01d806a80df011c02580c480d701bc053807d003e02dc035804b01b60272035c06f014e01aa037c07d0162001400f8037016e3c5c04f86f30dce03040518033029e37c41e687530426167c2ff806f0121028e0168c8d09a233d204fc07d00d60104025814880d7007c05b80db079101a62f481250049016e02d807d1cb2007c05b8f17016201960bf814f06660d0415a8aff15d62c641fb8b2080b706040bf801f016e3c5c058807d00b600cc032814d05061a2202dc07d1cb214d419d852d068200dc009801f016e3fa417086e700b603ec04d802901462d3a02dc00b00d6038c1e44037816202dc00f807307fa3c5c01b8845042500de00f80b71e2e02c41fe807300160a0c1094013803e02c405b803700b601cc0348a7d00d200dc06880b9003e004c09c406980b6027c01b80d1017201f4058819f003e02dc4228a3900763eba009c0d1064a01f4058819f000a0adc00f80b100b600dc06880b900fa067c05b80130366046c51c405b806e034419280b900fa02c40cf801f016e016c02c86e9000a28e403482b7002619da034cc9d03922f3202dc01f016e3c5c01b80d1017201f40cf8a390992004c08d8df306b2164201bc01f00fa034405c809f0162067c05b826b042200dc02d830100d203c4172808f0df216a42104069803e02dc099804101fd016e04380ae806f02e404f803b0162001414680d1064a007c03e8265144202e41038cb7042209ac0fe827101ae067c05b8301009e129c4fb80371b8a023c60b80690bc20f640e181cf056e1ddc64d8cab193230f46d0805b1c0100de06880b900fa067c00f80b713ee371401b40d7813e034406b40f1823600de08b81a302b600da06bc1fd01e9034605c809f00fa02c400f80b701a2035c052837f01360e6c040832f006216d444e80e98422043206bc0331be1034603e80d70172027c00f80b1016e040c068811b020e020404d80a5029e3d4c1ad814b018603a422940c798c6319409a8bbe8173099403e80b9016e02c400f809f018e02a407881f503fe1be407980f981423faa079c01f031503c605080b90072022c05f80b100fa02dc0788edb06fe04b422e83ad01f2) (ReplayFast.packedGroup 5 0x2dc1888002800f0004106800700021bac01686f50dee007c058807d000a01040c68075021204dc0b7400780021bdc00f80b100fa02dc003818b0022022c05f8787029e0f341e4817f0b4210e40934011860a0002003c001003e02c418280308003001c050800700021bcc06d40038b3239f2000c0070002007c058807d016e004402c8073000604e4017801280073b1c71e83ad0426000c0774013803e02c4000801100b201cc0038081016e084c0018239002602b4061841d005600745fb818307b9004e0be801f01620004008805900e6084c001807d000e030c01580ef047a004c03c82e30445004e05880b70dca1a447ca40118022019c003806301c5004603e801f1f8e001c0408001188d003e0338fc70185001e000801f016201f400480070032003c008808b011a006c01782e500ce39140168d0b0dfe3412008c0230032003c003807d0012004c00f80b1016e009c01d8039002a004201dc009000a04a40928067030e00fc2318eb113d603f4119813112e100460138019001e001c03e8009009a004401ccb2102ba2aca013c0270dce0112013c093004e007c00c800100fa0024007802f839a05745f04027803e02c4003807300320b8c011800f00fa002400080b7005e009c07e402f811e16a4056817f03563a1424f8fda804f001409281cb13d5009603481688047007c01c805c8033001c00f807d0152008c02e80188047007c03e800701523114000818f003e02c4003814700fa02a4622808d0bbe167471e80b71d061be4364863f107607cc09f83831441006600f8007015a02dc71e83ad00fa3b1c742853f084a006400f807d01623a7c6f84019803e01f400380a9188a02c403880730012084c01780e50092009a007c00700fa002400f80b1016e003c75988450036008c00c817d1f5e0362011c0391615006e00f80b1000e2114759807d016e021c0458faf020d006600786f3015a026c00ac007003e02c442280151d661bbc03e8009016e013422c81531f5e166406e86b106c23d74845400f800e01f40048001003e003c09c804d15fe004601c808b017e025405880b708b2054c06e80e71f2a0682007c007003e02c403e80b700ce061c008808b14ce1004103800f00ca3e4c0a94011803e001c058808f0bc2019c72282e5002201cc00c8cad194e1bfc65540199956007c376810b194632a464c8ca7194a170435481b7012e17ea008c0011911001e00d8011191a01f400480b1004a00640218007000a02dc09289eb00be25da003c0430032008c374801b00fa002400080b7008e00ec00390650235011e0588004808702c4021801f016e2a7c02a8a968087)) (q (ReplayFast.packedGroup 4 0x2c00180010dea1bac37b801f016201f405b8007000a003400b8011060a09b407b83c900fe0204752400d802600340074013958205645854011800202c403e811e801f00b400a815901c1001e05b801f0892001a005c00300021bdc00f80b100fa02dc008801300163da40c7808f001e186a00bc001016201f4755400b803e02c400086f500160f9c06d861a80270044004800300021bd437b801f016e004c02c8f69089201bc04d80a50006007c00086f700b2012c09780b70dea0444058807d00660054012830d06060adc15c4015806e2f32009c0110006000437b801f016e02cc08640118022083400040118006004400086f7003e33d40e08d008023002400180010dee007c058807d016e0174106818f001b10ec006813d1cb200a2006c1470195002603e80090102001e00180010dea0112001c0b700fa02c400f80010006083404580a1010a0044006823b0ca2186c01083e71f5e005c08c8006801b007c03e80b10002000c106800d0de21bac23080a10012118c03986f50dee00b403d8bd917c62fa45f38bbb036e17cc04c85bd0d52189c12385e280230004001807d003e02a42318eb10142002404280b1041a0ba40028657001a00f403d8034800f128c0a9400380021bdc00f807d000e000c0c58e590169000e000801f00fa) (ReplayFast.packedGroup 1 0x7c002800300021bdc106818e800b002405b801f00021bd4106800501b61c82002c00318ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27779 : (runProg 6 (evenMask 217) (s27779,get4 s27779 0) p27779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h40 h62 h63 h80 h84 h88 h103 h108 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s27779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1023 84),(R (R Z5452 u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1851,Z6842,Z1851,Z1851⟩,(R u113 Z2615 113)⟩,⟨⟨(R u84 Z187 84),Z4151,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1281 93),(R (R Z5736 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2058 103),(R Z7269 u40 40),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2851⟩,⟨⟨Z491,Z4600,Z491,Z491⟩,⟨Z1445,(R (R Z6236 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u108 Z2279 108),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u63 Z3219 63)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5100 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z6548,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R (R Z2461 u16 16) u40 40) u44 44),Z3496⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3797,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),Z5527,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 (R u84 Z2672 84) 124)⟩,⟨⟨Z267,Z4227,Z267,Z267⟩,⟨Z1327,Z5843,Z1327,Z1327⟩,⟨(R u109 Z2128 109),(R Z7362 u40 40),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u88 Z2885 88)⟩,⟨⟨Z512,Z4906,Z512,Z512⟩,⟨(R u29 Z1471 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2308 45),(R (R Z7485 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3319⟩,⟨⟨(R Z746 u16 16),Z5139,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6620 u40 40),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2508 113),Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z5598,Z1148,Z1148⟩,⟨Z1962,(R (R Z7069 u16 16) u80 80),Z1962,Z1962⟩,(R Z2760 u62 62)⟩,⟨⟨(R u8 Z303 8),(R (R Z4414 u62 62) u126 126),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1360,(R Z6000 u40 40),Z1360,Z1360⟩,⟨(R u108 Z2177 108),(R (R Z7409 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u124 Z2976 124)⟩,⟨⟨Z551,Z4980,Z551,Z551⟩,⟨(R u93 Z1494 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R Z7706 u40 40),Z2329,Z2329⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5188 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R Z6756 u40 40),Z1755,Z1755⟩,(R u49 Z2525 49),Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1229 88),Z5654,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2009 103),(R (R Z7191 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2791⟩,⟨⟨(R u1 Z408 1),Z4526,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,Z6120,Z1409,Z1409⟩,⟨(R u108 Z2220 108),(R (R Z7441 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5038,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1532 93),(R Z6420 u40 40),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7771 u40 40),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3452⟩,⟨⟨Z936,Z5272,Z936,Z936⟩,⟨(R u103 Z1797 103),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2575,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5462 u62 62) u126 126),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u108 Z1855 108),(R Z6857 u40 40),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2628⟩,⟨⟨(R u65 Z221 65),(R (R Z4182 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R (R Z5759 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2064 103),(R (R Z7297 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2867⟩,⟨⟨Z497,(R (R Z4667 u62 62) u126 126),Z497,Z497⟩,⟨(R u84 Z1450 84),Z6260,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z693 u16 16),(R (R Z5113 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1606,Z6568,Z1606,Z1606⟩,(R u108 Z2473 108),Z3505⟩⟩,⟨⟨⟨Z35,Z3811,Z35,Z35⟩,⟨Z1102,(R (R Z5540 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1924,(R (R Z6943 u16 16) u80 80),Z1924,Z1924⟩,(R u49 Z2693 49)⟩,⟨⟨Z283,(R (R Z4248 u62 62) u126 126),Z283,Z283⟩,⟨Z1333,(R (R Z5858 u62 62) u126 126),Z1333,Z1333⟩,⟨(R Z2157 u44 44),(R Z7374 u40 40),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u49 Z2895 49)⟩,⟨⟨Z522,Z4916,Z522,Z522⟩,⟨(R u29 Z1477 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z7521,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3325⟩,⟨⟨(R Z771 u80 80),(R (R Z5146 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6664,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2512 113),Z3585⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1169 u24 24),(R (R Z5606 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1967,(R (R (R Z7074 u16 16) u40 40) u80 80),Z1967,Z1967⟩,Z2772⟩,⟨⟨(R Z326 u39 39),Z4442,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1368,Z6020,Z1368,Z1368⟩,⟨Z2182,(R (R Z7414 u16 16) u80 80),Z2182,Z2182⟩,(R Z2997 u126 126)⟩,⟨⟨Z557,(R (R Z4989 u62 62) u126 126),Z557,Z557⟩,⟨(R u93 Z1499 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z7722,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3394⟩,⟨⟨Z901,Z5223,Z901,Z901⟩,⟨Z1760,Z6768,Z1760,Z1760⟩,(R u49 Z2530 49),Z3642⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4083,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1236 88),Z5668,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 Z2013 103),(R (R Z7196 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u63 Z2805 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z4546 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R (R Z6173 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u108 Z2225 108),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R u108 Z595 108),(R (R Z5049 u62 62) u126 126),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1555 29),Z6440,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7807 u40 40),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3458⟩,⟨⟨(R Z960 u20 20),(R (R Z5283 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,(R (R Z6790 u16 16) u80 80),Z1818,Z1818⟩,(R u49 Z2579 49),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z5489,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u108 Z1862 108),Z6875,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨(R u65 Z233 65),Z4198,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1310,(R (R Z5784 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2083,(R (R Z7302 u16 16) u80 80),Z2083,Z2083⟩,Z2872⟩,⟨⟨Z502,(R (R Z4688 u62 62) u126 126),Z502,Z502⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6280,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u108 Z2290 108),(R (R Z7476 u16 16) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,(R u63 Z3274 63)⟩,⟨⟨Z714,Z5120,Z714,Z714⟩,⟨(R (R Z1630 u16 16) u24 24),Z6588,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u49 Z2491 49),Z3530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1118 u24 24),(R (R Z5570 u62 62) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1946 u40 40),(R Z6993 u40 40),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2734⟩,⟨⟨Z293,(R (R Z4363 u62 62) u126 126),Z293,Z293⟩,⟨Z1350,Z5968,Z1350,Z1350⟩,⟨(R Z2162 u44 44),(R (R Z7398 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u113 Z2939 113)⟩,⟨⟨Z536,Z4952,Z536,Z536⟩,⟨(R u93 Z1486 93),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z7618,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3333⟩,⟨⟨Z776,Z5160,Z776,Z776⟩,⟨Z1723,Z6688,Z1723,Z1723⟩,(R u113 Z2516 113),Z3595⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1173 u24 24),Z5620,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1973,(R (R Z7079 u16 16) u80 80),Z1973,Z1973⟩,(R Z2781 u126 126)⟩,⟨⟨(R u103 Z345 103),Z4475,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1375,Z6052,Z1375,Z1375⟩,⟨Z2209,(R (R Z7420 u16 16) u80 80),Z2209,Z2209⟩,(R u63 Z3016 63)⟩,⟨⟨Z562,(R (R Z5000 u62 62) u126 126),Z562,Z562⟩,⟨(R u29 Z1503 29),(R (R Z6348 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z7735,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3417⟩,⟨⟨(R u84 Z920 84),(R (R Z5245 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1765,Z6774,Z1765,Z1765⟩,(R u113 Z2551 113),Z3652⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4103,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z5691 u62 62) u126 126),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u103 Z2022 103),(R (R Z7201 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u103 Z2823 103)⟩,⟨⟨Z471,Z4563,Z471,Z471⟩,⟨Z1425,Z6184,Z1425,Z1425⟩,⟨Z2241,(R (R Z7451 u16 16) u80 80),Z2241,Z2241⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R u108 Z607 108),Z5061,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1565 29),(R Z6504 u40 40),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z7834,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3464⟩,⟨⟨Z979,(R (R Z5308 u62 62) u126 126),Z979,Z979⟩,⟨Z1834,Z6809,Z1834,Z1834⟩,(R u49 Z2589 49),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1880 45),(R (R Z6932 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨(R u8 Z260 8),Z4210,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1318,(R (R Z5809 u62 62) u126 126),Z1318,Z1318⟩,⟨(R u109 Z2115 109),(R Z7324 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u88 Z2879 88)⟩,⟨⟨Z507,(R (R Z4704 u62 62) u126 126),Z507,Z507⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z6294 u16 16) u80 80),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2301 45),(R (R Z7480 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z721 u80 80),Z5127,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u88 Z1647 88),(R Z6605 u40 40),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u49 Z2502 49),Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1134 88),Z5592,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1951,Z7030,Z1951,Z1951⟩,Z2750⟩,⟨⟨(R Z297 u72 72),Z4386,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1356,Z5980,Z1356,Z1356⟩,⟨Z2171,(R (R Z7405 u16 16) u80 80),Z2171,Z2171⟩,Z2966⟩,⟨⟨Z545,Z4968,Z545,Z545⟩,⟨(R u93 Z1490 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z7695,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5174,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,(R (R Z6716 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2521 113),Z3615⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1184 88),(R (R Z5636 u62 62) u126 126),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2004 103),(R Z7147 u40 40),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R Z2785 u126 126)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z4507 u62 62) u126 126),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1394,Z6084,Z1394,Z1394⟩,⟨Z2215,(R (R Z7435 u16 16) u80 80),Z2215,Z2215⟩,(R u124 Z3029 124)⟩,⟨⟨Z567,Z5017,Z567,Z567⟩,⟨(R u93 Z1527 93),Z6392,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),(R Z7746 u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3434⟩,⟨⟨Z926,(R (R Z5256 u62 62) u126 126),Z926,Z926⟩,⟨(R Z1788 u39 39),(R (R Z6780 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2556 113),Z3663⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4123,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u29 Z1260 29),Z5713,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2027 103),Z7255,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2840⟩,⟨⟨Z478,(R (R Z4582 u62 62) u126 126),Z478,Z478⟩,⟨(R u84 Z1441 84),Z6220,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z7456 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5088,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6524,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R (R (R Z2457 u16 16) u40 40) u44 44),Z3489⟩,⟨⟨(R u84 Z1019 84),Z5439,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z1846 108),(R Z6831 u40 40),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u113 Z2605 113),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1025 84),Z5457,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u108 Z1852 108),Z6843,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z189 u72 72),Z4152,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2059 103),Z7278,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R (R Z2864 u24 24) u40 40)⟩,⟨⟨Z492,(R (R Z4614 u62 62) u126 126),Z492,Z492⟩,⟨(R u124 Z1446 124),Z6244,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,(R u63 (R Z3233 u61 61) 63)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5106,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z6552,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u108 Z2466 108),Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6940 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u84 Z2673 84)⟩,⟨⟨Z272,Z4232,Z272,Z272⟩,⟨Z1328,(R (R Z5845 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2133,(R Z7371 u40 40),Z2133,Z2133⟩,(R u88 Z2886 88)⟩,⟨⟨Z518,Z4907,Z518,Z518⟩,⟨(R u29 Z1473 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7486 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3320⟩,⟨⟨(R Z747 u16 16),Z5141,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6624 u40 40),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2509 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3849,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1161,Z5599,Z1161,Z1161⟩,⟨Z1963,(R (R Z7071 u16 16) u80 80),Z1963,Z1963⟩,Z2763⟩,⟨⟨(R u8 Z305 8),(R (R Z4416 u62 62) u126 126),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1362,Z6008,Z1362,Z1362⟩,⟨(R u108 Z2178 108),(R (R Z7410 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u124 Z2986 124)⟩,⟨⟨Z554,Z4981,Z554,Z554⟩,⟨(R u93 Z1495 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),(R Z7707 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3390⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5213,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z6759,Z1756,Z1756⟩,(R u49 Z2526 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4071,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1231 88),Z5659,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u103 Z2010 103),(R (R Z7192 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u63 Z2792 63)⟩,⟨⟨(R u1 Z421 1),Z4530,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1410,(R Z6140 u40 40),Z1410,Z1410⟩,⟨(R u108 Z2222 108),(R (R Z7442 u16 16) u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5040 u62 62) u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1534 93),Z6428,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),(R Z7774 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3454⟩,⟨⟨(R Z957 u20 20),(R (R Z5275 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1808 103),(R (R Z6787 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2576 49),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1031 84),(R (R Z5471 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1856,(R Z6861 u40 40),Z1856,Z1856⟩,(R Z2649 u60 60)⟩,⟨⟨(R u65 Z226 65),(R (R Z4183 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,(R (R Z5772 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2068,(R (R Z7298 u16 16) u80 80),Z2068,Z2068⟩,Z2868⟩,⟨⟨Z498,(R (R Z4668 u62 62) u126 126),Z498,Z498⟩,⟨Z1451,(R Z6264 u40 40),Z1451,Z1451⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R (R Z7467 u16 16) u40 40) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3264⟩,⟨⟨(R Z694 u16 16),Z5116,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6572 u40 40),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u108 Z2478 108),Z3506⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5546,Z1114,Z1114⟩,⟨Z1931,(R (R Z6944 u16 16) u80 80),Z1931,Z1931⟩,(R Z2705 u61 61)⟩,⟨⟨Z290,Z4314,Z290,Z290⟩,⟨Z1336,(R (R Z5864 u62 62) u126 126),Z1336,Z1336⟩,⟨(R Z2158 u44 44),(R Z7375 u40 40),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z2916 u61 61)⟩,⟨⟨Z525,(R (R Z4919 u62 62) u126 126),Z525,Z525⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6313 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2316 109),Z7552,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3326⟩,⟨⟨(R Z772 u80 80),Z5150,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6668,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2513 113),Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1170 u24 24),Z5610,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1968,(R (R Z7076 u16 16) u80 80),Z1968,Z1968⟩,Z2773⟩,⟨⟨(R u103 Z341 103),(R (R Z4462 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1369,Z6024,Z1369,Z1369⟩,⟨Z2187,(R (R (R Z7415 u16 16) u40 40) u80 80),Z2187,Z2187⟩,Z2999⟩,⟨⟨Z558,Z4991,Z558,Z558⟩,⟨Z1500,(R (R Z6344 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z7726,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3395⟩,⟨⟨(R Z905 u20 20),Z5225,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1761,Z6770,Z1761,Z1761⟩,(R u49 Z2531 49),Z3647⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5670 u62 62) u126 126),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u103 Z2015 103),(R (R Z7197 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z2810 u39 39)⟩,⟨⟨Z455,(R (R Z4547 u62 62) u126 126),Z455,Z455⟩,⟨Z1414,(R (R Z6174 u16 16) u80 80),Z1414,Z1414⟩,⟨Z2230,(R (R Z7447 u16 16) u80 80),Z2230,Z2230⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R u108 Z600 108),(R (R Z5052 u62 62) u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1556 29),Z6444,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7808 u40 40),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3460⟩,⟨⟨(R u84 Z967 84),(R (R Z5296 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1821,(R (R Z6791 u16 16) u80 80),Z1821,Z1821⟩,(R u49 Z2586 49),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1039 84),(R (R Z5492 u62 62) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1867,Z6877,Z1867,Z1867⟩,(R (R Z2653 u20 20) u60 60)⟩,⟨⟨Z244,Z4202,Z244,Z244⟩,⟨Z1311,Z5797,Z1311,Z1311⟩,⟨(R u45 Z2084 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2874⟩,⟨⟨Z503,(R (R Z4701 u62 62) u126 126),Z503,Z503⟩,⟨(R u124 Z1455 124),Z6284,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2297 45),(R (R Z7477 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3284⟩,⟨⟨(R Z718 u80 80),Z5121,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6592,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u49 Z2493 49),Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1119 u24 24),(R (R Z5575 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1947 u40 40),(R Z7012 u40 40),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2737⟩,⟨⟨(R Z294 u72 72),(R (R Z4364 u62 62) u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1353,(R (R Z5970 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u108 Z2164 108),(R (R Z7400 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z2942⟩,⟨⟨Z539,Z4953,Z539,Z539⟩,⟨(R u93 Z1487 93),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z7688,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3335⟩,⟨⟨Z830,(R (R Z5163 u62 62) u126 126),Z830,Z830⟩,⟨Z1727,Z6692,Z1727,Z1727⟩,(R u113 Z2517 113),Z3596⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1180 88),(R (R Z5623 u62 62) u126 126),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1974,(R (R Z7080 u16 16) u80 80),Z1974,Z1974⟩,(R Z2782 u126 126)⟩,⟨⟨(R u103 Z346 103),Z4476,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1380,Z6057,Z1380,Z1380⟩,⟨(R Z2210 u44 44),(R (R Z7421 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3017 63)⟩,⟨⟨Z563,Z5005,Z563,Z563⟩,⟨(R u29 Z1505 29),Z6360,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z7740,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3422⟩,⟨⟨(R u84 Z922 84),Z5247,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1773,Z6777,Z1773,Z1773⟩,(R u113 Z2552 113),Z3654⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4114 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5696 u62 62) u126 126),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u103 Z2024 103),(R Z7240 u40 40),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u103 Z2829 103)⟩,⟨⟨Z472,Z4564,Z472,Z472⟩,⟨(R (R Z1437 u20 20) u60 60),Z6192,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u108 Z2269 108),(R (R Z7452 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R Z612 u80 80),Z5062,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6512,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u109 (R u103 Z2423 103) 109),Z3465⟩,⟨⟨Z980,Z5425,Z980,Z980⟩,⟨(R (R Z1840 u40 40) u44 44),Z6813,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R u49 Z2590 49),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),Z5516,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1894 u39 39),(R (R Z6933 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u124 Z2665 124)⟩,⟨⟨(R u8 Z261 8),Z4211,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1321,(R (R Z5812 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u109 Z2116 109),(R Z7345 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u88 Z2881 88)⟩,⟨⟨Z508,(R (R Z4714 u62 62) u126 126),Z508,Z508⟩,⟨(R u29 Z1468 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3310⟩,⟨⟨Z722,Z5131,Z722,Z722⟩,⟨(R Z1655 u80 80),(R Z6608 u40 40),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2505 49),Z3542⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1137 88),Z5593,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1954,(R (R Z7053 u16 16) u80 80),Z1954,Z1954⟩,Z2753⟩,⟨⟨(R Z299 u72 72),Z4396,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1357,Z5988,Z1357,Z1357⟩,⟨(R u108 Z2173 108),(R (R Z7406 u16 16) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z546,Z4972,Z546,Z546⟩,⟨(R u93 Z1491 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),(R Z7697 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5176 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R (R Z6733 u16 16) u80 80),Z1736,Z1736⟩,Z2522,Z3616⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1193,(R (R Z5641 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u103 Z2006 103),Z7158,(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R Z2786 u126 126)⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R Z4508 u62 62) u126 126),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1406,Z6096,Z1406,Z1406⟩,⟨(R u108 Z2217 108),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u124 Z3034 124)⟩,⟨⟨Z568,(R (R Z5019 u62 62) u126 126),Z568,Z568⟩,⟨(R u93 Z1528 93),Z6408,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2381 u126 126),(R Z7747 u40 40),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3437⟩,⟨⟨Z927,Z5262,Z927,Z927⟩,⟨Z1789,(R (R Z6782 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2557 113),Z3665⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4134,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u29 Z1261 29),(R (R Z5715 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2028 103),(R Z7257 u40 40),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2841⟩,⟨⟨Z483,(R (R Z4583 u62 62) u126 126),Z483,Z483⟩,⟨Z1442,Z6224,Z1442,Z1442⟩,⟨(R u108 Z2275 108),(R (R Z7457 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5090,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1580 93),Z6528,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2458 u16 16) u44 44),Z3491⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5441 u62 62) u126 126),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1847,Z6833,Z1847,Z1847⟩,(R u113 Z2612 113),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3758,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z5458,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u108 Z1853 108),(R Z6848 u40 40),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z195 1),Z4154,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2061 103),(R (R Z7294 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R (R Z2865 u24 24) u40 40)⟩,⟨⟨Z495,(R (R Z4615 u62 62) u126 126),Z495,Z495⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6252,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u108 Z2281 108),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z671,Z5108,Z671,Z671⟩,⟨(R u93 Z1593 93),Z6556,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u108 Z2467 108),Z3500⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1091,Z5536,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6941 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨Z281,(R (R Z4246 u62 62) u126 126),Z281,Z281⟩,⟨Z1329,(R (R Z5848 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2136,(R Z7372 u40 40),Z2136,Z2136⟩,Z2887⟩,⟨⟨Z519,Z4910,Z519,Z519⟩,⟨(R u29 Z1474 29),(R (R Z6309 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),(R (R Z7487 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3321⟩,⟨⟨(R Z748 u16 16),Z5142,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6656,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2510 113),Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1165,Z5601,Z1165,Z1165⟩,⟨Z1965,(R (R Z7072 u16 16) u80 80),Z1965,Z1965⟩,Z2764⟩,⟨⟨(R u8 Z306 8),Z4431,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1363,Z6012,Z1363,Z1363⟩,⟨Z2179,(R (R Z7412 u16 16) u80 80),Z2179,Z2179⟩,(R u124 Z2987 124)⟩,⟨⟨Z555,Z4985,Z555,Z555⟩,⟨(R u93 Z1497 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),(R Z7709 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3392⟩,⟨⟨Z883,Z5215,Z883,Z883⟩,⟨Z1757,(R (R Z6764 u16 16) u80 80),Z1757,Z1757⟩,(R u49 Z2527 49),Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4075,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z5661 u62 62) u126 126),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u103 Z2011 103),(R (R Z7193 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u63 Z2796 63)⟩,⟨⟨(R u65 Z434 65),Z4535,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z6148,Z1411,Z1411⟩,⟨(R u108 Z2223 108),(R (R Z7443 u16 16) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5042,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1553,Z6432,Z1553,Z1553⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7775 u40 40),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3455⟩,⟨⟨(R Z958 u20 20),Z5278,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1809 103),(R (R Z6788 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2577 49),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z5476,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u108 Z1858 108),(R Z6862 u40 40),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨(R u65 Z227 65),(R (R Z4184 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R (R Z5777 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2070,(R (R (R Z7299 u16 16) u40 40) u80 80),Z2070,Z2070⟩,Z2869⟩,⟨⟨Z499,(R (R Z4686 u62 62) u126 126),Z499,Z499⟩,⟨(R u124 Z1452 124),Z6272,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z7474 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z695 u16 16),Z5117,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1628 u24 24),Z6580,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2485 u80 80),Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1116 u24 24),(R (R Z5549 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1943,(R (R Z6945 u16 16) u80 80),Z1943,Z1943⟩,(R u113 Z2708 113)⟩,⟨⟨Z291,Z4354,Z291,Z291⟩,⟨Z1341,Z5960,Z1341,Z1341⟩,⟨(R Z2159 u44 44),(R Z7376 u40 40),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u113 Z2927 113)⟩,⟨⟨Z530,Z4924,Z530,Z530⟩,⟨(R u93 Z1484 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z7587,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3327⟩,⟨⟨(R Z773 u80 80),(R (R Z5155 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6676,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2514 113),Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1171 u24 24),(R (R Z5615 u62 62) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1971,(R (R Z7077 u16 16) u80 80),Z1971,Z1971⟩,Z2776⟩,⟨⟨(R u103 Z342 103),(R (R Z4463 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1370,Z6036,Z1370,Z1370⟩,⟨Z2189,(R (R Z7418 u16 16) u80 80),Z2189,Z2189⟩,(R u63 Z3011 63)⟩,⟨⟨Z560,Z4997,Z560,Z560⟩,⟨(R u29 Z1501 29),(R (R Z6345 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z7729,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3397⟩,⟨⟨(R Z906 u20 20),(R (R Z5233 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1762,(R Z6771 u40 40),Z1762,Z1762⟩,(R u49 Z2532 49),Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4086,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5674,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u103 Z2016 103),(R (R Z7199 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u103 Z2816 103)⟩,⟨⟨Z459,(R (R Z4548 u62 62) u126 126),Z459,Z459⟩,⟨Z1416,(R (R Z6176 u16 16) u80 80),Z1416,Z1416⟩,⟨Z2231,(R (R Z7448 u16 16) u80 80),Z2231,Z2231⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨(R u108 Z601 108),Z5058,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6496,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2412 109),(R Z7809 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3462⟩,⟨⟨(R u84 Z970 84),(R (R Z5301 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1822,(R (R Z6792 u16 16) u80 80),Z1822,Z1822⟩,(R u49 Z2587 49),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R (R Z5497 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1871,Z6880,Z1871,Z1871⟩,(R (R Z2654 u20 20) u60 60)⟩,⟨⟨Z247,Z4203,Z247,Z247⟩,⟨Z1315,(R (R Z5800 u62 62) u126 126),Z1315,Z1315⟩,⟨(R u45 Z2089 45),(R (R Z7306 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u88 Z2875 88)⟩,⟨⟨Z504,(R (R Z4702 u62 62) u126 126),Z504,Z504⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6288,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2298 45),(R (R Z7478 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z719 u80 80),Z5122,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1632 u16 16) u24 24),Z6596,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u49 Z2496 49),Z3533⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1121 u24 24),(R (R Z5579 u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1948 u40 40),(R Z7014 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2744⟩,⟨⟨(R Z295 u72 72),Z4370,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1354,(R (R Z5972 u16 16) u80 80),Z1354,Z1354⟩,⟨(R u108 Z2166 108),(R (R Z7402 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z2946⟩,⟨⟨Z543,Z4954,Z543,Z543⟩,⟨(R u93 Z1488 93),(R (R Z6325 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),(R Z7689 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5172,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1729,Z6696,Z1729,Z1729⟩,(R u113 Z2518 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1181 88),Z5632,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1975,(R (R Z7081 u16 16) u80 80),Z1975,Z1975⟩,Z2783⟩,⟨⟨(R Z347 u72 72),Z4487,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1382,Z6060,Z1382,Z1382⟩,⟨(R Z2211 u44 44),(R (R Z7422 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u63 Z3018 63)⟩,⟨⟨Z564,(R (R Z5010 u62 62) u126 126),Z564,Z564⟩,⟨(R u29 Z1506 29),Z6368,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),(R Z7742 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3427⟩,⟨⟨(R u84 Z923 84),Z5249,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1774,Z6778,Z1774,Z1774⟩,(R u113 Z2554 113),Z3656⟩⟩,⟨⟨⟨Z141,(R (R Z4115 u62 62) u126 126),Z141,Z141⟩,⟨Z1254,(R (R Z5700 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u103 Z2025 103),Z7248,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u103 Z2832 103)⟩,⟨⟨Z475,Z4568,Z475,Z475⟩,⟨(R (R Z1438 u20 20) u60 60),Z6200,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u108 Z2270 108),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5064,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),Z6516,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2435,Z3467⟩,⟨⟨Z988,(R (R Z5429 u62 62) u126 126),Z988,Z988⟩,⟨(R Z1842 u44 44),Z6829,(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u49 Z2591 49),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6935 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨(R u8 Z262 8),Z4216,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1322,Z5838,Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R Z7354 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u88 Z2882 88)⟩,⟨⟨Z509,(R (R Z4715 u62 62) u126 126),Z509,Z509⟩,⟨(R u29 Z1469 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2305 45),(R (R Z7482 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z724,Z5133,Z724,Z724⟩,⟨Z1659,(R Z6612 u40 40),Z1659,Z1659⟩,(R u113 Z2506 113),Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,Z5594,Z1140,Z1140⟩,⟨Z1957,(R Z7060 u40 40),Z1957,Z1957⟩,(R Z2755 u62 62)⟩,⟨⟨Z300,Z4398,Z300,Z300⟩,⟨Z1358,Z5992,Z1358,Z1358⟩,⟨(R u108 Z2175 108),(R (R Z7407 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z2970 u60 60)⟩,⟨⟨Z547,(R (R Z4977 u62 62) u126 126),Z547,Z547⟩,⟨(R u93 Z1492 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z7699,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5181 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z6743,Z1749,Z1749⟩,(R u49 Z2523 49),Z3617⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1200,(R (R Z5645 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u103 Z2007 103),(R (R Z7173 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2787⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4514,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1407,(R (R Z6110 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u108 Z2218 108),(R (R Z7438 u16 16) u80 80),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u124 Z3035 124)⟩,⟨⟨Z573,Z5022,Z573,Z573⟩,⟨(R u93 Z1529 93),Z6412,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,Z7754,Z2382,Z2382⟩,Z3439⟩,⟨⟨Z929,Z5264,Z929,Z929⟩,⟨(R Z1791 u39 39),(R (R Z6783 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2558 113),Z3668⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4143,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1266 29),Z5718,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2029 103),(R Z7266 u40 40),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2842⟩,⟨⟨Z486,(R (R Z4584 u62 62) u126 126),Z486,Z486⟩,⟨(R u124 Z1443 124),Z6228,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5095,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),Z6536,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2459 u16 16) u40 40),Z3493⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5443,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1848,Z6838,Z1848,Z1848⟩,(R u113 Z2613 113),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3759,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z5460,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1854,Z6850,Z1854,Z1854⟩,Z2626⟩,⟨⟨(R u1 Z213 1),Z4155,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u93 Z1292 93),(R (R Z5748 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2062 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R (R Z2866 u24 24) u40 40)⟩,⟨⟨Z496,(R (R Z4616 u62 62) u126 126),Z496,Z496⟩,⟨(R u124 Z1449 124),Z6256,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨(R Z692 u16 16),Z5109,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1604 u127 127),Z6564,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u108 Z2472 108),Z3503⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z5537,Z1095,Z1095⟩,⟨(R u109 Z1917 109),(R (R Z6942 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2682 49)⟩,⟨⟨Z282,(R (R Z4247 u62 62) u126 126),Z282,Z282⟩,⟨Z1330,(R (R Z5855 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2156,(R Z7373 u40 40),Z2156,Z2156⟩,Z2893⟩,⟨⟨Z521,Z4911,Z521,Z521⟩,⟨(R u29 Z1475 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),(R (R Z7488 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3324⟩,⟨⟨Z750,Z5143,Z750,Z750⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6660,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2511 113),Z3581⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,Z5603,Z1167,Z1167⟩,⟨Z1966,(R (R Z7073 u16 16) u80 80),Z1966,Z1966⟩,Z2770⟩,⟨⟨(R u8 Z308 8),Z4434,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1364,Z6016,Z1364,Z1364⟩,⟨Z2180,(R (R Z7413 u16 16) u80 80),Z2180,Z2180⟩,(R u124 Z2988 124)⟩,⟨⟨Z556,Z4986,Z556,Z556⟩,⟨(R u93 Z1498 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),(R Z7711 u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3393⟩,⟨⟨Z900,(R (R Z5220 u62 62) u126 126),Z900,Z900⟩,⟨Z1759,Z6766,Z1759,Z1759⟩,(R u49 Z2529 49),Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5667,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u103 Z2012 103),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u63 Z2802 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z4545 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z6172,Z1412,Z1412⟩,⟨(R u108 Z2224 108),(R (R Z7444 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨Z593,(R (R Z5045 u62 62) u126 126),Z593,Z593⟩,⟨(R u29 Z1554 29),Z6436,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R Z7806 u40 40),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3456⟩,⟨⟨(R Z959 u20 20),Z5279,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1815,(R (R Z6789 u16 16) u80 80),Z1815,Z1815⟩,(R u49 Z2578 49),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5479 u62 62) u126 126),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u108 Z1859 108),Z6874,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2651 u20 20)⟩,⟨⟨(R u65 Z232 65),Z4194,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,(R (R Z5781 u62 62) u126 126),Z1309,Z1309⟩,⟨(R Z2082 u72 72),(R (R Z7301 u16 16) u80 80),(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R u88 Z2870 88)⟩,⟨⟨Z501,(R (R Z4687 u62 62) u126 126),Z501,Z501⟩,⟨(R u84 Z1453 84),Z6276,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z7475 u16 16) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,(R u63 Z3273 63)⟩,⟨⟨Z696,Z5118,Z696,Z696⟩,⟨(R Z1629 u16 16),Z6584,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2490 49),Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),(R (R Z5557 u62 62) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1945 u40 40),Z6991,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2731⟩,⟨⟨Z292,(R (R Z4362 u62 62) u126 126),Z292,Z292⟩,⟨Z1345,Z5964,Z1345,Z1345⟩,⟨(R Z2160 u44 44),Z7383,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u113 Z2933 113)⟩,⟨⟨Z531,(R (R Z4935 u62 62) u126 126),Z531,Z531⟩,⟨(R u93 Z1485 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),(R Z7607 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3328⟩,⟨⟨(R Z774 u80 80),Z5158,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1712,Z6680,Z1712,Z1712⟩,(R u113 Z2515 113),Z3594⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R Z1172 u24 24),Z5618,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1972,(R (R Z7078 u16 16) u80 80),Z1972,Z1972⟩,Z2779⟩,⟨⟨(R u103 Z344 103),Z4471,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1374,(R (R Z6044 u16 16) u80 80),Z1374,Z1374⟩,⟨Z2205,(R (R Z7419 u16 16) u80 80),Z2205,Z2205⟩,(R u63 Z3012 63)⟩,⟨⟨Z561,Z4998,Z561,Z561⟩,⟨(R u29 Z1502 29),(R (R Z6346 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R Z7733 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3399⟩,⟨⟨(R Z907 u20 20),Z5242,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1763,Z6773,Z1763,Z1763⟩,(R u113 Z2550 113),Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4087,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1242 88),(R (R Z5678 u62 62) u126 126),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2021 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u103 Z2819 103)⟩,⟨⟨Z465,Z4555,Z465,Z465⟩,⟨Z1419,Z6180,Z1419,Z1419⟩,⟨Z2235,(R (R Z7449 u16 16) u80 80),Z2235,Z2235⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R u108 Z606 108),Z5059,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1564 29),Z6500,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7833,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3463⟩,⟨⟨(R u84 Z971 84),(R (R Z5305 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1828,Z6801,Z1828,Z1828⟩,(R u49 Z2588 49),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),Z6907,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2660⟩,⟨⟨(R u8 Z259 8),Z4207,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1316,(R (R Z5805 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z7323,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u88 Z2876 88)⟩,⟨⟨Z505,(R (R Z4703 u62 62) u126 126),Z505,Z505⟩,⟨(R u124 Z1458 124),Z6292,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2299 45),(R (R Z7479 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z720 u80 80),(R (R Z5125 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u88 Z1641 88),Z6600,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u49 Z2497 49),Z3536⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1133 88),(R (R Z5582 u62 62) u126 126),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1950 u40 40),(R Z7015 u40 40),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2746⟩,⟨⟨(R Z296 u72 72),Z4380,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1355,Z5976,Z1355,Z1355⟩,⟨Z2170,(R (R (R Z7403 u16 16) u40 40) u80 80),Z2170,Z2170⟩,Z2956⟩,⟨⟨Z544,(R (R Z4964 u62 62) u126 126),Z544,Z544⟩,⟨(R u93 Z1489 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z7691,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5173,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1730,Z6704,Z1730,Z1730⟩,(R u113 Z2519 113),Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1183 88),Z5633,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1976,Z7127,Z1976,Z1976⟩,(R Z2784 u126 126)⟩,⟨⟨(R u8 Z354 8),(R (R Z4506 u62 62) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1383,Z6080,Z1383,Z1383⟩,⟨(R Z2212 u44 44),(R (R Z7434 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3028 124)⟩,⟨⟨Z565,Z5014,Z565,Z565⟩,⟨(R u29 Z1508 29),Z6384,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R Z7743 u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3433⟩,⟨⟨(R u84 Z924 84),Z5253,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1786 u39 39),(R (R Z6779 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2555 113),Z3660⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4116 u62 62) u126 126),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u29 Z1255 29),(R (R Z5703 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2026 103),(R Z7249 u40 40),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z2835 u127 127)⟩,⟨⟨Z476,(R (R Z4581 u62 62) u126 126),Z476,Z476⟩,⟨Z1440,Z6216,Z1440,Z1440⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z7455 u16 16) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5071 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6520,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R (R Z2456 u40 40) u44 44),Z3488⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5438,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1845,Z6830,Z1845,Z1845⟩,(R u113 Z2604 113),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z5521,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R (R Z6937 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 Z2671 124)⟩,⟨⟨(R u8 Z263 8),Z4219,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1323,(R (R Z5841 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z7357,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u88 Z2884 88)⟩,⟨⟨Z511,(R (R Z4716 u62 62) u126 126),Z511,Z511⟩,⟨(R u29 Z1470 29),(R (R Z6305 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3318⟩,⟨⟨(R Z745 u16 16),(R (R Z5136 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6616 u40 40),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2507 113),Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,(R (R Z5596 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1961,(R (R Z7068 u16 16) u80 80),Z1961,Z1961⟩,(R Z2758 u62 62)⟩,⟨⟨(R u8 Z302 8),(R (R Z4413 u62 62) u126 126),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1359,Z5996,Z1359,Z1359⟩,⟨(R u108 Z2176 108),(R (R Z7408 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u124 Z2975 124)⟩,⟨⟨Z550,Z4979,Z550,Z550⟩,⟨(R u93 Z1493 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z7704,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5185 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,(R (R Z6749 u16 16) u80 80),Z1750,Z1750⟩,(R u49 Z2524 49),Z3618⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3967 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5648 u62 62) u126 126),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u103 Z2008 103),(R Z7180 u40 40),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u63 Z2789 63)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4518,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1408,(R (R Z6112 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u108 Z2219 108),(R (R Z7439 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R Z3051 u127 127)⟩,⟨⟨Z579,(R (R Z5027 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1531 93),Z6416,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R Z7770 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3451⟩,⟨⟨Z934,(R (R Z5266 u62 62) u126 126),Z934,Z934⟩,⟨(R u103 Z1796 103),(R (R Z6784 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2574,Z3670⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4146,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u29 Z1267 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2057 103),(R Z7267 u40 40),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2845⟩,⟨⟨Z488,Z4595,Z488,Z488⟩,⟨(R u84 Z1444 84),(R (R Z6234 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z7460 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,(R u63 Z3216 63)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5097,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),(R Z6540 u40 40),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R (R Z2460 u16 16) u40 40) u44 44),Z3495⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z5447,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u108 Z1849 108),(R Z6840 u40 40),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u113 Z2614 113),Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27779 ok27779)
