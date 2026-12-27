import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s29917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 1153052360450097232) (lf 57349)) (node (lf 10920940896786378440740) (lf 7084369466302363254814) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 13490495625) (lf 15033172046) (lf 13490495625) (lf 13490495625)) (node (lf 15906726059) (lf 8560036922513145774088) (lf 15906726059) (lf 15906726059))) (node (node (lf 1122313) (lf 107212987547678) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 918844280247222312) (lf 16308953267) (lf 16308953267)) (node (lf 7583965257) (lf 882790748511567884) (lf 7583965257) (lf 7583965257)) (node (lf 17248952529) (lf 1153030365653811212) (lf 17248952529) (lf 17248952529))) (node (node (lf 46732801187861) (lf 112163272900684) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639465) (lf 7379517380278345973806) (lf 3825639465) (lf 3825639465)) (node (lf 1827027) (lf 1130517866685792292) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 9076734914359372414996) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990878240020267148) (lf 8264961085922410414108) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864796144030826654) (lf 112162400469046) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990851) (lf 1130533262801600592) (lf 1990851) (lf 1990851)) (node (lf 3457325) (lf 7674737348549831868472) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3309933) (lf 1153056760509939822) (lf 1597579)) (node (lf 11068532865973856059404) (lf 9298077834343338311710) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 131956428636256) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 1153029265873731592) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1155085) (lf 13086867496) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 138546787237928) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 1130494775464869902) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 6051207674188580175886) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 963865983540903982) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1130531060959739942) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 8560036937906308562980) (lf 3293443) (lf 3293443))) (node (node (lf 532511) (lf 1008892084881047580) (lf 532511) (lf 532511)) (node (lf 46734412161093) (lf 1008911876090347584) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 140754334580840) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 1153055657374416952) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 138549069316126) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 747682759421771784) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957436268774) (lf 9003074032256896827400) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 918828892453707908) (lf 11544059948) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508503) (lf 8264952087519248678956) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 140747018821646) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259766) (lf 7674674275065304383502) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12282159239) (lf 8264852999531353325596) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 7822284277342989189172) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1130537659237564472) (lf 6510338135) (lf 6510338135)) (node (lf 3293461) (lf 8707908128071660404772) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414891845003001860) (lf 918821190502776862) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 1008916274136858696) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 140753864188020) (lf 7986798631) (lf 7986798631)) (node (lf 3195205) (lf 9076843027138708570180) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 864780749122306076) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 954862082686615592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1098963530357309448) (lf 1712209) (lf 1712209)) (node (lf 16175194349) (lf 6789068428839538032652) (lf 16175194349) (lf 16175194349))) (node (node (lf 122893) (lf 864791194952532022) (lf 122893) (lf 122893)) (node (lf 135801968320663) (lf 112161729380396) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101239497) (lf 1130517865746268182) (lf 15101239497) (lf 15101239497)) (node (lf 2072827) (lf 9003074035555431710734) (lf 2072827) (lf 2072827))) (node (node (lf 12416360585) (lf 7895981168451274506268) (lf 12416360585) (lf 12416360585)) (node (lf 12684992669) (lf 116560312827956) (lf 12684992669) (lf 12684992669)) (node (lf 17248821457) (lf 140754334285892) (lf 17248821457) (lf 17248821457)) (node (lf 3227941) (lf 8560226090190170095654) (lf 3227941) (lf 3227941))) (node (node (lf 819750800901554310) (lf 7527055295275178770462) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 13690847308) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161865) (lf 1152999579059339272) (lf 7584161865) (lf 7584161865)) (node (lf 3490127) (lf 1153049061244076102) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 9076861061328427384936) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 100066161770526) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035209) (lf 117661971955796) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930637) (lf 7231952413996934955016) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9740205152082650513412) (lf 1134996726899245086) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579221) (lf 1080973869248479272) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353741) (lf 1130517865075179532) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577896691) (lf 9002947933666353479692) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312403) (lf 116561319460942) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 8264961095818015064110) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 1130533259848810532) (lf 1728715) (lf 1728715)) (node (lf 141303419248833) (lf 1153055654958497812) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1302559) (lf 8855301932278463594524) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 116560447045686) (lf 17248559295) (lf 17248559295)) (node (lf 7315726437) (lf 1130537660848177232) (lf 7315726437) (lf 7315726437)) (node (lf 3408175) (lf 8707800052675719594040) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 15906218155) (lf 1134993975838097438) (lf 15906218155) (lf 15906218155)) (node (lf 130306155323595) (lf 138005084799003) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167116) (lf 9076689871766028861448) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167751181) (lf 131952334995496) (lf 5167751181) (lf 5167751181)) (node (lf 134702591025301) (lf 1135023662652096552) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879364) (lf 1130511268139532302) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664330421) (lf 6125057700878335901710) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832446984199) (lf 16107724912) (lf 47832446984199) (lf 47832446984199)) (node (lf 2056381) (lf 8265096203806836424750) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 1130537658029604902) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 7674674287159932289060) (lf 3482023) (lf 3482023))) (node (node (lf 794653) (lf 116558702215196) (lf 794653) (lf 794653)) (node (lf 97926681115941660810297348) (lf 9298113881832055013440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1130537662727225452) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 8707755023276515573828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594852366) (lf 918828887084204072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898083468) (lf 882790748243132424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957436235950) (lf 9076897037348888281096) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5301854223) (lf 13087653934) (lf 5301854223) (lf 5301854223)) (node (lf 93696104730989123407855654) (lf 7527091331768779194412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038151) (lf 1130511268542185492) (lf 14967038151) (lf 14967038151)) (node (lf 1112522164304265398) (lf 7674728318260832927758) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171532435) (lf 810733698323644444) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 900818886755680308) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 1130512371275055172) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 1153051257985663012) (lf 3375389) (lf 3375389))) (node (node (lf 1026919682161262724) (lf 1080950779504033822) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 963880284776317062) (lf 116561655005256) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 5460866824533992112136) (lf 15638257863) (lf 15638257863)) (node (lf 3342661) (lf 9076897070334237114436) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 954870333855924252) (lf 4765048839) (lf 4765048839)) (node (lf 16174817453) (lf 900819985864507432) (lf 16174817453) (lf 16174817453)) (node (lf 53331750412361) (lf 140747891343368) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363537) (lf 6789140486433576091660) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 663567) (lf 105564055650368) (lf 663567) (lf 663567)) (node (lf 9076626847213796245654) (lf 8265096202707324796972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159665344712) (lf 1130534358420930582) (lf 123159665344712) (lf 123159665344712)) (node (lf 14020088513050675347548) (lf 9076870019049658892302) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101165137297544) (lf 6715398554930970476572) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592311) (lf 9298167918430513791028) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1130531063107223622) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 9076843010646034153510) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707295297670) (lf 8264925058224903012382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 116561923440716) (lf 13490512069) (lf 13490512069)) (node (lf 108807456308923179341512744) (lf 7305586267904576503816) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424597) (lf 1153055658313941062) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 9076897090125446414440) (lf 1335429)) (node (lf 15772016811) (lf 8855301933377975222302) (lf 15772016811) (lf 15772016811)) (node (lf 5302214667) (lf 9298239993616737894484) (lf 5302214667) (lf 5302214667)) (node (lf 110016824881924623630630988) (lf 8707691939896383438856) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1006739467) (lf 94568939094056) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 954875276826345512) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430988) (lf 1130533258238197772) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577880243) (lf 9076842996352382992396) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 138551552344142) (lf 10537312389) (lf 10537312389)) (node (lf 499755) (lf 8265006131814288850990) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 140754334023716) (lf 1663131) (lf 1663131)) (node (lf 1157563658807279808) (lf 8560117995003019984918) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 855771350710796430) (lf 109961632350236) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 123157516910646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 140754334384208) (lf 7852630117) (lf 7852630117)) (node (lf 3375413) (lf 8707908139066776682552) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (node (lf 11611185293) (lf 9298113863140357341214) (lf 11611185293) (lf 11611185293)) (node (lf 130305886871693) (lf 1130481580922486792) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 8781587002582412951560) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95118293049477) (lf 810742501865848876) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759972) (lf 1080987063388209192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416787) (lf 1044920335231418382) (lf 16443416787) (lf 16443416787)) (node (lf 1103514964915290292) (lf 7674584203072756809742) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10256777044238822162438) (lf 6346391615862070296604) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 123156980039726) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 1130511270958104632) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 7674728330355460833316) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 9298167905236374257692) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 123158187999296) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1130538762238869612) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 8560226106682844512324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 819750793317302312) (lf 12819226791) (lf 12819226791)) (node (lf 44535523106831) (lf 936833943771676680) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856946257) (lf 6124958620587021942796) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96217938911367) (lf 107214463942708) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015777091751) (lf 105564659515436) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650839) (lf 1130531059751780372) (lf 16577650839) (lf 16577650839)) (node (lf 7852597305) (lf 8560181040999756775438) (lf 7852597305) (lf 7852597305))) (node (node (lf 118209782145159) (lf 954848888546983964) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107741) (lf 8265060178308352278580) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 1130531062973005892) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 7674674288259443916838) (lf 3490077) (lf 3490077))) (node (node (lf 30239724199943) (lf 7895981169550786134046) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8707493781512778776584) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 8707800060372300988486) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 1135014318951071772) (lf 13355786375) (lf 13355786375)) (node (lf 16107700398) (lf 1008906378532012072) (lf 16107700398) (lf 16107700398)) (node (lf 7583965263) (lf 1130484879725854732) (lf 7583965263) (lf 7583965263)) (node (lf 132507057856721) (lf 1153011673955860492) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 663561) (lf 12886237248) (lf 663561) (lf 663561)) (node (lf 35737953558581) (lf 8855446056262632734764) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 747687706351681572) (lf 778315) (lf 778315)) (node (lf 114852565098911132447113276) (lf 7674584206371291693076) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302683) (lf 9297942725255005323292) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 138550545711156) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 1098987171132375110) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 9076870032243798425638) (lf 3326247) (lf 3326247))) (node (node (lf 31338833174537) (lf 7084360459103108497438) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614601) (lf 123158993305676) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461640) (lf 7674584199774221926408) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424599) (lf 9003056057440805912656) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 9076897092324469669996) (lf 1335431)) (node (lf 59926403915789) (lf 918821190637289502) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 123159664394326) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 7674728314962298044424) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624254603) (lf 105564055535656) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 1135019264605519912) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 140746883817484) (lf 16309199059) (lf 16309199059)) (node (lf 8389566549) (lf 9076870017950147264524) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295408773) (lf 1135023667417153620) (lf 14295408773) (lf 14295408773)) (node (lf 417835) (lf 918829986730311726) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 1130512369261789222) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 9076861016248450646038) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140077751713934) (lf 8265060165114212745244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 109964048269376) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1099005862830047336) (lf 7852564517) (lf 7852564517)) (node (lf 3506485) (lf 9076861034940148318264) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 15906218125) (lf 9298167906335885885470) (lf 15906218125) (lf 15906218125)) (node (lf 130306155323533) (lf 1130485978969063432) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856897071) (lf 8781695088973470040072) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918820095354028164) (lf 107213927071788) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424645268) (lf 7527055302971760164908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 1071941932995690510) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896983) (lf 9076536752677232869390) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429642899) (lf 7084261378811794538524) (lf 14429642899) (lf 14429642899)) (node (lf 1400987) (lf 8855256909476329340980) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 1130531062167699512) (lf 16980353229) (lf 16980353229)) (node (lf 3391755) (lf 8781587017975575740452) (lf 3391755) (lf 3391755))) (node (node (lf 1466531) (lf 138548935098396) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 8855355999663247949896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 140754334629998) (lf 7047274535) (lf 7047274535)) (node (lf 3473729) (lf 9076734940747651481668) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543577607) (lf 878288799225069596) (lf 1543577607) (lf 1543577607)) (node (lf 16040452239) (lf 819754091852234792) (lf 16040452239) (lf 16040452239)) (node (lf 61028197523471) (lf 1062934733338279944) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657386792662138960) (lf 7674485122781442850828) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 95668115988618) (lf 1135006073083625524) (lf 95668115988618) (lf 95668115988618)) (node (lf 135802102669463) (lf 918828887218683948) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101255893) (lf 1130494776001740822) (lf 15101255893) (lf 15101255893)) (node (lf 206716105719864) (lf 9002947934765865107470) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1237141) (lf 6420241642551826022428) (lf 1237141) (lf 1237141)) (node (lf 16980123837) (lf 963869282075787316) (lf 16980123837) (lf 16980123837)) (node (lf 15101321425) (lf 1130537660042870852) (lf 15101321425) (lf 15101321425)) (node (lf 3440927) (lf 9076626837863919976486) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120685952352403462) (lf 94568603549726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 963882476215320652) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 8559928836122088685576) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490125) (lf 1153035867104346182) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 878296495940796446) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 954868679756480552) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 747682759690207244) (lf 6510223437) (lf 6510223437)) (node (lf 16175177937) (lf 8560117989505461846028) (lf 16175177937) (lf 16175177937))) (node (node (lf 12013707411) (lf 109964249645128) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 138550008840236) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 882795697320525860) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 8560172037099036901396) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1946329101) (lf 8855247889082935050268) (lf 1946329101) (lf 1946329101)) (node (lf 12953575583) (lf 8265042165009354391606) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 140754334302278) (lf 1892515) (lf 1892515)) (node (lf 3522857) (lf 7305793459875714990136) (lf 3522857) (lf 3522857))) (node (node (lf 57728185999397) (lf 7896017198347805163550) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027399365) (lf 1080981565829988430) (lf 14027399365) (lf 14027399365)) (node (lf 7449976939) (lf 1153011673687425032) (lf 7449976939) (lf 7449976939)) (node (lf 3473755) (lf 9076861048134287851600) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 9076897076931306881104) (lf 155653)) (node (lf 10920940896786378424328) (lf 7379517371482252951582) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128106595131529) (lf 16107044942) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 8707610875103090622472) (lf 1941613) (lf 1941613))) (node (node (lf 2751537159) (lf 954870333990141982) (lf 2751537159) (lf 2751537159)) (node (lf 8929043885775664726162) (lf 109956397858856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7584096337) (lf 1130511268005314572) (lf 7584096337) (lf 7584096337)) (node (lf 9445818464107210014928) (lf 8560226075896518934540) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182836931262867980292) (lf 954875276826345507) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362543145) (lf 7527091332868290822190) (lf 4362543145) (lf 4362543145)) (node (lf 1827019) (lf 1044925283906158628) (lf 1827019) (lf 1827019)) (node (lf 141304224686305) (lf 9003056024455457079316) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 990895282651873428) (lf 100066027552796) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 1008906378532208694) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1071971067906097179) (lf 1990819) (lf 1990819)) (node (lf 3506477) (lf 8560181064089500958776) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3342701) (lf 1153056760912593012) (lf 1335443)) (node (lf 11068532865973856010252) (lf 112160789856286) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344237589254090412032012) (lf 138553498501216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 7674737322161552801800) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5167489035) (lf 116553870016547) (lf 5167489035) (lf 5167489035)) (node (lf 134702859493557) (lf 639016) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135158293) (lf 828747553117241358) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576181) (lf 7674521152677973508110) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836371475) (lf 15033720928) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548467) (lf 1008901980485697582) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 1062940781927301158) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 8707610890496253411364) (lf 3318163) (lf 3318163))) (node (node (lf 794655) (lf 1080949679992717340) (lf 794655) (lf 794655)) (node (lf 97926681115943860034904130) (lf 1135012667535769664) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 1071986464089030764) (lf 15638241445) (lf 15638241445)) (node (lf 3473719) (lf 1153056756886061112) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 810742494416699432) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 1130494775062216712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317913796782) (lf 9076861008551869251592) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171471) (lf 13087637548) (lf 1171471) (lf 1171471)) (node (lf 65425170161703) (lf 8855247897879028072492) (lf 65425170161703) (lf 65425170161703)) (node (lf 12618104422856248672278) (lf 140754333843470) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135805928128694) (lf 8560117990604973473806) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14429642887) (lf 8855148809891132719132) (lf 14429642887) (lf 14429642887)) (node (lf 4362575917) (lf 8265006135112823734324) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 1130538758749208632) (lf 6510338127) (lf 6510338127)) (node (lf 3162391) (lf 9003056033251550101540) (lf 3162391) (lf 3162391))) (node (node (lf 810742502000967812) (lf 86866653413406) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 1080973869248528456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 140754334679156) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 1153049061109858372) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764852231) (lf 878307490923020316) (lf 4764852231) (lf 4764852231)) (node (lf 12953444525) (lf 1008905279020367912) (lf 12953444525) (lf 12953444525)) (node (lf 53331750412365) (lf 1130537656016338952) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363561) (lf 7305577262904345001996) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5435940877) (lf 12215148598) (lf 5435940877) (lf 5435940877)) (node (lf 7010591510958326464662) (lf 963864884029276204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843413) (lf 1044920335768289302) (lf 1843413) (lf 1843413)) (node (lf 2056435) (lf 9076861011850404134926) (lf 2056435) (lf 2056435))) (node (node (lf 1220745) (lf 8264916049926136627228) (lf 1220745) (lf 1220745)) (node (lf 16980091053) (lf 8855401024664405458996) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942032) (lf 936857584546742342) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260709) (lf 1153035864956862502) (lf 3260709) (lf 3260709))) (node (node (lf 1035927981531652258) (lf 783713201815928862) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259970569) (lf 7896161338824648720460) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161833) (lf 7305577260705321746440) (lf 7584161833) (lf 7584161833)) (node (lf 3539279) (lf 9076861042636729712710) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1153051262549065832) (lf 1106053)) (node (lf 11745468587) (lf 7527136360068471586846) (lf 11745468587) (lf 11745468587)) (node (lf 15638012041) (lf 8855446078252865290324) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930605) (lf 7305739390291907379208) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13490004103) (lf 1135014319085289502) (lf 13490004103) (lf 13490004103)) (node (lf 31339638464533) (lf 1135017065582231592) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353737) (lf 1044920335097200652) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662547) (lf 1153035863212032012) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925139) (lf 117653516173347) (lf 12147925139) (lf 12147925139)) (node (lf 12953526453) (lf 8855256906177794457646) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 1098968476816801819) (lf 2056403) (lf 2056403)) (node (lf 141304157569248) (lf 1153056754470141972) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 2080563215) (lf 9298023790048298139676) (lf 2080563215) (lf 2080563215)) (node (lf 12953559225) (lf 117659958689846) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 1130538760359821392) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 8781587028970692018232) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 10603839518) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 698134917183275016) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368016167084) (lf 1153030365385375752) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42334217805837) (lf 138551552344104) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460773) (lf 14227767336) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879316) (lf 1130512367651176462) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135041812513980628) (lf 6789140487533087719438) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10256632915856606773254) (lf 16912769148) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564851) (lf 116559910174766) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 1130538757541249062) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 8560118002699601379364) (lf 3514795) (lf 3514795))) (node (node (lf 6510092317) (lf 8265105201110486532124) (lf 6510092317) (lf 6510092317)) (node (lf 97926681115943859833552900) (lf 116561118134336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1108015258624950299) (lf 16443547845) (lf 16443547845)) (node (lf 3440955) (lf 9002902928456405270596) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 954857684640038952) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523139655) (lf 1130511267736879112) (lf 44535523139655) (lf 44535523139655)) (node (lf 131407344877742) (lf 1153055654153191432) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5301985295) (lf 819754099167117364) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 8264961094718503436332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577716439) (lf 1130512368053829652) (lf 16577716439) (lf 16577716439)) (node (lf 7986913385) (lf 8560172033800502018062) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615985488007) (lf 864776894657396764) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107765) (lf 8265042163909842763828) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 936856485035114564) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 9076897052742051069988) (lf 3391773) (lf 3391773))) (node (node (lf 8412526040113556504708) (lf 10603528222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 117661166649416) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 6789032397843495747592) (lf 15638257831) (lf 15638257831)) (node (lf 3162439) (lf 1153055658179723332) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 1008913529384468508) (lf 9597689991) (lf 9597689991)) (node (lf 12886327468) (lf 918834384642424872) (lf 12886327468) (lf 12886327468)) (node (lf 5436465225) (lf 140754333794312) (lf 5436465225) (lf 5436465225)) (node (lf 17248952559) (lf 7674584201973245181964) (lf 17248952559) (lf 17248952559))) (node (node (lf 106505) (lf 954868685058244672) (lf 106505) (lf 106505)) (node (lf 9076653869361651826838) (lf 116559775957036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 140754333909014) (lf 761931) (lf 761931)) (node (lf 14020088513050675347516) (lf 1153052356020912142) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 237595) (lf 7527055294175667142684) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 123157382692916) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1062958374113345606) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 1153049059096592422) (lf 3211559) (lf 3211559))) (node (node (lf 31338833174565) (lf 9297942726354516951070) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 117661435084876) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 8707538817509052563464) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490133) (lf 1153056757825585222) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1153055660595642472) (lf 1597573)) (node (lf 8633859947400709554314) (lf 105563719991326) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 131955623329876) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 9076626821371245559816) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 80396297311661228071944203) (lf 107213926793256) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 93089501971846011145191444) (lf 963882476215304232) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131956429430984) (lf 1071941932861472780) (lf 131956429430984) (lf 131956429430984)) (node (lf 2007157) (lf 1153049057351761932) (lf 2007157) (lf 2007157))) (node (node (lf 12147990677) (lf 1335374) (lf 12147990677) (lf 12147990677)) (node (lf 499739) (lf 105564793733166) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 828753601303609382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303352131776) (lf 8560172038198548529174) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 999886538786652302) (lf 918820091125661724) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 565315) (lf 131953610063926) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1062977065811017832) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 9003056044246666379320) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 15906218149) (lf 116558836432926) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323589) (lf 698139315229851656) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007367613317292) (lf 9076734907762302648328) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112710479093893) (lf 864785697394393132) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759956) (lf 1135030259721961512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416773) (lf 1130531059349127182) (lf 16443416773) (lf 16443416773)) (node (lf 9298262528114529304756) (lf 8560027918612425900046) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256777044239291965446) (lf 6420178592157042720796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466539) (lf 138550143057966) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 1130512370469748792) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 7674737337554715590692) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 123155772080156) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 131954281152576) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 140754334613612) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 8707800059272789360708) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745419407) (lf 918829986595848232) (lf 11745419407) (lf 11745419407)) (node (lf 61028331806735) (lf 1130517864806744072) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856913489) (lf 6789041407241773760524) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 783713206178758790) (lf 954862087988478004) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505339063) (lf 7527172396562072010796) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 1130533258775068692) (lf 135804116164759) (lf 135804116164759)) (node (lf 206716105818216) (lf 1153030365788028942) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 7896026205551422750854) (lf 1008892084880736284) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 8855355988668131672116) (lf 12953559221) (lf 12953559221)) (node (lf 123160269340830) (lf 1062957274601717828) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522845) (lf 8560118003799113007142) (lf 3522845) (lf 3522845))) (node (node (lf 88859811120685952419553314) (lf 8264916051025648255006) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120453701) (lf 131954818023496) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 1152998479547695112) (lf 16577781959) (lf 16577781959)) (node (lf 3342663) (lf 8781587036667273412678) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 10940022812) (lf 10134610055) (lf 10134610055)) (node (lf 16107700396) (lf 1080963973643681832) (lf 16107700396) (lf 16107700396)) (node (lf 53331750395977) (lf 698140415009931276) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177961) (lf 7674593209172499939340) (lf 16175177961) (lf 16175177961))) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 9298167914032467279916) (lf 31339772813353) (lf 31339772813353)) (node (lf 680011) (lf 1130494776941264932) (lf 680011) (lf 680011)) (node (lf 141304224719085) (lf 7674674278363839266836) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269907) (lf 95667980976156) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 8265006136212335362102) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1130537660177088582) (lf 1925351) (lf 1925351)) (node (lf 3375401) (lf 9076897053841562697766) (lf 3375401) (lf 3375401))) (node (node (lf 57728185999399) (lf 7527082316872943042590) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012103) (lf 131955086458956) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542600) (lf 8560027915313891016712) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359067) (lf 9076843033735778336848) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1153055660864077932) (lf 1597575)) (node (lf 11068316684945203691532) (lf 7896125284738862252062) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162629) (lf 131955757547606) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 8560172030501967134728) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 109962102112296) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 13690830888) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 140746884603916) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 1153055654421626892) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295670933) (lf 14228414548) (lf 14295670933) (lf 14295670933)) (node (lf 352283) (lf 7822338317239982850094) (lf 352283) (lf 352283)) (node (lf 8389402717) (lf 936839992360697894) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 1153056754604359702) (lf 3195139) (lf 3195139))) (node (node (lf 253981) (lf 8855355975473992138780) (lf 253981) (lf 253981)) (node (lf 1663171) (lf 918839882334961728) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1130537662458789992) (lf 6778560549) (lf 6778560549)) (node (lf 3522869) (lf 1153051259327840312) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 123155906297886) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 738675560167014408) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856700463) (lf 9003056017858387312648) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918828891447050372) (lf 1080958479508570156) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 783720898397323308) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1071934784895041550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 1153011674090078222) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671546503) (lf 7526983236581629083676) (lf 10671546503) (lf 10671546503)) (node (lf 2056363) (lf 100067638165556) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 1062950677531951160) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 9002947946860493013028) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 783713199668396062) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 9298077857433082495048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 1108019656671526939) (lf 7449927751) (lf 7449927751)) (node (lf 3522881) (lf 1153035866970128452) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 89620666974236) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 864790088797028392) (lf 96218744414351) (lf 96218744414351)) (node (lf 100948774286038799349235726) (lf 1130533257969762312) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657386792527921232) (lf 8559928838321111941132) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 95668115988614) (lf 1135014320561684532) (lf 95668115988614) (lf 95668115988614)) (node (lf 100617327796375) (lf 7822338316140471222316) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761493) (lf 1130504671606538262) (lf 1761493) (lf 1761493)) (node (lf 206715971502136) (lf 9076734911060837531662) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 12416376969) (lf 6641602571436743295004) (lf 12416376969) (lf 12416376969)) (node (lf 12685058221) (lf 1008905279020580916) (lf 12685058221) (lf 12685058221)) (node (lf 17248821471) (lf 1107993270875504708) (lf 17248821471) (lf 17248821471)) (node (lf 3490079) (lf 1153022670817132582) (lf 3490079) (lf 3490079))) (node (node (lf 100617059360903) (lf 6715398556030482104350) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 1008918473160114252) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 8707502788712033533960) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 8707908146763358076998) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 810737553727979550) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 1008911876090232872) (lf 12148170899) (lf 12148170899)) (node (lf 7583965261) (lf 1130494775330652172) (lf 7583965261) (lf 7583965261)) (node (lf 141303419314385) (lf 9076626823570268815372) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161207443) (lf 1080973874818842696) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 7527082325669036064814) (lf 3825655849) (lf 3825655849)) (node (lf 1810635) (lf 891802896575283236) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 7674737328758622568468) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663780156267462668) (lf 9297969746852769595420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 109963377180726) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1044949473161969744) (lf 1990891) (lf 1990891)) (node (lf 3375405) (lf 7674728341350577111096) (lf 3375405) (lf 3375405))) (node (node (lf 57727112224777) (lf 8264952079822667284510) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 14362001486) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 6789149491433807593480) (lf 7449960491) (lf 7449960491)) (node (lf 3490139) (lf 1153051260938453072) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155655) (lf 3440993) (lf 1153055658985029712) (lf 155655)) (node (lf 3154485291) (lf 7896026205547059920926) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 16912449614) (lf 15638077641) (lf 15638077641)) (node (lf 62129722712141) (lf 9002758780282980319240) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 2751537157) (lf 1008913529518686238) (lf 2751537157) (lf 2751537157)) (node (lf 1482805) (lf 954873077803057192) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298487368) (lf 1130512367516958732) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1990771) (lf 8707800028486463782924) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046450943836164) (lf 1080976073842098252) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288719541) (lf 819750794927980590) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 1130531060825522212) (lf 2056415) (lf 2056415)) (node (lf 141304224686273) (lf 9076843000750429503508) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 990895282651873420) (lf 7527136358968959959068) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 12214452278) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1071971068778758224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522861) (lf 9076689898154307928120) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (node (lf 11611234469) (lf 963857187447881758) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114947084) (lf 138554572243056) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 8560181037701221892104) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3020136461) (lf 116559171977256) (lf 3020136461) (lf 3020136461)) (node (lf 101716973625493) (lf 1008922871206674472) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327672045589) (lf 1130504671069667342) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 9076473702282449567758) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47832446984211) (lf 15033983072) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548459) (lf 1135002771931119662) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 1130533259983028262) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 9002758795676143108132) (lf 3350935) (lf 3350935))) (node (node (lf 6510092319) (lf 10469621788) (lf 6510092319) (lf 6510092319)) (node (lf 97926090784102505085681668) (lf 12885540928) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 1130534364192292972) (lf 16443613413) (lf 16443613413)) (node (lf 3522871) (lf 7674737355146901635140) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 11142112669538808283150) (lf 864785690750451752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132620) (lf 828747552714588168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080995317913796782) (lf 1153051256106614792) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2080497675) (lf 819750794189783086) (lf 2080497675) (lf 2080497675)) (node (lf 65424633159703) (lf 9297969755648862617644) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134471) (lf 1130494775867523092) (lf 14430134471) (lf 14430134471)) (node (lf 1112522164304265398) (lf 9002839848374808018958) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429905047) (lf 86871887822876) (lf 14429905047) (lf 14429905047)) (node (lf 8389140541) (lf 9298023803242437673012) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 140754334187576) (lf 6510338079) (lf 6510338079)) (node (lf 3211543) (lf 1153049058962374692) (lf 3211543) (lf 3211543))) (node (node (lf 1026919682631049378) (lf 963857187447570462) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821732469624815622) (lf 13422411848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 140754334695542) (lf 16040927463) (lf 16040927463)) (node (lf 3260741) (lf 9076861041537218084932) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617434119) (lf 900827138327379996) (lf 2617434119) (lf 2617434119)) (node (lf 16174669997) (lf 1135006070465789992) (lf 16174669997) (lf 16174669997)) (node (lf 62127843434573) (lf 1107970729612066824) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 7674512144379207122956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 122889) (lf 13087719478) (lf 122889) (lf 122889)) (node (lf 9076653869361651925158) (lf 1008900880974069804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745097) (lf 1130531059885998102) (lf 1745097) (lf 1745097)) (node (lf 2056427) (lf 1153051256509267982) (lf 2056427) (lf 2056427))) (node (node (lf 1515669) (lf 8855211860285916020764) (lf 1515669) (lf 1515669)) (node (lf 16980091037) (lf 117659824472116) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 1130517868967493702) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 8707908129171172032550) (lf 3309861) (lf 3309861))) (node (node (lf 1035923583015338118) (lf 7822203200455068467230) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 8265096220299510841420) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 9002677715489687502856) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244369) (lf 1153051260267364422) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 9003083092232709718120) (lf 1138821)) (node (lf 11611234443) (lf 7822284265248361283614) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 9298167936022699835476) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722466349) (lf 7674674271766769500168) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13490004101) (lf 10940039198) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864357) (lf 13422362664) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 1130531059214909452) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662515) (lf 8707908114877520871436) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408787) (lf 117660831105102) (lf 14295408787) (lf 14295408787)) (node (lf 105565532897460) (lf 9297978763947629002798) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728667) (lf 1130537657895387172) (lf 1728667) (lf 1728667)) (node (lf 141304157569216) (lf 7674584207470803320854) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 86441664369572064459407374) (lf 105563585773596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17248559293) (lf 8855446061760190873654) (lf 17248559293) (lf 17248559293)) (node (lf 7047258181) (lf 140751447654427) (lf 7047258181) (lf 7047258181)) (node (lf 3506479) (lf 9002947957855609290808) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125901) (lf 7896161313535881281566) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 1130480481410842632) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 8560226073697495678984) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95118293049483) (lf 1335336) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322458773) (lf 1080981565829988392) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509764628) (lf 936833944174329870) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135041812513980596) (lf 7231862345302922264590) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10256777031044682629126) (lf 16913031292) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564843) (lf 117659421818926) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 140748629696550) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 9002839860469435924516) (lf 3547567) (lf 3547567))) (node (node (lf 794689) (lf 117658213859356) (lf 794689) (lf 794689)) (node (lf 117111747322053) (lf 117660629778496) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 1108015261108060268) (lf 16443547813) (lf 16443547813)) (node (lf 3473723) (lf 9076689904751377694788) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 963864884028997672) (lf 11745452199) (lf 11745452199)) (node (lf 52232238784583) (lf 891797947497889800) (lf 52232238784583) (lf 52232238784583)) (node (lf 1974385) (lf 1153056753664835592) (lf 1974385) (lf 1974385))) (node (node (lf 43433863667727) (lf 864790095440904244) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957927) (lf 100067101294636) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650887) (lf 936833944576983060) (lf 16577650887) (lf 16577650887)) (node (lf 7986913337) (lf 8707745986390446866446) (lf 7986913337) (lf 7986913337))) (node (node (lf 118208171532423) (lf 918820090991149084) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094009373) (lf 109963242962996) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 1130517868833275972) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 1153055656032239652) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 6420241643651337650206) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 8855446071655795523656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 7305541231908302716936) (lf 16577847527) (lf 16577847527)) (node (lf 3211591) (lf 1153056757691367492) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 1080953531236483100) (lf 10134560903) (lf 10134560903)) (node (lf 16107552940) (lf 100060793061416) (lf 16107552940) (lf 16107552940)) (node (lf 62128917192783) (lf 698136016963354636) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194321) (lf 9002749775282748817420) (lf 16175194321) (lf 16175194321))) (node (node (lf 5435924489) (lf 954870336271843392) (lf 5435924489) (lf 5435924489)) (node (lf 9076653868811560468630) (lf 8855401020266358947884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 747687700647411739) (lf 761883) (lf 761883)) (node (lf 14020088513050675216444) (lf 1153055654555844622) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 253979) (lf 7822203199355556839452) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 9298239976024551850036) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1130533262130511942) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 9076861025044543668262) (lf 3260711) (lf 3260711))) (node (node (lf 22542605918217) (lf 95668115193886) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 8855446073854818779212) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461640) (lf 6125057697579801018376) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359063) (lf 8707908152260916215888) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1153056760107286632) (lf 1138823)) (node (lf 1417261) (lf 8265042151815214858270) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 138552693194836) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016824868412175078228012) (lf 1153022668803866632) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9597722763) (lf 98966985670696) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 1008918473160097832) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080987069898653896) (lf 1130534357749841932) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8389566579) (lf 9076861010750892507148) (lf 8389566579) (lf 8389566579))) (node (node (lf 14295474325) (lf 1597518) (lf 14295474325) (lf 14295474325)) (node (lf 516147) (lf 900815588220796974) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1130504672680280102) (lf 1810525) (lf 1810525)) (node (lf 1157563658807279808) (lf 8560226081394077073430) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 999903581552459926) (lf 7822338307344378200092) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 581699) (lf 138550679928886) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1130533264412213352) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 9076843020541638803512) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 12684992653) (lf 117658348077086) (lf 12684992653) (lf 12684992653)) (node (lf 114912724033677) (lf 1130484879457419272) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 1153035862943596552) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 900827139401121836) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002839869819446395028) (lf 15033172008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295802005) (lf 1062934733740933134) (lf 14295802005) (lf 14295802005)) (node (lf 1135041811574325428) (lf 8781388847497343172622) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10671546515) (lf 6641539521041959993372) (lf 10671546515) (lf 10671546515)) (node (lf 1466523) (lf 7896026217641687826484) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 1130517868027969592) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 8560226089090658467876) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 9298239962830412316700) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 138551351017536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 1130537662861443182) (lf 7986815079) (lf 7986815079)) (node (lf 3408193) (lf 8781587035567761784900) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 95662746484776) (lf 16040452263) (lf 16040452263)) (node (lf 61028197556295) (lf 1044920334828765192) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722695761) (lf 7231763265011608305676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86871016292486) (lf 954870335466537012) (lf 86871016292486) (lf 86871016292486)) (node (lf 101717107859607) (lf 8265042159511796252716) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 140747891441684) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825528) (lf 8560226076996030562318) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10134659209) (lf 1080949679992406044) (lf 10134659209) (lf 10134659209)) (node (lf 12953559213) (lf 9298077846437966217268) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1130533261996294212) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 8707691956389057855526) (lf 3359007) (lf 3359007))) (node (node (lf 88859811084653856798556166) (lf 8855211861385427648542) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 138551887888456) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 6051171642093026263048) (lf 16577781927) (lf 16577781927)) (node (lf 3391821) (lf 9002947965552190685254) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 12214255656) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 738667312957390860) (lf 5436448841) (lf 5436448841)) (node (lf 141303419347153) (lf 9076545758776975998988) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1543675923) (lf 918844280247222307) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 123156845821996) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 828752501791981604) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719069) (lf 7305793440084505690132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269899) (lf 7527082315773431414812) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 105565330604086) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 1130538759688732742) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 1153055656166457382) (lf 3424553) (lf 3424553))) (node (node (lf 57727112241161) (lf 810734799580200990) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512009) (lf 138552156323916) (lf 13490512009) (lf 13490512009)) (node (lf 131957033582792) (lf 8707601867903835865096) (lf 131957033582792) (lf 131957033582792)) (node (lf 3391835) (lf 1153049061915164752) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1153056760375722092) (lf 1204363)) (node (lf 11068532865973856059428) (lf 8265060166213724373022) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535388872717) (lf 138552827412566) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 8707745983091911983112) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624270987) (lf 109964249595944) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573477) (lf 116553870327848) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 140754333827084) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 1153056753933271052) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626117) (lf 14228676692) (lf 99516339626117) (lf 99516339626117)) (node (lf 1007659) (lf 8265060175009817395246) (lf 1007659) (lf 1007659)) (node (lf 6510321693) (lf 1130517866820010022) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 6789149506826970382372) (lf 3219847) (lf 3219847))) (node (node (lf 4362330141) (lf 9298077833243826683932) (lf 4362330141) (lf 4362330141)) (node (lf 1728707) (lf 8265060184905422045248) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1108013062084804712) (lf 15906709733) (lf 15906709733)) (node (lf 3359031) (lf 9076870042139403075640) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 9298239963929923944478) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1130493675550572552) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076637231) (lf 9076842994153359736840) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 918828892453707914) (lf 1080971124496269356) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339772698647) (lf 7084360466799689891884) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1130534357884059662) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 6789149494732342476814) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12282224791) (lf 7822131141761518780444) (lf 12282224791) (lf 12282224791)) (node (lf 2056347) (lf 7527136372163099492404) (lf 2056347) (lf 2056347)) (node (lf 16980353181) (lf 1130533261190987832) (lf 16980353181) (lf 16980353181)) (node (lf 3195157) (lf 9076734923155465437220) (lf 3195157) (lf 3195157))) (node (node (lf 29140078370853) (lf 819741997224230942) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 112163608428616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1108019657007087732) (lf 7449927719) (lf 7449927719)) (node (lf 3547567) (lf 8707908145663846449220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 107212853018652) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 900818886352863272) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465358) (lf 1071941932593037320) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107241) (lf 8707502790911056789516) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 783713206178758790) (lf 12080930868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418983) (lf 7896125292435443646508) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843415) (lf 1130511268676403222) (lf 1843415) (lf 1843415)) (node (lf 2056315) (lf 1153035863346249742) (lf 2056315) (lf 2056315))) (node (node (lf 1237129) (lf 6715389547731715719196) (lf 1237129) (lf 1237129)) (node (lf 12685058205) (lf 12080234548) (lf 12685058205) (lf 12685058205)) (node (lf 15101305041) (lf 1130538759554515012) (lf 15101305041) (lf 15101305041)) (node (lf 3178789) (lf 7674728331454972461094) (lf 3178789) (lf 3178789))) (node (node (lf 127005875364007) (lf 7084333437505344225310) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 1080976068271784012) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161895) (lf 9002650693891923230728) (lf 7584161895) (lf 7584161895)) (node (lf 3408207) (lf 9003056051943247773766) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 878307491057238046) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 1135012667535654952) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192777) (lf 828747552983023628) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952553) (lf 7674728317161321299980) (lf 17248952553) (lf 17248952553))) (node (node (lf 7748434236364146507923) (lf 1135017070347386952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 8264952088618760306734) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056413) (lf 1130512369127571492) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 8560181044298291658772) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386137229) (lf 98966515908636) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 918834384776822838) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 1130531063778312272) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 8560172056890246201400) (lf 3391789) (lf 3391789))) (node (node (lf 57728185999369) (lf 9297969747952281223198) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 1080987063388209230) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 7305658325498614562824) (lf 16040960235) (lf 16040960235)) (node (lf 3539291) (lf 9003083079038570184784) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 286739) (lf 3473761) (lf 1153056758496673872) (lf 286739)) (node (lf 3154468875) (lf 8264961087021922041886) (lf 3154468875) (lf 3154468875)) (node (lf 14027399305) (lf 8855401042256591503444) (lf 14027399305) (lf 14027399305)) (node (lf 68726792478765) (lf 1153012773199069192) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 4899282953) (lf 1080971123556745246) (lf 4899282953) (lf 4899282953)) (node (lf 31339638579237) (lf 1008916274136809512) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579145) (lf 936833944040112140) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986913395) (lf 8781587004781436207116) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981059645083369476) (lf 13691805772) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639157) (lf 7896026214343152943150) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 1062939682415673380) (lf 1826971) (lf 1826971)) (node (lf 141304224555201) (lf 9076861015148939018260) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8117414155484147122316) (lf 7822284264148849655836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575609) (lf 8265096208204882935862) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 1130534362313244752) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 8560226100085774745656) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234445) (lf 1008893184392675358) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082885) (lf 137997836312584) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 8707754990291166740488) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5167620109) (lf 116561319460904) (lf 5167620109) (lf 5167620109)) (node (lf 134702591025317) (lf 1080980466318344232) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 882783600545136654) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 1153003977508569102) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 16107462768) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 11677581358) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 1130534359494672422) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 1153012775078117412) (lf 3449251) (lf 3449251))) (node (node (lf 532509) (lf 9298113862040845713436) (lf 532509) (lf 532509)) (node (lf 97926681079912863791333380) (lf 8265096213702441074752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1099008061853302892) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 11142328842320922066958) (lf 900814488306286632) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854107422429315212) (lf 1130504670667014152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436268718) (lf 9076870015751124008968) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 3154370575) (lf 11678277678) (lf 3154370575) (lf 3154370575)) (node (lf 93694038668630720082395158) (lf 98967589650476) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134423) (lf 1130504671472320532) (lf 14430134423) (lf 14430134423)) (node (lf 135805122822326) (lf 7305793436785970806798) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100615985488019) (lf 774704900767809564) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 105565196386356) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 891820488761327684) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 9076861023945032040484) (lf 3277079) (lf 3277079))) (node (node (lf 1026915284114751620) (lf 1008893184392364062) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575462789314) (lf 8265096218100487585864) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 5239505895649074839560) (lf 16577798375) (lf 16577798375)) (node (lf 3293509) (lf 1153051260133146692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764917767) (lf 918841536836894748) (lf 4764917767) (lf 4764917767)) (node (lf 16174817455) (lf 12080021544) (lf 16174817455) (lf 16174817455)) (node (lf 5436465229) (lf 1130538755527983112) (lf 5436465229) (lf 5436465229)) (node (lf 16175194345) (lf 8559955859918876213260) (lf 16175194345) (lf 16175194345))) (node (node (lf 5435940873) (lf 918839888039215168) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651925142) (lf 1080958476085739564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843401) (lf 1062934734277804054) (lf 1843401) (lf 1843401)) (node (lf 2072701) (lf 9003083042754686468110) (lf 2072701) (lf 2072701))) (node (node (lf 1515657) (lf 94568469331996) (lf 1515657) (lf 1515657)) (node (lf 1564735) (lf 8855446060660679245876) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1044943975603830854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 9003056034351061729318) (lf 3326245) (lf 3326245))) (node (node (lf 1035927981061849222) (lf 7895990176750040891422) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 9298113888429124780108) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047028777) (lf 6124994647185017716744) (lf 7047028777) (lf 7047028777)) (node (lf 3391829) (lf 9076897071433748742214) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1153052362060709992) (lf 1204357)) (node (lf 11745452171) (lf 8265006123018195828766) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 123159530176596) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 8560117987306438590472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 109960357789828) (lf 13087522846) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864341) (lf 112155421147176) (lf 64325255864341) (lf 64325255864341)) (node (lf 131955422757064) (lf 1062934733606715404) (lf 131955422757064) (lf 131955422757064)) (node (lf 16577880275) (lf 9003056020057410568204) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 131954482479182) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 100067235512366) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 140748495478820) (lf 2056395) (lf 2056395)) (node (lf 141304157438144) (lf 7305658333195195957270) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 105014031999119) (lf 900805692616146972) (lf 105014031999119) (lf 105014031999119)) (node (lf 17248559289) (lf 9298167919530025418806) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 140751448268880) (lf 7047258149) (lf 7047258149)) (node (lf 3522863) (lf 9076734934150581715000) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 12684992677) (lf 8265096195010743402526) (lf 12684992677) (lf 12684992677)) (node (lf 112713566560397) (lf 698136016694919176) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 8707800026287440527368) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112710479093899) (lf 1597480) (lf 112710479093899) (lf 112710479093899)) (node (lf 6936804533563976614036) (lf 14362001448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916741) (lf 1130517865209397262) (lf 14295916741) (lf 14295916741)) (node (lf 1135041812513849524) (lf 7305649321597894688782) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10256777044239291965458) (lf 711654505716105244) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564827) (lf 9298167915131978907694) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 140754334040102) (lf 16980386013) (lf 16980386013)) (node (lf 3383707) (lf 1153022670682914852) (lf 3383707) (lf 3383707))) (node (node (lf 303139) (lf 8855446047466539712540) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 9298167925027583557696) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 1108015258960576620) (lf 15369543845) (lf 15369543845)) (node (lf 3506491) (lf 1153030369411907652) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 1008900880973791272) (lf 11745452175) (lf 11745452175)) (node (lf 61028331806791) (lf 1130512367248523272) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946281) (lf 6051171644292049518604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911371) (lf 918833290969448500) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669491) (lf 8265006130714777223212) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430036119) (lf 1130517865612050452) (lf 14430036119) (lf 14430036119)) (node (lf 7986815033) (lf 7674737325460087685134) (lf 7986815033) (lf 7986815033))) (node (node (lf 118209782210711) (lf 85767141785628) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107757) (lf 918833285265195060) (lf 8389107757) (lf 8389107757)) (node (lf 15101321375) (lf 1044942876092203076) (lf 15101321375) (lf 15101321375)) (node (lf 3473693) (lf 1153056755543883812) (lf 3473693) (lf 3473693))) (node (node (lf 30239724216359) (lf 7527046288075924013086) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 9298167929425630068808) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 7674476113383164837896) (lf 16040911047) (lf 16040911047)) (node (lf 3260743) (lf 8560226107782356140102) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 1080971123422527516) (lf 11208302727) (lf 11208302727)) (node (lf 131954281660588) (lf 963870381587218472) (lf 131954281660588) (lf 131954281660588)) (node (lf 6510223439) (lf 1130481581190922252) (lf 6510223439) (lf 6510223439)) (node (lf 141303419347177) (lf 9076536751577721241612) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 663565) (lf 1008913531800387648) (lf 663565) (lf 663565)) (node (lf 1515577) (lf 117659287601196) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 747687708499165220) (lf 778323) (lf 778323)) (node (lf 14020088513050138345532) (lf 1153056754067488782) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1286299) (lf 8264925057125391384604) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 131953475846196) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 1130534361642156102) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 1153051258119880742) (lf 3309863) (lf 3309863))) (node (node (lf 57727112241189) (lf 6715425577628246376478) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 9298167931624653324364) (lf 128107132035271) (lf 128107132035271)) (node (lf 131957033582820) (lf 6789140484234552836104) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408215) (lf 8781695128555888640080) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 9076870070726705397868) (lf 1204359)) (node (lf 59926403964965) (lf 109961766567966) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 8855446079352376918102) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 7305793433487435923464) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476770955) (lf 100066497314856) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 1080976068271767592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 1130537656284774412) (lf 5839167571) (lf 5839167571)) (node (lf 7852679253) (lf 1153051256375050252) (lf 7852679253) (lf 7852679253))) (node (node (lf 12147925125) (lf 1135023665269669972) (lf 12147925125) (lf 12147925125)) (node (lf 516139) (lf 109962840309806) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 1130511269750145062) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 9076734915458884042774) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459918) (lf 7896125283639350624284) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1614019) (lf 8265042170506912530496) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1130534363923857512) (lf 7852564549) (lf 7852564549)) (node (lf 3473717) (lf 1153049060304551992) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 15906349229) (lf 8855446048566051340318) (lf 15906349229) (lf 15906349229)) (node (lf 121510062301325) (lf 698140414741495816) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856929839) (lf 8707908112678497615880) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 774704907278172292) (lf 918841537910636588) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857884217955877012) (lf 16912449576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416725) (lf 1130533258372415502) (lf 16443416725) (lf 16443416725)) (node (lf 2023543) (lf 9002749776382260445198) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 6715326497336932417564) (lf 12282159251) (lf 12282159251)) (node (lf 2056371) (lf 8264961099116549947444) (lf 2056371) (lf 2056371)) (node (lf 14832803997) (lf 1044936279022436408) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 8707800041680603316260) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 131951865233436) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 918844280381472840) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 1130538762373087342) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 9002947964452679057476) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006706695) (lf 734173611149213724) (lf 1006706695) (lf 1006706695)) (node (lf 12819226767) (lf 11677319208) (lf 12819226767) (lf 12819226767)) (node (lf 61029271330887) (lf 1130531058946473992) (lf 61029271330887) (lf 61029271330887)) (node (lf 1657386792662171728) (lf 7305550241306580729868) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 95667109314694) (lf 1080962877555081268) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669479) (lf 109962706092076) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 140754333892628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716105818168) (lf 8781587005880947834894) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 12416376981) (lf 10469310492) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 112162266251316) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348688) (lf 1130534361507938372) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408159) (lf 8781478932684030279718) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120682653817520134) (lf 9297933719155262193694) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 954875276826361932) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 6124958618387998687240) (lf 15503777959) (lf 15503777959)) (node (lf 3457357) (lf 9076734941847163109446) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 774708756708950046) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 105558351282216) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 747674506507804684) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248952557) (lf 7674674273965792755724) (lf 17248952557) (lf 17248952557))) (node (node (lf 10134659219) (lf 918844288233209928) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 131952938975276) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 1130504672546062372) (lf 1827037) (lf 1827037)) (node (lf 141304224719037) (lf 7674728321559367811092) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 8264952078723155656732) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 900819986267308086) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 140750777180230) (lf 1892547) (lf 1892547)) (node (lf 3457321) (lf 1153056755678101542) (lf 3457321) (lf 3457321))) (node (node (lf 31338833158153) (lf 7822230222052832739358) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 14227767374) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033566408) (lf 9002749773083725561864) (lf 131957033566408) (lf 131957033566408)) (node (lf 3440987) (lf 9003074071839315427408) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 1153055660998295662) (lf 1335435)) (node (lf 11068532857727317475340) (lf 8855355976573503766558) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162573) (lf 9298240000213807661152) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 9076680864566774104072) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7453250302387237781643) (lf 112163272884264) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 117653516173352) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 738675560569667598) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 6051198666989325418510) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230220957683957892) (lf 14362632278) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558540946620442) (lf 954858784151945262) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 1044926383417786406) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 7674593222366639472676) (lf 3260675) (lf 3260675))) (node (node (lf 6509813789) (lf 112160655638556) (lf 6509813789) (lf 6509813789)) (node (lf 1613893) (lf 112163071557696) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1130538761970434152) (lf 16443580645) (lf 16443580645)) (node (lf 3408183) (lf 9076897063737167347768) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 131951999451166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 747672307484549128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521126143666995246) (lf 1153049057083326472) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7527046286980775231620) (lf 1135001675037114412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424767508519) (lf 7527082324569524437036) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232641372183) (lf 140747891392526) (lf 52232641372183) (lf 52232641372183)) (node (lf 135805928259798) (lf 1153012773601722382) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14429708439) (lf 7895918118056491204636) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150015983770) (lf 864790089736650804) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 1130534360702631992) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 1153035864822644772) (lf 3277077) (lf 3277077))) (node (node (lf 88255274378863047984037892) (lf 864777994169024542) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 954873077803106376) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1130538762775740532) (lf 7986798663) (lf 7986798663)) (node (lf 3178821) (lf 9003056050843736145988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 878296495806578716) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 918833285130780712) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 1130534357481406472) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419363565) (lf 1152999579327774732) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1006739465) (lf 13087703092) (lf 1006739465) (lf 1006739465)) (node (lf 105015642742935) (lf 8265060173910305767468) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761481) (lf 1130512368188047382) (lf 1761481) (lf 1761481)) (node (lf 1024123) (lf 9003056021156922195982) (lf 1024123) (lf 1024123))) (node (node (lf 1515671) (lf 7527046286976412385308) (lf 1515671) (lf 1515671)) (node (lf 16980091061) (lf 8265096207105371308084) (lf 16980091061) (lf 16980091061)) (node (lf 17248821469) (lf 140750642962500) (lf 17248821469) (lf 17248821469)) (node (lf 3195173) (lf 7674737338654227218470) (lf 3195173) (lf 3195173))) (node (node (lf 127005875298439) (lf 7379481342685233922078) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874309) (lf 1135019264605536332) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161893) (lf 9076437670186895654920) (lf 7584161893) (lf 7584161893)) (node (lf 3457359) (lf 9076843028238220197958) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 918841536971112478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 12885426216) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 1130504670935449612) (lf 6510223433) (lf 6510223433)) (node (lf 16175145169) (lf 8707754992490189996044) (lf 16175145169) (lf 16175145169))) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 98967723868206) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 936838892849070116) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 8560226080294565445652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 846763051944411276) (lf 7527091322972686172188) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 8265060179407863906358) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 1062963871671484496) (lf 1925283) (lf 1925283)) (node (lf 3440941) (lf 9002893914660080746552) (lf 3440941) (lf 3440941))) (node (node (lf 10920724715757726105608) (lf 98966650126366) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15638012101) (lf 1135030259721961550) (lf 15638012101) (lf 15638012101)) (node (lf 15906726091) (lf 7674593206973476683784) (lf 15906726091) (lf 15906726091)) (node (lf 3318163) (lf 9076870055333542608976) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p29917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x181679880711e6601ac758806f1e3e01b47868f5f1e6e015430281f322eb059c794512b8ffe1dba834c503087d18160d883d522560e9e0d883d5072617a4326864f1e7241a43b58771108a1ec440787c10fa60e9c1e2914f0c0a12f479e85670b9a1a1435f50698362075c8ac81d505763cf412085cd20d245ce2bd8642a2e308e405d8417087a3cc401883a6a2df002c00a85891e6e163411c8f31087a02ea8b6d0d3102945ae0168ef101ee00c4798839722aa00a46808cff01ca3ac404a8027037206dc0be833f031e095c889417d846a05f489151698de6459e31591658af61aaa8b1d1031d61425e03e9096a2c30e4c03383d50982457e8a79151a2a204c28aec5ab0966437a406c3971019456e02c8131000602228acc2c52281455e2c68f30a2ab00bc0158e6aa2a70e541e2812d22a344c43e7514f8b7e13041e2514d9032452e04491498ffe1cd2175c5d300e20f32174c2e906560baa8a3c03f222145162cf85f2a18b06bc86251438d5609f43195141836244e289fc4cf079944f60d881f103aa44ee8758088a27316e403281d6a26f0e641e35135836203d415e81d7026244ce3b69131904e1d1a15cc07707950ad615c83230569420e03e90828d6b13341e346af836601240e146338d6a15b4357462f8c6615ac317512f8dbe149405490c10c1e0884896c84f0f0320bc3c04ba98d361a745d447858f7a1e12895c815108644a63b487cb03aa032c87d5127840a0922892c5af0395448e04a80b6a2431a24356511f8b561ab288ec0a91d0907a61be837f03d1446e1bd82e29daf11c4065863b1dad4466238848308f62f6a88bc0a913313d7e2db85b91ebd06fe0d78035043206fa88ac09501ad444e04a80d2a223025405d510f8dc21c3a363c505067d1b0e36185750d8d4436313870a832f05c427b8196a21717540f4510981ae083404a823e8f4320ec3d0419781ae065a0c2c16f0309441e04a80b8a20b05d40b780b8a207025406a51018b8a190287fc2bf03ad43f600c8584a1f7170c87b50f984aa174432250f7872a0f0a87ac5cf0c8143ce1ca8069078943c612c80daa1df09e419f50ed81e203ac7414dd981d23762875c6470e61131e07d84c7093d43a61938512a1cf191c40a50e59b121b2c6c550e387ca0f6462750e1909a1fa641d87e8a1bf0e5c2008045077543762c286e30d1e144a86dc9af033628da86cc5c50bdd435e1b583849073213436b87278e4e20e286ac393074d434e42187caa1a313fc2888440a19f0afc53450cd835e06fa375c6df0dd51ba636f86e8a18f1b8c86350c98cbe169437990c90c55432e1c9858d07be0e9a864c70d04c6036a863c68b0a254316145858f00720702060c6a90df902f605e800d018140ee1be903aa1871a943508584a1830d3c30786ee832b05c40ca50318a4a1824818507fa0fe1d6237fc5390dfd42fe0d980430b5a0a9c0e450bd809e0eda38ec0090e3a1c6a215c099085602ea85dc5a1076942e60da82d503cd427e2c781be8e830e6484f47238eca040c3918740a16f13341e650b5836a172c0f250b385c24292858c281067d428e1cc90a2a15f0e5c0d98051004d42b614e82ab067d42ae422873c904b210c4124cb9997a32e428950a98b5e01441dc47c78ffe1f1a853c67f04e11d7e422875ea14b1a2436250a3899e0fb41e443ef87de42862e4909aa13f133c1f683cc8ecf133436247258e4a1d9a04fc175013d0946128824d067d42761cc83c8a1370e641e550978732425a84cc5fd0c81425e2eb83caa12b06d40f447518a621d42849c36103051f6e3ed8855100142460868119004d060e29b8182879f0e641e7508f8732175c1e7507d82de41f2846c1b50bae07a283dc16f20f5422e42a87da8f8b1f1439fc8270e7d207e419881ea1131a24355479b8a5a1102396c72d0f35421e37086fea10b21143e050838bae079a3efc81f10661f0a394c7290fbd1df6425877ca103212440147ed8fda2154423507f8e4e1fc2839c16f20e541f629d907b86ae061283cc7c70ffe1d9205ac53b016940a681487bea0e714f483950778f82211440b507582e205d406a507386ca0612838c69b06961bb2837c795107621322fbc5690d8117d62fa85690bed41b62ba857b0c8141ae2b4856b0c8141a62e686c0905b1ca44165049869a4122833c19b142d415e1a49056a0cb069c5cc50638342285a830c33304c1417e0db81b9067d417637083630c4e1c0282dc5e30cb140f636f903ca0b301ac047800d01a91cbe397879d0595415e36f85290d361bb23a5c84b0e95410e8218384a0ab1ed43c9c84b0f25414e1cd839d0a25414634486aea09f125c255504da05e196a825c60b04414126294860b0ddd411e105835b067d411636f82ff0d360e14375904390921ed2820c35d0226409281fc277059540f629486eca07705c409e8194a073167c2f6480d8b560eea324c75d0c8f210c3b440db8c8e15cc32440d981b2005406d47bb8e5a1eea3c7c72d0f1d1c6638c880d0acd1e2e417878aa06f0924414878790aa1e1a81ac0f7004d40ce0b88196a063195c377902f905621264258848a05b01ac06a475590aa1d523adc80b0eb540ae275845ca053210c40640b582de02d43a8c36103091cae3958750a04f15ec2b583650a7a40940c1870102261ac20c1c16f022a060a812c16f0305) (ReplayFast.packedGroup 6 0x94c12a8eb123723ce28b8cdf1010600548b791710c09467e04186d10d8a1a2479d51998baa461e04186d1230d464e2d29192a2d745ac044518180f60f228bfc6d11e7544d602d9135036a3c7a8a8c4f50fe31fc441d87f6a26b016c02c8f1f1e1a0b5484150a58d963cf2828cf3d0fbb0aec36147398baa4662049c45d01261f744258738a0531b3c79e45c1810617a436885870b123cec2e08f3e9e6b175435f4bc7805a0222407c07b238113561cc807b09aa0f323d3c06522690f2e1cc807107951cf633385f08c8b168432240839e6a020c1e8919e8c8b12d48bf42cf90aa1e9c18f408381060b3c0388df100ee46b2167c0831e6a19140b382ce8d0b171c2f9856d0d810b3e79a82cf010516462b985ee859f19140af8f3323563c7c6f8864500aa002c03f8f0d072a46040b28ef101ea03ac73582cf1e7a13048a782c522a10b3e0b28ef101ea170c0d883950b8e0b3c2c884bd09b6137426f91530be6068c8d78bc68b23171c85286c51e7615b42f985ef07fe19cc7988f37094e165c342902907510b3e2e38ef10b8606c41ca8d0119fe0aec1848307059e448c888827304d605dc29d86730482409479b81d906ca1dac3b888450f62203c39e87d3020a0f1425084bd20a21afc79d85910d0947160c480d8a35f16842cf91af1e6146ae8d58df08e870b5c36146458e863ccc6f88f2900aa471403c80731e3e3ac48c085c303e20e5489e80890482090c39b87351e721ec43ff86670b8a1f4c3b783c50b7e460c25e8f3d057619142bd86c4a38b460479480551e1a43ac8d58f1ea3870a3c2538106a37f031400451b98b76116487b51b3a35a37c28afc4c10582457a875c1f1011243ac8d351ab80ea46b28d3c2bd2305462e0da908281073cd404187431be145d61cb83baa27314dc0c047438816467a2e0d1931e6d1596421874281073cd404185650b92161c8d291a10b8143fe15e81d69ebf0e5c025917485530aa425b86b08acb020c2b291b31e3e03940758eb11cd607c47948f3300ba46ac89c4691849e0cfa2e0cf370b263cc22b2cf332302017404185650112170439b8f1f0f623d7c85a45c180ba0224398884322523ac48dc80950b8116fe0d890fe8877037c735408381061702169c5f90c25020e2df8082859f0b3c1699176810710ec8d98f1f03e23ca404180e51d621a4479991399e7a44e48bdc15f1e1944e62e1839503620b14260914f0fa21f3c3ff88270ede1d1c0ec81330482062488946918d223cca823c26701ad1a460f88f2902be469c79b85c703e23ca46808cff1e1a462c823838b070e44541278690a08f170c0f88f291a0233fc18681651de203d48bd8257208e44e41394691867e1a4436050478b8e099482385f50d22137c362517ba22606248bd9152a31702546808cff05760b3c169917723160e2c19f824f01ad462e2e385c3072a06c4135824103b21dac3b888450f62203c3e9868523160f128c7d1b103c910ee21d805b00ae46fc78f45c181d639aa2dfc3f3233d10ee2df8f33231e10ec79e91b31e3e17048e08f0c8b8317040d882c52276075a8e0c5c9073247028c7c5c9073200c48c751c187e644fa8dfceb1237b094c85a51bb8aee15e401345bf80ba10ec79e91b31e3e46d4786916b08763cf402e91b31e3e16fc07280eb1d6239ac04a8089237306c439a87ff0ede07548dbc24101ad46d61ca82c5229e460c895d12b0fa146ce85a91b184a646b60728eb08877171c21d91958b3a46928c4c01d001e02da8bac43d077110ee8ba91ac885f10ec2178512a2eb462478f805b1e6e4604044873522ea1ffc15d9194a35f129c79d5189a31246b679990b78732171c1f990b6a31306d42e3805d03ca46248c08088a313017439b87b11ebf1f4c7af91891e7216ec87b51ab8b0e171c8d385f31e6e164c1ff8f30a3531a3419f43eb87d617c28d3c59d0b8e469633985eea34706d40f351a18b920fac2d085f2a33f17d489cc67d1e7d1a162b686850bde159c3339138a33b19cc2e4859d0bdd466e0d8805b21ff170487f519985ae079a8cbc39300620ea28cac76f230545fe1cb917ea2cb459431451938d121bcc35551918cce17d28c7cf3107d60f2a8c6c1b10b820b140eb518b897a1afa8c4cf5f04a63ce422c8eb0a30f3cec8c2c6890d7d45fe027917ea30706c42e181d6a173172c85c5181805200c40168ef11e6212d41cb85a122ff0ffc1dd51758b8e170c0d883950e661cdc39a9175108a1ec43ff8667101e1f4c3b78f3922fe17e43428566a2ff0e540d885c303ae0f1415d84bd0d8945d62e181b1072a1ccc39b8735108a1ec43ff880f0fa61dbc1e281d5097a09048ba517d8fa244ac0ea51758d8a15ec34286450ace44e62fc8f389ebf095485a46058c0a3d7c89c80e507ba3ac403b8f329ebf18147af91399be2457479d86d122e93d7e79b805501ca3ac403a807700e63c7c7af8f3303ea44e442188150bd2193432790f11e7144e61ca81b11e1a1da43e5913922b20f1415d8f3d22f712f43615129836244a28bcc00b003616ac25983ba8c0b3cdc02a8f310c0a37c401883e301ca3ac403a807700e63c7c7af8f331e1a07d48a683a6a2ef08d4113833ea26742143e646059e620154038806d00de01ac7af8f0d1e3e3ac4302800300763bc40c5913302c23ca2899c1b1057a07cc095913303ad)) (q (ReplayFast.packedGroup 6 0x1ec8514f29872e42ea3a0c07b0e811d460b7875081fb05cc07e4213836e084a0f2c1b503c9078e0da81e2882b0e6c20a417f82de05fa0c0c16f0301061e0b78186839706cc0e541c9836607220e2c1b30389071e0d981c683c306d40f043b7872e0eda1dec39707791bf637086fc8df71b8437d46f98dc21be21e6c39907990a0e0dc8282893f0e7424f41c38366070a0c9c171032506660b88198832305c40c847018dc21c0278fc35120790ee61cb83b8876b0e5c1da44d58ba61352786c07921713bc603a91bc9d6301f48464e6b872e42a26f8c53920b91f0621a83b88793009c2bb81e483cf0034041c25301ad000e1e48f3303ce01a478f80830006056c3e08f28921704d401343c98006020c036839907ea133c1e4484580de06d412981e48107242c001808300de3c3403388451e65242e001808300de079c422c5d70c0b0fd484d40838c0a020a3d7c4f5063e1ebc3fd40839e1a3c7c794808300ca079c00182eb2051209e2e7909a85d70fd41cc84cd05d51f063e080829037169c7af47af90161eba3f8c06f046d079e0f3816300051dc63d887708f831b3c79e85d509a247021e1c1f307851d1e20984448e7305e4081471b8b9a1afa302c1670005170687385e883cf000c0b38f2901063ccc00181e707aa3cc48ae917e83cf000c0f3815d1e1910ee27a87f109850e9e00680d683cf3ca47788f33000603d421d8f3d074e3c7c03781e6874f020c0f983a683cf3ccc2ea81e688770e548af41e7836a079c0f282bb04a646bc75887cf0316209c3a3812a875345b42f443a7810616dc1ca8003236a0f0c3688f3d0ed61dc479d88450f6245743e0881b1e62163401d83a707523cdc25091931e7d0eee160916085ab142426b4003810637c400181fd1e520b5402e91351e650b566f88083000607d478f82d5036a01f42eb918e85ab020c6f8800303ea3c7c0da81fd1e520b540418f330b6e0e546f883dd077612f41e287cd108a1f0421d8df10106000c79985b7072a0f741dd84bd078a1f3c413874703ea3c7c8d684bd036a094c0f082bb238a04ca21dc0831be2000c0fa843b1e3d0b5678682d500f2078412991b287770eec0418df1000607d478f8079036a07f479482d5236207821ddc3bb1e190f1e0da81e703ca0b3412843bb9be2020c00181fd1e5217040418df1000607d478f91ab1be203d401680831e660f742db8395000607d478f81b503fa3ca411b8f3d229e13043e687cf22a62114413871b0e8e04c415d81e703c217441298f391d62116448591be846f06d439c40039be2020c00183d107c60f747988f33072e08dc02a805b00b23c7c78685d7227d08de6f8808300060f8c798839707ba3ccc1e88237096a013c1dd85690b563cec1e384cd214908de6f8808300060f8c79883dd1e660f4411b84cf072e460211bcdf11de2020c00183dd1e660f4478680f50c0a12f42668f3d046e04c43a388270eda450484b8f1e8c0b020c6f8800307ba3ccc1f18f3107a239ac03b91791d623cec2c586049cd7020c6f8800307ba3ccc1e883e31e620e5c1e446b58ba61ad2302c60501be169c7af8e6a9a03200c3f3c84b0fcd33fe863851301f6127a3b4c25322290b6603e908e854745cc35f423785760b148c58f1e8007020c6f88237097a000c2668f3d099e3c343678f291a0233fc3658f3f1e760a8c78f9159058a1da43b68843104e1cc43a3915a854706d403e85d721060794166825105461bdc26d8632846f000c6f882d9226a08da3eec1b10486075211bc2371e1a057c16c47cb894e1cd61c983a8846f1cd479e8df105b208dc04186cb1e7602243e5802d0aea15a41548ef08e6b08dc00185d30f9508de04187350ffe1dbc11b8f1f22b241448a042378e6e1ec440d8733108a1f0416c8003073237c40418d0119fe06d403e85d7079a420c0f283e905ae0b3412a82511e623cf479c83930b1a00c41d485b50bd21284326864f0d963cdc79f8f3b0b4a08dc8b442d985b23ca23e5c003073237c40418089006200b48aa8f311de20fa425a90bd079a10f48b7860483af06c40eb42d985b2000a1e1c1b10b7243fa16cc0830d9e3cf42e99186800737c4799805d0006020c2db839505b212f41e183c48877002c03a8eb122e210ea16ccf33000645ec16c8f3d1e66000c6f8805d072a453c1e1c7cb10861cc43ee42d99e66000c1e182d90d8543ae0d891b9048645f23a1c24122290f0e79980030e863c7c78683c3000637c402e87dd811200b42e0c1651de10f0e04187350ffe1dbc3ee91408007020c79491991e3e000c78683c309a240a21e1d1991e3e3ca46f8805d0b821cd41e187ff1e7a1dbc2df45c19e52466478f80031e1a37c402e80830b6e45ac2e080730f7e3ac442191288b8337c402e839522d60224005917122a90f0e0d880830b6e0e5439b87350f621ffc3e9881b0ede0f0c0eb81d50576020c368919f1e76173479c863b0b8217a42599156800737c402e80830b6e0e5487582bd234e00a400191550ed61dc43b688450f62209c3e087d30e8e45c41e1812b031203248b151999e52020c81480830b6e0e546f8805d233212f41e287cf104e1d1c3e588430e621f3442287c1036a13442ea8f0d22b6022415d802922aa45c40f351999e52020c81491991e5145ae02e916aa3830b848cf510b80f206d4170910aa35f) (ReplayFast.packedGroup 6 0x3c1c3918fc500760e4c1e881671f320ebc77180610362010c047815d00e23c647f180f5057a062c1ea8b4920121d142d1871d038e02441188e948e470f448188ff9075e3b8c3918f471cd610d40708e948e47058c78383d120623fe40b38f9922ba406402280390b3207ac75990090b421c8c3e08e94a0630f44818900921064072818c3df1f8a457480c81670da23e6279bc75f05ea070275ac68120390ebe75a83af00d636c46d690311e8e010c79b900903e63db442282530ad207840e381c904f208bc112833f06fa036279bc40b1e6d40c60fc81eb20123bc47b64f3780d60ebc04780431e8e3cdc8048ef11eda07ac75a4f3783f23ad60b38f98875f01ac1d78fc5008a100404743af875e00a40218041007e3d1c7838e950b361c8e0b3815d1f323c64145817901ea1c8c0e04eaf8e7e1d8a1d7c06b011e0f441d743c3808a100c04743af80d60ebc804840b011d0ebe1c983af0b1a3a5401b816302ce05747838f991e3203d47578f6d036201941e1876b210a1c74051c0a321a93abe1d788111d5e3ad2759d15d1d5b1b4480c43af807e01ac04783af08023f121d7c3af1e8e01ac01f808f07a23cdc8258ff91d663ab48188f6d0b6221121d7c06b007e023c1e88f3720963fe404a82310176071c2b483af108a3f147568f6c9e6f025401f8f371e8e08c435780bb016e4306089835d216714ec8124f3780d607bc79b504b80d600fc203808ea06300f42c785e9102e42143af90d5219a105c10a91469e6f1da47b64eb5880e3fe2759c06b1d653ab62dc8ead1d5e02540478eb51d6642a275ac8151d420fd47f14eb38ca6405c12c91149d5f03bc74a4ead8086010401f8f471e0e3a548468e9f0f92194c3929017203a3cdc12c91611f313aa61e883e907da3f147fc8653215111262dc81f503a9110e22184fb08913a862e180690c8e46dc0ea425f84be40c20a3c027028e034a74fd0c121192d2607a812a87773aa403791350776423c75743bba26a3aa45a4800300de0f44205840102ce05740b18eb31d5a3aac7508e9f0b6e019c07a803b207a0eec75a904b1d72194c87b85d50f9a1f3c86991a3215644c440a82bb22ae04ac180819b020518062ea90b2845b08b4300916ca2f71e043d4517384f20aba8b8c5d503c908461088584a2df03f401344b989720ef28b6c0970425450683590d88cbb17142ce865d0bdd3aa689a8ea916920f44001840b07ea3acc8a08eaea2d714ec873514182ba058c0b38ea11d3e450475551698836432a8b3c66721b1458e120826ca2c30e3c3358270a2bf0e3c139515b8a5e1be28acc52d087d0e8e20b83a2a2af17a4854858b1d5a457475b508d806e42328aac5970e69454e25a9174a29f16841dc50c98a06158a5adc5c70be52d2689a90fb02ba2d6c864803f227a3a8475480031d5e058c74f81671d5645047598b492322412a5a4ceab057a3a7c07a8eaf00ce3ce43e791310262130475c85c7228a0ad475b828f169145062e1806703e60f0c36890a50ed6191c75b9085102a4574756803b2152119486550a3857a07cc85150e786ae4092862c3790321429615e90a299ff09ec07e4b5b80062d6c87d80e921892d6e864803f000644d467f90a51d5e16848ba84e302c6059c8ae8e9f1d563adc15a828f21ce412c5ad50e78b421cf267fc07119fe439a89fcb21024e2c1289ec06f011d44e62e3918496b711fc5ad513581d2000a899c03f011d44be89983c4a2571424220512980de40f2892c54f032543fe25c880ca1f701c484e50eb80e233fa873ceb302ce457475586d11d6d33f6209809e99f733ec67e851293df0bec18089eea193414400150c59d5e0f4c75650c1a0ee42a285ed0a90b1a00ec40b90bba10a1cd285cc5b721ed42a62c685e8a14b3acc1ec8eaea1473ce484fd12b1e75423620e90caa093412479c50838cfa17d2838c54f206541762988180a0a303a40778e4ea09711442278eb4a0931f4c3b881d4a07b0954818c5d103c90026081873f0011409e2eb83cc99ff17241e64855a0a633fa425c05b2279210e36f903085471734151483b8b7643aa419c34f225d17f62fe90c8905f1b948134813869e412a3e0c3970f81204603a808e8e7b171439e480b872a453a404c069234d1ffe0d7909e8ffb1b7c86040c18dc20302378c6df0de107060d781c082f705ac0bd43a387260e8a1d2c39307490eae1c983aa831b05b40c641d9836207621e2c395078907560d881d483a706c40e947fb8dbe41223dec6df20e11bb636f86ec8ddf1b7c37747a58f7a1e923bcc7bd0ef11d4e3de87528f5b202c3d647eb901620223f0c80b0fd51f6640587e08f63202c3ec47378f621cda390c7ff0e411f463ff87d08faf20bc3eb4777905e1dda3cac83b0f291dd641d87748f57212c3d5471f90961c7a3eac84b0fa91fce42a87f28f3b21543ce47e590661f9238bc8430e2d159e40985668ff320442b344f58ffa13d23fbc7f709e91fd63fc84f48fe71fcc27a47ad8ff613d23d5c7f509e90c7e3d5831e8f531eb418f471f8f520c7a004c71f00111c5e38b80088e431c8400450298de616948b34f5f8b8601a422890f69e7f05bc89c4f3d80c646e279dc06923050ae61cc82b883d306d40f44595836644920dfc595037d131e1ce84c69e7301a487d46ff8dc21bfa79bc1f921893cce1cb90bc9e63))) (q (q (ReplayFast.packedGroup 6 0x2a0c01580890e661cc486983c5097e049438e8411040e03ac049402b8012390c018802b1f8a3a542d787c0a14b020c0048e4322920224018802b1f8a46ac74a4809825a405c12f8f6d1e320024721805b01063e6417490a710120af4852876f2292139c0448a71006211bc7e283f91ff145362d1812d08af115c86c425f80ea097a8a5d0090b46459a87fc57b0d6140767fc901d0cd2036a851c2cf0ef60882847c049038d405e00491571c85084e2d782129dc71a3414142578b0e16bc2d682571f893abe02685ad055a0722754c04b076d15961f49152899316bc02883bc88af198c80e445580620222224c57b0ad61ac21f9c25304d908ee15381c8842701448ba412d825a0fca0bec4c9098a144a096d17d2012020c0048e43025a0f441f283dd07c63fe47f18fc5009610d422b8e6b076e161c2b485ab1e8e128425a8741203200bc7838f19052203d475781c0825b0024721812d00ae3b8c02d8f6d00aa1da2096d17d201204b47a3858f047605f47f190170b66020c0048e4301121ccc8a490850ebe20643ff81c10bd2085432686531ff240748af8f990516463c7839019008e43fc75485611f8a125420b90d4825b08ec04180091c8604b47718057011204b41098ee2825b01240d9823b02fa3f8c1cc917d2012020c0048e43012a01dc01380f32206062422a80890e62191c2b28449097a05240968f1888ab0024721805900b63c647b68149211d112603b80091c86035c1e782410bae1152109c0091c86015c024917d2012405c398864704263db41218448847705f47f180091c8600bc0188f471f8a16bc11d845787ce1f020bec0091c86017480b917d201216cc041817d0052012c02480471f8a3d1c783858d08ae45342f4445781060024721805d229645f4804901d0c9a1634041876521461ffc7cc821522bd11562248f6c82fb0024721817d22ad084e8be90091b6236b411881c7042616b47568f9882fb002472183c71ff246b480b80091c8601748be90090b6646bc87b845708aa0f141e38ff90142020c6d58daf02fa022439990850ebe46c47e28435220e444410a83610ffe40947a385370b5e0ef20bed01722fa40242d980091c8601748d783c521ee115c22a83c71ff202840418dab1b5e05f487f8fc523621f2439b8088a1ff0fe487f51b18b1a467a0bed0170012390c02e917d201216cc8d790f708ae11541e283c722fa402480c858b1ff202846d58daf02fa205c842919f1f8a10d41fc8437896a3cca0bed17d201240642c590170b66020c2f4864d0da240747cc817d0ac20e3c2488715086e1c028d7c3c71ff20024721805d01061f4c39b80890012390c8d6c02f00623d1c7e291ab8b5e0fe43e043a98b66194c22783a887f716841fd87c0a34f013c87f47c180961f028cfc73521aa147c24b9199884a1f5c3fa5193854a07228c7c28d231d46462cd90d4a31f16640e0518781d63a521f9c3f31d29460e33f85f4a30317242f8517f84f20b9a8bec7cb04753abe75781069d4302247508730a2c316841ff85f2a093090482450a7839a3e6478c82e9057a29a21e3c00901e2390a11dc0091c8608d60788ff8810700247218db11b5a08ec00580832012429c74a80491e8e07b40fb8f6d1f32172c77883c71dc60e2c11a916101ce3fe28b0c67f04e5429e04190090012390c3e580ed1ff11f2e33f84050be90fce00480eb1c85020e005800d0012390c0fa81fb1eda3d1c0248e950012390c06f80831dc5095e3e59018847708ec12b8e9485a317241f985f2859b175c0f242578012390c6d88dad01da3fe406f8ee304ae40240fa81fd03f63db47cc8f4700ea094c0f081e5059a0b442b481c9038e0a84112833e84af00247218db11b5a3bc47b681ed03e23d1c7cc85a30392071c117822505360cfc12b8387214d08ee0048e4304763d1c0f68f6d03f640240048e431de2455e0728ee28477002472191611f3208ec7b681f522ad45860048e4303fa455e80482310e4908ee6d88dad042708ec11881c70d5e15a42b5829b078e094400a81e304260b4419f423b854208ea1d4c3a921ed44d686a90770bd1428e01d828b0381412e03282bd03ad1fde25587e90fed40c62d681c89d6715a484d4b77827203f2392c5a3038d1c8e3af88170bd10ebe3e48725038108ee11d81c2825716bc0e44009875e3b8c09583d10e463db40378b77011e00fc74a809100863d1c0d783fd1f8a0e4c01481631e0e059c0ae8f991e320a2c0bc805f01ea00225bbc12b07a21c8c7b6806f075e3b8c7fc808f007e038c74a412b82563a541d780e11dc50ff602283fd011d04ae3918f6d00de00fc04784070e463db4037803f011e10040954b018b5e071a095cb770256057478c412b875e3b8c3918f6d2252405c5808fe31e7a1f3c89881631e0e03d40954b779f8a3fe43918f6d00de0ebc7719129202e2c047f18f3d0fa220642dd82bb2346172c804865302ce42a417d8f988257018c0c5812a96031c8c7b685d700de18123a2c231038d1c8e39183af1dc61d141fa840708163f8c7fc900908a2059c0ae8f9921463c62501c04303851d1639181cd075e3b8c0b38f9902ba3c64174818b057a280c0c8837f16ee032c58047238e8a3d1c3918fc50b36059c7cc81eb02c63c1c01d828b03821d742b283af1dc601840ae8f1903160af45a4474582c6) (ReplayFast.packedGroup 6 0x1fca3d6c7ad0ddd473e013857f08293ad617f8eb4a39b14c482051c9822646c61b29024843b1a6c1a7860b0dd6213442787950f020872855c60f20891e463ce8790a0cf14bc8d84f0f8ce6191421f4b17a156086a419c20510651e5e50b87971e1d1f5e1bb826c8f2f1f5c56b906713220d5c0c18531074e40940898b4d1792028407f91cd16f609dc1a382f50d3a0a5c3cb87950f0221343fa8bd50e0e471c8e4860306ee453458b51cd868e472c5ea869f0fea21343ca91b71519472e1ac87070469472638381650721471e1ac9086a38b0d4c1858390a38301d40f051bf89aa409c1725035a06a21328dec72d0db546e63ca8294a36f0d1c0de830105311d4e089817e89eb16a40e3445d819a092427a845c8e530d34394869f0ea6214c8a551b58e0e1bf484391b38b4a43fe87f862ca3631c1c84351af8a4a1bba7a3c8391e3d1ea603c81e08f430d1c13b82f3037a0a4c85582228f1b16a40e2478b839e0dc40b6831f0f521e843c58f468eb71d6c3c651ad839e09128cfd06f0529461e21284f10aad08760de821d22fb0c6414a516786ae0e428abc5170aad45560e291538b5a16a4380514d840a08828a5c60f0a4a1bc2875c365210d42ee29287fc8857186c21589b4a15b0d940c150438686410c3da8385062e0c54110829721571e543bf50438efa1e4c82150a7870a0c5414b50a5881e1092821c22106320a5a396c72d108140d63f484aaa03b076c88d47d78fae285a80cc6d70aae1fac41f4de786c6379a80bc0ff053140262d391748f5b1eb44284ff9a0861bb278cc69f1e311f5e0d087d68db3178c36c4fe38a621d448128047015a04240134f1986963c62165c3710a92049c35d818d05961d663d087589bcf14bc6f34fc5a08636ba3f0c4ab0fc220fa7ccc49b01f91f5e3eb8b989edb1eec4204de78e06379a7a3c2c7031609123ebc3551e1e1f5c38390671e0e26423ebcf0f0fae0d548338991030614c481280ff02260d5411a8b7b169a09dc5e48bd50d3e0d2c29082f51e330a5c3ca884d0dd91f5e1aa870917a6419c5ea8991030602d41d3853117922ef405090250d32148423d860901fe1ba4426884f0fd21f5c21284f30955196e2f1865a9e1f068c5e84f07a0e614f411c90869d6b1a7436b42c9839e0b22756c40f08b93a5608d82b2889715b42254e4386021a742f18f929bd311ec4214de78c3e421a6d8c8510fd6155a6d7c5210f7936b62a7903a9b57174c89b49b5a18e1ac2397c1210e5d202642487bc8feb148434c86ec8fc7183c4da478f8a62439a398c277059d1ca61a3851f01561996080817a89eb1e3c3f144bf8e4e2132252c7b110a1128e2d681c488af213439386da889b213c3eb8424889715ec3144411896e18ca1fbc04d03850fae3078e96878f168c0e243a78a6241ea155cae717ba02ac4d1425f8a62061212bc07b213908d61ba8309072108ae115823500d2019c6f34235845637f40328de88457016402d805d1e1d081e2d18043038d063e1fb90ea825b16841f5412580e640d2041c5c303a900ae07c8282801304b480b8259202e00ac03b80091c86035c04a9186805700247218235031e0024721802b1e8e00bc04182070eba433410a812d202e3ad409242079fc604b480b825f1eda170c0048e4300b6020c32381d504820f1c80e418f80563d1c2c79009025a161c22b412584b209b2016c077104d00ae09680091c8600ac01683d1104e3f8c1ee83db20123fe42e285a3020f19942f8410389be0f3a016c02b005a3f8c09685cf079e137c413402d825a00b48a540a3894e4552016c0a3005a0594783402d814604b480b825f1eda170c0048e4300b6020c01680890e661cc48a48647103207541208103054e40642c5812482070024721802d210a095c0159017074e0722051c12d202e097c7b685c300560024721805b010636c46d68f991012028c783802d0112212c399873104824214855864721a6095c79d83c5057612f43689019040e16347e280510392071c142829d0556040c00e8107031e054a081c0091c8600b480b8db11b5a0374857818f01e60cfc081822b02f23a52103c083025a405c12f8f6d0b863e640048e4300b6028c783802d0112452440c884b048204962f4864d01b5041e006809b215a0722051ceaf1d5900ae80b807300ee3f8c0048e43229a40241ee8809025a097c7b685c31e32016c041802b1ff204941528f07005a0224398864703aa03d479d836f0012390c1ee808300b60a94783802d01121cc48698f39089a1ccc85582a720320a1408384a30145049601580091c86405c03b8fe3229a40241ee800b025a097c7b6805b010607242c385af0b5a3f1420690190062297404487330d3a42ea051c0091c860f742e1839500b606c40419017018604b431a8dab1b5e0a1415282a71e0e406401680890e661cc4855871d0c8e434c08381d51e721294103844b04921e3c27a40938e521fd2015c12d202e097c7b680771fc60024721805b010601cc78c914d20120f74852876f1e7600ac049803107f23f12049c4610012390c1ee85c3072a016c0d880831b5636bc04487330e6242148698f39078a12fc09283f90e3a3f14208858d0146467a015c12d202e097c7b680771fc6170c0048e4300b6020c0398f19229a40241ee90a50ede075479d8461072a06c406186351b56)) (q (ReplayFast.packedGroup 6 0x328c202867907de31541f98c4103e607bc6228c3b1acf16a411981c5061609ca1f9cca307de19e41f98c3b1ace002c03a8d3b1aa5359e1fc8c49007a0fb462683d11afe40f46178c5d1e7a1f348429191082e139c24843f38cf20fbc1e1823300920fcc6a9cc2b01c230ba6a7cc4103de30ea651c1710f2e021c6514ce39ace0f5c6a74ca382e21e5c1f787cb0bce3152645c1fd03e2347a4f7c1f903fa30ea477cc5503ee340a1f7c327065e0cd40b8816719ce23bc651879707de01bc2f88163055e322c2ea8d7f02ba0b9c4f785e71962062c6714c8b87de01bc65181710f2e17c442291330bce322a683cd071af517c633985cb0be10fbe65188ef19ce059c6a983ef1ad5328e4778ce702ce328c6a9840b1ad5328e4778ce7194535fe0ba817104a6034a645ccb101c2322a651c40b080e321c26f83bb03f232c40748d7a91df059c0ba817111de40b465148ef82ce05bc0ba80e118fa00fc11c80b6910b1974130486b8b5208f40e3486390c606740d2886a90c7218c0cf88ee90fb21f442c81ab110935ae68181eb1a3d354e6a981f903e633ba6a9ccf503de344a69dc4392209348e2e591949a37090c22c913f13c5341e9058d6699cf010c1e14cb58ce616743164c8f8ce616748c04c5982e605d4907482782e605d42be857f004d0fbe33985f4878708cc27a412d878604b46bf8c8f18b235ac02e83ef1aa6209c683803d07860f440968d7f080a364c0fd8089104e341c1e1812d1afe10146c981fb18b235ac2db83ef1aa6166c01e83d1064e13fc3999149210a1d7c40c873521aa07042f484a1082e0a1434e864d1b4e12443198561210d31661e1812d07da35fa413c8270086316400580492429209e0968d7f0786209c647c40718b108ee2d6823a904f03ac6c78c8e87df04b46bf83f9078704b46bf83c323ee0fbc65a807700d635ac62c83dd19cd0fbe4138d53025a35fc1f780e1191d209e0b88797025a35fc4138c5907c6339e3e58d92904f0e7c1e1812d1afe144427f806b00de01c40368cb51ad60f546c9882723e6111c33f848e904f339c0c58d23065e0cd40b88d0702ce34ec17181eb057a26f21e1c3c3191e41d40708cb48c9316ac90043c38786364c0968d7f02e20fbc6a98649007e31641f187968c930f0c6c9812d1afe346c6b588271b4616cc1cc83ef1aa616340b9816f02ea46ec05b88a9004e0ae410a8d23036632d46838061048600f40f786489a370f0c6c981711a361e5a1f7c04b07dd346e0968d7f07ba0f5462c8d53007e0fbe21a9104878704b46bf817107de0f0c6b58c591a3604b46bf83c318b24856647907501be32d2824c3d721ed346e1fd8d5307ae1e5a1e1c51109fe44cc33f83c3088e123a096c12d01d232d2454c17302ea06d403e8026825b48546838d1b191e118428884ff02ea05c490b8215115201dc09680d31aa610fc120825904a600f42cd91051b46348c01f85bd18b207b402d86498c924332454d2151a0e41d40358c5900ea348c0f681711152096406c48a99ad6170c034907500d631641ed81711b46113c82480d8825b346c647804b072e118490b92151a0e05cc0ba817100ee034c01391bb04b2094c1328da31a4604b46c981ef0ca622a290bc51102de13fc0ba80bd016e012c21f52159a36323c8f9c0491b1f05bc0ba8231016d346e68d80ed18b1321e1298c869a37038c6c78cb4999b139c26e9136997f16240fa85e8990f05d40b88c86927305d40b88cbf1272094c643c07501b924e633c86770ce632fc90a84ff0a0e158c0b781711272321c0778d8f1855321e0b7817502e2321c6bd8d1b18a201ac0b080d3199a09940bc91f312a607bc001521581e203ac6434d8f80d641d265fc6790cee363c33b80e9197d0b3603e82cc995b32b490a80df01c6314290acc2b01ce321a656cc2f18da03b465651fb989a0f6490391fb18a1294615e8a50a427481c62a45f18b3a17c2908c5c30f4d281650280c7160d483e2b78571004d1c8e2c78722a41b0f641ef8d46a3e7010c8f9520b87a6353a904c5cb0bdd48061fc92008c9319240ea51c9809a4722903cc4d07aa3122902d20507c60f946a5520598a20f7c624520387f210cc900c4b3076947fe02e83c48773169c1dc51fd85ae1b028fdc5a707f20ee621983b8a37705cc0ba91ba9633090c58c50ff882e128414290fea3f305cc197833502e2054c0af82e4a3ef05c43cb4cf999f201440228c3a99f331240218cf8a3eb133417351f382e605d40e381b30ade009a640d1f3083e106c64051f3990e10846a540c18a6a0d7c0604939835a24e28f8c2a7038947be8398047236105360a4814d004d472615691c8a3db0e5c1cd843e8d4f146485246a38d461a9c2c251eb86fa15440a78194a3d315d42b486b0a3cf0df409e8190a3cb154409f8192a3c7154409f819482970df40a58190844716ac8d391750166061a10fc2230622087a49cc1a9034624e28f0c3790e25477e7d88e2d07ae3f3a8eec3e107be38fa8edcfbb1c420f947e147ad8dbe1eb28ecc69b2035475e1b286fc889b1494226914aa1d714f487551b18a7a46c28a6c11305693d061a1914c9e4737d47a081f51e4541be8378298a3ab21343ca91b6a3a701dc26b51c98b5a072a831c53d23913cfe08a8f3e8ea70d743a947fd8a3236c43fe47978f2e418c5cc51d1892e) (ReplayFast.packedGroup 6 0x6bc01e87170e72017c1e684cd0772319202fc05f1a5a31542d98591025a05bc0ba800b00fa05946208c33048603d40ea876b0ebe1c7469d8091185610e405f4739855634b4019921318aa48143a08c3707a20ae46178cef18ba164419c832f066a311439c807d18820984171824314a11ce66228033055634b49098c5507a20f3426686cf18c91c5e6968c5518c21c5c3688c448e2f00cc11d859102ca318461d8c49064e13fc19a850d186612ec15b8587894e0a44530423b85560f446968c550066481490982b9185e31243a08c3700be16341c98591025a05bc27f850d046608ec630858702ca0f0c4358c33097600a461584a701ea0244525895111461c5c05587bf0755161e11d812d046616a4193833513de0acc0e2423b825a08cc2d482ab1a5a00cc9098c55240a1d0461b83d119de31742d98591065e0cd48e48c3304760f3425e84cd23e2311417387a7231631021dccd2d18aa161c096423b855634b4019921318aa48143a08c3707a20ae46178cef18ba0ce41978335001601f411d8c4104c231141718243057a1784585403385560f446968c5502e605d4019858f0b1630ec6309179215d00ce15583d11a5a31540198c61077231441ec8c4d22f2426a2c3c6cf18d2327c62243b9825a00cc63085a7240500ce15583d1025a206c615839f1a5a315419383350d2600cc67c804f00a230cc1d7c2b7052217840b7817912f100ce15583d1025a206c61583971a5a31546778c5d0b6616448fd90090772314432984b5186600cc49c8c33115231043498173064e0cd40ba8c3b056e0a4446b81c1004e1d7402a80770c8e1d8a155cd2d18aa33bc62e85b30b2204b40b9816f02ea0ebc62886530e460aac630858b0bd2205c3af873918920e5c2d3873f18761d946b38027104e21b445d85870c591d9632985b30bd22054323800b00aa0ea462688a900ee31043b1c7dd185d1cfe49c812c8e7334b462a85910ca616cc2c585e9102e42140968d6b1d3e30ec6158d4f1a1d0aae6968c5518ba16cc62886530e4616441558c491d3e42a46158817210a1d7c39f873918751cfe0b781752392012461980bf0076105c86547399a5a31542c6812d0b4a164401e90cb0e6a43fc0e042ab825a16946968c5518ba16cc62886530e46164425982ab15111c8e6968c550b2204b41198d3b0e4630ea155cc5118ba05bc1f48c4d089e2b9c4d1858702de0ef4155804b1855161e21e80a518550ebe09683af0b0e08e41198d3b185630ec3b187650e7e1f1c634873918c232b4379857b1a061aac2598c488e7334b462a80350da231140af8165186e30cc14880f50e71353e014804d1a9d359e014804f03820a446194d4b8866352a2c3c587188a457c63445879a5a315409681710da23184634902909ca1e5a1d7cd2d18aa164409685870b4e16a42d28c491876318401e83af18661b446b34d6b807a0ebc619875f231e359e0b28c44995b164409685a50de618ac31482150466105c2198c3b195a31226b1c4cf23f1353e0518c328bfb1b2c2fe8c608b8317040ea4d4b9892105c21c83e7006e30aa69dcd2d18aa16440968215047208cc6158c3b006a1ffa696cd2d0cba04b2696cd2d0b8e46540964d2d9a9634ec6208d2d189a141c19783350a1a05d40b88c6501aa01cc61b82ed09ae0b142608b8a9a9731746968c4d1a76310419c832f185e09841218459164d34ee691812c9a6f062c4ed4d2da33a04b2656c59b1959347e1738eb09a2748346b183d51a95343e0b78175047a02da656c03d195920ee034883a875f028c14883ae91df23bc3154d03807a166c8c88735082e12848b24cf580ee41d2677d099025932d600d90fc995b435483c90cc9947002c83a43e78b1a43521dcc3e7077121ae024886a993f1bcc643c38f0e1927be02683c2927301441e148ef8de631a22c8c05302590fce6438c2e87df08e421c80bc85a30b444778d3685a331144f78c5480a70fbc28884ff07e6014c16885a9078608cc0248051088216446458c871271322e6458c55188207cc622493987e60b441e1804907de32b2168c05307de01fc1688c4513de348c62a42d187de014c03f82d11a4634da168c3ef00a601fc69188ee80ff328c61d8c4103d63112029c3f307de144427f81711272327c2ce867305a217d42f7865d07fe15d42b985cb19de08e4220862900a646ec03f80d904c6139c3898cb480ff057c03f405386720c9c19784ff0016014c83a82a904c21bf41c7827099df167432e86730bde172c2fa83ff067205bc197817502e2164413690d104c202dc00591029273144419384ff0b520f0c119804923e201440e2844119de1bf4317830b127133be33b915e993f32c46438c9f18a203a46174c9f993e03a400181fb1af532d66348d0f03da34b22c8c6730b2232d2658cd031a9e315264fccb103f6327a645cc8b1ad5328e65181f703e233ba651cd1303da33d21f9c3f31b1e328c00580751a7631b2651cd8f07e6328c2028d7f1a3e359c0fd80e51961359e0728c9e9a6f34dc0fd8cf491df07f44774c6d81ca03ac6364d1f8cf20c9c19783350b520f0c119804d1ace071468f82729b1f0fcc65184050cf2340c1e18233009a09cc6b384051a0616a40e28327065e0cd468fc2b3072213948144d039b1e347c0f68d029b1f07d40fd8cee9ad734dc0fa8d1287e7)))) (q (q (q (ReplayFast.packedGroup 6 0x722125d05716d5091e1258317048d3c6629481011e3104ae09a828280a3014409552338b3e1ab2918c06b01ad40c60249030a45f4724389522d9722489e35d8c18a43f1aa408d9227243d48ae2c781c0a4530d0c110522790d60ad2124d11904922fb2912c015001602ea911c6c31f4548860108013016d487e1af86a9243b14d4380521b807e44f2284c533088e142425d4bc189022f0290cc35d211d3a467488043055d423e089908f0ea54856133870aa41f01c40474e0783e6381a67ec60f17d91bae10780af19f9085e10b86eaa41b168c2cf82b4a417182c378512d974212945ce48138b4a18aa3d2c7a510811d661a7860b102644b437542c78eb20b1a748c2af23ee071a418c5a90c551e163c288309cf7096c88d4e799cf239ec3688e909cf31b343658e78995b1b8c6565207808e012415a52058016035a901cb91156a073c5985117a22e258c0538adea4030de46bd5117814a445a8fdc6950e3117de34485f70d5547e60e682e2a11f47dc84782aea3ef0abc2d682b289e7119c23a8bc088471f543f3842309e612a2378c34f044244b43784c4584f231128e7d1cf184547ce1a787f4a3e3028483e51d7840a46528e7d19517e1472629c861d0e0146ee102821aa35f1c141c848ef883623ba8cec379206546561a788bb225a30ca8c8c5d30d8146061b78b9089871aec24b8127098545f62ea86c0a0f341e41734e0186e628ea6fdc9b3014a2bd26f6cdfb1bda07e470051658a7a41cc11c8700a2bf027c27d8700a297050480e513f8aee15f4320510f86f20e4287fc32b072143f628180ad013d43de27e8b0aa1d30f5471150cd84f20b8a865c19500e640ca1adc35b023a02c40bf50afa22a0642852c6ab05613a9606381271d493f8e7f18e06a13335146d081f91a2141e62ea807503c9419e2e386c0a09301ac047800d01a541160359114a07b127c289502d8c763002813cf5b1c0e07dc7934fe39bf207bc71f4f0f868a1bb261dc35b18760aba31bc603044109262338bfc8413082431b82489e0f187437f4eb182be0652485c13b12153a7e035808e9b4f04d47cc445b88d60f0422d4da3810e179c1014d3781a234da252d0bb094a31326c9c2c90f4a214a6c7cd7b0ea535fe889800b222135ee819809518c935ae03c81e49acf1aac15947df8fbe184a6b1c30305f229c26a7c67708893136292860f1899352e25390bc9a8f104c6324d3b85f2281a69bc0cf004d34b615882b3009a071a689c60b15bd343e238865a974f1c745d34d0789fe144490b844499f3409467c81848423417c108833e9a0701243924cf9808e02ea677c185204a011c8884cbf996a161401080d6995b09f419f4c9f8ada15a43624c65832a40cc03980d698c3012c1de4c5d80de078262ac3ad087d0a6e14d833e989b02a423390a49867183c6194c4988e2195a622c37d067d1d1602487449883182423d904d0c1246ba61dc333047d30de11f820b04e130ce0548220985f10945dfc7b10f052c2e1ae9024960319fc78747658a721d92019c3d900652b9e2dc8cbe94a30e6c8e7459987be3a7a111c5ab044502462cc80909497344c683498f80ba4122353c4630d4d0876180821c847708ec903495186c63c1a3b4c0750ed123be01e9190810701a404148d78b5a47c2051c03b014522ee1a7914a8c0313443004565809e159235ac3990d69202e033880a91530de483848a3868a41121d7c357030508f62d4823c853f0a7c1d743a98b560ea2436c0511601209e1ac90668fbb14f48eb47a780fa409a2cac0510b291d963708433084e43a4843476386f2478a39fd17d04351ce60c291ef0175088e1da853b04451c8e1b08fe28e3b0d740c147178a9e1c242b14627827a0df417145fda0661e5a2efc3450fe916462ba84c68973124c22043f38c4e1bfa1dcd10f1b2108f6024823d03950ec603e83e9099a409a0f4c1e903290ebe07c8ee28753013c25c43398de60aae2b0870a84770f741f18d4681230a440e04029825a00a433b8c6880bf0a14319403380d20ea2014c05f1a5a31540968029001647ec01985730ad216c4048858b0bbe318439188ee8123017c6968c55025a00a400591fb189a00cc2bb859104760244628876518ba173463285fd18d108ee02a85b10ed61f3440b90f7078a17a41558c5d08b218ec61781d500ea3102014c05f189a00cc2b48d2d18aa04b40b98327066a05d48dd80290476481c1ea90af0096013c2198cf9185630cc90083af18c108ee019802900be313411d85b10b2202443b587cd21ee0f14155907518ba116461742ab8ba217346208c650d763cea048c0330ae615a46968c55025a42143af8d4b1a7618b2014cc5100be31346968c5507b208ec01991bb012200a211dc06900c60fcc620409182ea05c4227845118ba024461740298052017c62680330ae615a42d88d2d18aa1644096816f21ee1f34842875f1a7618b420b83e7189233e402783b10766163c0e08c33131e04045df409184b2037202fc03300be173c62e832f0ba631942eb8c4106720cd403b807b185e098461b82ed04860b14587405f8066174c2eb8d630066173c19785d318ca175c19a8c3705da017c83a8c2e80bf31041628c5d06720cbc0b880c30486098469b40339a5a31546778c5d05560f440198c49240a484c1c982b9185e1d0461b823b1876) (ReplayFast.packedGroup 6 0x16e42e05279832a1e5a93bc54f06f206526b3c0310b261cd23d6cd670f5940c61539030874713a424684a10745409e81381f103d637e2784c28b051a3c2244bc89711320bc444a524f846221b2681c2311a0543ce2e190f29de70a447794b67a49e2d9a6ffc1eb1bfd49d62108219157d49ce0d489429f37443c1aa826c9edf382c8994f499f363d240f58f6ea47f0d4c91f83909e1f1c1c37e4e958bc60bec36d47f384f20c1c74a44a990723c3a189c6990a4a1b7c24b854122ae200440187e7109212a437686e9062610643f95271905a201a937c3590e0a3c1a936c2f1070949ae2e49136a4d3188c3528700a06b36bc34f9034a2cb070c0e2800b0ad2468a33ac36322c9130e2a484c289e711e427943398cea0ce26f2c3711bc946fe1ab910e9b4f04346d3409180720242855c34f215546d629791b48e7f0d1c39f414780e6051a87bc07b237d0a6e0b782a521ee0a6a923c4cf248d499e15891a7055d49961a786ec879306d41e452638d7e0ba253cc10b14f1498625982b2a4bf03c40748ddea4bb38cc0728edaa48f01ec1e64e0b802a002c05b4c618bae1612156c53d23620ab4923443d887a3182704ce0907aa382a926cf7d07ae3e0a923c35f0e0148fe19583210561007600e800f0175489e29e8700988b05c46225207a40e444253cc49d14f148168e0917122fd47c673583b51e6616ac15a510b8a7a41cc04a87389a5b34b42ba86aaa07b167c2d182b0995b16848ba49958a3a146428b89948d470d7c3518700823b0d7408e804b02fd09f665686aa84f709ec19b827d20792dde29d843e83d3175488581e89263029c4984a7984f62dda522ca4514f13206640812c9ea7169c1da4c618b4e3182790c32b06420ada78ec0711be7010c0474def8152029449d42a180863a7a14dc2a1053537b66f98f1d1bde07bc0fd8dec9e3b37cc0fe81f31bd937be6f781f51e3937ce6f98f2103d607dc6f64f219ea607b47074df39e563c840f88df2a39f0f3488bc575093d433613d90cc9e8f1a647a350cd821603f2852c07300ea4332817c5750ad21aaa6f4c1b3037237a26fdc5e70db537a62c185712149359e0d681a3137d1a26159868914fb47dc6b3444d8c1e0d3c2264a4594fa0d3c5224a7994f21fd453e4de58a92049c0c64dcb8b0215bc358479186da28ea14bc791052d364e436878d0d5e110a6c6c1a113f520d60a081db05d11eb653d81a1138d1e8e35783f702fd0b760de8f2c84a30b7412847a183061ac23cfc5ad0d5918e631c923f16d118e634d924c81a718e406985848f3b02c4088817e8eef1ddc71a80ef1ba51dde07880eb1d151d2e3a580ef01e2372a3a5ce7701d6383237fc69f02023792378c03f220d149e00692048937003400580d481a732d401080d287e7178c79543ef9362069c5d742c985ea3e82125c4911d090806125820112a2092c10091b123de1f741b2816f0dc2248c492810905922ec40d08a3b248e09ba164caf5049608048318b6b20e602848d880ff21d6180c1b2823517221e8455a4201849630844d9819b034e28ec5d883790ec60d648e2823507222dac5c882ef069209dc9138ab50bc60fbc1f9826317e22cc424d80a70a4e073c164879f0f461e743a58777106a05ec10082910da90fbe4d981a71762066c51d837904960d6455a8763046a2e4491386c3238a2dac6108af51bf61bec0de8e6f1802445c23886ff07de000a125cc211846092c5d881a703420d144d98a3b0de202d48498bf1181e11ec29286091bd240b4598837f23c630042488c19081e151c6c684970f591bc6139824b9846308412586f1016a2fc423d85250c12364c55a86e9205e196a378c24b1846308457a860b075e303c2908d930de208145988377238a2ad410e8b6a9b270ebc34c8c0e8de3308c8e791f10de1092e61189b3033628ec1bc8763238a2dac92e835504c608d41c88b31156a2e4424d82ef04ee092c9138d92a4bb26cc0cd8a3b06f247145b58c2318422bd410e8ab4a48f496c1bf9247053e064419f820f121519961a48664a4b746c4084924723cd49660de8a7a8ccb148c332525783c2317403c8168a4ab05ac0b68940a22f445c05e824924a7124474541818a7604440c04289807e05a2143c16b050e0a240bd52518bc63102836d06d0505493e55881bd15e11426251878d0d5e16541fb8508a49b1a645af47d78fae0e4237dc4a30f1a1bea313c6272497094c8f3524986820a5a451c60b114506060598180a48f47bc69b50dd8ba643726a3c5031a8d1c7e10283470e3d344e3c982968aa7154c2894bef99fa2fbc579860d183d33f667e86091a2533f667e8af087e70d8c1f9524586c60cfa1d6c533088e0eb422252438b5218a231cc01f0032034a2eec6390bba196236bc6bb0dad47e624c833e848b0c6413a91f90489490600e801701ad208e3b88822875b0eb4249523f8d3a3032398c36f0e6145ee91f917b168548fe17f82f516e50a5613b82948267478c361412f8af215fc3204005826600140975237a46e2cc291ec27f05cd46e68dc831ea0db41b4130523b8c061a4c38052398b92161291bd02d184145ee17c8b3685130a2c144917b04350a1e1a38286a46b1a248f486c08e931e5418f449ba3022cc224cc49b09320a0a143c7490e9e0b3c3c08319050e086a83cd1e7027a41e431350578b46)) (q (ReplayFast.packedGroup 6 0x464a973c63b1b7116be8d584070b5e36e296ecd5119a2028c25387bf0c8e434c97285b10baa17346908d9700d243cc79c84bd25ba1b0a972c6e30d7e1b0425e82d721e634828d5d1ab0bd14b7615d81d90c76304a952ca8b150a1a7c52e519ba33619c496e92a4a5c7101c970c15d24f1466e95286710d02466a96bcc611aa14af62038df2a54b4abc95252a78dc21c2a87cc6e521f14a96338919b1b4146ae63581f51a5d466e35b8cdd0f3e4a5a8c9cdc31ac24b2466b50e3809a464a82bd2af1b6533766d086cb1b8519c620286708fe707c48cd46718cfe337424745af978a18ec5e942c587a216bc3f986711cd60b1482b867b2545415e82b83db07ae353282bcc5307a6312a162c5af07a219c473582c50fe6313c6a483e11aca337e33d8d788ce31fcc1e88cdf10da17d4118867099bf33743f9467b8ac219ea083c5c5020d33765a4850f09fa4adc68184468cf71b8433d4b498a1e13f4220886b087d19ee33d870a8ce3143c27e8b4910da110433884469693143c27e86210cfe11123f9c7f30b5e0b149408c571ad20f6c6be91ab254d1fce2d782c507a20ca4502805104262d241ee84b309b635cc3f986c325792d2650283290966136c63187f30d8629ce3658c66940b4a9462783d518951cf68718c5307ba35922d7c2c500864b5c2d790570e7a35a4037806d25c6337a39ec5af00a2010c82b81c325ae01ac036806f04621cf41ea8cb301c2323239ec50506620cdc6a88d17195233740b38b491a6116be19892d700d61414036819900de0b141e8833b066e142c50285af19ce29cc2d18b5b0e7a0bb426b826125c20f4c6578d1d19c2346c6c352e186760cc413085050332345c6548cdd1a36355a673d2df1cd529ce9498a728b5f28141628ce70b4616bc9498d6899cf0b146738a0500860f4428784fd038e08c42228e6b252635a48418d78940b0b1450292e525c235a2972d2d700da0b1466f806f25c734640358cab0a0a0cc419b8b4902ce34ca5a4c19905de07cc15e82e3137a03245364a05a5ae0cc4036806f066e28141ea92e305de0b8c97392e506520cdc5a48cdca5cf0ca419b8d171693058c5a452e5857a07cc53a52e386520cdc0b381631a622d268ae82b2940b4b5c035806d00de015416292e1196634846728a0504822d240b38d389693170c15e81d90eda44c40c58b4902c63342502cce51a4232cc198850503321b9419b850b25c619b432182710b9a0c2c1768d9f09ae34e426082bf14094b8e6728d2119660cc428281991b2e1164121818b13c54b861e89182a5af010c1e8808ea58b35a4539cd5107a635f2162c3d1058a3c7453942c5858a48e41e892c51aa239ac96b92df8a1e13f449c924f08894b5e962923905571b841558da0a58b0b141f292b18dc24a7c94492c50d9e1b2c958879f1b120aac6e152c58a0a0e640d984fd0dca143c19e85af21ba1b846c582ab1b894a7e3718c61258a3572630c6cf0d9634c43cf8d588c2717e4327861294e706cc1628c4b0b5e14141cc84fd0dca143c19e90dd18ce48e462b83d1042612cc3658c62858b4b5c1f181b325be31841e883df1e3a310c37186e5073216142e78c5f0a0a13f4287833d21ba319c6298331066e3cc461c82ed058a4a7c2f38a730d0231aa96fd2d707be0f8c1e885ad0ace314c6c481671d671b4469a45678b5a16a42b4858d07260ae4759805500f601f40388c391886316c6318c310b724b6c62f85f90486159c96cd2cb18cd159e0d88687058a159c3b8c77103b14b5e91c92d718ae0f4478e52398366168c91c52d787c20f446be92cb1b3e3cc467292d72316348416292db25b201dc84e92dd09ba124a96ec6811b414b6e37285cf0cda190296cccb31a420cec1988d9704c2090c58752d7a5960cc419b909705d94b5669c8331066e33948fa8d2105c607c415e8a74a3eb462c8fa87a6a5a719a46bc52d180b211526a5cd391a62350466386551a954b3e018916898c31b94371839918c1498610984b524c14b362688f358dc63cd2695c79f1a524b2c3658d2aa5971b8c96251918dc64642964c3d501454b1e3cf8c62a58b174c26686bea58716341f19196a5831b2c00452bf87c6353295ec6cb1ae936de3658db68f3f1b8c370879ea5771b8c3708d750d9635cc3cfc2a70f3d20c63308830a13f1b8c35f86c1097a0aec84f90f2a4731b94371839924714ae6024823122214ade33c8830a56b1b94287833d0a0a13f46ae8d4907324372155c68105554ace37186e10d550fa603d84cf07d24272958c6e10d963504259902ea55f1b8415552ad88424352955c4b30d554aa611892a781d63232418c6e50dc220c287ac6e521e94a7e37286e10c9a193c62d8831846620c222ac3e308a91d9e1cc86e50dc606cc2c285ad254e1d9c94f52a78dc61d9c6cf52a587ba0f8c6a452a39ac20f5c63550678dc6419a950c4b70d554a0e9418d43253f1b446df52838d9e4a0a94ecd8b25371b3c69a52998d9e34c294bcd450d9e371294ac4cf04ad4a4e94983d907be3522949cd6507aa3532948c5ad0d554a3e69980691a294a362b486bea517173432552898dca1b8c0d983970b5e1612943c6cf1b6d4a163688da8a5071b2c6a052819ad235441eb8c56a4ff16342c58d589e1f0d647874df380de37ca93ed1c5023d49ee1ab817ea25714cc89584ba8b83) (ReplayFast.packedGroup 6 0x33844058d8a8ce30174044465d81fe1b9437184fd0dc2142c25d8d8919b6129c54c8aa9114e18242c285eb154d18061d18339007603fc0038b49058a13f4370850b0c0216b425d865d0b6e19c46c484a715522a4430490bc8ce345a483b86d28cbb35f46cd841b094e2a42300c3a3000e2d2430083b91af9180630083a3000e2d2432e841b0caa2a5a32ec3a3000e2d243a28c8908422a6a300c3a30b260ce401d8007058a1b8c370864d0cba16dc2f490bd102e1284253908522d2180232ec64d0746164c19c803b000e2d241df82c51afa368420d8a8121aa10343e18043103e071c10a82d30cd6365a1d1c339000e2d2416286e50dc61b841d18d810b5218a432686711afa16dc85e84a1094e18063558d8887470ce40038b49058a0e8c34b88310c021f3c2538a85114e19744c78d948cbb1b9437186e1036621ac2d48c8d0b0a17ac3144601883a2a442538da90c0219746cd4831800e2d241d18697067216dc61a841d0b322a4432984a71b6a20c46d44c358672001c5a483a30d2e16dc16287cf094e2a4423d90bc8d2f1b8c37092908747001c5a482c515362a342708ab508c62a8a19cc3a301de0e8c19c800716920ee434b46d38b6e195485446978d2e438c15285a907ee08c464846979d5e1f3c3698c3510d61a5a61acd3d0da236523e7cda910d6325a369c04d0da60ee620d8a9a87470e8c0038b49058a06cc1dc8d7d0b463c7c6c087cf08421d1464447cf8dca1b8c3708a81113e13842c28d910bd61c2a1dcc3391d5e001c6c483a316920b143e78d81077232240b18c348773108454084e107723644368838f1a693c7e2d18d438dca1b84338862899b71b845428cd98d322a2a61ac00716920efc16286e10e8a08c42d1840d15162a043078a4687470e8c19c804d000e2d2461a8c8919a708c40e18cc7822602f261ac3a3000e2d2419c87cf1b023abc6c486e108422a6654c8699152130a601b92ac8f9f3abc6c486e50dc216a431490e31a6a19c43688d7c8ce319bc6c843a386720e8c20d841d0f9e19c25e3c66f1939263e2d187d18e8a32423e7c04d0da7168c3a283c3192119c620e841b1d5e19c434b8eaf10d634f49428d948d2f31fc64b86d1191919c67578007077e0b1437090e3054a16a46d492a502c21032300cdb5078b113c54743a3800e0e8a19cc007199e0ce41d1cb4915350ce620d841d19a621ac63841d98b8e427a003c0070672076431e86d11a8904c6162850506624b846354067858a141419892e2800f466c3388d9f1aa20ce40ec82c50dc614141988337074615a42d486bf0d82365425e84d105763394171800718ae101c93c4007800e365c33690f8800f00c40338597072a0b142dd85f9078a1f343e787d1210a44c439a8131000e1a5c3fc43a3a33619c46cf81d906720e8c02681c702c64aa462b443b89be22721d1cd391aa21a4c37286e3065213f419b850b03660acc25d8cd103920a3c2538013008629842c28c570baa07c4690433983b2466c33882c50dc60cc437083370746354469c8d9b1b3e16b47578cd10d5600ec25083391b2a164c39a87bf21a610ec3008d2103e243cc62b84bd2579180637085ad0dc646aa21dc3a30ce2366c37085ad23360ce46ca8eaf1aa2143c19484fd0e8a3234223818708422a644a686d3097e3c7a19cc3391b410e8e1d1858d0b1249fc6aa83391ac10e8e0ec919b058a1b742828331198e205c40a8819210a434c8a483a31a8230a46ac8cd908764b8c631443b8b6e00c48cb92d123fe263c86a84970a8e103c28f843a8747434c1628eaf0c020e8c6648a8d080e312c02e8bc687473abc2d685b7058a1b8c37086ab09421cd4961800100760f1461a84bd080e138c1d14cc78b6e076416286e30a0a0cc4370912f0b5a3abc30085e90c9a4abc35584a11ac2335c01d87350f921cdc66392e318d5331e02e84548c033abc2d685b703b2466c16286e30dc247f46a18d31198e00ec35584a10e6a1efc869928f0c023cd466d84bd00ce0f12947c5b7077e0b141988337251e34541e281f5097a311c95ec6c302ba0b8a8fec2c50a0a0cc40fe81f323fa4b8c62151fd8b5a1b8c37092bd18ce46ae35584db1e6944be1628d41235633660fe81f318c64af469441d9a33619c4162879f03b2366c6df85b724fe1f4c694912f102a33648d5c5e90c9a4abc6e1512f8fa634a403485b70c8e434c1e284bd0d860aec79d8cd983ea059c63141d9a33607643b8cdc50c7b1a0495745af8c9a4abc6e241d98f3e19c416285af0ee207640b28cd083b335442cb87d31a4201a42e181b1072a13f4370850b01fe129c05184bb0f7e191c86992e521e63ce42e684bd1b2e1b0c15d81d90c7a47ec60a47718fa61dc43408d2e8fa71b8c2ea91fc8ee3193434081cd0f3e49fc2db82c502ca464c87984bd0d860aec9738f3b03ea1dc43e992c9210a205c662c16723551f4e0b38c4a8ee3059c61a45af8f3e19c416286e50dc613f4285816509764b742db92e90d7e1b0425e84d105760b5c66280690b5e43cc32187d304821dc2662cd17198a33640518067225d4ba695785d51a5e17342ea879f058a19c4957816509fa142c25d92dd0b5e0aec36184bd232643ca2d7c79f255e4b9c03482c50b5e42e48c9d1930f994b9e8c9876a8b5f01a43cf927f0b6e4abc16281d925ce16bc40b9193a10a))) (q (q (ReplayFast.packedGroup 6 0x18f46d9429b87e23c7211bcc612569018e0038d65247235f401b80071aca48e46be83990dca143c19e850509fa06cc2d690dd0f3e4a7201bcd890d964b2c6c54007800e2d2419c8237006e018c6be829b1b1208cc1d183bf1912012435781c7078a0a9466792c90f7e434c16292b9195e3cf46c3906b0cd636421e2c049038e1abc1948337198e47da1dfc00716920ce411b803700c635f414d8d8904660e8c6c085b7072a0b141df83f7054a3aca1dfc58d18521f1c2108d8909fa1b842858ccf0976129c56d890317ce181c34a87f88747085411b8007006e018c6be858d058a36041d18d870bf2193c1188c8908420ee63ef8c28874700dc00380631afa0ce437282551a3a07d40f98c5302ce34d214dc58d058a1b942d682330e8a3604644842118521f0c40f83a3042a184c6c382551a3a07d40f9829a874716b40e388d7008634d40fe8c528537314c85f8d3480c7001c01b8b490b46350c2d18037046e001c16286e50dc606cc6c080631b0e16ec2fc829b0b0a171c2e58d8b1a3a0e8c6818c88874706c42c9839518521efc86987190d7243ca14dc037000e360411b85a316921d146448421120d018e01b800700c6198c6c840638dca440201bc6e5006e018c2e286670c81018e01b82370536106c20e83a30672001c5a482c50dca08cc33582551b2a324469282310e8a4ae40f986af0b5a32dc69e82a52326018a1d1c00716921214648906b0e890a6e01b8237000e2d2414d83a3090a365487890f91a42164c1628cb320d63d7c3a287cd191a421461443a3853600dc0038b49077e0b1437286e306521b8419b83b91772103402183a304b2059c321856909ca058c53e81c88747001c1df82c505362d241dc8bb9081a010c01b86e101b641ac5ee8745038e11441318c6f0e1a0e8a1dcc037053643e40038b49090a0ce437086551a4a36cc0f98c871a790a6e01b866b077200dc19c800716921b9412a8da101d20a6c95c8c7b03ea07cc616816718fd0a6e19d8331194231bc0f98231194a1abc14d80bc8773193401b866b1b420e8e372803704aa08dc84687bf210a434c40b83a284ab09542e8864a87470b143718d2f21e612f41d1871b252d0e8e11b858d0b6e0b146624249969208ca01bc007169200dc12482331b4909261248037000e08dc5a482c508360e8c1dc867d1b710ee61df840d17790e8e11b841b049200dc0038b490a1e141427e850b07460ee40748cb88773365c02183390662059c1dc806b1a7e15a40f981c70392349c132815d24090e8e32682c50dca1b8c0d985a3040e0e8c2288cbd04ca32fc2f582a0849300dc1248d970b461d1464a83c501da317a1e2c5a30e8a3254287850509fa142c1e280e319710f1620582a0849308dc01b8007169212146d2841b058a19545ee8bb908de139c12443b98672059c4228d3f03e6349a01bc007046e2d24227803707720f142428d950ca62f740038b49046e113c1dc83c5090a13f420e8c91009216a611881c3208202f2242c6e50dc2490a1dcc007169208cc3268007169208dc1df8037089e0b143708683077215a43a285a91b2a324420e908d176e1f0c20687e5008612140e3855504d21c3a2d4c44f046e001c5a485a88773113c11b800716920ee42d4c41b17c10ee62278237000e2d241df82c51b2a0ee4648841d211a2edc3df840d21a6018c79c8cb7108a34921dcc00716920124118911101d232da1d2c41d120100de22786e50dc606cc2d18037122a161201bc5a3089e0b1437286e30dc2172c1dc8629078a349479c87cd210a1d146488037083a0e9486a84a10b2e1aac6d443c5883619445ee43b98b460b1437286e3036619341d1841b083a1f444358bc6846f001c5a486e50dc208dc6a885a307723554314866f1ac10ee611b8d51000e353437283b90c9a19448808d568773001c6a683c51aae113c1dc43c5846e35442d180071a9a2d2437286e3036617142c283c51906107c3338904878b08dc6818d50877308dc6a885a3000e35345a482c50dca1b8c0d983b907472f745db89010bd6161211bc0071a9a0ce411b8ca918c235740718c830e8a16b46ac86d11a62059c3e98c4b03ea345a119c6e50dc216a41198630846f0ce428282371a6207f40f98c4b1a2e094c62e903b01b108de19c8167189607d468b8075046e1a5a031c06308a242e219cc3390746320c32f8cc9009a001c5a48cd287470ce41d18d510cbe332402680071a9a2d241e18d55083e195454b8d610cd60f146ab43a38672001c5a482c50dca1b840d985a30c0219746aa83a30c51197e00383391a9a2d24372832909fa1b8407f86711aaa21ac2d486291906061c32f8d57089e05e44a7465f8cbe3582338c2c5151a0ce43008d510b6e0b140038d4d077e103433885690b5a1b4c6ae8735213e345a39acd591aa203fc3f886d11a951b4e19c860125ad19c630083391aa219c434bcc611ab919c619c86011aa216240038d4d0dca1b8c0d986710b0a17542e68d170066355a338c007067235345a483b9113d19766a686e50dc622742c285c51aae113c5414601800e0ce42d18d4d16922a6c1dcc41f0e8a320a1d1cd4d0dca1b8c2f58d610b0a198c6ab844f11410ce60038b4907460ee430085a30746164c19c803b000e2d2416281b30cba4acc25087350f7e1f2486987370ce2314c205815d16b6) (ReplayFast.packedGroup 6 0xb4e2bb856f0bd90b161f190e885570dfc0ca42a78aee160435f42a58abe156c829429b88de11e4480425584aa240423b890e84ab118c2368904849332d406b41b1894e0eaa098c4092305016602c81308267163c2f44131805e07dc0444107869e182c28d86ee820736b409940a38bce17844e4406790c621f2031c0631562178454340638bc6179c5e640578a5e3c3a003c00700a20ca419b805700c60fe4930405780ae001c9448051054e040c2ea806721ca001c31e9289020617546e280a300cf001c94481030b96019a081c103000e0144153810700ce04c431e81b10467059c63541b1800e040c083806700ae4a241cf81b1256217620d8c00700a20a9c081810700ce04c431e8d2f020e019c336800707f20b140fa8a89014616ba098c05721c9041e00383ff0f96339a033c007249e015c6be8c8d00ce03ac62b4103800e015c94485c702060aac6be4103800e24e494485cd0ba6018c31e8d2f1b7206c400383f91cd6014415392890b6221b410a8103000e0fe416286e1151607d40984103882e35e46e18db3072a162c2fc861323f62072031c00719ce4b7c031408188a2113c65e4057800e118496f800700ae018e27284c880af11846738006805b31943cb4007800e00b42eb807d0206425a016c063000e48e4016805708c22d2407380ed19664ae4646406380c64a7c003406380ae018c32a8007005a0b149679085102e2b9c04081fd1a563452040c2c5005a018c02b8655259e421440b8ae7083611845a48a97215216cc697866b1a4d018e083805700c6355420e8c91005a11845a480e7257232da031c0072472015c2308b4900c6015c2308b491536001c016805708c22d240fe82331a7a1e7c19e400780ae11845a48007010208cc6b64081800e35241248d690b1a015c230802d010210341c98b49058a1b94370841b259e2eec47a8a810f7e07f40fa8d331a321e7c12a8d731ade17e42d991fa849300b40038d490062015c2308b49058a06cc2d182491ada164c20d90d50f86207c152821505a635bc14d864d21b10b4e32882d2854b001c6a48057049235b420d802d00620b142c990d50f7e191c2d183930dca1b8c0d983c70e4a004c2c285c70b960fb46ba8d191ae61fcc1538d3285371b9437185c50b0a24143318d788493001c91c805708c22d24242866f1af100b601680072472313c10382151a92168c02b846116920b1437281b304661d146b68c850b26106c61487c3103e092432686510745092637286e305a635bc2e28667120a1612016c057000e00b4627824901de3212124c04300ae11845a484fd0b5108de2298caa820f015c2308248805b015c2308b49005a041c1198c5a820f0b14282833107ea4b82031c2331b2900b61628063020e00b411b8d96805b0b142828331053600b46ab429b86620cdc14d918b05d605740b382e68537015c20d846116920b1414d8d2707ea2a040f981671a7d0a6e16282378a0a0cc4016c3f5005a17f2083c06307321b9437181b318ae317c2e785850b5a038e63186cb25b1018e02b85f90ca2018c62b8c4b0b1216cc20d8107185a166484687bf0f86207c30880e3186208dc6218253059908de6258393036207cc38c8c470d2a4b1a083c0571896106c31a846116920cec1988745257215a42d68c3118c6114c08383cf00fa310c1308b18820f1334539406380c6041c02181c70462001c0d982370086071c10a858900ae106c30988210f8e42348b4803b02c631c2083c04300ae19442fc82c51aa2164c20d8063038e1d1410a83b91919018e03885690c09015e003806300ae0a940838d690536315a083c5a32472313c204810707e235ba152c05700c6001c15282d71ad10fb62d885c50b8e172c6b78d751a3217e434381b10e310b5e0038cde854b015c0319239054a0fb469c81f105ae34821f6c0632472015c6d083bf8dc21a0464342a580c60b1415242d78bae0fb43a092d480af018c003805705ae35246ab90f50cd2358216bc05700c60b5c37283bf0536317c2e786410cd231aa1dfc00700ce313a16bc05700c60b5c0038d6f25a60ce69578d7885af015c0318339058a0efc3cf92db1b6a0b5c32683e7a55e36e216bc6e105ae349c0fa8ae7102e42141f68cd91acd0b5e8c582d71b6d0f160fa805b0b810efe02b806325b60fb42ed82c506620cdc69f81fd077e1d048fa82e319d229a41608766877f174c94342a587da2a3202bc063054a015c2b385b30672193c2c482c50dc20efc1e2908507da11540fe8a8b15121a04958803118520f9c3078a470462327222ac3390b120b1428283311a6200c461483e718fe105c95c85fc878b16cc3278589058a205c2f48ae703fa0f1468a43bf867216241628c47077e205c2f486d10d9e47f463143bf98960ce42c482c5210a30a461683bf0e890a9602b80a325961dc2051c79f0bb618f466e40578ace0ce43278589000e0b146a48c4f00ae028c842881715ce34643e992ba81470b146148c85046240c43578d73054a028c6654057806216cc3278589058a34cc0fe90a9102e2064842914918520f9c6428417257232ac02b84548acf001c14d840707e3010c31a82c5067614141988df31d3e023c68c8cab04c201b41218b15033203244ef43c58bae01f41f6909a877f0fb42b343a3a20235ba19ecda90d964b2c0044339a56e)) (q (ReplayFast.packedGroup 6 0x86445b40dd9222240430788b8805b14dc2be856f073200b438487070abe156c2b080dd0c560cf4242812d20a635b46d282d71b0103761cc802d0ac2157c38387090afa15dc2b78013072e16ec31485ef01ba0a948828c811496139c47b40dd84c6006c012801300420f2401685770ade1c242f787070afa157c2b085bb0c520e3c1aa833b000e08fc05c902502c6001c1cc83971bda1d24206889c805b14dc016855d0a6214b4297857d0aee15bc06e802d032e14bc295856f0b021aac2bb826906aa17bc1c883750d821f3a0cbc02d0a6214b4297857d0ade006c0108387047609a41318629032e132a11dc537005a1574298852d0a5e15f42bb856f01bb18c406e868309ce17ca06ec57d0ade18c401080130172121474b80ef1ff500b601688270aee15bc8d284e70476153419787bf0aee160435f80dd005a102400d80130f2e023c1cb87350e360f6c1e983d91c350cbe8e5802c85530f641f28e168477158c06ec02d104e180c1ac84090dc21564829832f0722139c3e5879702ce0e641cb80290476338a016c2a90b8a122c016801b0026023a016c2a90b8a03740108013091202e42ac848b003600b42c99052805b0084198858b04ce00b22e2c9150ac6153415485770b021afc33087bf0b8919862bb801b06ea08d4184832305ca099c0f245c58a6e0e648039021089e3faa2d7c459195d163629b83991ade08dc6b2458b87320e5c3e58748855315dc2b7858109ba138c27386bf0d5617b403385590a9e16bc3cb40dd8afa15bc1ab90250cc2162c06e858d0c5103762e285e90a9a0094204801b0ade160402b82a922ce0dd40a985770d9203722e2c57d0ade16041bb826322ce18ac15480568b170d5c81283a70ade004c2c080210b8a198449480210036035c45488c9122a162c31d85371dd517161bb826322ce02ec15485c506791986134866081bb1efc00d8577212a008406e8537073240847f58f1b1dde346c7bb466182de198482983a70026008405d854d0cbe0d5c8128577073616045808663070e0dd436486950f9d198e0b291668cc30e9c00980210a0a09a42b18489017517463818f0719f114de33089250a6e138c8e68dcb0f3e198c3ee892d0ba21e7e330892509ce23fa2e8c661124a138c29b91cd1b9614c433185d10b8b1564033c0670b89198e29b8661124a14c40b7913f07320e5c33182a506521d240b190248ba3198449284e30a6e47346e58399072e17447e5900507a63fa22d7c3970f3e1dc40b387ce8a6f44fc29b85ae8fa7004c2b781c700060e5c3e987df043222dc2108f5d03de3ec23efce7303de3a0a3e9c89f1156183c44944738fa6240423988f88fa7118c23488f68cdb4a841574661a27e06b44798661120e19b400980210cd609a446180bb08f202a4745464b9f763f641eb8e348a6f15f42bb864a887715dc00d91a30b021b041cc839720263f2c7f490231eea3d341ea87bf03de10ea1cec397073a045429b464b84ce192a330d13f07360e5c3e8866d0cc22dda336c66d227d1f460d488748f9f1f3c3e890150d9a3e5a3e8c6cb0da23e8a3e7cfa120461b3c80943ab8ba20eaa3e6c86f0c1a219a3e4c4851ff51f0e0d1888a8ecf08ec3b347bf91ca1aec490479f87320e5c7dd8fd907aa3fd23b8d1dd23b51d9e67192128e93281494047418afa15bc1cd83972442110422185390c551ce60d481a310b11c6e1cc83970e36477c1ea873787ba386239ac399072e3eb471483e31fbd1c6e1cc83971f4a0b147e747198aae202440146ef8c3a43aa369c46f12211ae60b7853b20a51a5e18283908cbf1c14875861f24de14f41b2865e8d2b15bc2c086ad0e3a1aaa343c69909223fda338c6ad23b119a634e904e8ccf14f41b290eb1e0e187c39c465f80421ce2308c611249a383a32ec7050c3e471a32ac7490525194635d8f588c830d94356463586ca061a29bc53709750ace1a982b28c2338241ee83e31ef1181e38982008c0b0bec0e78f588c030c0416e4345868a3fe22f5c34b1f8917a6370816f0a7a414a2e8c6990ba1173e7dd84211d150ace13c830505650e8e23187fc8157219447b80ab1169019e1cb83a320a6357c1cc8d77064e05bc19781710b9e17a40b1816518d20e441eb806709ce1e5a2f4c3971abe0c9c0b7833502e20e741598cd509760c2c253886911da067444145cf8746414c19386fd072e357c1ce85cf19aa12ec25389190ba31a6c46a45cf872e357c1cc8d7702de0cbc012801302c6056408f8c6909ca0f5c93c43a3866e0ca400385c70b9e001c68883971ac20e7466b84bb0745173e0038d1102ca351414688de8b8f0adc0b282b08b8b0e6c1ce8dc11b86144a2ddc57d0ade0e6c1cb843f088208e431545b79006155a2d7c8f3034e21d2204c52f0dc20e6c1ce84088b5303840728dd08b47376c0758e5c8b2741d46368d528b1b02d4315440982e210222b3c08f1bd9132e265801b004203542b3888b033621c22b3c013004202e42b3860910fe066c433458b911e031c46445679d2e038477244cb910e066c4374485925a1214482860f11791216304860b116d115613b8f18883b1b8438644098a9e144a1f8c37f23c50ee610c83b887db13dc81243b9884222da1d5c9190d3a236a1d1c4a7052223521cac6e70e150e4e1bf9032867b14b48f642d7889e2452153c4cb054d) (ReplayFast.packedGroup 6 0x1c68881971a8a07dc0f58c6b1a5e010489e41978026001c68886e50dc6058463581fb03da368469781b51e1a172c2c285a101bb460c6b08505066236441f09278806336cc6c880071a220cec287832909fa111464e823f083e0864569402d86660c94157401b8c5e169c22040138aee1604016816f003600c426e8531239a372c35f80131b5a153c20487bf20a60eac6df40138026068444740318062249205fc699203500c60d68012805b1f4449284e309ba004c43a891d033a223c6d6840911ca1efc49682f91e8d006e38e856f0b02060c320839c802723cc0168925017e068c1d780dd09ee41046e5801b0cea00b40188dcb00360d542bb856f00260eac38582350bde072421d40dd8036098c05a83af006200b42f4869501ba0de40ca870b02be3e6a06ec0310afa15bc314802d124a09543e1888310fe221c3048686804b0dd4012403184d2006a012c30522fd00867f181ed03f63daa00dc57700360374010819703c9008606e87630aee160401086bf0475008606e87630aee004c2b781c7004a00b4492801b004200c41d7822b09ca17cc2b3422b83522172018c4e9080e10146f688ae80430c2c01280130ade071c2bb858101ba1d8c36487bf054a0a9c6e5802d124a0e640b3816502be13a411583d100420eac8d887d080430e6400d8397004239247e48fe71e963dcc01881ed1d410a9e010801b01ae00b4272826709250a960af90c484770c2409e82e8832f15dc00d924b23450376009856f038e0094230802d124a065c1d780dd0d2a08ec1d587c30a360a9493288510fd6223c2a28556854b068c43c423b861645320cbc02d0e72249206ec3af06ae0094009802120e614f483180bb0872372c38040bf805a1f4449240ab8a361c62033c51b1b62041a012c0ab004a15dc2b78399072e019c3a0853b06ae40940b185ef0819019e0168925072e009403392210736110427b80210e720de41338c6480cf02ac0168925004a49bc033839b072e14ec1ab8b770d721394820902501ba02fc2bb85810d8215bc359802d124a0eac80181a30f7e1d8c44740dd86ae19dc11a40bf88de2344237890901fe11bc0d185170da6220481a8551092e2432055c8ff0156037416980bf0e35037601280ab0e82058c8b540bf805a2494234847d121d02ae05f88ff004a004c1cb8021016e110c01689250036004c23f808f015502fe01288ff07360e5c5bb83570a7600b4492902502c611fc055c399072e1c6c337864a804b00b449280bf08e602fc2bb856f0be602fc2be856f004a006c009802101ba18c431682670cbe0f0c05d808f0792000c38d889d01561f7a06ec0dd017e0e641cb8fd11f663fb41ea88f7116a004c01080bb223903760cb80bf0a6e180c15282a701ba006c009823a854f1c1434142a5832e02fc00d8013067208ee047871a832f02fc2bb856f0be5037645a88f70c1a23ea05fc56f0026037405f81c7000502fe2be856f047618b406e832f017e0b5c06e8197054a230c0098021043202ec74142a5832e037429b801300420a9419e8219054d0cf629b83971f6a004c01088b708420a9e05d8e86854b065c327823b117a0cbc2be856f0c5a037401689250026008405d90730549065e2be856f047618b406e82d71fda04b41978067032e3fdc37a9053071e3e2436782a700110cbe11d80dd005a1c2c19741978da20e3c7c440bf80260e5c01090eb1ff602fc2e781971d150cbe2be856f0c5a1f2216bc013004202ec205857d0ade08ec31680dd05ae121474280eb1c5d0b5e0098021017615f42b7823b0c5a0374016892520e60a940d4885e854b241c05481a90f9a3a1211dc23b005a24941cc839705ae0d6438282a5081a059c8878738854b0374009856f038e000c16b870507a214dc1cc801b0042099c85a80d708163f648008f631dba0a9441d42d785ae102c29b857d0ade18c40098021047602fc06e8025003616043418267071e0f2427287d30d563fb47fb86d11f110b5e11d8399072e103433e8013004202fc3bb423b81ba15bc1cc801b00260e5c11d840d038e000c45782a584ce19f485a829b9c6a07b47b1423b8026008405d835702c605fa06ec02d05362492033c50509fa15dc06e823b080a19ec33f903900cd08ee16b80dd09fa1b841cd8397054a08ec22392210652141419884fd07320e5c81281630e92056493c42a5854a037416b86e10afa15bc243862b20ad0a9615282d70652141419884fd00360e6c1cb80210c06111c91080d5204a05640ca42d7854a037419782d6867323dc45a860f11f90cbe00d8021208d0b5e2be86e10ade18c42429056854b0a94282833109fa00b44928013004202ec83d90330e710a961cc80dd054a0b5c3408d7885af0e6419c42a581ba0a9416b92af19850b5e3408cc2854b245429b845901ba0f9c1cb853708b2355c243824907aa19fc6cb42498a0a0cc42fe423b8afa15bc33c862a81bb14dc1cc823b1b0e359406e8caf08b2245206ec0dd072e1b842be856f09fa0e6c21f862b0aee1604010824884771b842be856f09fa0e5c1cd80dd087e18ac2bb85810042245411d824984ce092211dc5370102163206ec53707321b8401689250afa15bc0098397004218c405d80dd1ada36946aa8d811922113c1d240dd8026008405d80070dc20e5c06e846f000635341dc8c88832f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c37085ab255502061c7866b083901b6002806d0cd643e2036c03d00da425c0408d7d1b2e020c6b44081807a425c03680070102000c6b28d87151a07ec629808f0b5e2f12040c03d212e01b404880c501ba1da40408bc481bb2f142278c5f01da3252062c0070a1e141427e850b189e33ec0fd8a8c81232f140478081046e35ba047c06f03ce2042041c44f178901b6036909700f74a4c962406da12e017c022913c80bf1cf46be8c5707b635a202ccabb0192273202ac1c10942017a01ed083000900c65fd8b2d0c76306a002c055006200f46d08005000e344403d8c6b03da34bc78680dc80ab00c401e8da1000a001c68891610b9634bc0f68232806300f46d080311af22a3402c85a10a0a142c5ad8dc500aa33ac26b84c1155d01666b083d300d901560ae8c6b07b601b201ec07b18d600f401880c51af100f600280071a2207ec1194031800e344401e80551b4207bc0184055807a065c66b80071a220ca427e83370a1617248a28dc3056e0a448b08d610976129c5b0403d807a01548d08da080ab00f49658dc50bb6016402a8d9107ca31ac8ae8cdc80ab00f40038d110b1e015466b80830ec2207c9658dc525b636e40488435011e3272048c5db0c923372047c0071a22163c20b84331b6608643094055800e34442c7803d0a1e13f42b284b50b4e3ccc6d9841700aa32742228219037e1d8440f861325b636e202ac03d096a3ccc2b2856900b210d46c883e500a9020e0038d1100721b8c37081c101220a1488f8dc280b30014282833102be49e201ec059007a020c7988cea81071414198812124f100f66c8807b18d601646b092cb1b8a1b943708083193a00f4540841b1b6608e43188c8f011d00f602c807b18d6020c64e80071a2235842cd803d25963714372850f09fa1b8420b843f0472323c6d085b5226a1b2c32688131b85023e2d28cdc810703b46c8407b82ce001202ccd61000a01646d083e3046501666b0805918d60f84036c7cb1b2101662e48d61000e344419484fd066e142c0b1914519ae0adc6e184bb0b0d01561e58c6a8063425c6974005800a351401890671b8a1b340ec8dc28063351400386e306521b8419b8da10da24a5c6e186c10bee15a4047400580aa00c46bc87a7000a36842669296800b01540188d790bae00141988337216e491c1734031802601540da86e50dc600c46d085cb01061612018cd45000e34440188c6b03ee00bc1ee858f00f633ac02c87330ebe01b40e0407b80aa0b8494b4055857635140038d11006231ac0fb802f06620cdc69782e505c613546bc8f3b0ed61d7c8c78dc300da13440e091390b1e3682002cd45000e34440188c6b03ee00bc1988337000a0aec02a81231a5e0b8c0a8807b1af23cec3b5875f231e370c89c806d24563682091c0051a8a001c688803118d607dc37286e300fa077c6bc8cb501063684062c3dd1519020e6a280071a2200c463581f706520cdc2cf85a1207a370c951828d14b90156198833705ca01e417340059a8a001c688803118d607dc282850b000a01f403c8d7919d601546e284d70582130453740558dc645f2002c0051b8a01548c88d7880ab00146e28d2f1a8a001c688803118d607dc37285c300aa1dbc041904b048233ac0398cc304864a2c6dc40559a5e170c0028dc51a8a001c688803118d607dc01786e30f8e01546e1918f0eba191c041904b19d601cc2688cc30d92090c2e68db880ab1b842fb917920ce12846b092c31b41001669780551a8a001c688803118d607dc01785bf0ed61d7c8c78dc3000a01ec6bc812304a900166a280071a2200c463581f7005e34bc02a85bf0ed61d7c8c78dc30ede45243b69131057e0cec1988ceb00b2048c6bc80771986039c6c880c525b612f46dc8261000a090c0648b04824745e495140c599d634bc02a80071a2200bc0d7833b0a0a0cc403b8cc30332039c6c892db1b72098412188c513b62c1c09180c50e41076600386e306521b8419b859f0cda48ca0e3ca5905f2296a047d121096e0aba036c0071a221b84142828d0516370c2088cd68063076469780311a8a14141988337011e01ac0368cc319d60b8c0cc82bd031626f2047c0311a8a001c688832909fa0cdc89981c7011d07660188d45000e344419484fd066e486c89e81c7993a010466b82af030e0a2c0bc8948806300c46a280071a220cec287832909fa0cdc0cb909903d6335c1578d2f0516486c03785f1193a0ff46d9823f088e49d46b04031800e071c0ec90991b424a5c0098d910dca1b8c1158d2f036a486c89485d50b0a32740188db90b4e16cc32985991ac108ae0038d110b1e0bac6bc80331b72173484f41d9838e35140038d11047634bc0f58d2f1a8a08ac6bc825503b2371212ac331066e1adc17290ce8477486c2f88030845735141988337101e0bac67582e71b8a0b0453441c79b2235140038d110a1e0cc427e8337038e34bc0f5822b047635841e98d79101e0bac6478ceb05ce37146d9843f0582106c535423b9b22071c1158d45000e344469781eb0b4235140038d1106520cc419b864522ba05745ad82af1e1233ac1738dc505822962115cda107b235e41759296838f36441988337243644a40e38da107b235e40ae91f4838f36e464e8d91000e344419d850f065213f477885f1198636cc11f844508a6086420f8ad8832f) (ReplayFast.packedGroup 6 0x6d4471888d118e22b406381cf1d7d0c5e2bc8571036a34bc18b81ef0bde36820ecc35d022607643a9439b85fe0d1216fc5390e010b6e16f82db067d0e661f68194872f15ec316433d8016427219dc51b0d3620e43de433986ca489a162c3090d8508ee299823a836300ec0d841e987be0b120efc1e9112d04960ef8124866f14e4934409188620242197c0071a110ca60038d0c862f001c6884287869a0a1a122c31504890c161ac91b484f70cd413d42fd8a8e116a17bc34f18650b9e13f813722350b96370924485c702ec38642398c76244a05dc0bb047223c205dc0bb035a248a170c2f104ee492211cc0bb0472248c0d1888c85a706a443941e983d2233417b88ca8177007c29782d306ca02ec6f385d0817702ec1c182d306ca077c17082e306fe19d413742e38176068444640bb81761c1c47840bb91e20b4c1b281df074e0ddc4a880bb04d90b862b88583239a1e82169c2d3111a0b5e0cd887285a70b0c11cc1710dc208e2161c2bf11e102ee38180ba83730c2c0dc42c185fe0be446542a58cf208fa0dcc1b903660a92153c1b5037206cc17782ff05ca0a9c46e42bf834e21ca15ec5210d3212a2153c321054b0abc08d8de8851714f431a4255895e10ba124c69b10f5090e34d88ce8477121c62a41d183a206fe34d81be84730de411c4211836a06cc108423986b2417a11bc84f10a61e043dd9229062e0e12119c60b10ed08ae2d485a284330db444642119bda22520f3c16d0a96079a05dc011003e379c78380ba83d30bcc17e88e083cf103c8cc412f825e09820efc16f0dc20d9482f41d98022007c05b90b30175074e458869b117d074646c869d122d06fe34c88d2835f2244052885a8333119475641978152029c4b340b9802a002c05c4151824e0bd435d8371207d053e1bf907080270dfc009414d9b5e42048ab414786ae14c412f902524ee04cc45440138a9e41c40098194811702340458026826702540238012824b14bc2a78365204a097c8f79071032a0254009412380ee4272071d25f24b90376221859500050316025843d077a16ac38040918bfe026420a401380260492047c0130d450226009890a8107004c92d4081802634da03dc01304210176009872280b7004c0a6405580264242020c013218500be0098584804f004c013401b8b72016c0fb802f0036075c044858f1e6e1cca00dc05b03ee00bc89d40058e160802000c0050002006c02a80410c7a017494a805d06620cdc171919100f6020c0408d8b07be3572040c08107be4a6a040c083253101ee02e8331066e0b8c8c8928280bb0cdc39e85db00f64574198815d05c64a0c37186c10d8615a426d90de8083000400d804100ab0004047805d0102006c0488055259a4a0a048c007066e0ca415786e30a0a0cc437086ad0ad235ac93c408f80ba020400080070652141419886e1066e023c15884b7205e024403a85fc8123141484a903b0f2d023e000801b0102017437084110a0a0cc43cb90cb03d24a0a02ec081000a000400d909700ba18f439e405d86620cdc037815d00b90206002801b212e06d42ed833b0a1e0cdc28582530c7a023c037921b02c6092404f808100f5023e39e82488103004c0ae804522dd01b624b80618a4240d202fc045076d01768b882e703c10106546800700ba010467b405d800e07e40f98cf280ab14141989278808307e40f78d14807b001c6a08d0d03d634a201bc037007a2afc3048ac2807b183c3058b52806f2d54562860d16d9006e01e80071a0a000469c800506620cdc01b8c5703ee006c6908055008201746cf82e5057e29d202ec6e306620cdc26a85d305c61b0202ac0011a7200dc0038d0518ae07dc546401b8a0a0cc402a927918ae0154020801b1aa20f8431e8d7c80370cc419b801b1afa039c65983b104a6347a02ac055099e1e9a02ac0071a0a315c0178d3903ee1b846b4805d0082022439990850ebe463c6cd805f1aa2166c02a919680bf001c37183290dc20cdc8d385ab055e1ab2020c63d00bd00de0ae8005000218f46be80071a0a34e4287832909fa0cdc01b86771b2a018474f8041008a00fc1578cd1204a354421f8c8d051605e420d897480c335f40748cb2806f0004002863d0a0a0cc40ca9279006e35440228ce51afa001c6828d3906520cdc0b182af19a20a2c0308d691d3e32cc228818b13e901866728d3906620cdc1758d9f05ce0b0459d403799ca35f40038d051a720ca41988337073e01ec17581631b3e0b9c1578cd105820a2c2408b38803703940758cb3191a0ae42b487c0800300141df806d006e023c0008a8d000e07d40fd8cf28003004c048808f006e00140368081000e1b746298c4318be30f4613838f0b72194c2c781ef026600cc40b8815189e42143af8647104a018461880770036028404a80c5000201940e087ff1872085426a8c6701ba074c5bd8241222609bc0a78677079a316c2bc88ef028e012c62540dd868e074416182770c7e17ec2fc90a2818b001c61e81ef0b7204cc40b875f003601dc2c787430b81006e0038c3d0dca143c27e86e1185a00d40df87ff18b6085433b801b0c55024601b809080c3090c03085c081231414198815b24f1023e01e808e806f00f401b808f9afa059c0788c56806f059c01b8083011e0f941ef8c4a811f4afc62940378e7a038c1f280368107)) (q (ReplayFast.packedGroup 6 0x286c25289d087cf2eb40d38bad077226b41f3845b834228d221cc1a108710f9e8e683e70a9e36b422c845b0a42302222dc441068a0e6c17c8b3488b3060c79f8453864235ea228c5210a4a2f8a227cbad034e26b21dfc1df09ce123a1dccc19035226b40d18a35088a0e0c1df84310771111660c81ad175911065b2869f181110f61b0879c88730e6c4fc441d86ae1072219cbfb15de12945f543bf975a30640d489ad03460ebc21983bf13ce2744516834f040a1fd4204884f20fa43043c080a113f2086c0de89c4877f068c21983af06f210f483e90c11af614fc1df8438883b40ec20e91e6887b2bbc5f58833165910ee171907c886728d41d7843317f611bc2a1843996ca0534604443382221d4c08982bf815a0afa218c53b20fa060487380af02120224153442197160bd45b2441f8bc60c0436d43ed87da279c0658a24845f07f47034225844a08bc19f441d89ee33ba20dc69f23ad104620880a9014e2582208cadd014a265a204c9e7143620cc4e84111822202c493d43fd8dc642c2188c36d1469004e2988012861f032c31d860908f6210c32b8311061e40da1dccbeb17f612941dc43ed818e032459043e786d62cb21e5c0810dd50f260d489ac878711bc23c8bd8877f11bc5fd43bd8a862fea1dcc26315dd0ec613c862687371a6c1cd43ab84f241e21d4d1c103c201e486243a38bc646dc18091bc87130bfc2f5433d86fe053c0ca8135010100468d8801120e50cbe29e865c865314b42448716862f46c4084907323de0a9c057808885ef16ac1da42c3a0aa0b82111c2d70bdd013e1b2804f04460b0c14542e3815e02cc01342d78b3e167419c42d383060c848f1404f809e469c8048338858710f419c41498a860e8a087c49d0292043c67f42c18faa16da15fc089017d0a9e1bf8081032109263888200818b0d9429e80c50516013c1d483bd0b4e0ce205fc379017e439a121cd010aad08ee2448562847306dc32486f88433012c406401386c21d4405690250162004a108c33d076d077e2a785310ac50766383835906f249dc0af839083a73e5c71f81f11ed507465498a4d0c1a2ab2017c617005d06fe50081a316e506e62978700836f10cc7a941b586ca442a0d9c205189a2efc17b41af9c8e3e740f88f70830b0d840c2413386564182008c0110265022e008808a8027004400941478022051a047c011011d022600880888107004404140818022020202dc01100b50156008805480bb004402e404180220102017c011005d009e008802680cb01948c6419da3521bf2097ca2b134a06745d240d3837a1cfa05fc4f7032902ee28084ba807b3c8c01e8f6503da38da01ec1fb03de380a019c67d0ce643aa011d1db0ee23fd41f18e348043409c7ad8f2f03da385200fc1eb1ed5006e7cb8f5b03de3cba00cc0211fc63c9c0fa8f44802302ec2b881b50b06007c05f802304d200641c7867d071a0e2433586770d0200440b7905f09fa143c0008cf907a208ec6f486b303a235046cd8d89065234a401e8db50036163c0198c6307ea35ca00cc02300220d5c05f80190b0615c42bf82670af2034c45682690366231c460888d0346031c49191cd046a137446e86c111c6247c0de86bb1d71004605d80bf004600642c18571115a09a400881b3003e02dc16b888910ee215c052812f10f609240de86ad1cd904be01180bb025d006601180bf04ce0de40b88019003e035c63290710a0a417c1ab82d31245008e11c8923017624ac01191cd0585008e01184e3037d008e05d88f109ba008c0d784e3123506be29085790b061afc10c8345054e0b02011c8f1057e36b42a781710ae2160c05d86ad017e06d40088023036614c427184e709ba00048ba849f0a2606bc2b1867d036e409419081951d6205746f681df113607447bf8f9307be3e320dbc1b5036605640b28163032a37b41b381df113222942f58210835f004400c8023003e1224528412f86a606e205fc927017e02ec49540bf817604bc386812f058602ec09781af06c202d417185710afe18a48e680bf0a6240942b885830d5a06dc30488cf04860bfc0b28fa0836f15c42c186ad2036060c0e840bf8ae2160c4738609017e1c7419740bf8ae2160c47586ab017d06be09780bb04de06bc0db831703a622cc30585710afe18ac2c181d9065f19c446641d3865e182c0ec85710b0622c435681d305fe3e840d08877074b0dfc1cec54f1d610cbe2b8857f0c56160c0ec86ad2036138c0e84317836e04bc171c201047306b44784233909a214c3ca87bb214d06de09782e2835f04bc05d85710afe18ac008801f016e06bc38a82bf1166218430580a511d211c42b08e84835f0afc2b8857f0c5622cc430860b014a3a5a097c12f06aa0d5c1c6838b017615fc2b8862b0022007c05b81b5036606bc1d28f48835f22440d7860b1d2d04be1ce823320be14140db812f003e31944464233825e05c444641b7825e02ec2bf857104c618ac0db8171046604b20dbc0bb0ae215fc131862b073a06d482f81b7115a0e941978d2503d634f20dbc0bb0ae215fc131862b071e0c5c6d9860b112104be11c839d0312006400f80d5036a06dc097423983120e742bf85790ae2160c06988c70afe15e432180c7033608e482f816f10e508e611c8cbc874b182c460439d8b0615c42bf83790af20ddc06983750712) (ReplayFast.packedGroup 6 0x20b432d4583a4e2155a2c0cd13100511761028373081e18ec22e457f8a321fac3d8918688c7118c2a185190aad15f630687e28af7183c612457988c611dc4d145778a3a267a2b8c205241515be05489308acf182430689d68687029c0548958807700ec8e140378dce00da0d8c597036108de1a1823686c70d8c30f87008acb0dac1b689ec8a8b150c4f145378686435a14fc5df21020a7a287caf70c122be2145cad110662e7a026c1cb009a0124145450586ea1a5a277c2d70bd9135e1ba83fc851b0a3477944af8d9e1b4480141dd83ba12ba26ac6212219134634e8a308997032c4e144b789ee41a2257c6bd05d112a62378479169d08be28e85171351083606384a883ef07dc063820c83ef28ac06589ec803f000c00f8e0d03da3d4200fc1f71bfd006e00d801f03e607e479341d383a608bc70a81f51eb507ae00184af03f207ac7b044af9f0e07bc7a8401f803e3d12254c0c9164908360648b26813f083404f408f8a72023a24ec46f16b9121628d851d131511f634d8b6088e711bc23f84831785116e73585a11bd9115606380c9163d112630c84490671113e59280c913d5112e5d48b450d322d02141c2830aea468a117c22f03a5111634c84aa856f120c15b4409a3be07a439b8fa4872f11fc2378bc4856f11e45f9414388de0ada051c14301450e56056840886b71894358406f8a2e01ba164c51b0a322fd215bc47917c108fe3ee83390c3e1c4a118c46f08f22e6a037c51917d100460d4806f002206160d18944827315541ca406f80de098c0c240a38272009a037c185047e0d6c38e81a3016a0d840088555097a41048318113061629e43a984f909ee02b426f80270f2e050c23f816900de01c426b86890656471413482312106125405180031f9e3d8478a8f871dfe07ac908423f8346061405a8011047e0cbc51183af034628cc0d18a3f034627b40d1802b145508fe0d180111482068c05a80111446061400883af034627fc519823f14550a7e2a1846322ad08fe2a184630299061600880918346016e0d68a12805711e42a183b90fb6455a008c1710aa247ac14f8361016a02441bf820b20660654067801100b602c41ad817f030a013427e823f067e0994225802a854313bc03040918ec60242087c4830299027e056809f09f60612048d1e523c60cac09f829f06c206b408782a1021e47948f591c105a615442aa82b701221c3c839867d046244540358ded14fd043e8f1832b087a479409f82d306c247ac2a8810e856f1c4c048c0910c662d1c5ba8ba90591043e186810f20c64104089875309f202b4013807709ae17dc11882b68543044c0b482af09be0a82048c1710a7a41cc87587dd012218944da429f8ec608f60d681a9131908b604e84210e0e03dc1e48c1881ef027421083590dc205bc29e83af208241ec8d880f7238e1f7411a823d053e47a41cb8267045a078c19f83870ce6058c6f68aae872f027407b842106b246c41cb81650fad0e5e04e80f712a103e60a0901d106a0a0435f849f23d203e419c409799f2025c19f8311853e00ac19c856d072d03de04e84210e0e03dc1888c1881f302442a940f7813a14f4210835906f2439c8f781d101ee056415340f781ee111413640f788420274370853d06f2439c8f7835903a2060c820907b02de02b44a8808901ee43141c7867522ee01d48f48ee30d1a498a07bc02701ee03e4857820b05c9111604e853d0842439c1bc835924de1c1432e81b508730e440ab90c48843108422d8bac8843113c222809d20e610e4057842108a31c0c3334421813a11142288420887302742228451024a10e41374451889e027422280b520e602b433a89512362153c0b8852f0dc21bcc4178109082a431c28990ad093d11067448e7d094e399221ccde7236206d40ac912488671a7436d442184de04961bf8124881302c401343ed8bc6196c91d86d4844302a4306822087cf18ec89340fb8d1e03ec24f43b98a86032c0ccc63b03310e660d181a9127d0c460d18a3484f70dfc1058361087a07441538081011243f481941d1826a04241cc4177a0aa492204ecc1d006f0c4404e826718360ee41888037013a139c13181d0813b00dc1dc831102ee0274194827a813b00dc04e827b833628d204ec3b9006e027460d84e703a32bbc5e587fb0bc2182c240904c813b0ee4188817709ce00046d688a906f200dc1aa81d1013a2d945c5842108aa302204ecdad0a9e05c42968c65013a026c8fc851283a3153c29688a909c60d541bc817118ca027404d827b067d05de01b831103a205dc134819b081105de1dc83110e1200dc0bb837904d2138c8e280bd082211043198e9a83a3074460d4351871e3d620e8c03706a22fac9288aae806f0ee418883ed006e26b41d791cd0f1e099c05a844101fe07445b18c0715da2ab41a591d50fe907465b28aef043a2aba01bc9ad07720c441f683e70a6247341ab8267006e098c6774037875e18cc220826308e600dc0648b5915c62fe410e8a9e806f18bc7768ee1071e00dc0e883011d890fb61dc831107ce26b41dc8311075e473431991cd075e110406c83ed1dda1c2406d80311dcd0f9e0a389ac86232eb40d38bad07720f9c188845b0a9e0dfc8198195019e02240c089ac862310cc18889ad239a11f48498451087110ce2198013135911f60d08473944a))) (q (q (ReplayFast.packedGroup 6 0x265413380910b060c62112c3f1077a00840878107132a08f41338224845f1aec4c14107845e06a44d4823d0676041a1e7c46f02990cee3b1926f013a1504010810f92fa26e430c814c820f08f43b189ad047a00842a081070c6a155c403882d0676043c4be433b804209b418cc30906b240ec27b813d23ce1d8c313825305020ba435f91e90e02180c14f865b12ad041e11e87630632041a087c29f021e26e2083c10713710c66112823c852b15042bc829f09061a7417a86bb203108961ac83ed0b1504e617a86d681830bd419d40218042147428a82852082068c06080191289030601085152082146428e899f0aaa04e4060830b04ce0c6408d86a909ca487c249849d225503060108515208206b406041578a3215da060c555018104e60108515208208ba060c0c10909024623681568043089482084f7050a024400c837f1d620894831871d050a024400c90c10ea6410427b837f20664444024811d228e478c1de813920761554387922502260d748478295205e450c27483cf23464834010840d08c2155c4018849035a291223bc03f1bd9024609c8090844b08f409cc353050a0c2c23b82250032443c1338138820f162c14f86e7013a041c42887eb09f915be0d489a889fb150431642258c62430423b86e703460a1427e82250a8227642b785b289fb1b9c2aa831888ef0c2c142855508ee418c27e8019242a46fa27ec4770346418c520447786160d4c142858b0c620de400c91e3221e08b41d8835304ce155418c83ed853e150423b81a90906155c4038805105a1c9c2418579133e255c35d82fb0a720fb223bc54108ee13f2318c1a3034918b631a85568b1706a44b345858fda130a18cc30b06a6099c18c87d688ef183423b85850aad15e60d489828adf200c4248a412176288a287c50f15c115162b78def139d0c6690a870e821709e48a5810b02ea0c6216acb77096e0b52282c753218200749128152893b12cc24e41b1a066083c363403b83621f1401d44fd8352255a254c0a70b15023e2b4856b011d127643684b50569107603c91a2853f06a44db4025a05e4614012429b86a61412112c019044a02748318398844b08940d18019053600440158a411066276214dd063034908960d18019144643040d241ab945618ec51f41a5835225120b0c2052359055e2bc899a80572bfc00c802b02c2055c86083af034627844f284790626279c2a280110ffa27320cfd04109fa044c0b7830b06a60dd413c822522e50586015801902c206940d589330e3a43044f289e1053e278a0b0c1a313b900ae00c802b1665055e0d181a9126500ae4f6819f20c625ca00cc1ad00322bfc58981a90c6225ca00cc62d0c8600643168157016a424c5ae8b6f16ae00ac5b04157803218b40d68269168d027e088809f01124312033c54112b625e44bd848300cd006613680190c5a190a00cc64506f20d5c00c91b10e0a199c839910f002a055c85740198c8a18b424e84a9083a0d5c32587a30c920ea40b0838f003105860ad8161017d006600c829b0cfe000a325c357237e1a0433e87a30c920ea40f54649948629944198a5e893b19141ab837903a218b429d818120fa439c05782e302aa02248628075093a0594324429b803219fc14d464986ae46fc34087a3003e299a322c62d035a2d1a321c1a912f905560aa8641a08a43120a5c0750295074e01083c703a518fe17d86d88c6b06a430f462d835a06a431683790ec6471411686310c6918f63f587d92056155a31ac30b0ec60de41d583a912ae1b0c4c182fb039e1942318c379208213dc6c7462d931a418c1ae90c103062ed45cf8bab08f220cc1898ad100220272315c0f101d239348a38eee8c5318ec5d244698a8611a42ab462585f20af2236c57908d91886602863b18490af635d82bc8c3f120c23789a28c3311bc4d240c186be1aa491780c08c27149c88845ff8e1e488a058c1130ea62c2c05880ad09ee02240c9923102d10a5686092070ea5085e13b83470f6a085c3c982948bfb05443d286d68bf709dc1b78654842f1b7c3d987b5059e212410b45f99b5e1a7c080906e858f0c0475540dd80061e3406e41f5824e0b1c6f24137826e48f20f6c1ed1bee3d0c0fa8f2481fb0c8c07e45f7801e002c0a941ef8ad207120f6c1ed03de07ec70241ed9ece07b471d41f38bee17e40f981fd1c0517e67b281f11c6d17de7c88e1103ea3d522e9c5d313a517c64e985d313f517a66f685e88bdf18e47d045ed892e45442614433a4de2ec213fc72d0865043613f810d1f3117a63088a868baf37b455a45d5a05a2cc22e9c1bd138d0336066863b1bca1d6c893430385fe0c0a047c623011d01361b2853d22a601322e8c4c320fe37922e7d1e9230917360de8a708b971e4c3da85368b8b0df483c45c38c361ac22e0c30704f248622dfc7571bc916ee28f8c2e822f0bfc86b410b8216045c01343038606298a2dcc34f188116de29787070ac5111624b84448a9718cc74444658a8e474222ec4650a961172192c325041e33e219dc6bb067516d62378bd68b1702945644319841e162a149c319052516ce0a185568b5f2c3c1dc8b848b531aec53a45a392e60ee44d245858b0a201a2cec6bb14110ef62a083bc88db11b44c945998c1a12447fd45978a862e922c6c9d50c1e28f22c5c37b21dd161e054895c8b0b) (ReplayFast.packedGroup 6 0x150401c81a9052a0a0c34f8daf029a213442781a301de1e543c080d3125d0a560d489b88527016c01c82930e0a49bc14a91b120e6199c07f80a10132068c0b787dd0a7a0084875861b0d62431c29f86930c0627fc511847922ae15fc40187990faa46dc35389c2852b068c12d8293052a016c93780bd0e0a00e46f78c991936137c1a3870506b206a41cc8267046a24cc49b820504ee043c1b78727063d0a5601c828380420a0a149c0390526068c51f42938906008401c825b05260a548d880ff044a0a8626f80f6852b068c4ff425b80721e5c0d18021052a11fc02d829300720aec34e82a101fe439c93d853b0142096c2788a41089a288a12dc5170aae0534401825b14410a861508a408577145c4fe834f0fea21443f5846913e90a86150814c844b145c2a08224852b068c1498039004227fc8d880ff0292272a0d5c1ab13d90a4e01c86308523161c4bf428d834649ca141c1a3035224d213fcc1502862e5212ec301037a178c79683c71f25096e1d0842283ab29fc069c30101a5072e7e585951e99052634e83010bce09fc8db41438d3a0bd42fe40ab840a02aa095c293043504a6161811986d249b2086c49f0aa504163058bf481e70c046d140cf8fea27f202dc1a30072016a060c69f1b5e438425640bb82d2139408f40ab84ee0bcc3c5406784ee0bd4165406192fa06f44ab405580722762020c13d025500e601c806100820ebc02a404180721084020806080ab1d8c1e4404185a608f201cc05500c200e48568021059202ac563804100cd02ae01c8061215a01541d781ad173e2ed403dc4a5174901560308039075e42b407e84e500320e5c0d6854101562ed2020c47915c100e601c8055028500e60d4823d00aa02f401c80610042267c02081970a6a1c147458679238d019e2a0871915f1015601c823d24de00840d480418a8225f44dc851b0c321c6201cc039008201841d7806700aa06b45d94067835a2b4202ac48300c20ebc2aa90ad0e2218bc2cc81ad173d01060d48039056e15044b389b7134a267c28c8197081e183416084248073018401c83af01fa09ba01cc1a9047a09b401c80610a6615544c1813d2076479c184810d0a06034406782a700aa0ecc0b484e51ede12e201cc1a90072010406089b880830084033403984da008425e82bb017608f41ac897d02320de403086a50d421b843618533094205c42aa824122aa0524862819501a2033c281805500f6003c07980b7075a185c37980411e363d3c78585b104a604a401c81051eee1cec32381d5037a259a03dcee3067e01ec272825d04b6048c2fa85d88293008415d80bb047a0d641bc86e100c205c42aa813502923b8c1d9833f0396093c81941cb86b213940af8493221e1bcc25b40bb897a0aec3618061004215541418019051a08f41bc8359218a04646a380bb066e448c0e582910a66139425a84b885231554272849308e63c04001829120050a361418019057612f4361823d06f20d6419b80bb039604640ac855509ca124c239815f00060a348014119857608ba05dc533001a04641d980bb18c90a0e299855506fe0a0c0ca81910a020344067805509ca12ec1d980811b4e0c8c37e87131d3e0e3c0b4428386fe1b8415d8171027604d411e8359052a0204044820f067e0a0c836429586fe14cc0b88119076612ec280849903631a44819414986fe05c409a808901023b8c0d841398c7a20fa048c69d200501860308149052a024460a8aeb17d220cc5954091812201840a48295036a46c407f91e723ca03dc2a09073014200640378be916562e2409c847904ee0dbc35d82f50aae4314397880082732bac5958b8902722eaa14ac295029200640308c1517ee146c2a1846f0e310a560308149035a2eac121d26f04d9060623c85b48293018404880fd0042041c60a8aeb17ee12945f4410781fa0dfc0b886e1236214f40418365021233e4107833f1dc6041a07ec18101fa04d41e5808881fb0dfc15381950212074428080fc80c3024403081ad02921d8c8f283f1173e2b4458981b510662ed20a4c061012203dc2a081490032090c28b8143052a155c0a6880315f22fd43be8347040a02a410d81bd156d090e048806101ee46c407f81490032150428b8143044b08942ab4149892e150428b80210286155c40088030efa1f9c1218149029a2be45fa8c05068e02a42078ab7037a086c18d831d08c905260108ac716ba2d5c0a48b7084870dfc0b886e1236214f4041836501fe33e4255820f0d260cfc083c7dd067219dc18840618a2e0244010853b035a018425e876323c647ac083859715a22e941908b750d3a0d1c237902504ee0bd42ab80ff0b0101860d680910a76145c01080f7077a125c1788019062e0b8487380ff00c23014334846f04850c5e01082f10032145c8d880ff062e200c2ab848308de300c9378ba4862f1f9c33442f188620c5c5a382e1976a0f3c5d24295964e0f3c59942259a0219a209cc20506820bc42e5853705c21ed4349877d0c6e0ce2087c69d0271041e5a3876316c902462b781a9012208f43b189ac8123024408389950042150411e899f044a043c1ac82350e0a09b2112c5410042043c00c80bd097a1b0c1178197052a1c1474e4091820e02f42aa83f101220f0c210822d0822099c929409187e20ef40838021047a089408783f1077a)) (q (ReplayFast.packedGroup 6 0x1e8c09088471b5e2ba43008aa4824300442a4816d0dbe1d543c381f51c02031c0c68121048a0b3c1028af4844300449164117844e045c11080190f1e03fc1d7806d1655089e08b8221075e006411e8019044e1e3c07f83a701420ebc0368aeb040a1a6c3ac4227875e089c11ecc13046308243c74227816a1e3c07f806d075e08c45f44221822e00641379093175614c41b09025041303fc036411780220064373800480d300443de8daf0a4a2f9200cc069022e00620fac011166101a600c806903cf0684520406983ce01a400c80af0e06379c856907321d6028430181a1144628ac4ec8a33081e119c2dd8f4083cf00640ebc0110333068451d406980d229040d0801880d300640348117834227b2034c019034246c407f90ad06d60d045198a3f022e1a743d987b902521e1c845882d1456151c31d80cb08e20f9c0cc8657048e416c32c820908be17742c4861500d2208c0eb418581920612066c5cd159502be38186ee8033004400c80af06ae0ebc05a81e715f2308c5208b33182a031c0668709046a17445ca40cd94822ccc1b98c2503ea08d460280cd172907d60088c2514822ccc0638c1518460a14319869d09ce15845ea848101b23b620f3c0b5048506b60d6847108d62f4a0d6cc0309022f12057cbb5002200641b28bb104be02d4057845104dd06a65c781a3818e17420c2c49708ce147c0f38319194e122c16140938022300200ec0110401006600880190a8e03640498357075e061400e8c2314822fd460a81f70e1205b4207851f092e330411a87ab0b7e2e5200ec3af01b2151c5208b3317ea309460a81f701b605b4310801c830b0d5c06c8285097a41cc8d891ef02120614382832f046a070c912815303ee3aec75381a3024e016a0d1cacd037a29d20c2c3af01b20614383882700ae25448d941858022036c2488c211dae2cc2049cbb501b241cc85680a10126053438190eb0c06284c5d58b9f03ee125c28f84671982079a0a6c0111761024e06c854714262c4c5d58b9f176607dc06d816d0c52007624b851f081e066465d8092803300640a68ba5180a0d5c25e90730e0a06d400e9225046a054c0fb8a2b170a049c7534181802228ec5989203156a2e4406381f4829b05341978c04829b2e8c09cc0111bce2ec200cc019174a04e41d78bf6827330141d78285236203fc182801118422fc45988af50a3e0d1c10282210efe1fa4334406f80222e8200cc01921262fda00ccba5180a00645158143170900860088b91028628ea00cc011092e46c48e5867501fe30845f88ab50d26147c3f0841e802306b40d48021029a098c0a6802100de04e4134861f0042061428d86e70022027415d80188273053403786e70042004404e9093087a02d40d181390032089c07f806d0302146c373802100220d22118c30f17ed089e15f927a8347008405a806f0346089c23c8a22844f068c01080b51446068c0109093146600843738011062602720a6c06f131a00840a6827b0346284a0a6c021016a424c3738011013a068c5098bab173e006423c814c844b10643744157875e0c2417485cf0ce904e613d802080df01bc09c8337047904e609c8337176904e609c832f004104e68d880ff0042424c831837100222eac5a38231044a03da037c1a30aaa01bc5da89b9184a290414a848306e20ebc3b18b3301b60b245fa8c15092230141de80f70c420ee424b8d85081e360c049406f834601bc11e829f0c6a251401089570bc6055c6f88693134a04e44c18e95107a20b432c863b04c625ca09cc763135a1504010895704c6479c4b98019018618ec09c841e82af08f40d189450ec626b42a08157133e155c400908b004208f413185a280df01bc1a780f680df0dc411383970a8246c407f8021075e418c037831104f60adc00c85571002422c1cc83ab044a304a1d5c54100de155c40287270d76089431f8aaa87332e4c2d78b808623068c188422786e20e5c25e91b101fe0d94839816f034600841d7906302120c241ca82270cea050426b91e90d7e0ba40a5831194660c4411289fe872f068c5d98a13004209ec1b88ba516262e7c23187db077105362a0814c86770cec4f54371816a00821a7c01100410d2615d809c8677032c0638a28866f09a4010431f845e26b218ec3570469061e35783f7030d0c6e61f8a0319d90c6676d8ea309823b3a18bced503f23b02188c48308f2287a17cc4a905210bc613b8205037a073c1798cf1237102ae1a380aa80b7016c4ec42e18d762dd212bd09d04ae01dc0c841938112064a169c6df0d3e1fda161c3a10f2d0186030896685830be459d42bb8a821c620fac27705e607d214ac2630041030629080c081e706f40794293860e0ec2085c307021507d61b881f4851b0d242fc42838a421112119c37d0465096e14690da82330d0408c416186de058208bc341022d00ae0158afc84730fe411c4233860e0eaa0cec6e3033906961a08232819f25cc31d89a48043068c010405b837a272a01cc5e70602115a010c05b004200e41d781a48043068c0104055860237ea010c0550346008401c8a328043096c26f829300b600e4010809d0a820a0c14a80cf00da05340d180ff08de11e4873853b1431033e1a781a30a82145c0678699109a21443f487eb209e155c07f847921ce14ec4f9429583462902141c293013a) (ReplayFast.packedGroup 6 0xae015869b003203cc08a814d00560bfc07e826502ae00441a581a1138e174c02a8a1509ca28bc2f58daf062a467a0abc0110342274a08ac02b0d3600440a6802b022a045c17f8bf10253183c05482372175045e0088af4822b004400c814d005609ec3c882ff068a14945f840f380560044373824880ab03cc02a87791081041e38a801c8057004400c819904f6041c6114019803200ac8e68aff016300ac00c80b1022a0ebc0a391cd022e1e3c07f83a701420d5c8e682350e120ebc5b08b6f0d32148414185710fd22b1c42680b50dd218245ab4115805602c400c8115239a051c1d7811681c7058c071411793fe2d840d18b3a822b47348e58b70816300ac8e6801902da36b408b80b102ae0454094415796c2189459d4117803200ac0b691cd022e2dc401591cd02ae09ba08bc019005647345b8802b00ba05b42a78751015a432c1988017212602d425e8531239a05bc2248116816300ac00c80b082db00ac00c80b1005600648e68155834227fa058d1cd168d0226870828280d3004451c81a102a900ae008801900d200ac831875320821c7459784f7165202244f4903b161218949008b10811300448318b2f0e3a2ca434c86df208214548608b1d0ea602840b6854903422c440cf8b090ba217b426180e90fde108c424822480d3004400c8069011205dc373818106f2077c86087532082471418584f70e1602c48ce867d2382451c95c85d6830312f400c806901121b0c11081770dce1c3c0ef826b0022410427b8753087a02b40c991c124063dda0bbc0110032077c8318c228113004481d84f720822daa034c011003201a404483af02ee1d4c18590c1022606a437384bd0d86088400282690a0a35fc04892571d4a18144e34177802205dc5af4089835206040608088835300440e8817720c606a451c40698022006403486e703320d5c11a870b04d217045b54199802206640a6406980d2077c0cfc19f0b81077e0088b6a830300440c041d1802201a41d78b5f20c63032034c15500d200440d09063147106060c0835d034a06840c18a2e834b00445d34181802201a45a1417780222cdc0d189fa82ab00445d790631685030600881a1140e34ec15e40898022283c0d18b7280d300446c6401982aa05dc00c808900d236b409480ff022a03020bbc01900d2051c0aa8129022a2eaa0aac01900d20224104812882730c8467741298a62153c82e8453204903061a5869b02522e2205fc06b05c5027e0088b90812300445bf8833159501a600880890dce006414284bd01220e0c38780690d8608848bd830d1f4501a61c18069212609aa034c011207613dc1c186e7050a18e41358011050a0d84812830301fe069405a909300d102460088089013e1b9c00c8285097a05341d786330c72024436182210752480c7b9409180220ebc1ab8285027a479c11a903b04d219dc33e8681017e13dc3d180ff20f633bc3208769096e07b41cf80c1154902260448b33003202440a38dad011246c485680ff16260d045958b0f0d3a04a2048c0111662022600c80891b5a04e40bb81550912139c27182850c6612f43618b95180a2f5460a86bb08d602420aac0190112055409c818106d60d046d684bd0d86153c57c8b9517ea1aec1028277180a151c2078459050a18cc60a84970d3a147c6dd8dbd0f5d06062988dad06c2424c81282850c6612f43618b95182a0bfc35d869d02ca3e7a0bbc089027200640a3870d03be139c13780b5091d04e600c8147050a055c09c4155811200640a3828502aa2ed40abc5310a9e05bc856907323de1c0c6f381df0fba10ac8754155803202246d6814705c212f43618285029604e609c80b504dd052e38684e30c66112c81141398032051c13791b1021241cc85685310dc212f42a7828502de11240568117882a144c24f868b0ce9022600881171846004400c90ad070604841a08285097a022409c822122f6435c3db872700223ad46074139a36203fc83990ad06ca1b841a0828502de0df409e91e7215e01d40da861d239220bc34991e922da461419f82e904ea0bbc09c4089802246c407f90ad0a7a0e0c0908341050a12f41b1869323d204a48c28b9100220e0c090853d06c61a4c8f79073015a02248d88109072a03fc1a0828506fa052c176830304ea04e60bb90d68243004430341178032027c0088c230022045c21991b106ca14f4677814d06f21c1421c41178a7a197409c409f80320a1425e809f04d9025e83983650a7a05bc04b409f802208048f0800501b648dc1b281d123de41cc8d88713016a02b41ca809f092202240aa807502ae1b0c1108e4701e23ffa00cc121022e159400c834b05fe06041cd838509d61ecc84584e503ee28ac17e8a168303159417f85eb146504860d0811783020ebc08b82271465045e0908181022e0ebc14280190dce18cc06c822708aa1a6c3848eec844f00640c0823102410606509812109c62c4c08b8121003206043738285089618cc063828b091203642738ed90f2e11ac5d24181a1262eac00c81210a42125c2988361204a03fc05a854902da2e7c169840f1749048608b814d00220a1400c8269075e1b9c31c812113d228bc4e98205232a287429d820921cd048600c826902420602066c0110199063600880c9018e2c8a090c011075e0a1437386330c720d5c1a583750612)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc31986391c96404c05791eb23c60d9c07580f11d3640140798fcb07c601545cb40afa026392c3cb83e30f5a07ec0e5409980222b3c8968bae80fb01ec011801301ee136c05780d280f7008c387404f818206840624023a36205948d88163009201f43ee90eb0c0642b48f4869301f2013c83980a1236203fc00e86ef244a123484d8099004601ea04cc0110c222e5c56a9043169501f685680f9009e46c4084804920e60d9400980f700fa47ac8f2813f0e2606d430e91c905c648d403b868105a901f68d88163002603dc02491b1021203e4856804f23de0134839853d0dc205bc05787970c2205f404c802700fa37b404140f980260a82079c4351d5101560088ad516962f3c02a8b7881a7004431985ee818b004456792591685030600885f0815f00441818b43060229ea044c01117a101ee0088b9705fe2d2a024c01904c6004c07b84dd0091017602e8aa90d36298202ec6990d3a2992024c01100320ebc02e86390c66004c07b84df04d2044405a801301ee1d8c1d7804880bb004400c832f016a004c07b91b109be12540b180630bea48dc06d8e3901e23fba024c011076e125403185f51fe23efc3cb83d307c23f749078e3a8057004c010c4dd01ed006600980f709ba00441b08183003218cc31c801301ee053438781a1021a47ac8bd830d1f41006683980ad06c2060c224801301ee02d40a6841503ae004411f91b1021241cc1ca80b506c2060c062853d02de47ac2a891e522f6431c03b807500d6137c358816505ae16b42f4401380260064010826706ee471483191cd0e15008600991cd0032090425e802100560174860875306fe41042e084f7206644448a3811d0092048432682210d861c3c31590071f9a39347a7848d0b360f4433f8253202a0f147bb405d802200ac0108013239a0a1403490c10e3a170402e81a1034a2e7456781bf0d32161445d405d8022283c0608a2e8057008400991cd003209940834021a0c6004e00c80210056004c02e80b500f61e3c07f83af16e22b1c5b0808923e5017600c8021002601ec133802b00ba299c5b88b5716de2b1c2f185b880bb006413180138026006407e802b13fe0684069401380560084009805d01e606845b88b5713fe2b1c0948dad05810176009802b015e00ac0098abd167a02a400c802101f212f409290ad236241cc38180c5036a27c45a08109244a017487584e7167e427436181530c06061207cc02b0042006406980f30e1a055c0aa40f38056008400c812502a9034e0158b46802700ac0108019002605545a340af968a2cf459f84a5157901b62a7833c80bb0dec0b78365215a46c48f787dd21d604242d286b105020ff4107802702ca452a015c02b075e0064010807b0f1e03fc0a3805d015e0d2c34d806d171228cc13b82f5052e0542057c27f148101ee3c783770e0e198a02ec78f01fe0ebc13391cb04c60c24319805d0d3601b46098aab04ba2baa02ecc25156e30540798af88057017400c8021005601ec05784e305fe034c13d80fd01f20da43128aeb21562fa207ccacd02522e02069ca090c4a28ca057c0210032138c0578b9501f23052057c125023101ee0d0802b8032017401580af142609ec07e8ad100f62e7a057cb7504ee0bd416580c9174900ae010802b00ba0b8425e86c3176a14c41b28de7236202bc3818cef21d619e4071405d80ba008401584e3021e00840d0869b1b5a14c4519806d0bbe03fc426884f20ba40943ca878101420d844ec80d31395043e00c802106f6043c6d681e680bb008408a84e30d360d2c298805d17562b4403687f501fe2134427905d0f2a1e0405081d4822b0064010802b06f62ed4087c53102de0d948568de7015e1c0c192819d0fba170c875402b803200840a186e70e1a055c08a802b02961aec0878a0882af03f41df410f97260db408788a31712424c566414b804212f401586c302861b9c386869b2046138c3194143822a12f401586c30042006417f81430e1a06845ca86bb1f460e9452041438032049485681a10233282407c8a32822b00ac17084bd0d86008400c814b024a284c8568b7502862eaa087c36d071103e60878f6d023100ae08a802109c600ac6d68157147e28cc2ef84bf01f1055e0d081158042138c0158bb30a620174568821d14fd01761b0902501fe01b45d5402b804236b402e8a3f00ba00ac0108dad022a29048d880ff13b2272c0798a32822b00641bd8dad0a6205bc1b0820b016a409407f8a3305fe1a7407c88370f261f9c924866904ea147c1728a2081f31a7420f89ca80bb0684015c02b215a2ed2015c273004214c400c805d06c240945da84bd02de0dec1b0820b07fa19d48f486bf02ca20d2010c1df005600641338020812f0044611408380222ad2010c0f9010600640158377075e025c07e8020821b004451d402180220084607409780220804953870b012e46c207cc01904c600aa041c0190056020c3738357242a08d2041c01100560064133830904c60ebc08a91b101fe03e40418a3713a628bc07989c681f300ac8d8810920e60c2429e8357046a006413392a7075e12f40b78189021a03e421d410d80560ebc00c835704c608d40c490732362042429e8267254e12f40b7832519f2135c04c810c822b00445598af3183e18e4319825c81e71a741d1405586960e141a284ed042d) (ReplayFast.packedGroup 6 0xbfc8d88013021203dc0a281dd04460fcc06085e31e2202fc0c58ec2817f41cc12981b5017e37b20a3c6e103ce050c1618b6f02960bfc8d883af002603fc0a382450292137c3cb414b83ce052c12d80a523ce04f47349123008e0a220c0c267024a178c133808f030206141f886c304423e542fa809308e210147c7418584ce023c0c085e3030a01f20d2c209033606920d8c0c1033606940de819e830b004c07b84df0f2e17d4240818389263e1a0c0c2fb013d05fe0c282ff0395050e0859172811f099c171400784ce0b8c1338263011e1e3435783c707ee280c251801d071a1e8c003814302fe079c0a58b6f014a060408081470a12487415d417f8f1a128c0a18a0307ee0f1c0dd817f0c160af40d282270a12075c146869f0dfe04040fe8f0282ff1e342518143078e05fc10582270e0214d472181d682ff1e34251814314060fdc1e386af0c1a05fc10e82bb052e1424052825f020206067338e6103fa37220bfc2df0e02089429a82750d3a09720a1c18103a21834305818305be06a2003c26704c6023c50183c70d5e1e340a1818104ce0074131808f0d5e1e341c68a03000e0f1c0a184a302fe06a416f824b0305050e0a181f2800f1e340968a0307ee0f1c00381d103e605a48b2824d05b505fe37387a314060f1c3c681bb02fe07cc10f818482ff1e3450186af0287094c115408f84ce00140bf835304c621b41338377055a06c40c081e70296096c052808f092202f40a882931cee0bec0a141b1855a06c420b80bd022e092e23d84170c1a02a412541b190da0ac408e808f82e2001c047853905be1d14223829d0a0606c2158c2ad00f9096611f819b034505fe4f7886b037605fa10fc0a5043e1df43c0882b109e1fec0d48d0f02ed05fe3018267024a0d4c0bf8263010601ec08b8093014a11c410f87850cb504ae3a7874d0f021e5409541ef846a0c2419185c483730d0c052896a824f065c052899e820b143c093860d0209049e2bd8bf2823f257c305899c80ff159c4e7860b144101de2c68a1e80a325942be899a805305c4014807f0616047c12982670bea049c83a879700ee01ac028411f99ea05c40148797023e01fc13385f5061607bc83a800b064e13742719179201206e402e809d1ae208b61e08aa283df059c3b3411f84a601fc01482670bea0c2c26e816719620144131807703de0f32028ccb100a21d9a03fc32706ee01fc1c8856104ce01fc014849280ff41d4133806b00ee01d4039802902de01fc1318e0a80ff0cd40058173064e05bc28384ff04c601fc09384e30ac605a42fa811f04b20ac48bc90290459096643684f5045b43445258c811501049e0b78171010b06140cd81ca805305cc0ba816f04a6096413182671946009c891807300520e3c273801c805305d40b9802704ce098c19a8241229600a203fc07f0e4a322a014c17302ea022c19381710fae137c273822d06060c3c01480eb010a049c639430f87a20c0c01480eb061d00a628884ff00523144301849107f2111a187cc7918fa324c2de884a8607118407780f1185600a4301921682cb05948d842ff8ec60b5a17ec26900390bd608e81171066025a177c11d022e024c252809685db03ac74242e59ba203bc71742e3871e007216bc01301ed05b613180db00223e2a0a8d11902da119c0a842a1829a0a840a682d705fe077a16bc14d05de069c03d827984f2004c089835d0e3a418c07b91730d120514174816909be37ca16ac27905261712169d02f22890b3e201804522e9049e0df8127039500460089236859700442ea42c98022480a002c0110009018e0088062858700445b342c1802218e215fc01124a90af60088cfc857700445f742b780224602150c0111ac50a7e00889e8852f00444d8429580222f6a145c01113010a0e0088b36850300445bc427f80222e3a13ac01117c909be0088b8684bf00446064249802226aa122c011182d090e0088940847f004450e423d8022281a11bc01113f508c60088b9c844f0044560422580222d4210ec01116d1085e0088aca8417004457942098022274a103c01115c908060088ade83f7004456741e780222bc20ebc01115d107560088a6283a3004452741cb8022271a0dfc01114e106a60088ab2834b00444b141a3802226620cfc01112ed064e0088aa4830b00444a9418380222a520c0c011156105de0088bfe82db00445fe4157802226820aac0111705054e008896e82a300445f6414b802226ba0a3c0111815050e0088b8c827f00445134139802228e2092c011184104760088bf0823313842644115928a069c509410f817244ca083c5312082008a079d0410031029e053894701522532053c0a5014e2922038c0710799034e00883ee818b00442388bc0815f00444d981a7176101f60088a3b033626ca03dc0111365015600980f723ca04e48f1404f809e27dc34c89fc809f1a6c2684023802603dc26e8049002603dc011807b00fa015426d8011009e47ac8bd830d01a5013e00882070c6618e40278f4c80fb058c8d8407b8046004c07b807b00aa136c008801d0c6618e472580110c7218cc078867f200901ee01190ad01f201ec3ee91e9006613ba03dc02300f60ce4337871280f7008c07c90ad23d219f42774055804619f4389402380fa059c00980f709b6004403d80f900fa0bbc01180490026)) (q (ReplayFast.packedGroup 6 0xa140a681a100d2050c10482a10251004e0088013013a1d4c8f283f10c25024604880cd00220244069818b013212940d381568123004408b809104b20014419813881230c2c0088763000a090404b8233075202443618221014504c68b18004824f20cc0024125824e2b8207ec5e1011103468f4909a8167169c86f406f87820222036c69908f900de05983f1006e022424380fd00da1b0c110819d00de099c387830d200e09940a280f101d2448c0ad8dde816700dc04480b309ce099c057406f84ce0a8409240418dce013201bc13104a6099c13280d107a20dfc07e803700da153c8f1852d0912040c84e8421032a158c758815d0cfa01ec436804b1bda08b40208e2301de3732020c01f01e23f5a00fc31f034e007a01bc0fd0262099c068837f23c60674326804d07a2427401b82210d861c3c7f583c10082069c03741318c9a0dfc0c19071009a1b9c13382a104421b0c38781251dde03940c8815b1c99049611085fe822705d47648ecf07aa3b52047c86d24cd01ee206808f011100461af86e102a20044183837d188a479c09e809b214a060406b401180220014373812480231b9c02681310482051c373804d0c9a418c08982210d86045c03d80a5030a054c06d80110a4e448c74c415381b600447744151a0c601f20a3d06300fa1b9c3b191eb024b04c402640c587420222045c16502a50226044808b173102ee3738359046a0132045c7970ec6022a044c089034e2642044c383020e0222045c0bb0f2e022417f81d906f226445ea808b04d21c241948ad709c647145de8bc90e522d32045c0891b5a2dec5e98a8d0d8617d404582fb0bc63e541c79014817702ec83289908177004c5e5409f93ca066c4b6409389823f3a00cd1cd0031022e5e586bb16f5018e0d48301043900e6041806302260bf41aa81690ec600e404f830904c6479c00282690186490429381250022022c00a80bb039a079412385690f0e072441491090c06312404940bba3ce149c920808b002a04f405d82e9028e4424203840b09aa03120a3c149039103160a881ea813f098c04f81690752031417981f505fa073c1c782690022051a01cc039018b044c0ef403982d20bf401c830904c6479c13480db0022149c74f812509260314841816d1c6207f47f7403982d20bf43b18063031a0a0401c81550bce1c1423586c3044217d42498ff2831b0bcc0028241039e0ea4361822106a100e6140827f05160d2c294803882d3018c03e41138106044c13481248227018c1858263022605a432682cb01b601f43b183a902761b0c11090c500d606ba0c2c0cb0125044e089816980c6098c119807c8227098c0f0806304c60c2c03e809f0592020c3b182fb0d8608847ac4111813e07d4051c6050105018e08882ff016a0bf4024801302261d4c185826301ee02b453c80a309be009c0b4806b04d2420c248806302a204fc76a415386b246ba0a3c0db1ead05161bf8195054e140486640ab828e2dba054c28b039e054a026c097024a068c0198269024a025c0d18033030a0124057403381060614054853d004641ec8d8804d0066099c912816503c2058c6f640a9830a02f405480ab028903360c681fa81571c141ac8267000a1bec055910f0ec60ea416282211cea39bc0e780cd050502ae0d282bf036231d40e98243051602ac0cf41d3840a066c1a6823d046e06d610d87310ef5061683181850e0a47141bc807c8347049404b819d833a49bc0a2419da4de06120c6c1a712cd04fe0c6829f019604fa0c5c231034e068a0c2d063015d04e614b819b027102a60cb80a90401060e2a8839283030ccc73d417d9bfa048c6eb417b860e09e20bac1751d960f4c768417587be0f6476341738b3a28d20a5c69d134d05262b6928c828f1a6c34e8c1080731a6c01c86ec828b008c057412b868e04ac0bd41438462068411f41378ea6008a054c0a9014a068a093c215024d04ce37e9087033a0d6a017c623005d04c6326812082330fd487d408f811e10240f482a8821316a455740c18816420a05fc1191cd502de0be91ce811f102404783e107a63892047ce1b07b63e9a046d009076e203416f408189f64322023c5691a5901060ab83c1049100a631d8b84803f0b845d6401d8a9a1c24296823a8037074c501801a800f08f40cd828a800b07d400382670009001e0fa80830302007c1338007011e00741c686e10602050c0ef401f8302099c00e838d011e001c131814704ce0074370838d011e001c1318377028602fc00f8029008203048f38253010237b40468063018a060a020c08f04ce17d4020808d080a1d2a020c267003a17d41bb808f071a1b84014800702860104045820f008d022e013808b028202ea023c6e106ee05d419f91410266020403e404184a6348c904824d03b6167c8af8026805305cc1738251026d007e133801d000e023c370838d028602fc13181092312099c00e85f504c602f429c86e1071a023c00383770052007c05b8175041e104c0208131080610fc6918884808317d40a180bb05b64504130401fa3ce02f40a18047007e05a4202801f1a46093468382da803f007c0d880e91d5500a6003808f0dc2099c00e838d0286098c1bb824f0052025489184d7067e022c0238169008201f2084c0c123ce094c23b91228183178c0d88f2a817f023c003826704c6) (ReplayFast.packedGroup 6 0x134031808500ee099c142800718ba078403a8e0b20a203743408487010e37e2003c1a50d360d2c003836f05e1022e002808506961b7c29d83af21ce41f407f80a101160c042fd8299162e085a045c2850581021614282bf0a760d5c1d781870c660b04685407d80ee018c026828504d2099c17f83a900fa05ac054831b19da03ac3578c7680fb09a408b82ff00ee018c010804d06961b7c002826700fa02a4145836f04ee0bcc398871f0ee61dec3c481ff2376037c0b0407d800a0adc02680210696001436f8063014a086c3bd87310f061cac332826f0a521dfc3ba8077050e139404380fb040501de0318021009a0d2c36f8005002609a40e8820500ee0624019817f037e05ac05281b480ef008413481cb000a031c031804d050a004c93782670d36021429d8357075e061c31980d91d6d018e031808280670de417f826904ce00ca031c269009a06f408b404d8026013486081de809b077c133807d06161d8c16a82210d860ea40884021802649bc010821d21820132010c269002649bc10581a9000a0a140de8347004246ec3bf8795009a0ebc8b580630582405a026c26704d2004c937864d009a0dd409c8033a076479c0f78d470a4e13dc89186811a9d008605080a520fa0a5a009c0210026001413482f48043004c32687050175004e009837904d2029c0108197017a1c240ec808b0e2e14ac01984e702a6471404f40338026022c0538269004202f40cb803300ee373c27381528117004c0ec870906f2471427186330e120de433f854f1d62040c3e7403382ba49da009c0c3011603dc065803304d2029c0108197017a099c02c80131c9d022e06580c304d2029c0108197017a099c06c80590116371a065c0c30e1209a40538021032e02f403b8dd304d2032c009ca0304d2004a07bc26709ce4122065c03304d2029c0108197017a030c3848e708187008403e409f80ba152a019c03304d2029c010819704ce036402c808504d202f43848e5e8117016406c8197017a027c72c867f0916022c72d409f88ce2a8a045c48d027a055472b8e5509c613741084033811600cc03b8269014e00840cb80bd04ce139c0a980c30cfe19cc6e7882709c6058c0348013013e18cc22040c3814e00cc38484e7004209a40cb80bd01f63a4a045c03300ee09a40538021032e02f413384e7011619fc06c80c3018e371c72d816703f2394a061c03309c600cc13380a704d2008405e819700ee139c0458679104e19fc13480a70042065c05e801301f6013c3198e8e8117054c6e784e32092017c72c8e7d018e0314519407789ce021a019c269002201dc010c0cb06ae029c134864d00420ebc008803303a2064c0ea841b009a06a4382823480670d5c134802100221e8c1d780c3014e00cc1ba830901160b0431982071066087403182dc806709a400880a70c9a013401982c123ae081a061c0c30196008404140c38186032e015800481870bfc13380d9014e09a405883af01ee008400880c306ea022c17740c38196193402681b3042e075c11381cf05e61a7c06184df010d030e0618c5d03c647a46ee40c39bae059c75e40a7823a04ac134802101862534053810103362702080ca8f129a09a405e84e70e12099c27188a924ee07643b1813506f2095c5488527013a471493e806f14be040473140c382561c2401084e704d2099c043818b1b5a138c454927703b21d8c09a837904ae0ea40618527013a471493e8e9f038605e4037899315b22df45eb8bdf169e05ac1a6836f0d3e0bc20bcc0bd1bc637340be8179039e0a420c5ca23025600840cd899e804302c4010412b84ce0014095802b12d504ae133826915720294002870914a6066c4f08dad09c60de45818b1b238a148c57d81bd02020bcc0954185986e09ca0bbc177125d056e0cd815a811f069c0474183811e068449d4181930e068449e417582ea03ec0cd81778342252a0bac0fb137e069c497416d824e046c7db41698342066c4c6416581f603f44e4415b834e28320abc383015d02262f2808882ab0f8c0444087810e02220a9c475011105462358088828f1204044414587c202220a1c3df011104f61ee808882530f6c044412787b20222092c3d70111046e1ea808882270f4c044410d87ca022207dc5e70111034e0cb812480d30ffc03440b1848202c2066c4d301f5028e2d082ce8133083419d4097812e3b540728e2c812f03c46ec40919312066c508408f9416066c4c2407f80e6474a020c7130e1e1934020407783620212034c4e31e51016602c84cb1375016606380c914a9011e03f8076802700448e680bd06161c241a98267072208d4887832b0026011c034808f012219e402c882707d6113a047c08f012e26ec17d89da812f295c17d819b12d1023e06c8e5280d327840cd896a808f06e40cb8ab88027004438484e706a60c2c1c8832b011e0224887823504ce473402388270ce619e406c806900260b3408940698022473406385450121011e008835306161c241c8832b221e08d413391cd008e01a40fb8012812300448e680bd0122058c748409181d203946e740698e120d4c185910f04ce0362009c0bd1cbe0be405381cf0025011e0f192570236011a009c0bd1ca23af417d80a68023045c08e801300d20244008817b024e0014026845d02ed004e0488013021901a604880130022))) (q (q (ReplayFast.packedGroup 6 0x26400681291c7d00467fa8fd9027a38d2006c1270131002603b80090226050c7c140099efa049c7bc400780120034003801101b232b4025801905da04a40768e7e8033006472280070012316c0068011025a037c172804b00c500660038009002200348a7804b05c900360048007001a389c71781271c6d0036006810d02523f6a006cfed027a3f42004c007025a002400c811b001a10d401e80eb1cfd00f609e80eb1d1900d605f800d815a037406b80d9076a0edc2b6856b001a003c20a849f00a900660038091001203ac1fd80b11d2d00260588e44800f001c0048019016239140aa80b1201500660048007013e0282004d08324d6038c2e482b9214204b41158009098a02d42fa8009002a015405f84150ad617ca004c0a7011202e2003c16d000e3ef400c8145000e3ef42e482b91d9a00240738fb28033001c0b58fbd01ae49aa004c0071c3a38dc2d0926b2142002c00c9174800f058470e816b000e00641098df50b1e133c6f584cd001213140718c5b0bb604b42178dd1212e00d4701803d00ca1dac3af81c1050a1b2c720917901a1001e00384b302ea39020b0c16d02c105d635a92c082db035c06c800781f242742b4800682d7036406b8210802f427489b8017222d05860868fb301623f1a08dc11b1f7a387409e8fa8823705840aa811b1c4d017e200805e82d305a409381431de905a677e81131df1025604a811b027a387a03fc07f1c5204347eb4145817e17d202dcfcd1fd60494726405980b2016c0a281291f5905967f3807f202102667f0810d1c5501b60368098812302c404841619fb6049471b415b816205360a68fe11f5e055471541578a1a142c0ab414d829a046c09e8e2082af12c442a414f80de001202ac0550a25053671f81251f85052e16b801f028f03a408a413f803e3f248088143200504e609c813f0286044c7ee413f9f56049c7df412b82563bfa09ccff102da3f5209bcfd71fe6046c7dc4131820e0452010c0fd004104ae77d811b1ded048616b811582d20452011c17500060182002c023000902ee05d8004823f456c002407d80fa001200ec01d000901a60348004823b0e74002411783b20012040c0810009041e0838004822316dc0024103829e0012080c103000903fe93b800480af015c00240fb9152001207ccccd000903de8e5800481e7209c00240f1860a0012074cdad00090396892800481c7153400240df8ab6001206ec55900090366271800481af137400240cb8e060012064c54f0009031e3838004817f122400240b58ac60012058c561000902be2af8004815b157400240a78a620012047c52f0009022629680048107020c0448e33028638f2044c155028a3fca041cfc11c3e04347dc407f824e04f4719407587d2110a039c177034e29fa033c4e70009015600284e7000100ae015800480733c4c7e084c11f4d006626c8005800a00e400c404d811e060a024c05d011202aa020c0a700e9008e71584e300463f6408680a71fc232b402580ed1d01008e715802b01ca03ac7698e81009a3ebc0aa91831fc100660018130800b02bc0cc800505fe4304011400585fe001400c853100a9004605880be800b001417f8010800b031c04180b505fe012416b827b026e03cc8f2817b0aa202b427c81210082019c06b807f09be1a1403980048107020c063c2ff003102ee296874680a3051c05d404780a2066c02340a9815238c203ac0751f7502fe05f8fb2815302a47da40c382b6060205fcfd1024a38ba05dc15317e502c6058811302523872058cfa9028a389a054c125028a3f4a053c0a7022604a471040a79c5605147d740a586f61e9c87b911a81433fb40a28e36813f050c0aa8e2e8133052c4bd40959c5205547d640919c8a3f940928fc681173f7c7e081251c79014e02981091b3901f62a7807b23e201f475840338066306a042cf8f1c2604a47c2405180a2259c306811e80fb02fc1da84370b563c8203bcf871ef6046c7c040759c6a04947ec406780ce1232039c4f302a20a52033c00301f2122c0a6848b02ad00de04a80d7006e0352031c255195901860b280fb01fa066c4aa402181220684010405b9c3e044c71440599f723f5c0928e32809b012c21a91068023008c860801080270bac00940338d762e4a010c1a71285007606c80d700e649da009c7a705d1001e0059174800b03ec7fa4003800e004c002848906521c24937826904ce139c26e808101b2138c0108003003a07dc4e58a2b13fe0544185923f05a60c5a00ec2670026001438483290912137413480810042000c06c926f013a00ac0cd801c804321b48ac886b0f3500760dd806106a60c2c14d91c50d8608bc19580e3055d001e009800509120ca4937826904ce0a146c98007003a139c26e802b0006036401084e30c66066c4b3869b037a3b640a8894e8043031c02c80c9037a2aea001c0d9000500760098269000a12241428d930652099c00e80d900b6000e00183bb01e203a46ea400780260014194870924de099c00e809d013229040cd8067000e2c3418e8970800f02c44dc400584d200140038205022d001e1338269002601341428077000e00cc03a830900c6036409f82c6800f01dc0318021009a0a14009926f04d2099c03e808b000e01d66c98a0303861a042438527010e04fc6f0400784d2004c93780050042) (ReplayFast.packedGroup 6 0xc00386e1011e031c07b805701e60d6408b8263238a47a41c880f1005e059c345868d00c2003c19f8011012e03742148054801f1b0c029400780520ddc03380d901ae000c003800f01624714319801901d20c2400a80a52296006c89980228033003c05880d906ee47143198263000e00a4033801901fe00747b78023a0b2002c033800300c23a3c0708ede803b0364319806701ae000c00d80f90d6a0b642b481c5001601840f681092021006e319801b086a002c0308e8f01d638ea00dc633001601847ee8fbf024a38ea00cc00f0162019c94a815d01b20ddc8e2863301ae027401480030d86006400d801d0046404402d8e3c803b0c7c0cd859c8037057c0ae8377238a098c01480d7010a007400d8062803b0364319801d1f2a40447b48e3d03e2017200ec06701f900663618633006602ac8088e49027a3f9a007c00f002f000c03381ac801f005c014806701b2035c0078019004a18ca00cc01701d2019c000802901b200641a9810b05650066011800b1fe1005e014837700ce03640018017003a00640b3811d005a0174024838f010e38fa016c0611fe100a603380030be9006600b806701ae006200ec01701ae019c001830b0bea006600780ff0d86008c7f88ff30d9a3e1a00bc0d70d86027403380d9000640bc81c800f01f203fc0118f1501263fca003c2630006019c317801701fe05740828006802f123c02880d30c5e02f40238e84802b0c8c87f40118136093c00e400b809e066c036400980621aec0198029161d000e004802d0012019c06c80d70022000c00a8017076e0ed4754800b0296052402585930069005e0338018802b035c16b806701b24a5407c816d213a36ac09180170ae60054072814b082a0134061803d018a03740568d5b00a9009e04a808a8027019c0a640118006035c0a5806724d601a4004808300ce0042004c0d70012046406c80bf00be037405880030842057416b80670026065402680c3025e03140378fae8027035c04680130012059c0ae8067004e0cb4190800304d60a940218df31d3e0ba40728380804f0dfc039401381ae002405f82d700ce043a004c0d70232002406c8045016601f400980df015e000c0ae813101d20aac072924100d600dc3a38026801301f400980090076035c0b3800302ba019c01c866f088600fc89e82e9006e0394090403780d600da01cc421029600e201dc0670006035c16b86c301d20202004c07d00ea059c001816301ae0b5c03380d900760bac361814901d2437c004403b802601d406b8167000603640a58f8f0076457405180908077019c06b81670006052c06c811902ba3c5c0b18f0101ea3e3c20b8fb9026e00ec1699002802701f403a80d702ce000c03380d9002601dc03f8071031e40bc0a58f8f012312bc7f9407f81b2017c06b80670296030409b40778026036402f807d00ea035c0b3800302c60b5c03382eb0d8605240748009a112030403b80090272030c36884a71f61004e00180d705ae019c00986c301d201fa009c0d900ce035c03e807502ce000c210815d05ae004c0a5805f018200e60488127022600e2048cfad02863f7a009c05f00e2004c0c7902f027e054c02680ef01ca1bc473c407d80fa035c001815d05ae024409880c901ca02d404486f1029603bc74e409181ae0236001808385ae051c361408182a204ba03fc153009901f603380d705ae000c210811902ba01f406482ab01ca149c74f407d9fb201bc09740758196023c05a80c900e7035c0018120805b035c01680bf00e600f603380d702da00f2039c02b00e6000c08a407381ae019c05f8089019203a405a86c30cfa012a032c1ab0336033c4db402d8006052a007c00f00ca057406c82d701d20504016807309360eda039c49b2206035480480ba809701fc7f98e3d02523f7a007c0d7001d00b60118096801f012c032815d01b2084c039800f0a0614440408075234e0bdc40685ab085a17dc0b6815f00fa00b461d808304d6040c36182531bda042403f90ed1c79020e088837906a609f203ec633022e1bdc065818480eb01cc0078081009601940ae80d90426057c0ac82b500fa0edc804917500ea15a4048808280fb0364032821302b2057c15a8073001e02040ae800b0bee01f40b680831bda1ea4042c2530205020e04186c30119020e02b8df1019609ca03ec081042608441da8569193e468c6f68109011a01fc06580511fe501ce032815d01b2023c0448211076e0ed417b800b0bee15b42b4815f00fa1b148d1845b0119003e000806501b2003c40685f702e2032442a400f80ca00040af808302b20b5c0ae80d904260ad400780570d8604240398171019204ec09a8513239e021403f81c720220a3c782400f82be0364032821302b20ad4000808302ba003c2b48c9f248e0232007c00122ea003c00585f702e2032428980cd239e0232041c15d01b2084c1688ded00f2468c2ba8569098e45d428980c90bed012e032815d01b2084c025881b1d5208648ba856d0ad2131c923800101ae020c21780df193e047c0af8159056a0234048c41d1bd9023602e810902c9020e06c917502ba084c0b8833502de0c9c62c808d0b8e01e40af8ded00ba008c6cc407782d204aa032c15d252a01ea031c0e90211016e043805c807b49ac6d580828033056c03d401180b202c402d400d8022)) (q (ReplayFast.packedGroup 4 0x36000800d011202d40648130801b0044007806701b200347948040801b004400780670019004600380672529003e0ae8006801702c4000810701ae1084097814f0002000c08380211b56052c80a4007800e002406482aa8013000409840078002000c1384001800e019c06c80d70006002c07480ff01f60de409d813502ba040400780b1015e0004008805101b6149c09183b700b200240544011819205c46a38513098e02dc2b685f50a4e45d403d400f8006001c005800f1f35002e03380030bea0044058800a8023006c00a800f0056001c001801701b601947f786cf1f15002e00c80d90056004414d800b0c66001c00180db00ca407a00dc0190022003c015800700ce036406b8003054617d40a49089002e019400d80b10536002c80f401b9fde3e2c3688ffc803300ac06b801901ae1b0c00ac02b000e000c00b80db00ca3ffc0589020802300ac003806701ae000c07b8029002200ac08b80c7000e000c00a4019863e066c0b9401581b601948074011818e045c00886c301b60194810401181fa00ca007c02b000e019c06c80d700060c2c184815f0bea03fc1c78387071609b4008808f01e608a40998061001d004618580d90006001c033802b02be03fc31985f501b60194030800b2019001e06b82d700520ddc03380d901ae) (q (ReplayFast.packedGroup 3 0x19c06b80010052000c058814b001203a436192950095000e001808f000a02d40648008800b00a4001800700ce003c06c80d7000a0044006800a8023037404781b70eca109c0ab811e801b035c033800701d21b0c94a80290002035c00780670296009a002c029000e056400191b1011e019c000800f01b2035c11c800b01d24a5400f86c3004d000e00080030e1a000c0068067091e003406e80ad000e003c03380d90052004c213800500f2002c0b880e9010a01542c89094800b03640338013042600a4006800101ae1084008800702be003c6f68005001601bc0748a6d15422a743128a76802700a4008800f0025) (ReplayFast.packedGroup 0 0x7001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29917 : (runProg 6 (evenMask 217) (s29917,get4 s29917 0) p29917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h72 h76 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R Z7814 u64 64),(R u1 Z3 1)⟩,⟨(R Z1011 u24 24),Z5247,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u108 Z1859 108),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2714 113),Z6812,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z141,(R Z4224 u103 103),Z141,Z141⟩,⟨(R u93 Z1293 93),(R Z5373 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2049 8),Z6062,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u88 Z2886 88),(R Z7008 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z478,(R Z4592 u103 103),Z478,Z478⟩,⟨(R u60 Z1428 60),Z5522,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2318 109),Z6372,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z7270,Z3209,Z3209⟩⟩,⟨⟨(R Z719 u80 80),Z5133,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1604 u127 127),(R (R Z5679 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2518 113),Z6612,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3531,Z7697,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R Z7851 u64 64),(R u65 Z30 65)⟩,⟨(R Z1119 u24 24),Z5283,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,(R (R Z5865 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2776,(R Z6847 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z247,(R (R Z4284 u84 84) u103 103),Z247,Z247⟩,⟨Z1344,(R (R Z5395 u84 84) u103 103),Z1344,Z1344⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨Z2978,Z7054,Z2978,Z2978⟩⟩,⟨⟨Z512,(R (R Z4692 u63 63) u127 127),Z512,Z512⟩,⟨(R u93 Z1484 93),(R Z5560 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z6428,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3325,Z7495,Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5167 u103 103),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1723,(R Z5727 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2551 113),(R Z6672 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3575,(R Z7731 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,(R (R Z5312 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1972,Z5978,Z1972,Z1972⟩,⟨(R (R Z2834 u103 103) u127 127),Z6875,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4366 u63 63) u127 127),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1370,Z5438,Z1370,Z1370⟩,⟨Z2209,(R Z6167 u64 64),Z2209,Z2209⟩,⟨(R (R Z3047 u124 124) u127 127),Z7120,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z546 76),Z5068,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),Z5601,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6524,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3418,Z7552,Z3418,Z3418⟩⟩,⟨⟨Z907,(R Z5199 u84 84),Z907,Z907⟩,⟨Z1770,(R Z5763 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2590 49),(R Z6706 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3633,Z7757,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4146,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1200,(R Z5345 u84 84),Z1200,Z1200⟩,⟨Z2030,Z6018,Z2030,Z2030⟩,⟨(R u88 Z2870 88),Z6906,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4470,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1406,(R (R Z5480 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u108 Z2279 108),Z6264,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7164,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z605 76),Z5096,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1534 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u108 Z2478 108),(R Z6568 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3491,Z7606,Z3491,Z3491⟩⟩,⟨⟨(R Z983 u84 84),Z5226,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1831,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1831,Z1831⟩,⟨(R u60 Z2645 60),(R Z6747 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3686,(R Z7786 u64 64),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z7835,(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1863,(R (R Z5842 u63 63) u127 127),Z1863,Z1863⟩,⟨Z2748,Z6829,Z2748,Z2748⟩⟩,⟨⟨(R Z165 u12 12),Z4246,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1310,(R Z5378 u84 84),Z1310,Z1310⟩,⟨Z2070,Z6072,Z2070,Z2070⟩,⟨(R u113 Z2921 113),Z7013,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4624 u103 103),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1445 76),Z5527,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2322 109),Z6384,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3310,(R Z7291 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z724,Z5144,Z724,Z724⟩,⟨(R u88 Z1641 88),(R (R Z5692 u63 63) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2523 49),Z6620,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3538,Z7707,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨(R u88 Z1125 88),(R Z5290 u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1953,Z5942,Z1953,Z1953⟩,⟨Z2781,Z6854,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z263 8),(R Z4298 u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1349,(R Z5401 u84 84),Z1349,Z1349⟩,⟨(R Z2157 u44 44),Z6132,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2991,Z7082,Z2991,Z2991⟩⟩,⟨⟨Z532,(R (R Z4720 u63 63) u127 127),Z532,Z532⟩,⟨(R u93 Z1488 93),Z5567,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),Z6440,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3335,Z7514,Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z5177 u63 63) u127 127),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1736,Z5736,Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6680,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3591,Z7736,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1172 u24 24),(R Z5318 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1976,Z5990,Z1976,Z1976⟩,⟨(R (R Z2838 u103 103) u127 127),Z6881,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4420 u63 63) u127 127),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1382,Z5445,Z1382,Z1382⟩,⟨(R u108 Z2220 108),Z6196,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3051 u127 127),Z7129,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z551,(R Z5075 u84 84),Z551,Z551⟩,⟨(R u29 Z1506 29),(R Z5609 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),Z6536,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,(R Z7560 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R Z933 u84 84),(R Z5204 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z5773 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),Z6714,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3641,Z7766,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4164,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1242 88),(R Z5353 u84 84),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2035,(R Z6026 u64 64),Z2035,Z2035⟩,⟨Z2874,Z6948,Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4522 u103 103),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1410,Z5489,Z1410,Z1410⟩,⟨(R (R u108 Z2289 108) u124 124),Z6280,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R Z3179 u64 64),Z7168,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5103,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1554 29),Z5645,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,Z7621,Z3498,Z3498⟩⟩,⟨⟨Z988,Z5230,Z988,Z988⟩,⟨(R u108 Z1846 108),(R (R Z5801 u63 63) u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2651,Z6770,Z2651,Z2651⟩,⟨Z3710,(R Z7795 u64 64),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,Z7840,(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),Z5264,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1886 45),Z5848,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2755,Z6834,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z195 1),(R Z4254 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R Z5383 u84 84),Z1327,Z1327⟩,⟨(R (R Z2080 u72 72) u103 103),Z6084,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2934 113),Z7025,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4644 u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1470 29),Z5537,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R Z6400 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3314 u127 127),Z7347,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5156 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5701 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2527 49),(R Z6628 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3563,Z7718,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1133 88),Z5296,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1960,Z5960,Z1960,Z1960⟩,⟨Z2785,Z6859,Z2785,Z2785⟩⟩,⟨⟨Z290,Z4318,Z290,Z290⟩,⟨Z1355,(R Z5408 u84 84),Z1355,Z1355⟩,⟨(R u108 Z2165 108),Z6146,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2996 u124 124),Z7087,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),Z5058,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),Z6496,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3351,Z7523,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5185,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,(R (R Z5746 u63 63) u127 127),Z1751,Z1751⟩,⟨Z2575,Z6684,Z2575,Z2575⟩,⟨Z3613,Z7742,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1179 88),(R Z5328 u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1984,Z5998,Z1984,Z1984⟩,⟨Z2843,Z6888,Z2843,Z2843⟩⟩,⟨⟨Z343,(R Z4440 u103 103),Z343,Z343⟩,⟨Z1391,(R (R Z5463 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u108 Z2225 108),Z6212,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u60 Z3067 60),Z7139,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z558,(R Z5081 u84 84),Z558,Z558⟩,⟨(R u29 Z1510 29),Z5620,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),Z6548,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3456,Z7580,Z3456,Z3456⟩⟩,⟨⟨Z953,Z5216,Z953,Z953⟩,⟨Z1818,(R (R Z5782 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z6726,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3649,Z7771,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4184,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R Z5358 u84 84),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨(R u8 Z2040 8),Z6036,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2878,(R Z6958 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (R Z4550 u63 63) u127 127),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1414,Z5499,Z1414,Z1414⟩,⟨(R u45 Z2303 45),Z6351,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3183,Z7207,Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5113,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z6590,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,Z7628,Z3506,Z3506⟩⟩,⟨⟨Z997,Z5236,Z997,Z997⟩,⟨Z1851,(R (R Z5810 u63 63) u127 127),Z1851,Z1851⟩,⟨(R Z2677 u84 84),Z6798,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3719,Z7805,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,Z7846,(R u65 Z26 65)⟩,⟨Z1114,(R Z5277 u103 103),Z1114,Z1114⟩,⟨Z1930,(R (R Z5856 u63 63) u127 127),Z1930,Z1930⟩,⟨Z2769,Z6840,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z227 65),(R Z4270 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1333,(R Z5388 u84 84),Z1333,Z1333⟩,⟨(R u109 Z2115 109),(R Z6097 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2958 60),Z7032,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4668,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1477 29),(R Z5551 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6416,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,Z7390,Z3318,Z3318⟩⟩,⟨⟨Z776,Z5160,Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5716 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6662,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3569,Z7725,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1137 88),Z5305,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1966,Z5968,Z1966,Z1966⟩,⟨Z2794,Z6870,Z2794,Z2794⟩⟩,⟨⟨(R Z295 u72 72),(R Z4340 u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1359,Z5422,Z1359,Z1359⟩,⟨Z2182,Z6154,Z2182,Z2182⟩,⟨(R u60 Z3002 60),Z7093,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u76 Z542 76),Z5062,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1496 93),Z5594,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z6512,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3363,Z7542,Z3363,Z3363⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5192 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,Z5757,Z1761,Z1761⟩,⟨(R u49 Z2579 49),(R Z6700 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3617,Z7746,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4124,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1184 88),(R Z5340 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1996,Z6010,Z1996,Z1996⟩,⟨(R (R Z2865 u24 24) u64 64),Z6893,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4462,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1396,(R Z5473 u103 103),Z1396,Z1396⟩,⟨(R u108 Z2269 108),Z6244,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7149,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5088,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u93 Z1530 93),(R Z5626 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 Z2466 108),Z6560,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3463,Z7586,Z3463,Z3463⟩⟩,⟨⟨Z962,(R (R Z5221 u63 63) u127 127),Z962,Z962⟩,⟨Z1824,(R Z5790 u103 103),Z1824,Z1824⟩,⟨Z2626,Z6742,Z2626,Z2626⟩,⟨Z3677,(R Z7775 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4196,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R Z5366 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2045 8),Z6050,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u88 Z2882 88),Z6986,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4560 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1420 60),(R (R Z5508 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),Z6362,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,Z7251,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z682 16),Z5123,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1582 93),Z5667,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R Z6600 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3515,Z7688,Z3515,Z3515⟩⟩,⟨⟨Z1004,Z5241,Z1004,Z1004⟩,⟨(R u108 Z1855 108),(R Z5824 u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2682 49),(R Z6805 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3738,Z7810,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z7815,(R u1 Z5 1)⟩,⟨(R Z1015 u24 24),Z5248,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1860,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1860,Z1860⟩,⟨Z2734,Z6813,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z147 8),Z4228,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1304,(R (R Z5374 u84 84) u103 103),Z1304,Z1304⟩,⟨(R u8 Z2050 8),Z6064,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2887,Z7010,Z2887,Z2887⟩⟩,⟨⟨(R Z480 u12 12),Z4593,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u60 Z1431 60),Z5523,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2319 109),Z6378,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3304,Z7280,Z3304,Z3304⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5137 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1606,(R Z5682 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2519 113),Z6613,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3533,Z7699,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R Z7852 u64 64),(R u65 Z31 65)⟩,⟨(R Z1121 u24 24),(R (R Z5284 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1946,(R (R Z5868 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2777,Z6848,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z251 8),(R Z4285 u84 84),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1346,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1346,Z1346⟩,⟨Z2146,Z6126,Z2146,Z2146⟩,⟨Z2979,Z7060,Z2979,Z2979⟩⟩,⟨⟨Z525,(R (R Z4706 u63 63) u127 127),Z525,Z525⟩,⟨(R u93 Z1485 93),(R Z5561 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6430,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3326,Z7496,Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5168 u103 103),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1733,(R Z5730 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2552 113),Z6674,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3577,(R Z7732 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R Z5314 u84 84),Z1167,Z1167⟩,⟨Z1973,Z5980,Z1973,Z1973⟩,⟨(R Z2835 u127 127),Z6876,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z300,(R (R Z4368 u63 63) u127 127),Z300,Z300⟩,⟨Z1378,Z5439,Z1378,Z1378⟩,⟨(R Z2212 u44 44),(R Z6168 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7122,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z547 76),Z5069,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1502 29),Z5603,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),Z6528,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3422,Z7554,Z3422,Z3422⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5200 u84 84) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1788,(R Z5764 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2591 49),(R Z6708 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3635,(R Z7758 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4148,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1229 88),(R Z5347 u84 84),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2032,Z6020,Z2032,Z2032⟩,⟨Z2871,Z6908,Z2871,Z2871⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4510 u63 63) u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1407,(R Z5482 u103 103),Z1407,Z1407⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6270,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7165,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5097,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u93 Z1535 93),Z5639,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2485 u80 80),Z6570,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3493,(R Z7611 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z984 u84 84),(R Z5227 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1834,Z5796,Z1834,Z1834⟩,⟨(R u60 Z2646 60),Z6755,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3688,Z7789,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7836 u64 64),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z5259,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1864 108),Z5843,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2749,Z6830,Z2749,Z2749⟩⟩,⟨⟨(R u76 Z176 76),Z4248,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1321,(R Z5380 u84 84),Z1321,Z1321⟩,⟨Z2073,Z6078,Z2073,Z2073⟩,⟨(R u113 Z2927 113),(R Z7015 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4625 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1451 76),Z5528,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2323 109),Z6389,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7292 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z729 16),Z5146,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u88 Z1643 88),(R (R Z5697 u63 63) u127 127),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2524 49),Z6624,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,Z7708,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1127,Z1127⟩,⟨Z1954,Z5954,Z1954,Z1954⟩,⟨Z2782,(R Z6855 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z267,(R Z4308 u84 84),Z267,Z267⟩,⟨Z1351,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1351,Z1351⟩,⟨(R Z2159 u44 44),Z6136,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2993 u124 124),Z7084,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4730 u63 63) u127 127),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),Z6444,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3337,Z7516,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z793 16),Z5178,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1737,(R (R Z5737 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z6681,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3593,Z7738,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1173 u24 24),(R Z5320 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1978,Z5992,Z1978,Z1978⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6882 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z310 8),Z4422,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1383,Z5449,Z1383,Z1383⟩,⟨(R u108 Z2221 108),Z6200,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u60 Z3054 60),Z7131,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z555,(R Z5077 u84 84),Z555,Z555⟩,⟨(R u29 Z1507 29),Z5612,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2397 45),Z6538,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3452,Z7564,Z3452,Z3452⟩⟩,⟨⟨Z934,(R (R (R Z5207 u63 63) u84 84) u127 127),Z934,Z934⟩,⟨(R Z1814 u103 103),(R (R Z5778 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),Z6720,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3642,(R Z7767 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4172,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z5354 u84 84),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R u8 Z2037 8),(R Z6028 u64 64),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u88 Z2875 88),Z6951,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4526,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1411,(R (R Z5493 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2299 45),(R Z6292 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3180 u64 64),(R Z7169 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5106,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6582,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,(R Z7622 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z991,Z5233,Z991,Z991⟩,⟨Z1847,(R (R Z5806 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2660,Z6774,Z2660,Z2660⟩,⟨Z3713,(R Z7796 u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R Z7841 u64 64),(R u65 Z23 65)⟩,⟨Z1091,(R (R Z5267 u63 63) u127 127),Z1091,Z1091⟩,⟨(R u109 Z1906 109),(R (R Z5849 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,Z6837,Z2757,Z2757⟩⟩,⟨⟨Z218,(R Z4256 u84 84),Z218,Z218⟩,⟨Z1328,(R Z5384 u84 84),Z1328,Z1328⟩,⟨(R (R Z2081 u72 72) u103 103),Z6086,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2946,(R Z7026 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z497 76),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1471 29),(R (R Z5541 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z6406,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7356,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R Z5157 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5704 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z6654,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,Z7720,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1134 88),(R (R Z5297 u63 63) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1962,Z5962,Z1962,Z1962⟩,⟨Z2786,Z6861,Z2786,Z2786⟩⟩,⟨⟨Z291,Z4326,Z291,Z291⟩,⟨Z1356,(R Z5410 u84 84),Z1356,Z1356⟩,⟨(R u108 Z2176 108),Z6148,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2997,Z7089,Z2997,Z2997⟩⟩,⟨⟨(R Z537 u12 12),Z5059,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z5586 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z6500,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3352,Z7531,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5186 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R Z5749 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2576 49),(R Z6688 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3614,Z7743,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,⟨(R u88 Z1180 88),(R Z5331 u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1987,Z6000,Z1987,Z1987⟩,⟨Z2846,Z6890,Z2846,Z2846⟩⟩,⟨⟨(R Z347 u72 72),Z4442,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1393,Z5464,Z1393,Z1393⟩,⟨Z2231,Z6216,Z2231,Z2231⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7144 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z564,(R Z5083 u84 84),Z564,Z564⟩,⟨(R u93 Z1527 93),Z5621,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6550,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3458,Z7582,Z3458,Z3458⟩⟩,⟨⟨Z958,Z5217,Z958,Z958⟩,⟨Z1819,(R (R Z5785 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2615 113),(R Z6730 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3651,Z7772,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4186 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R Z5359 u84 84),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z2041,Z6038,Z2041,Z2041⟩,⟨(R u88 Z2879 88),Z6963,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z406,(R (R Z4552 u63 63) u127 127),Z406,Z406⟩,⟨Z1415,Z5501,Z1415,Z1415⟩,⟨(R u45 Z2306 45),Z6352,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3195,Z7240,Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5114 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z5658,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6592,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3508,Z7630,Z3508,Z3508⟩⟩,⟨⟨Z998,Z5238,Z998,Z998⟩,⟨(R u108 Z1852 108),(R (R Z5813 u63 63) u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6800,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3733,Z7806,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R Z7847 u64 64),(R u65 Z27 65)⟩,⟨(R Z1116 u24 24),Z5279,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1936,(R (R Z5859 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2771,Z6842,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),(R Z4274 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1335,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1335,Z1335⟩,⟨(R u109 Z2116 109),(R Z6099 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2959 60),(R Z7035 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4670 u63 63) u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1480 29),Z5552,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2332 45),Z6418,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3319,(R Z7397 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z5161,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5717 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6664,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3570,(R Z7726 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1138,(R (R Z5306 u63 63) u127 127),Z1138,Z1138⟩,⟨Z1968,Z5974,Z1968,Z1968⟩,⟨Z2797,Z6871,Z2797,Z2797⟩⟩,⟨⟨(R Z296 u72 72),Z4354,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1360,(R Z5423 u103 103),Z1360,Z1360⟩,⟨Z2187,Z6155,Z2187,Z2187⟩,⟨(R u60 Z3009 60),(R Z7094 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z543 76),Z5064,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1497 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),Z6514,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3412,Z7543,Z3412,Z3412⟩⟩,⟨⟨Z883,(R Z5194 u84 84),Z883,Z883⟩,⟨Z1762,Z5759,Z1762,Z1762⟩,⟨(R u49 Z2587 49),Z6701,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3619,(R Z7747 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4126 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1186,(R Z5341 u84 84),Z1186,Z1186⟩,⟨Z1999,Z6012,Z1999,Z1999⟩,⟨(R (R Z2866 u24 24) u64 64),Z6895,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4464,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1400,Z5474,Z1400,Z1400⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6252,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7150,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z599 76),Z5089,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1531 93),(R Z5627 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 Z2467 108),Z6562,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3465,(R Z7587 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z979,Z5223,Z979,Z979⟩,⟨Z1825,(R Z5791 u103 103),Z1825,Z1825⟩,⟨Z2628,Z6743,Z2628,Z2628⟩,⟨Z3680,Z7782,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4202,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),(R Z5368 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2046 8),Z6052,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2883,Z6990,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z447 65),Z4576,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1422 60),Z5512,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2315 109),Z6366,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,Z7257,Z3206,Z3206⟩⟩,⟨⟨Z696,Z5125,Z696,Z696⟩,⟨(R u93 Z1590 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6606,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3527,Z7689,Z3527,Z3527⟩⟩,⟨⟨Z1005,Z5242,Z1005,Z1005⟩,⟨Z1856,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1856,Z1856⟩,⟨(R u49 Z2694 49),Z6807,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3739,(R Z7811 u64 64),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R Z7816 u64 64),(R u1 Z9 1)⟩,⟨(R u29 Z1044 29),Z5252,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1861 108),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2737,Z6815,Z2737,Z2737⟩⟩,⟨⟨(R u8 Z153 8),Z4236,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z1307,(R Z5375 u84 84),Z1307,Z1307⟩,⟨Z2051,Z6068,Z2051,Z2051⟩,⟨Z2893,Z7011,Z2893,Z2893⟩⟩,⟨⟨(R Z481 u12 12),Z4608,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1440,(R Z5524 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z6380,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3305,Z7281,Z3305,Z3305⟩⟩,⟨⟨(R Z721 u80 80),Z5139,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5686 u63 63) u103 103) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z6615,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3534,Z7703,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1122 88),(R Z5286 u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1948,(R (R Z5871 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2778,Z6850,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z261 8),(R Z4286 u84 84),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1347,(R Z5398 u84 84),Z1347,Z1347⟩,⟨Z2155,Z6128,Z2155,Z2155⟩,⟨Z2989,Z7066,Z2989,Z2989⟩⟩,⟨⟨Z528,(R (R Z4708 u63 63) u127 127),Z528,Z528⟩,⟨(R u93 Z1486 93),(R Z5564 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),Z6432,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3328,Z7498,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z787 16),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1734,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1734,Z1734⟩,⟨(R u113 Z2553 113),Z6676,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3579,Z7733,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1169 u24 24),(R Z5316 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1974,Z5986,Z1974,Z1974⟩,⟨(R Z2836 u103 103),(R Z6877 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z302 8),Z4375,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1380,Z5441,Z1380,Z1380⟩,⟨(R u108 Z2217 108),Z6184,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3049 u124 124),Z7125,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z5072 u63 63) u127 127),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1504 29),Z5606,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),(R Z6532 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3424,(R Z7556 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z931 u84 84),(R Z5202 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1789,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z6712 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3637,Z7761,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4152,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1231 88),(R Z5350 u84 84),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2033,Z6022,Z2033,Z2033⟩,⟨Z2872,Z6909,Z2872,Z2872⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z4512 u63 63) u127 127),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1408,(R Z5483 u103 103),Z1408,Z1408⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6272,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7166 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5098,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u93 Z1536 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2490 49),Z6572,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3495,Z7618,Z3495,Z3495⟩⟩,⟨⟨(R Z985 u84 84),Z5228,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1837,Z5797,Z1837,Z1837⟩,⟨Z2647,Z6761,Z2647,Z2647⟩,⟨Z3691,(R Z7790 u64 64),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,Z7837,(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z5261,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1867,Z5845,Z1867,Z1867⟩,⟨Z2750,Z6831,Z2750,Z2750⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4250 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1322,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1322,Z1322⟩,⟨(R (R Z2078 u72 72) u103 103),Z6080,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2928 113),Z7022,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4628 u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5530,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),Z6392,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7312,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z750,(R (R Z5147 u63 63) u127 127),Z750,Z750⟩,⟨(R u88 Z1647 88),Z5698,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2525 49),(R Z6625 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3542,Z7709,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1131,Z5292,Z1131,Z1131⟩,⟨Z1956,Z5956,Z1956,Z1956⟩,⟨Z2783,Z6857,Z2783,Z2783⟩⟩,⟨⟨Z281,(R (R (R Z4310 u63 63) u84 84) u127 127),Z281,Z281⟩,⟨Z1353,(R Z5404 u84 84),Z1353,Z1353⟩,⟨(R Z2162 u44 44),Z6138,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2994 u124 124),Z7085,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4732 u63 63) u127 127),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R Z6446 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,Z7519,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5182 u63 63) u127 127),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1749,(R (R Z5742 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z6682,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3594,Z7739,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1175 88),(R Z5321 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1982,Z5994,Z1982,Z1982⟩,⟨Z2840,(R Z6883 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z320,Z4426,Z320,Z320⟩,⟨Z1388,(R (R Z5453 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u108 Z2223 108),Z6202,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u60 Z3056 60),Z7132,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z556,(R Z5079 u84 84),Z556,Z556⟩,⟨(R u29 Z1508 29),(R (R Z5616 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z6540,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3454,(R Z7565 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z936,Z5208,Z936,Z936⟩,⟨Z1815,Z5779,Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z6722,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3644,(R Z7768 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4174,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R Z5355 u84 84) u103 103),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z2038,Z6030,Z2038,Z2038⟩,⟨(R u88 Z2876 88),Z6956,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u8 Z366 8),Z4528,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1412,Z5495,Z1412,Z1412⟩,⟨(R u45 Z2301 45),Z6349,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3181 u64 64),(R Z7171 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5108,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5648,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z6584,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,Z7625,Z3503,Z3503⟩⟩,⟨⟨Z992,(R (R Z5234 u63 63) u127 127),Z992,Z992⟩,⟨(R u108 Z1849 108),Z5807,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2675 u124 124),Z6793,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3716,Z7803,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R Z7842 u64 64),(R u65 Z24 65)⟩,⟨Z1095,Z5272,Z1095,Z1095⟩,⟨(R Z1920 u103 103),(R (R Z5852 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2759,(R Z6838 u64 64),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z221 65),(R Z4262 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,(R Z5385 u84 84),Z1329,Z1329⟩,⟨(R Z2082 u72 72),Z6088,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u60 Z2947 60),Z7029,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u76 Z498 76),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1473 29),(R Z5543 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6408,Z2329,Z2329⟩,⟨(R Z3316 u124 124),Z7371,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),Z5158,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5707 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6656,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3566,Z7721,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1135 88),(R (R Z5302 u63 63) u127 127),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1963,Z5964,Z1963,Z1963⟩,⟨Z2787,(R Z6862 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z293,Z4332,Z293,Z293⟩,⟨Z1357,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1357,Z1357⟩,⟨(R u108 Z2177 108),Z6150,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2998 u124 124),Z7091,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z539 76),Z5060,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1494 93),Z5592,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),Z6504,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3357,Z7540,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5188,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,(R (R Z5752 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u49 Z2577 49),Z6692,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3615,Z7744,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R u88 Z1181 88),(R (R Z5332 u84 84) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1989,Z6006,Z1989,Z1989⟩,⟨Z2852,Z6891,Z2852,Z2852⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4444,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1394,Z5468,Z1394,Z1394⟩,⟨Z2235,(R Z6230 u64 64),Z2235,Z2235⟩,⟨(R (R u60 Z3074 60) u64 64),Z7146,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5084 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1528 93),Z5623,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6552,Z2435,Z2435⟩,⟨Z3460,Z7583,Z3460,Z3460⟩⟩,⟨⟨Z959,Z5218,Z959,Z959⟩,⟨Z1821,(R (R Z5788 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z6734,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3672,Z7773,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4188 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1254,Z1254⟩,⟨(R u8 Z2043 8),Z6047,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2880,Z6969,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z408 1),Z4553,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),(R (R Z5502 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2312 45),Z6358,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3196,Z7248,Z3196,Z3196⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5118,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z6596,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3510,(R Z7631 u64 64),Z3510,Z3510⟩⟩,⟨⟨Z999,(R Z5239 u103 103),Z999,Z999⟩,⟨(R u108 Z1853 108),(R (R Z5816 u63 63) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6801,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3735,(R Z7807 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R Z7848 u64 64),(R u65 Z28 65)⟩,⟨(R Z1117 u24 24),Z5280,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1937,(R (R Z5862 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2774,Z6843,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z233 65),(R Z4276 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1342,(R (R Z5390 u84 84) u103 103),Z1342,Z1342⟩,⟨(R u109 Z2122 109),(R Z6100 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),(R Z7036 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z502,(R (R Z4672 u63 63) u127 127),Z502,Z502⟩,⟨(R u29 Z1481 29),Z5554,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2333 45),Z6420,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,Z7490,Z3320,Z3320⟩⟩,⟨⟨(R u16 Z780 16),Z5163,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5720,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6666,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3572,Z7728,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,Z5308,Z1140,Z1140⟩,⟨Z1969,Z5976,Z1969,Z1969⟩,⟨Z2803,Z6872,Z2803,Z2803⟩⟩,⟨⟨(R Z297 u72 72),Z4356,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1368,Z5432,Z1368,Z1368⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨Z3045,Z7096,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z544 76),Z5066,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1498 93),Z5599,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2365 109),Z6516,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3413,Z7544,Z3413,Z3413⟩⟩,⟨⟨Z894,(R Z5196 u84 84),Z894,Z894⟩,⟨Z1763,(R (R Z5760 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2588 49),Z6703,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3620,Z7754,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4128 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1190,(R Z5342 u84 84),Z1190,Z1190⟩,⟨Z2001,Z6014,Z2001,Z2001⟩,⟨Z2867,Z6896,Z2867,Z2867⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4466 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1401,Z5475,Z1401,Z1401⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6256,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3105,(R Z7151 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5090,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u93 Z1532 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u108 Z2472 108),Z6564,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3488,Z7589,Z3488,Z3488⟩⟩,⟨⟨Z980,Z5224,Z980,Z980⟩,⟨Z1828,(R Z5792 u103 103),Z1828,Z1828⟩,⟨(R u60 Z2633 60),Z6745,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3682,Z7784,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),(R Z5371 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2047,Z6058,Z2047,Z2047⟩,⟨(R u88 Z2884 88),Z6993,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z455,Z4584,Z455,Z455⟩,⟨Z1424,Z5516,Z1424,Z1424⟩,⟨(R u109 Z2316 109),Z6368,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z7259,Z3207,Z3207⟩⟩,⟨⟨Z714,(R (R Z5126 u63 63) u127 127),Z714,Z714⟩,⟨(R u93 Z1591 93),(R Z5672 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),Z6608,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,Z7691,Z3528,Z3528⟩⟩,⟨⟨Z1009,Z5245,Z1009,Z1009⟩,⟨Z1857,(R Z5828 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2708 113),Z6809,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3741,Z7812,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R Z7817 u64 64),(R u1 Z15 1)⟩,⟨(R u29 Z1056 29),Z5253,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u108 Z1862 108),Z5839,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2743,(R Z6817 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R u8 Z160 8),Z4240,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1309,(R Z5377 u84 84),Z1309,Z1309⟩,⟨Z2068,Z6070,Z2068,Z2068⟩,⟨(R u49 Z2895 49),Z7012,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4620 u63 63) u127 127),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1442 76),Z5526,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2321 109),Z6382,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3306,Z7285,Z3306,Z3306⟩⟩,⟨⟨Z722,Z5141,Z722,Z722⟩,⟨(R u88 Z1637 88),Z5688,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2522,Z6616,Z2522,Z2522⟩,⟨Z3536,Z7706,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1124 88),(R Z5287 u103 103),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1951,Z5874,Z1951,Z1951⟩,⟨Z2780,Z6851,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z262 8),(R Z4288 u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1348,(R Z5399 u84 84),Z1348,Z1348⟩,⟨Z2156,Z6131,Z2156,Z2156⟩,⟨Z2990,(R Z7067 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z531,(R (R Z4718 u63 63) u127 127),Z531,Z531⟩,⟨(R u93 Z1487 93),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z6436,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3333,(R Z7500 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z5176,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1735,Z5733,Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6678,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3589,Z7735,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1171 u24 24),(R Z5317 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1975,Z5988,Z1975,Z1975⟩,⟨(R (R Z2837 u103 103) u127 127),Z6879,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4418 u63 63) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1381,(R (R Z5442 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u108 Z2219 108),Z6192,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7128,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z550,(R Z5073 u84 84),Z550,Z550⟩,⟨(R u29 Z1505 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2393 45),Z6534,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3427,Z7559,Z3427,Z3427⟩⟩,⟨⟨(R Z932 u84 84),(R Z5203 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1812 u103 103),Z5769,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),Z6713,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3639,(R Z7762 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1236 88),(R (R (R Z5351 u63 63) u84 84) u127 127),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u8 Z2034 8),Z6024,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u88 Z2873 88),Z6911,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u8 Z360 8),Z4518,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1409,(R Z5484 u103 103),Z1409,Z1409⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6274,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3158,Z7167,Z3158,Z3158⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5101 u63 63) u127 127),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1553,Z5643,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6578,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,Z7620,Z3496,Z3496⟩⟩,⟨⟨(R Z986 u84 84),Z5229,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1845,Z5800,Z1845,Z1845⟩,⟨(R u60 Z2648 60),Z6766,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3708,Z7794,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R Z7839 u64 64),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z5263,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1873 45),(R (R Z5846 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,Z6833,Z2754,Z2754⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4252 u63 63) u127 127),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1323,(R (R Z5382 u84 84) u103 103),Z1323,Z1323⟩,⟨(R (R Z2079 u72 72) u103 103),Z6082,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2933 113),Z7024,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,(R Z4636 u103 103),Z491,Z491⟩,⟨(R u29 Z1468 29),(R (R Z5531 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),(R Z6398 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7323,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z767,(R Z5149 u103 103),Z767,Z767⟩,⟨(R u88 Z1650 88),Z5700,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2526 49),(R Z6626 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3543,Z7710,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1132 88),Z5293,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1957,Z5958,Z1957,Z1957⟩,⟨Z2784,Z6858,Z2784,Z2784⟩⟩,⟨⟨Z282,(R (R (R Z4312 u63 63) u84 84) u127 127),Z282,Z282⟩,⟨Z1354,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1354,Z1354⟩,⟨(R u108 Z2164 108),Z6140,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2995 u124 124),Z7086,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z535 u12 12),(R Z5057 u84 84),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1491 93),Z5579,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),(R Z6448 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3341,(R Z7521 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5183,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1750,Z5745,Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z6683,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3595,(R Z7740 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1177 88),(R Z5322 u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1983,Z5996,Z1983,Z1983⟩,⟨Z2841,Z6887,Z2841,Z2841⟩⟩,⟨⟨Z340,Z4434,Z340,Z340⟩,⟨Z1390,Z5459,Z1390,Z1390⟩,⟨(R u108 Z2224 108),Z6204,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u60 Z3061 60),Z7137,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z557,(R (R Z5080 u84 84) u103 103),Z557,Z557⟩,⟨(R u29 Z1509 29),(R Z5617 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2412 109),Z6546,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3455,(R Z7566 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z941,Z5213,Z941,Z941⟩,⟨(R Z1817 u103 103),Z5781,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z6723,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3647,Z7770,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4176,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z5357 u84 84),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u8 Z2039 8),Z6032,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2877,Z6957,Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4536,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1413,(R (R Z5498 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u45 Z2302 45),Z6350,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3182 u64 64),(R Z7172 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5110,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z5649 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z6588,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,(R Z7626 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z993,Z5235,Z993,Z993⟩,⟨Z1850,Z5809,Z1850,Z1850⟩,⟨(R (R Z2676 u84 84) u124 124),Z6795,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3718,Z7804,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,Z7844,(R u65 Z25 65)⟩,⟨Z1102,(R (R Z5276 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1924,Z5853,Z1924,Z1924⟩,⟨Z2768,Z6839,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z226 65),(R Z4266 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,(R Z5386 u84 84),Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z6092,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2949 60),(R Z7030 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4666,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1474 29),(R (R Z5550 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z6412,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,Z7375,Z3317,Z3317⟩⟩,⟨⟨(R Z774 u80 80),Z5159,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5712,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6660,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3568,(R Z7722 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1136 88),Z5303,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1965,Z5966,Z1965,Z1965⟩,⟨Z2791,Z6869,Z2791,Z2791⟩⟩,⟨⟨(R Z294 u72 72),Z4336,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1358,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1358,Z1358⟩,⟨(R u108 Z2178 108),Z6152,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2999,Z7092,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z541 76),Z5061,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1495 93),Z5593,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2362 109),Z6510,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3359,Z7541,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5189 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1760,(R Z5753 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2578 49),Z6696,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3616,Z7745,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4122,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1182 88),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1994,Z6008,Z1994,Z1994⟩,⟨(R (R Z2864 u24 24) u64 64),Z6892,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4454,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1395,(R (R Z5472 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2241,(R Z6232 u64 64),Z2241,Z2241⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7148,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5087 u63 63) u84 84) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1529 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6556,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3462,Z7584,Z3462,Z3462⟩⟩,⟨⟨Z960,Z5220,Z960,Z960⟩,⟨Z1822,(R Z5789 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z6735,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3675,Z7774,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4194,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),(R (R Z5365 u84 84) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z6049,Z2044,Z2044⟩,⟨(R u88 Z2881 88),Z6984,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4556,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1418,(R (R Z5505 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u109 Z2313 109),Z6360,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3197,Z7249,Z3197,Z3197⟩⟩,⟨⟨Z671,Z5122,Z671,Z671⟩,⟨(R u93 Z1581 93),(R Z5664 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R Z6598 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3512,(R Z7632 u64 64),Z3512,Z3512⟩⟩,⟨⟨Z1003,Z5240,Z1003,Z1003⟩,⟨Z1854,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1854,Z1854⟩,⟨(R (R Z2680 u84 84) u124 124),Z6803,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3737,Z7809,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R Z7850 u64 64),(R u65 Z29 65)⟩,⟨(R Z1118 u24 24),Z5281,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1940,Z5864,Z1940,Z1940⟩,⟨Z2775,Z6846,Z2775,Z2775⟩⟩,⟨⟨Z244,(R Z4280 u84 84),Z244,Z244⟩,⟨Z1343,(R (R Z5391 u84 84) u103 103),Z1343,Z1343⟩,⟨Z2133,Z6114,Z2133,Z2133⟩,⟨Z2965,Z7039,Z2965,Z2965⟩⟩,⟨⟨Z510,(R (R Z4690 u63 63) u127 127),Z510,Z510⟩,⟨(R u29 Z1483 29),(R Z5559 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),Z6426,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3323,Z7493,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z5164 u63 63) u127 127),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1712,(R (R Z5724 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6668,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3574,Z7730,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1146,(R (R Z5309 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1971,Z5977,Z1971,Z1971⟩,⟨(R Z2809 u63 63),(R Z6873 u64 64),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z298,Z4362,Z298,Z298⟩,⟨Z1369,Z5434,Z1369,Z1369⟩,⟨Z2207,(R Z6166 u64 64),Z2207,Z2207⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7106 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z545 76),Z5067,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1499 93),(R Z5600 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z6520,Z2382,Z2382⟩,⟨Z3417,(R Z7545 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z906,(R Z5197 u84 84),Z906,Z906⟩,⟨Z1765,(R Z5761 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6704,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3632,Z7756,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4132,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,(R Z5343 u84 84),Z1193,Z1193⟩,⟨Z2002,Z6016,Z2002,Z2002⟩,⟨Z2868,(R Z6900 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4468 u63 63) u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1403,Z5476,Z1403,Z1403⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6260,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7160,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5093,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u93 Z1533 93),Z5633,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2473 108),(R Z6566 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3489,Z7597,Z3489,Z3489⟩⟩,⟨⟨Z982,Z5225,Z982,Z982⟩,⟨Z1830,(R Z5794 u103 103),Z1830,Z1830⟩,⟨(R u60 Z2639 60),Z6746,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3684,Z7785,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,Z4220,Z139,Z139⟩,⟨(R u93 Z1292 93),(R (R (R Z5372 u63 63) u84 84) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2048 8),Z6060,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u88 Z2885 88),Z7004,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z459,(R (R Z4588 u63 63) u127 127),Z459,Z459⟩,⟨(R u60 Z1426 60),(R (R Z5520 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),Z6370,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z7266,Z3208,Z3208⟩⟩,⟨⟨(R Z718 u80 80),Z5129,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),Z5675,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z6610,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3530,Z7694,Z3530,Z3530⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z5246 u63 63) u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u108 Z1858 108),(R Z5830 u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2713 113),Z6810,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3756,Z7813,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29917 ok29917)
