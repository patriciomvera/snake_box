import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s29120 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 7046897701) (lf 7822284261949826400280) (lf 7046897701) (lf 7046897701)) (node (lf 106115624304816) (lf 16845373448) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925315) (lf 9076861023945032040484) (lf 1925315) (lf 1925315))) (node (node (lf 11610988683) (lf 810737553325326360) (lf 11610988683) (lf 11610988683)) (node (lf 105015240155279) (lf 117658348077086) (lf 105015240155279) (lf 105015240155279)) (node (lf 15772246155) (lf 101163660148763) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 8560226106682844512324) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295408787) (lf 7379382255796850196496) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424759972) (lf 9298113871936450363438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1062940778772611080) (lf 14430134419) (lf 14430134419)) (lf 16577896681)) (node (node (lf 12617678988) (lf 112159850332176) (lf 12617678988) (lf 12617678988)) (node (lf 94905178124558540946620442) (lf 9371864829330008408128) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 8781713106670514438158) (lf 2056403) (lf 2056403)) (lf 3522847))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 9371864807339775852568) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713432342661) (lf 1130537656418992142) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 828753599491670054) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365067) (lf 11544059948) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719377) (lf 9297969755648862617644) (lf 3288719377) (lf 3288719377)) (node (lf 112713566560397) (lf 1130531063778312272) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983726) (lf 9076861048134287851600) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517438318590189256710) (lf 6420241635954756255760) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104703966975552176150) (lf 105565196386356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269653364884) (lf 1098979471933243400) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2072701)) (node (node (lf 6509813785) (lf 6715326495137909162008) (lf 6509813785) (lf 6509813785)) (node (lf 4094074925) (lf 7896161336625625464904) (lf 4094074925) (lf 4094074925)) (node (lf 1810645) (lf 6494001593950499291158) (lf 1810645) (lf 1810645)) (lf 3391797))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511141) (lf 7527055295275178770462) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035937878814244998) (lf 792724797103849499) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 8560172052492199690288) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175854089) (lf 13087719478) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 116559775957036) (lf 1466419) (lf 1466419)) (node (lf 7449698375) (lf 1130538762373087342) (lf 7449698375) (lf 7449698375)) (lf 13724936101522781798484)) (node (node (lf 118209782210711) (lf 9371729694952907980816) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 7379562420672666271798) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 1062963868517138440) (lf 999917328870719638) (lf 999917328870719638)) (lf 115457101795695841518534718)) (node (node (lf 3557138469) (lf 7895981166252251250712) (lf 3557138469) (lf 3557138469)) (node (lf 4362592287) (lf 139651667968076) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 747687706687225892) (lf 17114603743) (lf 17114603743)) (lf 3350935))) (node (node (node (lf 1677860873) (lf 3539327) (lf 1677860873) (lf 1677860873)) (node (lf 61026184060943) (lf 7379562407478526738462) (lf 61026184060943) (lf 61026184060943)) (node (lf 7047094345) (lf 1130512369932877872) (lf 7047094345) (lf 7047094345)) (node (lf 15638241481) (lf 891813889879621688) (lf 15638241481) (lf 15638241481))) (node (node (lf 1543675923) (lf 14362632278) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 9371765740242601426990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750363153) (lf 1062931982679457800) (lf 53331750363153) (lf 53331750363153)) (lf 69826975031351)) (node (node (lf 1677893641) (lf 9297978747454954586128) (lf 1677893641) (lf 1677893641)) (node (lf 4362543129) (lf 9298113876334496874550) (lf 4362543129) (lf 4362543129)) (node (lf 1549291054145536024) (lf 6789194529629104635916) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3547567)) (node (node (lf 1035927981061849222) (lf 7822230218754297856024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 17114325167) (lf 137998238859272) (lf 17114325167) (lf 17114325167)) (node (lf 15101296848) (lf 7305793448880598712356) (lf 15101296848) (lf 15101296848)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 7046832137) (lf 9298023787849274884120) (lf 7046832137) (lf 7046832137)) (node (lf 581699) (lf 1130512367516958732) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 6789194543922755797030) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11611021453) (lf 963859940656201752) (lf 11611021453) (lf 11611021453)) (node (lf 131403384938639) (lf 138549069316126) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 1130531062973005892) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 9076861041537218084932) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516071190661) (lf 9297843639466133225488) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 123156980039726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933397) (lf 882802288551657480) (lf 5704933397) (lf 5704933397)) (lf 16510779624)) (node (node (lf 120958896734348) (lf 116557896908816) (lf 120958896734348) (lf 120958896734348)) (node (lf 2056381) (lf 9371900858127027437632) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 6493992585651732906004) (lf 6510321749) (lf 6510321749)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 9371900836136794882072) (lf 59926403915789) (lf 59926403915789)) (node (lf 7822338331541218279556) (lf 1130517865612050452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 8781713119864653971494) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938927759) (lf 11678277678) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416605713) (lf 100067101294636) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323533) (lf 1130538760359821392) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 9076861061328427384936) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615582834835) (lf 7822194185559232315408) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 7822338320538517733428) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1044942872669356040) (lf 1761367) (lf 1761367)) (lf 114852675792889672121417788)) (node (node (lf 4362280977) (lf 7822131139562495524888) (lf 4362280977) (lf 4362280977)) (node (lf 12953559213) (lf 123158724870216) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 9076590800270807924758) (lf 1826911) (lf 1826911)) (lf 3359031))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577741) (lf 7084360459103108497438) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899528773) (lf 1130512369261789222) (lf 4899528773) (lf 4899528773)) (node (lf 15638257863) (lf 1044931879163985968) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175837705) (lf 963875884313002048) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170899) (lf 9298167914032467279916) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879407054918) (lf 134149009473563) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 13724936101521842143284)) (node (node (lf 7896026202252887867526) (lf 7527082309176361648144) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 8265006136212335362102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272597) (lf 1071986461069115400) (lf 6510272597) (lf 6510272597)) (lf 1148555360443547838)) (node (node (lf 1026919682631049378) (lf 6641611576436974796824) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523341879) (lf 138552693194836) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 8560081973902582349860) (lf 17114587295) (lf 17114587295)) (lf 3547567))) (node (node (node (lf 1006739467) (lf 878288798419763216) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 8265006123018195828766) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 1130534360165761072) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 1044936277210497080) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 15033983072) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 7896071250339426730030) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 747687700647411720) (lf 123709085556881) (lf 123709085556881)) (lf 13798732086115580952630)) (node (node (lf 466969) (lf 7822284257551779889168) (lf 466969) (lf 466969)) (node (lf 12953526455) (lf 9371909859828724056118) (lf 12953526455) (lf 12953526455)) (node (lf 778267) (lf 9076861010750892507148) (lf 778267) (lf 778267)) (lf 3260681)) (node (node (lf 2617548809) (lf 9297969744653746339864) (lf 2617548809) (lf 2617548809)) (node (lf 8657575999) (lf 137999715434504) (lf 8657575999) (lf 8657575999)) (node (lf 942147) (lf 882795695508586532) (lf 942147) (lf 942147)) (lf 3490125)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 7896107267041817853976) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 1130537656284774412) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 9076590809066900946982) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758472325) (lf 864780749256523806) (lf 13758472325) (lf 13758472325)) (node (lf 8781505959783715651726) (lf 7822203208151649861676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 138001863671876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 936857582734803014) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295670933) (lf 6641539514444890226704) (lf 14295670933) (lf 14295670933)) (node (lf 65424767508519) (lf 7084369478396991160372) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 1098975073886666760) (lf 64327135043605) (lf 64327135043605)) (lf 16510681272)) (node (node (lf 105014031999119) (lf 123154966773776) (lf 105014031999119) (lf 105014031999119)) (node (lf 1466539) (lf 123158187999296) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 828743703887020052) (lf 8389369941) (lf 8389369941)) (lf 3522861))) (node (node (node (lf 4630814725) (lf 3277173) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 123155503644696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 1130504671606538262) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 7305739412282139934768) (lf 7449944167) (lf 7449944167))) (node (node (lf 711647915559436422) (lf 1008905283517022260) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751783057) (lf 105564659515436) (lf 106114751783057) (lf 106114751783057)) (node (lf 8117504253868195217548) (lf 1130534363923857512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 9076897092324469669996) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171548823) (lf 9371720687753653223440) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505339063) (lf 9298113875234985246772) (lf 135802505339063) (lf 135802505339063)) (node (lf 7986667543) (lf 107760730013704) (lf 7986667543) (lf 7986667543)) (lf 1139548161054572732)) (node (node (lf 1297071879068254224) (lf 9371657641756916432920) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1548469) (lf 116561923440716) (lf 1548469) (lf 1548469)) (node (lf 6510338079) (lf 1062931984022339606) (lf 6510338079) (lf 6510338079)) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 9297969747952281223198) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 1130533259983028262) (lf 7047028807) (lf 7047028807)) (node (lf 16040911015) (lf 1098975074692530224) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059469) (lf 1144019869408149568) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 7084360467899201519662) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 1071934784021839880) (lf 1712209) (lf 1712209)) (lf 16980549861)) (node (node (lf 13745439023113) (lf 9297969740255699828752) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655861) (lf 8265042165009354391606) (lf 3825655861) (lf 3825655861)) (node (lf 6510272537) (lf 130850474541064) (lf 6510272537) (lf 6510272537)) (lf 70927023841345)) (node (node (lf 1368103) (lf 7822203197156533583896) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 138552827412566) (lf 12953575607) (lf 12953575607)) (node (lf 794705) (lf 792723702961012772) (lf 794705) (lf 794705)) (lf 3260741))) (node (node (node (lf 11476787339) (lf 900827137522073616) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 7896107270340352737310) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114362699792580) (lf 1130511270958104632) (lf 114362699792580) (lf 114362699792580)) (node (lf 9224444023324234301610) (lf 1098979472739041336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 17046986878) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 8265042160611307880494) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734800) (lf 1044925280483049480) (lf 123159329734800) (lf 123159329734800)) (lf 17114783975)) (node (node (lf 10268885140) (lf 9371810759746200797200) (lf 10268885140) (lf 10268885140)) (node (lf 12416622745) (lf 8265042170506912530496) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 8781397854696597929998) (lf 1827037) (lf 1827037)) (lf 3162391)) (node (node (lf 7046832167) (lf 7822239225953552613400) (lf 7046832167) (lf 7046832167)) (node (lf 8657575993) (lf 138001863180296) (lf 8657575993) (lf 8657575993)) (node (lf 1990885) (lf 8707800041680603316260) (lf 1990885) (lf 1990885)) (lf 3440975)))) (node (node (node (node (lf 1335435) (lf 3228003) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 7822338305145354944536) (lf 15772016811) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 1130511268139532302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 8560118003799113007142) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 10940039198) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719405) (lf 7822230229749414133804) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939107644646129676) (lf 1130534361642156102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584176538450182190) (lf 1062958372301406278) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 30238650343447) (lf 8264852992934283558928) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 9371765743541136310324) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 936849882931986440) (lf 121510330671253) (lf 121510330671253)) (lf 2072827)) (node (node (lf 122058542669966) (lf 139647641436176) (lf 122058542669966) (lf 122058542669966)) (node (lf 1548349) (lf 139650862661696) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 7305649325995941199894) (lf 16980386013) (lf 16980386013)) (lf 3506479))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 6420241643651337650206) (lf 97318390292621) (lf 97318390292621)) (node (lf 127007083520135) (lf 1130533258909286422) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986864231) (lf 9002839867066505691184) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206178758790) (lf 864791194952532022) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318457409680) (lf 7822338316140471222316) (lf 97318457409680) (lf 97318457409680)) (node (lf 8707854109071898083468) (lf 1130534364192292972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880243)) (node (node (lf 100615985488019) (lf 7822203192758487072784) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 9371954894725486215220) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 1071965570347876360) (lf 135804116164807) (lf 135804116164807)) (lf 70927023792239)) (node (node (lf 1368227) (lf 7084324427007554584600) (lf 1368227) (lf 1368227)) (node (lf 2072765) (lf 123158993305676) (lf 2072765) (lf 2072765)) (node (lf 1040479) (lf 7674593222366639472676) (lf 1040479) (lf 1040479)) (lf 3440955))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488437388) (lf 7822239229252087496734) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 91268055351323) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 9002893914660080746552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114358941237388) (lf 963886881576763476) (lf 114358941237388) (lf 114358941237388)) (node (lf 64325255864357) (lf 7527091332868290822190) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 828743699054886920) (lf 6510223433) (lf 6510223433)) (lf 16443547829)) (node (node (lf 31337759301641) (lf 7527091316375616405520) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655833) (lf 112162400469046) (lf 3825655833) (lf 3825655833)) (node (lf 5704851481) (lf 6789140486433576091660) (lf 5704851481) (lf 5704851481)) (lf 3285391)) (node (node (lf 127005875364007) (lf 9371729699350954491928) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 139653010145376) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 8707691955289546227748) (lf 123709958095056) (lf 123709958095056)) (lf 3211591))) (node (node (node (lf 42334217707533) (lf 10939924496) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221931) (lf 112160789856286) (lf 131403519221931) (lf 131403519221931)) (node (lf 127557309112516) (lf 1130533261190987832) (lf 127557309112516) (lf 127557309112516)) (node (lf 13429788191944845590604) (lf 8781541999571487998020) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268876947) (lf 6420151563962208682000) (lf 10268876947) (lf 10268876947)) (node (lf 134702591025301) (lf 112161863598126) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 792724797103849480) (lf 5839167571) (lf 5839167571)) (lf 16577650871)) (node (node (lf 12349284500) (lf 9298059812248247402512) (lf 12349284500) (lf 12349284500)) (node (lf 516147) (lf 7896125303430559924288) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 792711608333107214) (lf 1827027) (lf 1827027)) (lf 3408159)) (node (node (lf 3825606693) (lf 9297978751853001097240) (lf 3825606693) (lf 3825606693)) (node (lf 106115557171377) (lf 138004547862536) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990887) (lf 936838891037130788) (lf 1990887) (lf 1990887)) (lf 3408215))))) (node (node (node (node (node (lf 286725) (lf 3293529) (lf 286725) (lf 286725)) (node (lf 7046733833) (lf 7896071238244798824472) (lf 7046733833) (lf 7046733833)) (node (lf 106115624272048) (lf 1130494775330652172) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925283) (lf 1062939680603734052) (lf 1925283) (lf 1925283))) (node (node (lf 13758472331) (lf 819744752580083736) (lf 13758472331) (lf 13758472331)) (node (lf 131403519221903) (lf 123155906297886) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053954476615417994) (lf 138001058365496) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 936856483223175236) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268876933) (lf 7526956208386795044880) (lf 10268876933) (lf 10268876933)) (node (lf 9002857885867424759956) (lf 117659421818926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 1098969576328445960) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577896633)) (node (node (lf 14765162636) (lf 9298077826646756917264) (lf 14765162636) (lf 14765162636)) (node (lf 1564861) (lf 7896161332227578953792) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 9076861011850404134926) (lf 2056395) (lf 2056395)) (lf 3211553))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 7896161310237346398232) (lf 59926403964941) (lf 59926403964941)) (node (lf 117111478853765) (lf 1130494775867523092) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 8781587019075087368230) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387275) (lf 13087637548) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416622097) (lf 7527091331768779194412) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886871693) (lf 1130533262801600592) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 1062963869859545168) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517546404981246148614) (lf 6641602564839673528336) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 9298023803242437673012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098995421161226388) (lf 101163660148744) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70926889558125)) (node (node (lf 4362330129) (lf 7084261376612771282968) (lf 4362330129) (lf 4362330129)) (node (lf 8389107765) (lf 116561655005256) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 6789194535126662774806) (lf 16980353229) (lf 16980353229)) (lf 3424565))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (node (lf 97318390243469) (lf 7895990176750040891422) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 1130500274633703462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 8707755012281399296048) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898505) (lf 1135007172595253302) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421747) (lf 9371900847131911159852) (lf 3691421747) (lf 3691421747)) (node (lf 5033746447) (lf 130850474541083) (lf 5033746447) (lf 5033746447)) (lf 13724936101522781798452)) (node (node (lf 6715326495144419672198) (lf 6715425569931664982032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 7527136373262611120182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 114357799878664) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140204310388927)) (node (node (lf 3557072901) (lf 94568200896536) (lf 3557072901) (lf 3557072901)) (node (lf 8523358271) (lf 117661971955796) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 6789194542823244169252) (lf 15101321375) (lf 15101321375)) (lf 3375425))) (node (node (node (lf 4899086345) (lf 734170311808974864) (lf 4899086345) (lf 4899086345)) (node (lf 25841409253391) (lf 7527136360068471586846) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416009) (lf 1130517867491098672) (lf 5436416009) (lf 5436416009)) (node (lf 128108541542600) (lf 936849886153408568) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570453523) (lf 14362894422) (lf 5570453523) (lf 5570453523)) (node (lf 93091568025198314593337364) (lf 7379562416274619760686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396644407632368042000) (lf 1071939182068416520) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 13798732086116386390102)) (node (node (lf 3825410069) (lf 9371765723749927010320) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974297) (lf 9371900852629469298742) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054011318296) (lf 8707691942095406694412) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3178761)) (node (node (lf 8486322024707295297670) (lf 7896017195049270280216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325151) (lf 137998641561608) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 7674728330355460833316) (lf 843877) (lf 843877)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 7046897673) (lf 9371810764144247308312) (lf 7046897673) (lf 7046897673)) (node (lf 1614019) (lf 1130517865075179532) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 7305703377987562766374) (lf 1876069) (lf 1876069))) (node (node (lf 13758505101) (lf 1008895936929988632) (lf 13758505101) (lf 13758505101)) (node (lf 7010555477762724118670) (lf 139648580960286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 1130533261996294212) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 1062957272789778500) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136316053) (lf 9371630615761105649680) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 9371954891426951331886) (lf 1499191) (lf 1499191)) (node (lf 7852433477) (lf 891809487940616200) (lf 7852433477) (lf 7852433477)) (lf 135256306679992)) (node (node (lf 1302559) (lf 9298113855443775946768) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 8265105220901695832128) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 7674584206371291693076) (lf 6510321741) (lf 6510321741)) (lf 3440941))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 90671650296583557193433100) (lf 117657945423896) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412634141899923931268) (lf 1130531059751780372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 9076861025044543668262) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 13087653934) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362477585) (lf 7822284272944942678060) (lf 4362477585) (lf 4362477585)) (node (lf 130306960629957) (lf 114357799878683) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 1062977063999078504) (lf 1990771) (lf 1990771))) (node (node (lf 118207768879251) (lf 8264916043329066860560) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669491) (lf 8265060178308352278580) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667603) (lf 1062957271447273480) (lf 7986667603) (lf 7986667603)) (lf 114852565098911132447113276)) (node (node (lf 6509764625) (lf 8264852997332330070040) (lf 6509764625) (lf 6509764625)) (node (lf 1581245) (lf 138551887888456) (lf 1581245) (lf 1581245)) (node (lf 6510338135) (lf 8707691947592964833302) (lf 6510338135) (lf 6510338135)) (lf 3408183))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (node (lf 103915460010125) (lf 7527082316872943042590) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259987013) (lf 1130517866820010022) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 9076861030542101807152) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361882121) (lf 1008911880586788928) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308936883) (lf 9371954890327439704108) (lf 16308936883) (lf 16308936883)) (node (lf 12322848423588385046542) (lf 138005084897396) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16980549875)) (node (node (lf 7896026205551489900678) (lf 7822230214356251344912) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 105565330604086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167561) (lf 1099008059235991560) (lf 5839167561) (lf 5839167561)) (lf 1148555359906676926)) (node (node (lf 1026915284114751620) (lf 6715398552731947221016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228243487) (lf 139652204838996) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 8707655926492527198244) (lf 1843297) (lf 1843297)) (lf 3178821))) (node (node (node (lf 9597722763) (lf 864780748316999696) (lf 9597722763) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 105563719991326) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035271) (lf 1130537658700693552) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 9076861034940148318264) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 1144037461594194016) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 105564793733166) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085524113) (lf 792723697592205320) (lf 123709085524113) (lf 123709085524113)) (lf 17114783987)) (node (node (lf 3825410057) (lf 8265006115321614434320) (lf 3825410057) (lf 3825410057)) (node (lf 12416639129) (lf 123157516910646) (lf 12416639129) (lf 12416639129)) (node (lf 680011) (lf 1071933685718958092) (lf 680011) (lf 680011)) (lf 3326217)) (node (node (lf 7046750245) (lf 9371756720948718764056) (lf 7046750245) (lf 7046750245)) (node (lf 4362575921) (lf 137999849668616) (lf 4362575921) (lf 4362575921)) (node (lf 106994141370981130044981282) (lf 7674737337554715590692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539277)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 8265042148516679974936) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 1130538755796418572) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 792724802472640550) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758734477) (lf 878307491057238046) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715618958) (lf 7895990184446622285868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 1130517868967493702) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413527748780) (lf 8707908146763358076998) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136283269) (lf 7084261372214724771856) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508503) (lf 8264961099116549947444) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319301) (lf 96765613572104) (lf 134704470319301) (lf 134704470319301)) (lf 16376463544)) (node (node (lf 104464276177038) (lf 9298167898639304491024) (lf 104464276177038) (lf 104464276177038)) (node (lf 2056371) (lf 9298167925027583557696) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 9076861015148939018260) (lf 8389369933) (lf 8389369933)) (lf 3359023))) (node (node (node (lf 10000375941) (lf 3309941) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238057828838834188) (lf 138548666662936) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839069255) (lf 1130511268676403222) (lf 5839069255) (lf 5839069255)) (node (lf 7986815079) (lf 8560118009296671146032) (lf 7986815079) (lf 7986815079))) (node (node (lf 783705509597364358) (lf 12080930868) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751766673) (lf 9371810775139363586092) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707800064226900869260) (lf 1130537662458789992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662547) (lf 1108015259296120940) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834823) (lf 6641611572038928285712) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107859607) (lf 117659824472116) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 936857579513495560) (lf 65426781003799) (lf 65426781003799)) (lf 1139548160517701820)) (node (node (lf 319523) (lf 6420241640352802766872) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 9298113888429124780108) (lf 16980091061) (lf 16980091061)) (node (lf 778327) (lf 1071939183277096982) (lf 778327) (lf 778327)) (lf 3522871))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 8707655931444491223180) (lf 9371756724247253647390) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899528713) (lf 1130534359494672422) (lf 4899528713) (lf 4899528713)) (node (lf 16577781959) (lf 7305793459875714990136) (lf 16577781959) (lf 16577781959))) (node (node (lf 114910844559503) (lf 13423370312) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482805) (lf 7527082325669036064814) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 675621309442588680) (lf 5436448841) (lf 5436448841)) (lf 16980549845)) (node (node (lf 1677910037) (lf 9371756716550672252944) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 109963377180726) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839069209) (lf 6051207673089068548108) (lf 5839069209) (lf 5839069209)) (lf 70927023611969)) (node (node (lf 3691372583) (lf 7895990173451506008088) (lf 3691372583) (lf 3691372583)) (node (lf 12953575599) (lf 139652339056726) (lf 12953575599) (lf 12953575599)) (node (lf 1056865) (lf 7231952429390097743908) (lf 1056865) (lf 1056865)) (lf 3293509))) (node (node (node (lf 13624270987) (lf 918841536031588368) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 109961766567966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476249747652) (lf 1130512370469748792) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 7674737355146901635140) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 17047249022) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 109962840309806) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329702032) (lf 1062939679260966920) (lf 123159329702032) (lf 123159329702032)) (lf 17114783959)) (node (node (lf 101165338640532) (lf 7527172381168909221904) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526425) (lf 109964048269376) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 747675612059320334) (lf 1810643) (lf 1810643)) (lf 3277079)) (node (node (lf 3825524745) (lf 7896026202248525037592) (lf 3825524745) (lf 3825524745)) (node (lf 8657575985) (lf 138001997414408) (lf 8657575985) (lf 8657575985)) (node (lf 1876163) (lf 8781587017975575740452) (lf 1876163) (lf 1876163)) (lf 3457359)))) (node (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 15771984011) (lf 7896125281440327368728) (lf 15771984011) (lf 15771984011)) (node (lf 97926681079912863791333380) (lf 1130512367651176462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 8707691956389057855526) (lf 15906709733) (lf 15906709733))) (node (node (lf 2080514063) (lf 13087522846) (lf 2080514063) (lf 2080514063)) (node (lf 35737416622125) (lf 7896017206044386557996) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114897932) (lf 1130537660177088582) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485231) (lf 9076870049835984470086) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47830836387863) (lf 86871082516496) (lf 47830836387863) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 7527136372163099492404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 1044936275599491080) (lf 134704470204565) (lf 134704470204565)) (lf 2089211)) (node (node (lf 999903581552427150) (lf 9372080975723843518480) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362575925) (lf 9372081002112122585152) (lf 4362575925) (lf 4362575925)) (node (lf 1843421) (lf 7674584207470803320854) (lf 1843421) (lf 1843421)) (lf 3522863))) (node (node (node (lf 13221666949) (lf 3277175) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 6641602572536254922782) (lf 130304007577771) (lf 130304007577771)) (node (lf 127008023044231) (lf 137998776664086) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927751) (lf 9076626843361478115376) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 963877534855512118) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 8265060173910305767468) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449747527) (lf 1130537662727225452) (lf 7449747527) (lf 7449747527)) (lf 9224480056519836713138)) (node (node (lf 118208171532435) (lf 8264925050528321617936) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418967) (lf 138550545711156) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 1098987168514752520) (lf 135804653068487) (lf 135804653068487)) (lf 115457138711704186634747966)) (node (node (lf 1400995) (lf 7379472332187444281368) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 9298167931624653324364) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 8560036937906308562980) (lf 778271) (lf 778271)) (lf 3473723))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 100066161770526) (lf 1433647) (lf 1433647)) (node (lf 7047028805) (lf 137999850405926) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 882806690624864312) (lf 1908841) (lf 1908841))) (node (node (lf 114361021636750) (lf 14228414548) (lf 114361021636750) (lf 114361021636750)) (node (lf 64325255864341) (lf 7822239238048180518958) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 891794094777597960) (lf 6510223377) (lf 6510223377)) (lf 16443416757)) (node (node (lf 1677910025) (lf 7822239221555506102288) (lf 1677910025) (lf 1677910025)) (node (lf 4362543157) (lf 9298077847537477845046) (lf 4362543157) (lf 4362543157)) (node (lf 6510157849) (lf 7674584201973245181964) (lf 6510157849) (lf 6510157849)) (lf 3318163)) (node (node (lf 819750800901554310) (lf 7084360455804573614104) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12819292319) (lf 9372081019704308629600) (lf 12819292319) (lf 12819292319)) (node (lf 15101313244) (lf 8781478931584518651940) (lf 15101313244) (lf 15101313244)) (lf 3260743))) (node (node (node (lf 81000834017446539126980612) (lf 13087408144) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 9298077834343338311710) (lf 105015240155303) (lf 105015240155303)) (node (lf 630859) (lf 1130534360702631992) (lf 630859) (lf 630859)) (node (lf 13429788191944845590572) (lf 9002902928456405270596) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 99516071190675) (lf 6641512492847125954576) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 9298077843139431333934) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 828753594659684360) (lf 14430150867) (lf 14430150867)) (lf 140204310421687)) (node (node (lf 253979) (lf 9371846788543219826704) (lf 253979) (lf 253979)) (node (lf 516139) (lf 8265060184905422045248) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 8781478919489890746382) (lf 1827019) (lf 1827019)) (lf 3440927)) (node (node (lf 3288637449) (lf 9371765728147973521432) (lf 3288637449) (lf 3288637449)) (node (lf 869299194305118384) (lf 138004682096648) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 8707908128071660404772) (lf 1892547) (lf 1892547)) (lf 3424599))))) (node (node (node (node (node (lf 1106053) (lf 3342681) (lf 1106053) (lf 1106053)) (node (lf 3825606665) (lf 8265006119719660945432) (lf 3825606665) (lf 3825606665)) (node (lf 106115490054320) (lf 1130504670935449612) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990851) (lf 1071946879858491428) (lf 1990851) (lf 1990851))) (node (node (lf 9731940485) (lf 864780748853870616) (lf 9731940485) (lf 9731940485)) (node (lf 131403384971407) (lf 9298167906335885885470) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 1130512371275055172) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 8707908145663846449220) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147957909) (lf 7822104113566684741648) (lf 12147957909) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 9298122879135705120814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 91268055351304) (lf 1744981) (lf 1744981)) (lf 16577798329)) (node (node (lf 14765490324) (lf 9371864802941729341456) (lf 14765490324) (lf 14765490324)) (node (lf 1548467) (lf 8265096213702441074752) (lf 1548467) (lf 1548467)) (node (lf 1126021967398977738) (lf 1062927585975828494) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3260711))) (node (node (node (lf 872488965) (lf 3260781) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 116558433779736) (lf 59926672416805) (lf 59926672416805)) (node (lf 125907840311429) (lf 1130504671472320532) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 8707908129171172032550) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 864786796906020910) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477613) (lf 7822239236948668891180) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323589) (lf 1130534362313244752) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017663150) (lf 1071971069114302544) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 84023517546408279848181766) (lf 6715389541134645952528) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730988573316399126) (lf 9371810779537410097204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 891820483057057800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 114852675792889672658419772)) (node (node (lf 6509813777) (lf 7379409281792660979736) (lf 6509813777) (lf 6509813777)) (node (lf 8389107757) (lf 9298113886230101524552) (lf 8389107757) (lf 8389107757)) (node (lf 1810637) (lf 8707655918795945803798) (lf 1810637) (lf 1810637)) (lf 3473717))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577765) (lf 8264925058224903012382) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575395639430) (lf 1130504672680280102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 8707800048277673082928) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288473615) (lf 918839888039215168) (lf 3288473615) (lf 3288473615)) (node (lf 92487031301390908245950482) (lf 117659287601196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7449698319) (lf 138004682244206) (lf 7449698319) (lf 7449698319)) (lf 13724936101522781667380)) (node (node (lf 7895918115861830975622) (lf 7084360451406527102992) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 7822284278442500816950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 1062977062656868360) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1148555360443678942)) (node (node (lf 99517413499013) (lf 9297933715856727310360) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 9298122900026426048596) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 7305703376888051138596) (lf 17114587351) (lf 17114587351)) (lf 3408193))) (node (node (node (lf 4899151881) (lf 878285499884830736) (lf 4899151881) (lf 4899151881)) (node (lf 61026049810471) (lf 7822284265248361283614) (lf 61026049810471) (lf 61026049810471)) (node (lf 7047028745) (lf 1130531061630828592) (lf 7047028745) (lf 7047028745)) (node (lf 7449976939) (lf 8707908139066776682552) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 1144031966183538774) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 7527136368864564609070) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556937) (lf 1098960780235292680) (lf 123709085556937) (lf 123709085556937)) (lf 13798732086116386258998)) (node (node (lf 3825410057) (lf 7379562399781945344016) (lf 3825410057) (lf 3825410057)) (node (lf 12416639157) (lf 117659958689846) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 828739305840508940) (lf 761931) (lf 761931)) (lf 3211529)) (node (node (lf 3288653861) (lf 8264952076524132401176) (lf 3288653861) (lf 3288653861)) (node (lf 9371810785588483047582) (lf 137998775795720) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942181) (lf 8707745998485074772004) (lf 942181) (lf 942181)) (lf 3440973)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 7527172385566955733016) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 1130531059214909452) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 8560081975002093977638) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552868493) (lf 10939990040) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 9372080983420424912926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 1130534361507938372) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 1071964472044535876) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12147925125) (lf 6346391609265000529936) (lf 12147925125) (lf 12147925125)) (node (lf 31339772796967) (lf 138550143057966) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704818709) (lf 1044931877552914440) (lf 5704818709) (lf 5704818709)) (lf 16510779576)) (node (node (lf 2080563215) (lf 9371900831738748370960) (lf 2080563215) (lf 2080563215)) (node (lf 1564843) (lf 117660629778496) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 6494001592850987663380) (lf 8389402717) (lf 8389402717)) (lf 3457325))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 9298122867041077215256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670170696942895236) (lf 1130538756333289492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1062940780115361830) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 864790095440904244) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783085) (lf 7896071249239915102252) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886822541) (lf 138002668978256) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 9076870070726705397868) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301511) (lf 94567664025616) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 112162266251316) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667591) (lf 1071964470836232200) (lf 7986667591) (lf 7986667591)) (lf 1139548161054703836)) (node (node (lf 6510092313) (lf 86871619387416) (lf 6510092313) (lf 6510092313)) (node (lf 16980123837) (lf 139651399532616) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 828744803398647830) (lf 794719) (lf 794719)) (lf 3424567))) (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 7822230222052832739358) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 1130531060959739942) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1062946277673500720) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288473609) (lf 12886237248) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 138550008840236) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879407054862) (lf 138005219115126) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16443662549)) (node (node (lf 7896026205551422750854) (lf 8264952072126085890064) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 9371810780636921724982) (lf 1515577) (lf 1515577)) (node (lf 5839167513) (lf 1108015258624950280) (lf 5839167513) (lf 5839167513)) (lf 9408965512754617893054)) (node (node (lf 1026919682161262724) (lf 7084333434206809341976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8523341871) (lf 9372081013107238862932) (lf 8523341871) (lf 8523341871)) (node (lf 8657838175) (lf 9002803831672416895012) (lf 8657838175) (lf 8657838175)) (lf 3195205))) (node (node (node (lf 11476770955) (lf 878307490117713936) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 9298023791147809767454) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035269) (lf 1130538758212337712) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 1062950675720011832) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 16912769148) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 9298023799943902789678) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734856) (lf 828752495148040200) (lf 123159329734856) (lf 123159329734856)) (lf 16577880279)) (node (node (lf 101715094462613) (lf 105562780467216) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703129) (lf 138550679928886) (lf 106115288703129) (lf 106115288703129)) (node (lf 614427) (lf 7674584203072756809742) (lf 614427) (lf 614427)) (lf 3195149)) (node (node (lf 3825606695) (lf 7084369463003828371480) (lf 3825606695) (lf 3825606695)) (node (lf 4362543153) (lf 138000520839176) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 9076689887159191650340) (lf 1892581) (lf 1892581)) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 109961363914776) (lf 15772000427) (lf 15772000427)) (node (lf 46734412161093) (lf 1130494775464869902) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 7231952430489609371686) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046280383705464964) (lf 963859941058854942) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 95669054717996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 1130531063107223622) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 8781713137456840015942) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 7379409277394614468624) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633258023) (lf 100067638165556) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 882806686598234120) (lf 117112149942421) (lf 117112149942421)) (lf 1024123)) (node (node (lf 122056462221454) (lf 9371954874934276915216) (lf 122056462221454) (lf 122056462221454)) (node (lf 2056363) (lf 9371954901322555981888) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1062930884510711828) (lf 15101305045) (lf 15101305045)) (lf 3408175))) (node (node (node (lf 11074117765) (lf 3162487) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 139648178307096) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 98531217821732469624815622) (lf 1130517865746268182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 8707691961886615994416) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206245908618) (lf 13087703092) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 864788446912544912) (lf 109962706092076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898132620) (lf 1130538761970434152) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 1099009159552991342) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879239) (lf 7084333429808762830864) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669479) (lf 123157382692916) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 1044943972181000200) (lf 65426780905495) (lf 65426780905495)) (lf 9335178535360133824700)) (node (node (lf 417827) (lf 6641602569237720039448) (lf 417827) (lf 417827)) (node (lf 1548461) (lf 9371900864724097204300) (lf 1548461) (lf 1548461)) (node (lf 8523604055) (lf 6494001601647080685604) (lf 8523604055) (lf 8523604055)) (lf 3359035))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488486540) (lf 7084369466302363254814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 1130537658029604902) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 8560172056890246201400) (lf 16577781927) (lf 16577781927))) (node (node (lf 114910844559501) (lf 13691543628) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638579237) (lf 98967723868206) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223437) (lf 738671705165299720) (lf 6510223437) (lf 6510223437)) (lf 16980549813)) (node (node (lf 1677910025) (lf 7084369458605781860368) (lf 1677910025) (lf 1677910025)) (node (lf 4362543159) (lf 7822338321638029361206) (lf 4362543159) (lf 4362543159)) (node (lf 6510256201) (lf 9076473701182937939980) (lf 6510256201) (lf 6510256201)) (lf 70926889394241)) (node (node (lf 88859811120685952352403462) (lf 95667712540696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 9372081014206750490710) (lf 12953575583) (lf 12953575583)) (node (lf 8657838161) (lf 7674674287159932289060) (lf 8657838161) (lf 8657838161)) (lf 3342661))) (node (node (node (lf 909820592747806859) (lf 954852740864573456) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 97318524510375) (lf 7822338308443889827870) (lf 97318524510375) (lf 97318524510375)) (node (lf 127556839325892) (lf 1130517868027969592) (lf 127556839325892) (lf 127556839325892)) (node (lf 68726792478797) (lf 8560181070686570725444) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10182981059645284720658) (lf 5829855753602429288464) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 101716973625493) (lf 7822338317239982850094) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229187940496) (lf 1098968476816801800) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114783927)) (node (node (lf 101165338640532) (lf 7822320286348798918672) (lf 101165338640532) (lf 101165338640532)) (node (lf 864792845495992472) (lf 9371846814931498893376) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 8707655914397899292686) (lf 1810635) (lf 1810635)) (lf 3326231)) (node (node (lf 7046897703) (lf 8264961083723387158552) (lf 7046897703) (lf 7046897703)) (node (lf 96718788228421268288241712) (lf 138002668584968) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876131) (lf 9002947946860493013028) (lf 1876131) (lf 1876131)) (lf 3539279)))) (node (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 112160387203096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 1130531059349127182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 8781478932684030279718) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154255887) (lf 1134996726899245086) (lf 3154255887) (lf 3154255887)) (node (lf 26941189365777) (lf 8264952087519248678956) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724082829) (lf 1130538759688732742) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452463) (lf 1071965571556163654) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447000599) (lf 9297870661063897497616) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 7822284277342989189172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364932) (lf 1062950674377408520) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056435)) (node (node (lf 2080579601) (lf 6420178589958019465240) (lf 2080579601) (lf 2080579601)) (node (lf 4362575917) (lf 7822338331533634011208) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 8707601875600417259542) (lf 14832804045) (lf 14832804045)) (lf 3162419))) (node (node (node (lf 13221798021) (lf 3309943) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 94568603549726) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575462789314) (lf 1130517866685792292) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927719) (lf 828759097049808944) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 1008906383028650038) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564995960976) (lf 112161729380396) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436399631) (lf 1130538762238869612) (lf 5436399631) (lf 5436399631)) (lf 2007157)) (node (node (lf 100615985488007) (lf 95667175669776) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015642742935) (lf 139650057355316) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 108860241657864) (lf 135804116066455) (lf 135804116066455)) (lf 115457138711704186634616894)) (node (node (lf 1466531) (lf 7527046284777389129752) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 9371954907919625748556) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 8707610890496253411364) (lf 8523603999) (lf 8523603999)) (lf 3506491))) (node (node (node (lf 1140924423) (lf 3473791) (lf 1140924423) (lf 1140924423)) (node (lf 26941189316623) (lf 9297978755151535980574) (lf 26941189316623) (lf 26941189316623)) (node (lf 4899512329) (lf 1130504673351368752) (lf 4899512329) (lf 4899512329)) (node (lf 1621353597059760200) (lf 8560181064089500958776) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114361021636748) (lf 14228676692) (lf 114361021636748) (lf 114361021636748)) (node (lf 64324987297813) (lf 7896026214343152943150) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 1044916484389896200) (lf 53331750395977) (lf 53331750395977)) (lf 9298262528114529304756)) (node (node (lf 3825410071) (lf 8264961079325340647440) (lf 3825410071) (lf 3825410071)) (node (lf 35737953542169) (lf 7896161326730020814902) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549291054145634376) (lf 8707601870102859120652) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3449251)) (node (node (lf 1035927981531652258) (lf 7379508360984463310872) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 17114325175) (lf 139654889193596) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 9002839860469435924516) (lf 123709958095056) (lf 123709958095056)) (lf 3293511))) (node (node (node (lf 9731940491) (lf 734173610880778264) (lf 9731940491) (lf 9731940491)) (node (lf 97318524477583) (lf 116558836432926) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 1130537659237564472) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 9076689904751377694788) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108257235091) (lf 6715299469142098378768) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 7896161322331974303790) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 936839987327189000) (lf 14295916691) (lf 14295916691)) (lf 140204310323415)) (node (node (lf 12684796045) (lf 7822338300747308433424) (lf 12684796045) (lf 12684796045)) (node (lf 417835) (lf 112163071557696) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 828740405352136718) (lf 2056415) (lf 2056415)) (lf 3473695)) (node (node (lf 7046832165) (lf 7379562404179991855128) (lf 7046832165) (lf 7046832165)) (node (lf 869299194305118384) (lf 138005084798984) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 1044925282094219300) (lf 1892515) (lf 1892515)) (lf 3178841))))) (node (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 7046897713) (lf 105563317338136) (lf 7046897713) (lf 7046897713)) (node (lf 565315) (lf 1130511268005314572) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1098968477622763556) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787525) (lf 878307490654584856) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015105872015) (lf 9371954882630858309662) (lf 105015105872015) (lf 105015105872015)) (node (lf 42336231399437) (lf 1130517868833275972) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 1044942874280263748) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295441557) (lf 83572547584016) (lf 14295441557) (lf 14295441557)) (node (lf 9002857884217955877012) (lf 9371909855430677545006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933445) (lf 828759092217905160) (lf 5704933445) (lf 5704933445)) (lf 16443580601)) (node (node (lf 14765490316) (lf 8265096187314162008080) (lf 14765490316) (lf 14765490316)) (node (lf 1548459) (lf 116561118134336) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1071934785230585870) (lf 1810525) (lf 1810525)) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 9298113859841822457880) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172896167502018) (lf 1130512368053829652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1044926381605847078) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387271) (lf 1008901984982138926) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288702993) (lf 8264961094718503436332) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 1130537660848177232) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017630382) (lf 8781713156148537688168) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 87421443301523) (lf 7084324422609508073488) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957927) (lf 109963242962996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653250196) (lf 936856480001851400) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 114852675792889672658288700)) (node (node (lf 6510092319) (lf 7526983234382605828120) (lf 6510092319) (lf 6510092319)) (node (lf 12953559221) (lf 117661166649416) (lf 12953559221) (lf 12953559221)) (node (lf 2072797) (lf 8781442895090918227990) (lf 2072797) (lf 2072797)) (lf 3522869))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511117) (lf 95668115193886) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 1130511269750145062) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 8781587024572645507120) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957193) (lf 954868685058244672) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 123156845821996) (lf 12282405043) (lf 12282405043)) (node (lf 7449665551) (lf 1130538762775740532) (lf 7449665551) (lf 7449665551)) (lf 13724904574675183108148)) (node (node (lf 7896026205551489900690) (lf 7379508356586416799760) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925142) (lf 7896071254737473241142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 127551939608584) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1148555360443678910)) (node (node (lf 810742502000967812) (lf 9371720692151699734552) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228309023) (lf 123159530176596) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 7674638258362913259556) (lf 14967038111) (lf 14967038111)) (lf 3522881))) (node (node (node (lf 79791760533807327459983364) (lf 734173610343907344) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 61026049810447) (lf 7896071241543333707806) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455614661) (lf 1130533260654116912) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 8781695115361749106744) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 7822284274044454305838) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912724066449) (lf 82471962198024) (lf 114912724066449) (lf 114912724066449)) (lf 13798700558169410289718)) (node (node (lf 204809) (lf 7527136352371890192400) (lf 204809) (lf 204809)) (node (lf 106115288719513) (lf 9298122883533751631926) (lf 106115288719513) (lf 106115288719513)) (node (lf 761883) (lf 9076689873965052117004) (lf 761883) (lf 761883)) (lf 3227913)) (node (node (lf 3825524773) (lf 98966247473176) (lf 3825524773) (lf 3825524773)) (node (lf 1581121) (lf 90162369617928) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 9002893903664964468772) (lf 942183) (lf 942183)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 7822320290746845429784) (lf 3154485291) (lf 3154485291)) (node (lf 1663171) (lf 1130533258238197772) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 9002803832771928522790) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988677) (lf 13087473688) (lf 11610988677) (lf 11610988677)) (node (lf 8781442908838841073806) (lf 7084333445201925619756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 1130538759554515012) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 8560226107782356140102) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14295408773) (lf 6420178585559972954128) (lf 14295408773) (lf 14295408773)) (node (lf 31339772698647) (lf 139649654702126) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433429) (lf 1062946276330831880) (lf 7852433429) (lf 7852433429)) (lf 135256306679992)) (node (node (lf 86441664369572064459407374) (lf 117657408552976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056383) (lf 9298122889031309770816) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 6789194534027151147028) (lf 6241820749) (lf 6241820749)) (lf 3506477))) (node (node (node (lf 4630683653) (lf 3195253) (lf 4630683653) (lf 4630683653)) (node (lf 90673421184014633310388236) (lf 9371909843336049639448) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412670172895966150788) (lf 1130500273559961622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1071947979370119206) (lf 1892455) (lf 1892455))) (node (node (lf 6420178585566483398790) (lf 963877534721294388) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524526737) (lf 8265006130714777223212) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898132676) (lf 1130533264412213352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852679219) (lf 1071986462277091436) (lf 7852679219) (lf 7852679219))) (node (node (lf 100615985504407) (lf 9297933711458680799248) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 116560312827956) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839052823) (lf 1098986069003108360) (lf 5839052823) (lf 5839052823)) (lf 1139548161054703804)) (node (node (lf 6510092305) (lf 9297870665461944008728) (lf 6510092305) (lf 6510092305)) (node (lf 12685058221) (lf 7896161338824648720460) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 9076861016248450646038) (lf 8523620447) (lf 8523620447)) (lf 3473719))) (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 98966650126366) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416071) (lf 1062940778772611099) (lf 5436416071) (lf 5436416071)) (node (lf 16040911047) (lf 1071953476928258096) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316511015053) (lf 13087801408) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308953267) (lf 139649520484396) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879407022094) (lf 1062926485121237000) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16443662517)) (node (node (lf 1253401) (lf 98965710602256) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 7896107283534492270646) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272585) (lf 129750962896904) (lf 6510272585) (lf 6510272585)) (lf 70927023841377)) (node (node (lf 8412526040113556504708) (lf 7527055291976643887128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 123159664394326) (lf 8523341855) (lf 8523341855)) (node (lf 8657838161) (lf 9076590807967389319204) (lf 8657838161) (lf 8657838161)) (lf 3227973))) (node (node (node (lf 13624254603) (lf 900809545336029200) (lf 13624254603) (lf 13624254603)) (node (lf 91277957880799342247591950) (lf 9371810767442782191646) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044949476249747652) (lf 138000521494576) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 1071957874974769208) (lf 16040943787) (lf 16040943787))) (node (node (lf 945853788350218387) (lf 16913031292) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322573461) (lf 9371810776238875213870) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912656949392) (lf 936838887815544840) (lf 114912656949392) (lf 114912656949392)) (lf 16577880247)) (node (node (lf 101165338640532) (lf 9298023783451228373008) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526453) (lf 139650191573046) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608356753915930) (lf 6789149494732342476814) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195157)) (node (node (lf 3288653833) (lf 7527091320773662916632) (lf 3288653833) (lf 3288653833)) (node (lf 70922862534705) (lf 138001057775624) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925349) (lf 8560226089090658467876) (lf 1925349) (lf 1925349)) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 9298059816646293913624) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943860034904130) (lf 1130500273023090702) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 7674674288259443916838) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 1008895937332641822) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 7084360466799689891884) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 1130533262130511942) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 9076861042636729712710) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 7526983229984559317008) (lf 1237015) (lf 1237015)) (node (lf 65424633258007) (lf 9297978767246163886132) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 891813885987192840) (lf 134705007206597) (lf 134705007206597)) (lf 1040507)) (node (node (lf 122058542669974) (lf 138548129792016) (lf 122058542669974) (lf 122058542669974)) (node (lf 1126004373065187498) (lf 138551351017536) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101305037) (lf 6493992586751244533782) (lf 15101305037) (lf 15101305037)) (lf 3457327))) (node (node (node (lf 13221601413) (lf 3211639) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 9372080980121890029592) (lf 97318390292645) (lf 97318390292645)) (node (lf 118210990497927) (lf 1130531059885998102) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 8781478938181588418608) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206245908614) (lf 1135006073083625524) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 105564995961004) (lf 9371846803936382615596) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854107422429315212) (lf 138004279591016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 1108016358807748718) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782161559) (lf 7527055287578597376016) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 9298167918430513791028) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 1062958370958917640) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2089087)) (node (node (lf 1351843) (lf 6715389545532692463640) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 117661435084876) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 6789149506826970382372) (lf 6376054815) (lf 6376054815)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 7527091324072197799966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416069) (lf 1130538757541249062) (lf 5436416069) (lf 5436416069)) (node (lf 15503777959) (lf 8707746009480191049784) (lf 15503777959) (lf 15503777959))) (node (node (lf 96766755192972) (lf 13691805772) (lf 96766755192972) (lf 96766755192972)) (node (lf 64324987412517) (lf 7084369475098456277038) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 747678904554258440) (lf 5436448785) (lf 5436448785)) (lf 16443547861)) (node (node (lf 204823) (lf 7379517363785671557136) (lf 204823) (lf 204823)) (node (lf 35737953558553) (lf 8265060179407863906358) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510256153) (lf 6493992581253686394892) (lf 6510256153) (lf 6510256153)) (lf 3187075)) (node (node (lf 100617059360903) (lf 9297942723055982067736) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114341567) (lf 138553498501216) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 8560118002699601379364) (lf 123709958095056) (lf 123709958095056)) (lf 3162439))) (node (node (node (lf 1155085) (lf 1008895936393117712) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 8265060166213724373022) (lf 97318524510351) (lf 97318524510351)) (node (lf 127557309112518) (lf 1130531062167699512) (lf 127557309112518) (lf 127557309112518)) (node (lf 68726792233005) (lf 8707755023276515573828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182981059645284720644) (lf 6346364587667236257808) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 134702591025317) (lf 7896125293534955274286) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 90168543707144) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 12349284502) (lf 109960827043856) (lf 12349284502) (lf 12349284502)) (node (lf 499755) (lf 7822338327135587500096) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 8781442890692871716878) (lf 2056413) (lf 2056413)) (lf 3359007)) (node (node (lf 7046750217) (lf 100065759117336) (lf 7046750217) (lf 7046750217)) (node (lf 106115691389105) (lf 138004279394312) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 9076734923155465437220) (lf 1925351) (lf 1925351)) (lf 3244369)))) (node (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 9298077831044803428376) (lf 1417261) (lf 1417261)) (node (lf 117111747322053) (lf 1130533258372415502) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 9002839861568947552294) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154370575) (lf 963877534184423468) (lf 3154370575) (lf 3154370575)) (node (lf 4362477615) (lf 98967589650476) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871749) (lf 138001997889606) (lf 130305886871749) (lf 130305886871749)) (node (lf 139654017663206) (lf 8781713142954398154832) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 47832447049751) (lf 9371657637358869921808) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 1071957873766367240) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056427)) (node (node (lf 4362330137) (lf 6641539518842936737816) (lf 4362330137) (lf 4362330137)) (node (lf 8389140541) (lf 112163608428616) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 9076536757075279380502) (lf 16980353237) (lf 16980353237)) (lf 3375413))) (node (node (node (lf 1105927) (lf 3342711) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 7084333437505344225310) (lf 130303739125901) (lf 130303739125901)) (node (lf 963880284776317062) (lf 137999716188196) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 7305793455477668479024) (lf 7986798663) (lf 7986798663))) (node (node (lf 1140973577) (lf 12215148598) (lf 1140973577) (lf 1140973577)) (node (lf 105564995944592) (lf 7896161321232462676012) (lf 105564995944592) (lf 105564995944592)) (node (lf 7449747471) (lf 1130537662861443182) (lf 7449747471) (lf 7449747471)) (lf 68727329169461)) (node (node (lf 118208171532423) (lf 9297942718657935556624) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802505322647) (lf 9372080995515052818484) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951430) (lf 1044949469739221000) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 115457138711704186097745982)) (node (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 138552156323916) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 9002758795676143108132) (lf 15101321431) (lf 15101321431)) (lf 3522875))) (node (node (node (lf 1140924421) (lf 3506559) (lf 1140924421) (lf 1140924421)) (node (lf 61026184060967) (lf 9371765731446508404766) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259970569) (lf 1130511270421233712) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 8781541992974418231352) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 1135023667417153620) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 100067235512366) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395921) (lf 792716001010696200) (lf 53331750395921) (lf 53331750395921)) (lf 2023543)) (node (node (lf 204821) (lf 100065222246416) (lf 204821) (lf 204821)) (node (lf 3825639449) (lf 116560447045686) (lf 3825639449) (lf 3825639449)) (node (lf 1549285556453179416) (lf 6789149493632830849036) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3482023)) (node (node (lf 1035923583015338118) (lf 7527082313574408159256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12819226783) (lf 137998104625160) (lf 12819226783) (lf 12819226783)) (node (lf 15101313232) (lf 828752499980042276) (lf 15101313232) (lf 15101313232)) (lf 3342663))) (node (node (node (lf 112709673787531) (lf 878288798956634136) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221927) (lf 9371900839435329765406) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 1130538758749208632) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 891820486949388356) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925139) (lf 7084234350616960499728) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 116559910174766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 1044926379994693640) (lf 16309215443) (lf 16309215443)) (lf 9372058511608756486326)) (node (node (lf 14832279693) (lf 8265060158517142978576) (lf 14832279693) (lf 14832279693)) (node (lf 417819) (lf 9298077853035035983936) (lf 417819) (lf 417819)) (node (lf 1728715) (lf 8781532962685419290638) (lf 1728715) (lf 1728715)) (lf 3490079)) (node (node (lf 3825508361) (lf 7527136356769936703512) (lf 3825508361) (lf 3825508361)) (node (lf 106115624304824) (lf 138005219033096) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 8781713118765142343716) (lf 1990891) (lf 1990891)) (lf 3211609))))))
set_option maxRecDepth 524288 in
private def p29120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c7f28dd50e0a1c1c1a58df91bee37d46dc863f1fbe14b435687230fb21f744228811105e20f436086c30dce1414285850f05a60c646f18d8b1b3600ec7f54fe583e608146dc8dc703723f940ef4ff78c3e378a79bc047081214bc21a87d70fb6210c41487630ee63cda7b9c06b019e02ca1a5c047081206e43258f4703c2366c18583351bee0d2c29a87d70fb6210c41487630ee6056c79bc0670002048a2a3c6491e6e11a46f184070056151a79bc40d08863cdc2828f729feb199c3464ff3866a07827f8c407005610727f7c6670d453cfe0b68f3e9fdb1cdc39c8f291be53fae0b68fac9ee7142c2878de31ee6362a7bbc219072d11066f1846908811ba67bb87cc8dcb1ba42f386e49fd3192420686f90e02110c6fa84691bc63f9e0158fd09fcb3f7413e8fe39be6131c6b64fe18c963d1a7efc4090c7e14b421a4fdd84fe3d127edccef017e35b402981f71b713f661f18fd78b92065a11cc24704720e5a7e9cfd30cb93f562bd84ae9fa720444104fd1880e185c2a3c50b083915162a285790a8d3c9602d8f249f9f13ec2a14fcd8a1a1072352c40b0d490486204843502423f343ed4a1182b614bc508434b8c7e14d421a434986920e2c1a5404980920634090443d881a10f27e6c8290ee50c2602a8440860b0c241c283049f9716fc2ec4f0d80b63c327e4c1310b8e150a7e3c1071f8b16842904fc38bd61b8c40b8845106d3f065508b23074a2a5a550c39f07360e74550414b8aee15c41ee8748828f052c00881468a2f1bd428b4fbf836e00d40e34fbd86be0d441ad89ec8d2716542ec468f8d2617bc3474fbb8e2a164c03c8f5d0cee08c47dcc84f0f1b20b43c647918f921e42442c20f04e10cc628a858486570cc4195839690fb3ee444281a310f93ee60ce81a911213ede1ec83429f6b03940a24fb38d2e13347d8c7e310961fba766c2710e2e3b327d7c4d717713eb607281149f5701ac0594fa980d602ba7d3c06b01293e961618f7187023dc442340ed81da16127c7c5711f1d3e460808f909f473e8c51881a513593e8e0ce81ab1505078e32a81e289370f4c24d4fa19f42281c0ce8a6a9f4306a40d189ac9f3f02cc109806b04ad3e765c88f9b835228c27ccc1af0bc306ac50345df8bc215c42ef47bf90c20e043e487be9f2f0c7c7cac85b0f5b21043d64f93881618a421785a10a3606127c8c5a1030926ae7c889ab035e06944d149ab9f2226ac0d18a049f2306740d581a914d13e3e05981989f1b1f647c5c845105d3e2603580b09f0f06ec10980209f0b0f4c1fd4f83802618227c0c6510d453dfe13f86a29efb10240278434906320a44184f7b858e0e5a7bcc1b90ca218227bbc8450ec93dd6108828a8d6f182438e86b70b093dce01d842c9ee3215c3da4f6f877e0fd2392c39f0e493db6203841a9ed7210c3eb4f6996e629cc0cf8a148e4b1c5439246b38e3a1aca7b3c4070c22116420d46b38d6616127b2c19707c60f7c05b4f6388f6162c2494f618b920f8c3a546a787b61a9a7afc3d70e361bac3a44f5d874a19dc39447338e360f5c2e087490c9a0eb42cc87330cce10122b2c5c11eb5126e10882ad0521125624a856509353d6e38d83d70e953d663ae877a9eaf2e445ec875117ad3d562d18732880b1c6439887330d62188c3044403880a0e0c2014f53807610a27a8c66d09053d3602c8f4c9e9f0ab47774f4d881a14f432984449e970f843a64f498c42198a7a3c1b90666078228bc3dd1dfd144e28985170b093d160dc864b03bd3d0e36d870e9e83103423586490885200601d81148eb31d64400855e9e7f03940a4474d8e361d3279ec4fb0b0920ce2348f328edf21143b7475b8eb620ca79dc62d007a10aa79cc8110fa53cde294855e9e6b11ac799c6491e5d283e2868a0e9e6309ec13a83968ff720a440047778ff61dda21fc40d087d3cbe20684409e5b193c32b828c9e4b103479244cb89963cae3af877c9d97189c34647f39d961fca794c6670d3d3c9e38d81e30ca219543a64f258cae1102791c65503c13c862cd8eba9e3f0ed475c4f1d821e04040104eb98b423ae278dc40d08893c66206865708893c5e0dc865703c53c561d584009e270ea41ff4823875a10023f6c8570fd91e9e41c88228ec31d843d34f118e321cca787c8450f993c3632b81e09e17208c41c87ce8ebf1d7c3f9478990961e223fdc857108d1d763ae87fa9e131eb442087f09e0f1694782c3ab030d3c0e2af8f018f9a21143ff4ebd8b4a3af277ec5a71df93bfe38d87469dfb0ee40c34efb8cce1a2a77cc7a31082213277bc21105193bd62fc85ff0d3d3bce2f685ef0d3d3bc642a88469ddf0ea41fd4eed87220a52775c091030d3ba60dd81bd072d3b9e10882549da30ef47684ee59db20fd2771c0ad033103b607681969dc31f143d0c84b0f413b7e20784110b093b761638edb84220ebc1cb4ed990921f1276bc3b11dab04140c24ed392ee068c5394ed185860c7a767c10b02f11a9e09781968d4b18a421640b78d4a17dc35340b5816a003c05b481590c20fd43e3c7610f8d1e6e3b0879a8eaf1d5c40a85ea9d9b3b1c39f4ecb905a2172764c13302ed3b1e42e8797905a1e5a3c9c8570f253b1607280209d8713ec290484990962122760c8570eed3afe42f877f90261dfa42ac85710a93af60498ebb876a061a75cc1070309) (ReplayFast.packedGroup 6 0x37aa024c05d19de07dc6dc81b90416375441b8dc700921ff402d86571e1a366c0ef832d04fa35b40ad8121032606344d6412199de01741058dd503ee36e402481b906d63c32024c05d1bd633bc0fb8db90372082c6ea88371b8e01245388d9a809333bc0aa805d1bd618d42048cef08aa048429484350fb620a43b987d710861d8c0fb8db9024a014c41e8d6d00ce0004024412580ba37ac31a840919de11540908529086a1f6c414877303ee36e40dc88371b8e0494000883e824b33bc02e8deb0c6a102422a81210a5210d43ed88290ee61f5c421876303ee36e441b8dc700ce02ec2f18529037209f40ed830b05d60492090c05d19de37ac0fb8db90372082c6ea88371b8e29c402e8cef1bd6115431a840903ee36e46cd863900a635b40ad852f086a1f5c421818d017e1d8c090800100cd28460dc83350caa077231ccd9b00ba33bc6f5845503ee36e40dc820b1baa20dc6e3865b0ee237dc29a847714220dac0ed827b04fa18e20f0c1b903c2077c1938f30907f048c185883e8ee306e43b84835880e18447e64519881220d2198c519066130f62888af1880e107211dc66b047529c61998057107f20fc0ed41e380ae06e41a081e2907f09f413f8fe2907b3f6c02e483780ba082467747fd83721ff241ac52f0869200e0228803037236e2419c1b9066a3c32401c045008636e46cd87fd86663c323c2c06f0b091dc632a8ff280bb33bc6f787850c920174223845d0ee114f620680590a7a110a3e6c59d0a411ed632286628ee31dc46f147859bd601742298cee8ee3187c33147478c2e14443634227844e185424786e88c7f005c05c42778b8217720eac8570f6a0e0202ecdef00ba00fc13b805b00b201546dc8d9b19de35b40d9863f0e0a1c1c6fb8df502b60c6432085310d5a1b9c41d883f10521f043c287690eea0754091812500020264033463f80b636e467781f31ba909de6f7805d04ee37ac67787051bf237dc20d852d0fae210c3fe8f3685d7062c05a42779baa33bc1758dd519de00fc02b80531b3635b405f8deb0a5e33bc0b58df904ee000402485d30eea18fc2b042778a5e05ac033876b0f82201413b46e58bfe1a8a02ec05d19dd1b8e0dc8f0c8a4f1be41a445238a4615cc293463f8f82201231ccd9b1ada064c0c68a70885b102c21645478b42060a222c5ef0d4511062bf857b0a7d0cbe1c8828a81bf210c3b8405d9bde037c197864900ba182c31f87071bea185c6c58de2865f059c6f58047106a18fa175c1f31b710a1e20580370881017e17982eb072d0176372806100be18fc3838df500ba20d46f587051bee19241438dc70c7236e4320840d1bf202ec19785df017e174c6b68b6b03a611142e986ad04ee1ffc401884510221f3441e8fd10dc6378c39c84691be60a0c578432f8e0a37dc3838df50c7236e43208c3d06160da42a385311b360cbc19488328c7319240dc8f471fba07846cd8df3061614c431c8546850f37dc6fc8061187a0aac0f780c11b7235b40dc81df03c20a1c144836b06d21d1c6f98739141520d63828df71bf23f7c29687d710861ff413b463f9baa07cc1028db90c7e371a2a3c6ad0dce20dc41a884510861f343fe8546906708e415f45478a8e3f447fb46e98cca19f2372c0c71ab51a6613e8f448c7f3d1413e85e3817e35b2220c4ad0855037e6f780df0bc6179430588331bee1a646f886e51baa1c1c2208df91bea36e430b80451bc618fc32486451bd637cc7ef852d0e721ba231fc0450cc611a431f8dea8d3320cc3098df50e0e37540f98db90c961a647f28dea90671c044198df50c2637c279bc16704ef174c2b0423b84ee08ec038821c8dd31f7437486e28d8704dc0bb441b808e3f7a06fcdef01be186c41986e51baa1c1c6fa84411b72011420d8de30d8637ac3248d8b88d2198a361c0df106637dc3728dd5088236e432080450e0e37d43568df91fbe14b436187dd0c8a20446f9883d0e721b8a20dc02b08363f42361c0df10661b946ea84411b7237dc32080450e0e37d43568df90c7f3f7c29687dd102220f47f686e288831c1c6fa8df70372192c0f08f470616366c31f8deb081a11040ad80430d8518fe0ad863f1e6d1b964198df70c3607cc1028db91b8e06e432581e103be3f74185827d1be6198c6b6804102d63f946f5840d08d2378c01580670ed61f0441f8df90e721b94222c529088920ce30d86470e0a37540f9816b1fca36e46f581b903c20d047f48d9b0cc61f340218469108a378c3b2802b00cd20be3e0883e902f211440b85ea8dd3204441e434b8372078206fcdf10696103432486e91bee037c6dc81f31baa1c1c6fc8df50d5a1c8c220802b0a163f44360875b8eb61f4a415c8431069037e1a586e91bee19242068df1037207840ef830b07b21a646ea8f47064e366c29880df08811a6632481b903be096c6fb820502d6371c7ee827d1be635b402086991066378a34cc6390cca00ac033876b0f8220ac6fc87390d311ba6324840d0e0a37540f98db90372078437c844488371f34422876502ce019a06fc15b008630f4203802b00ce1d943b1884510861f343b8841b083a048c247850d01be356c6c58033004201b40be83968d8700ac7e886e900cd0d2e6f88deb08120d2c317864b0c8a191c6dc8df31bee06cc0f986651baa1c1c6fc8df50a5a1ce43568fc28697)) (q (ReplayFast.packedGroup 6 0x5540ac8e01064e3aa40fb820b041211547158e6b1c96403c74b432782b23804310827b888e35342298e970c92198a0accd4d088e080c0f48ea91c56056474b805b1e6505662298d4c82ab353413d83271d52056470081e903fe38ac735883f02aa36ba0accd4d197a18840e681591b5e3fa471581f31e6239aa7f4c0571fd13cc66a682f502c2364a0accd4d02b2054473582f51b250c9e6a68cbd03ee082c10482031c5639ac7258e01200240340f085ed039a072c17482371e620e5c19681da84f735340128cbd064e3a5c13d8d83008202f403387650eda402c75481f7041608241018e2b1cd6392c700900f80b6195c0f0900d84820bc40e3500b9a9a02f4034900b1c0207a4715805b1fe712fc7f9500b8c92353401286210396087c03d84851e1a3a242458ea108d6198a786c469085509ee6a6802520123aa413d82811c963a8434c80cb1c5607a402281f31c02019c73586210ed207343fd82f505ee364c7588eb30b9e3c32804c0551a9a07dc1048e2b1c9609f4801c65703bd0c9e6a68cbd09763a842638d8305023aa40fb820b0412080c7158e6b1c963804029827d03b6077c193832d0bda07340e582f11f6b08dc1cb42819a9a32f413d8e4b01a61a6471581e903e638047358621039a072c120823705d20e5c14083f7057909ee6a68cbd03de07ec7158e0100a63fa2125cead1a9a32f41258e01040607a40fd81ff1d5238ac7258e6b0d32192c6c1827b048e3ed40f0427b9a9a092c70081e91c5607ec72582031d521a646c181ff1cd620fc6d78ead017e05540c6900304f6064c80480d5097e3a82804cd4d03fe39ac0fd8e4b11ea24340e0891106da0afa803c4470cc5400e34c90031e8940160aa8d4ca007360c7dac05b1f69092e6a690051cd6092c71581f703de400a802cd4d040a082c801ce4b1d52090c7fd424b9d5a353465e824b1c9608247548fe92003016c0298e97098e360a125c24b0486072c7df85ed0bde0ba40f08f31001e077410e832d072d092e178824a9fff18ac0e64ffd825603ba7fdc62103953fe628f8ff78af217627f9cf351d413fb62868af09fd71b6c291424b8496071a7f4c64b0c423f961a581df039a178c0e54fe38c5a07327f0c3a907f63f761c682549fb71efc39d4fd38c5a072a7e6c24303951f6e026852f0eb31d643ed4fb5898e3a5a6cfc105076216940c2482d850602ca25cc2831ee512ce259857509711066017841884b3039412c8fb485130a2441645198a5e367a026c04d0a31202e36586088dcf1ab47e886e710161f427e1c36707f537b61cb823f847e19ac6f64fbb858e0bfa7b3c2190c113d8e1d383009ec314c4373451b8a3610ba7aec5f70d1137b6036821c9b3337b46cc4f5587aa10027a9c6db0a393d462448f668833143420c4f4f87ba0e5a2b0cfdf0a5a15827a3c5990e593cee1c381869e6f183432e4f2786520522791c81d0cb93c5e3278f1a9e1b143c2b14f0187c63bae2e481988e2300b43884ee38a62373a76ec3df03253b461d581849bf30f540c94df7805e3f426cfc52d1b3d15863ed87fb0ac137d616480ee9be70b3407748399072375c6db81f11b8537c62d281828fef15ec2ec44e38fee138a6f6c52f0a6237b26f7c36b06911a9628d86a49bd717240cd4de388fe01d26eac61b0cc51c462458f668d631c4c358871090af1894215484b9de61ed2422c07d0041210e2e181989083166c0c1483b8af2148241cc8391b9207b46dd483983ea081c6da482f84fe20b632881de8887195c2214829874a3eea40cc1b91e4d204e205882e90231c547ae47338e661592407c4d51ec520362d28eea8e571c543954417880e105a20cc40708311fa61a78ed0831f05ec0c747c987be3b8a39dc7170e751d0638b87408e7b1c5c39e47278e2a1c9a394c7150e511cfe38b873e8ee7116c3b947b38f921eca3c0c7c90f011ef640987bc8f83204c3f4476b8f821daa3eec8110fb91f9e41687e68f4721043d147bb90961eea3cec84b0f391f8e42587e2900f215c40347a990ae1ea2405c82910751fde41c87f68edb21143b642c590860b122f5c8190bd515be407856e9013202c2b74807900e15ba3dec80d0add1eee404856e87031ef41c047b98f720e023dbc7bb07011e763db8380858b1e741624dc78bfe1a2a6dcc64f0879106e229841a861310341844d9b881e3d426c5c7191ea935b62058f529ab70f4c7a74cef80ae3d1a538c64b1e911aee38e86ba843b06ec10e47458e361d123a4c71b0e911d2e38d874a83bf06e40ef41dd83720772241c40f0905073e0db81ce839b06dc0e641c9836e07220e5c1b70395076e0dc81da8853102c214442f881610ba338c71f0ce11cc638c87308e5f1c64397472d8e321cb2221c40d08850b460de82d08a07104428141c7836e071a39ac7190e6910ae205842a884f102c213405d80ae017229ec6530a7920fe02b8fe0847706ec11d469980a61a6241ec71b1ec120de02d8f16906b102c79d482f894e10aa401c0210bf6077a3ebc4fb0a7d1f4e093802084b30284010425384a60e1c12c47759fa23c042b14773805e20d231cc64f1e5d0a1e31282868bc70f6476e44358ae614fa20ec327072d048618c812085d710240178511083a04967e987d28243048c373882f0ee901760dc83411e45012602e8cef0416375402480471006) (ReplayFast.packedGroup 6 0x13a427587f11aba08945ac8b2d177e2f0416183510e123cac3cf87a91fe640062cd85da9fe70f242e185bf14f22edc370811f063d1c2635e86bf1762165473385790b7e1474290803b085617c42f6861f0dfe1c22795c3a105c603c43f2c59b1da108966ae87f109d21a3c74487e516da2cec5ee82c30742166c1d58187030a034406a80f11e561e7c1d08bdd0802100c1e983d5069a2c3405b8a8905be1a5c04f8d77044a3602795c3c90e2e10041e983d5161a2a24107817b03a9392e370873c8fcb1fc46ae87e509d21a3c2cd83ab030e034406a840107a60f547258a4e8fcb11ec3f247eb8b2a399c2bc851c8fcb0e9433b859309a2166c1d58187030a01dc06a80f1092e1f943f587e70f461e44427872b08063cac1be82d704653cae1a681c105bd3c262df85da9e0702a44214e678b2a176a72fc1c105c135761eb859b0756061c06a84008fe335743f84d6381520a426aece8915522a7c161835109d6397c7338ab506e6270c0328d631aba0f4c78a4d5d89d62ad41b989c300ca358c7448aa9159e0f242dc84e9157a11ec2688f1507aa28f46ae81191e063cac0c74d6381a60fdc1588843016e358c51e8d5d19a1399e554840305622a5405b8d6303a6387432581dc9cbf15941eb85c10e921a5436f87051cce100a3f8c4e9157a3a245548a9f06a20b0c2688e5f0aca0f5c2e087490d2a1b7c3f88e6789d22af423d8e891552134406982b110862a5451e83cb03a616ec6ae831d1e12133272fc4eb09d22af47448aa9153e0d4423d8ab509a22b3c1e48e5f0fe20a5c06983f70562210c54a8d63147a074c6ae8f0304e61e6e3cd87f49cbf2aa420182b1152a02dc6b181d31cce347c70e84550dc6397a3f8caa9153e0d44161847b0fe228f41ea85c30332065c0548097022e2a541e281d306361ebc3af8f030aca1d2434a84cd0b663cd63798ac49e072b3c6b185b909991fc65548a9f06a20b0c56685930e2a11ec0bd83c70b763c541e983d71ac6357454a84cd03a61fbc3f887bb0f5a13dc18d831d022e047c36f8ac50b7e150a762c7c110a13ace04481869d6308543444ea98076215a750c5ff0d113a5e01c81c69d1338ac1b484029cd70f3c0c7873d022e1b7c1a34e4b816e2cf456a8a9f1676027c34b86771b0138ae06a8d929ac72a5434b8ace9abb027c54a4ccf999e35740ff8d629c0318840e44d938b363c126a6c1c9038e17b400281de905b166c0c3463f87a20d9c1ff402f82c614340178f0315e10a260288ec4850303a4010427b81ce0b420f0c0510c7e053206fc2710f2e1eda060c5c10e91009e02a86388047009c06f8d4d008a38ac0f480231c01011602982888047009c6a6804503e607dc0f78e6b1d52392c80586211b2609ec759816100460a040e68ea106e2173c2ef8a308047402c6c98d4d02c2008c01380df000e001401e8e891d2e1f543b58067017620b2013cd4d018238ac01381e903c200e47004e979a9a00ac79a4daf83aa1e1c11841e1804e03047158d4d03d207cc0fb8e011cd6078475446e58bf21b92013c0c11c56353401381f31cd5360e01a81ca9ad318ac0e440279a9a364c0608e2b004e07dc7544cbd8c5a35a2013c0c11c56353401381e91c01009e06f86451a9a009c6c180410c4209ec3838eb31d6205842878cbd00ce1d943b48f0f0ff63f442b18e890b9e048c7504cbd817e3532060cd4d1b06010465e8e4b01823fcc75490091cd6008c41f87071b5e3ac48008d9302a207ec7008a71088e019c3b287690a1e3c3c3fd855f1fa214bc74b50019fe63aa48048e6b197a392c6a69001201700e40f050099a9a32f41028e4aa00b171c0cc500183f6380235ac6b505a13a5e74484691d2d3fce6a68cbd0412392a7f2c62d007a3f927f6c0390c560bf40e64fe989aa28c27a0c03708513cc6316803d085d366e0378d9a9e1b19bc10e4cbd81be09fc328844501be09fc32881df00ae016c00281dd1a9a037c65e8f0d1cd607fc70081cb039a090411b82c7072e0f7405b4f0d9b5e3a5c6a6836b0a8a14bc0ad8a2a9d5b0bdc0e64d69807a10b261ec27d1ee5204e23383268d4b187c2368326883300ec3524327806e204a125c497048f1f9c40440298c3e3c32011cd4d004600a40138e011b260786310815985ea07320aac6491879048e236866281bf3ab46a68cbd02aa001401181591d520c9c06f8d69006e00d40198e891c02364c0f481fb03fe18647158e4b1cd6192c34c81e1107e360c1fc82471b5e010480281231d42030c03387651e1e3fb2091c0d5057d037e0ac8ea9004600146a6824b1c9607bc10281fb019238ac7358e010c9620fc01e8039069636bc7448d930616010c0a880e100ce1d943b18f0f01be048c29484191d423d042978e96883312ec20c8e96849705647548023000a35341258e2b03d207cc7008e6b007a00e47448d931e62092c7158d4d008a058403387651e1e3cd67e887071d613cc60638d4c987b11ac18444199e6a3a84245841884971a646c184c71fe63a5a0acc023000a001c6a681f70412080c7158e4b1c0200f401c80351d12364c6b481591d2e12ec2638ea11b0609f406980b282b318446a6845f040638041048e4b041639ac0fb8e2b197a40243fe86571b0636bc0f08041017a054412082f100ce07243b2862b1e1e30f475841559d5a353465e824b1ad2))) (q (q (ReplayFast.packedGroup 6 0x2ad45938b53175a0b0c15281c10ea20fd43e287890f4208d416f807701e22102863c08b0305431683e906ea06f0eac81b509b8f521e7a841c5991e2140de4378a73210640dc6c990292086426c85a50c3829a05da81bc3ab06e6100c55a82971d7240dc03b8efd03023c1c0828ba9034a4314593820f074207045d18bab173e19dc35f822d1f7241ba81bd0c3206e06142d3817b218a0f2c86383a51755431e862820f030a16942d38181052e0dcc8638b2712ee2eac5cf80850e2a19dc6d782c1206a0bfc36c81caa18f431410782971d720704115878d109e2e8c5d58b9f0d7e41ba861c0f1020a2ea40d28b27218a0e8410790c2a18b25dc1588af2a1870a5c0e0822b0f161e8c86282c32185431616f8351218718fc5a950c18caa077285fc29920d142f6107829d105142ee0828178a1731afc17150b7880642d61e982b8a08f0eb42cc90470e6142ce1e990b186e641da857c3ad1e213afe2de83cf0dc23afa856c59b20ad42ae1d3836d07fd42a602981daa14f0f3c2de873ea14b1e8c17050a387ae0ffa850c3d305620fea84fc1050301427631381ca8f3709c43cd84cca13740a484cc0d50bbd425e04f8d76a12b083c6d74d5d8b36357413b50938d7209ea848c3a707fd423e7ca87409d7f047c3a08ebf031d420e4378ab50756420c14b829908020f4c579508394e628540d0819d075640744bb8ba9044a2d4c795859b0bba0f1c08c8af30b52083c0e9809f210542361b783fea11736ac70d908980ae076a834c3a105860d440e082df20d208d2843c6270391421637a8748a09f074c3dbc3c702f61ee43db87ad0f2e413a841c26b031e42063bf8798a0ff0eac80e507d9df20b8283dc5951e1141e60788180a0ef0eac1ff507581163c1a839c23520e341a41734e5f8586397a837c6770b261caa836c3b91e2120462c98810a0d70ee475c50698f461e2a818c7890f4240c2110c37d04420b82833c39d06b6070435f83f506f20b82831c6bf2021415623d8496a06308c41be82e29feb188c7fa4fc383ae3eda530c3c30e7925e61ad8f6e92e70f447e1495787461afc393486f90de29ca4a3c3a9207e40a2437ca6110de2dca2ecc4e90b2e176248ac57b096924063de885090df068c1da89751682166c4808185128e0414831886f12ae0b0c1a78973206225e2437c1a3122a25d45a08901076a166c437887120aa3b2448050659dca1c9a831c6bd20ce418c4bc4975834e2ea248ad065034e2ea483289151682240248ad065034624544ba82c3128f0ed45a0859b030a04144a3497586e225d24bdc3f51db21ca24bad065034625d45a08979076a40c24bac34d20d22d044b9c947076a3af478f859b030a25cc4ba80f10b1e40443a885db0b8225ea834cb4120cf251c78f86bf12e941965308b72a0c70edc2cc8730a0c33b14248505f863e41767ca873ca0b711ec24850598b36415282bc5c10bb5415679081850066020407c8020a0230e8c808872696a31eb43bd4a138c5210aa4fec65103b92456530891513fa284c48081a306d6255a5a0c3b516a127f65a089fc94270ed4530891516a2284a27ec4fd01dd414e0f48e0c96a3166c7594a1396a227f40d38a1296a3414c1b58b50a0a7069c5a0c36b168141461b983faa09b0224826504f86360634135504d83020954127810320912dc62dd8b70a097095412790498c4e0732823c3d70b820ffc3818748a08b0f5c1d4904386e60ffa820c3d70752100481fcefd0b4e09247885035820a0c0a3f8c3a9055a1fc2813c4fb0a8129868138a61206e40d281ec0891df940ee0e9831ca07302240c05037834a2ea281ac37308060acc4bb5033844a177a818c5991e221a1c812502f88f613323fbc7f7096940b618d818d04e540ae02980209d4317c4750502986e6100a813cd9301123af4812c4ef0bbd298648a8a148f5f1e5c3d74915829e067c0d08a61122a40945d44b71813e063a48ac9150b362dc2812c0891b2529860ce8976934b097418d496587a20da41fd4915876a3acc48089fd14c206744b24901922a068c0cf8900922b26940d48914a047170c35350219f7208b280fc2c303a61edc3cb826c8f7f1c5c37082c30f7d40761e8836907fd406e1d68f2a9e070f7c78147f58ca610f2299c09f0b761c5c34b84cd0fde1fd43af87bb0f0221740c785330e8140667848b64a02f16e423d900ea02b3c44809c673092d08962cd82249d131a5c39f4225844a0ea475944cb8b76047c21984cb031d132674484c8a0233be4171500f8e7e1fcc266500989f6147274dc38d04a13a263f987409c5704440c2485f86de100a112c22506de38ac20147338daa1cc2384c7bd10bd089674484e909d608942cc83ad0e623c44311868d0c02180c2fb86670e661c247958e9b16a62dbc56f86970da62d7c21384151e1210f45b284331cf13a6e27584e9044a16641d687311e22188c34686010c061ccc74d8bad0da62f2c784854b17a53a6e11283ad1e5613ac2748e890b321cc478886230d1a17fc30086030e66199c2fb90091e1210f437f8e2b08060dcc80786e11d35403e5d38bc30ab228aa74dd00f0a963a6c57f500f9746153450a5009844a0eb42cc8ff38da61cc23dfc7bf0e813a6e34b84331d353cae15887f187a61002384c6bd16b22cb455e8bc105860d44795879f0f523fcc2ed42259d12) (ReplayFast.packedGroup 6 0x46fe860883703b6015c2a251bd99ee07ac6a351bb813a09ca4fac36106aa27d240cc5c907c620628dcc39f0e4d46de1d98732a36b0e2c8c951b38db6042c18251b1898e14da8d7c0bd1a453d2e34e8f4aa35b19cc11851ab9dbe1012744c5b91d1146a61f185c9232d469e028817081ef1b8c2a240f5826a10dc2a2400181ee000407a51a58ae615fc25b4ed5875e0f7c84f8ed50102023c2b885770f923b6c01049158ae224528d1c38b05fd45e638f8215072d0c5618a826c8fa704b43e94093812645e28d0c12709f9467e27d8fc6a33b21243944edb85923b6a8c5c0ad231507160e281090609466e4088ec522b908d60868234a33306fc17f5197a326427a8cacfa9000a3e9a8c9c19900d63ed28c8c05703bd3c2e2e486a68cfb3c2c33e518f81fe0434010515d8b2619dc8ae4eeba1ea065a40cc81900a63baa222c5ed08894636106839687230e441c38300a31702ac010518981f600828c3c19701da05228c2c5910e551d1e3a38df6a3070c0418180390395460647488e70c1145fe1648020a2fb188c30d870ea2f70a7410783a50b2619dc03c91530f1e1f0482a51798b4a06228bac28d22ea0a428b9c18522e6061a7b3cee91ece0e5a8bbc0351ff545d6029834aa2e700cc04a5171830e06140198fa6a2df3e0c304801b01650b2e1658396948b027404d8a449f6b065c0cc805101650ba61d782e91f6945b601b842ea2d7005c0a4516981262ee28b3c2a9158d459689a91191079458e1748396a2c317241f1874ca2bf1a7430451438b42450a8aec07920ab135c82a51538cee454a8adc097033145661ed8396a2af1e34833515587be0a527e6c0351f9938ae1d88e2aa2a701e41184ed387620612265c3c7099518662328618941f1174507440f881e3b4a110c3a10441442e36d910aa26f0f5489b51518c623cda878c3ad208521be27d886ea1cf1354878503f8b72439a81ac3b120693c9e1db903e8247187c09142c581d63c9a0dac1b5058944fe2de913e9c970f24725512f876644ba61ec053187943e631590f892af16444ab514f875a428a7f3c45d1fcd41be1d2906e9d670ed47594e2b8b4238aa8a6c59920ad452e1ea8842a24f0eac75c42ef85de449a28dc6290a353f4e01e8fd2a1070eb484149758b4e25d2221c05b088545261ea90e8a28f170c2ed5145830e43dc04a5143830a061c0358f1ca283043c0c4510b858e0444885513f879e1cf2725c5b51c9544f62e083dd0e9144ee36d8520a0b30ed482c51398112427a39dc08b21b115a62bb8188862b215439f873b0ad20c540ea51378566100289ac5c907c61d22899c47b0b1e15ba898c12f07b60d0a897c6d50e5d44b61d6912b87aa410a894c1990fed40ae146829100d640aa6f5c5a5030d12ae3438d8a893f0f8c6f54323893e12ac2c2432186460de4190512781ce1ad230cc611024a3f9a28dc03b0a3500c6018861915e14496327869e87df0fbc4674f83802a3e0a507c161141d43f623390fca247119c890c4a51069447e1b28371028d427601a911e8eb700f484e47478eb61d1a88fc627049a072a88ec61b0d19446e2e98f56a2331934351509d848a4272756c62b1d59445e02b833303b5445675681cd05ea1482889c0050171400e02d90029e33016c78c51118de614fa35dc6cb0d75443e3658730a21b0a6c496510b86ca0c0a17ec03905f944260068608a20f191434f51058a7e14b447151038cce3de2880c40b081a11d287ec62521f943fe2fb868ca1fb129421550fb818e019a79cc48f08be3db278cc7fd0ee2150c78c4827904e3ce47b648038372200a3acc52d0eb23f7a87cc2f703913fae2d0807300d616141c481868227044c7f550f79dfa00cc86550f5827604fc01042fd85fa073a879c217052143c62c59054a1cf083c04e90e6a1df0f6c2e38141032d43b61ed812f032543ae2e38131032943a62e38131032d439e14e90e5879a1a5c766437787b604f40c9423581220622117c23506ee08ba871c5af0b6229ba740ce811a7e11347475037834e21fa7b4c5a10da625d2539c3b100ee20b24bac3b90e611fde81b8f69206e29cc3fb8974a0db169c83650cb8b4e432a4bac97516e543860828304a0cf0e7414d9066a1bf33cc6fd81f71b794376311868b0bfe1b720e7c62b039d2ade2d38ab685cb0df417250db87c20a4e37985c50e910a3e149838d051d43660838546a13f0ec484f50d78532419e10782308fef40dc3fb8b72a02b13e440347f78fee166c82b8bac9da70084301848290df041c28f47f790de29cc3fb8ed30bbe2ad42748179020e35b426890d7219e16f438b817b17462e7c27c858f08f620243f390150d1e2eac3a89066a02b166c1dc8efd00ee405286bcba721ab166c78450678b2216f438b817b20ce0fb45938b9f12ae19dc23d88471cae434e2838806a0cf16445938957109a214c3d187c720cd434609a81768fef0dc43fb50cf8b363b5a55bc10521951fde81b8a7310de2adc3fb50cd81163bf2865c3b903092ade5b98b270b320d341b590571e120ee478887310ce61af45d38b53023e2adc0788184956f0b0c1cd82e30f3e1ea43f486e1156e0a9477e807720d143261dc8efd0952362a138c69704e11fde1b5903714e621bc5b981a30b360d3482b8977219219cc55a8bab0cee2e7c274808b0fed432655083c11756)) (q (ReplayFast.packedGroup 6 0x2f9e76c8f6e90532dac5eb8b91073e3d5c8b38ac710520f7c8748d8b233621845dc87c71b3e3c341fa4829958e459c5eb8b911eae02ec15d8b09242a083c78688291b3e2ee2480c4871722068c54181a914622f5c7ab8717017643bc3538bcf0ae216a476b8b3517ce3af478f8bb91f5e13c45e3859308f632ac4ab84f912012f9e35385711dae2cd48768bd711d2239c5c88f5722ce2b1c81f919b16122ee45f3913106b648525f3c385059a20348c54b519d8e09ba522c11f2475121e05d8be707521fc45f4863f2256291475e8487166a0db4082909f2156100c12191a2890f2f5c5dc8593224e2f1c54185bd02f62c245b581d30e2e0e8c1a882c30d7e0dcc5a88bcf237e387c6b790d1015e3ea400381811abe3e4c0788e1505c6121c28387610add2d4616183510b7a0f34370811f20762d440c74be997ce1fc41d48fa307aa0ffc5f48bd7069a0f5458491e907520e8c1b48b6b03a60b0c8dd879f1dd6061c0c085a101e242e45e34eeb91d2239c0478081231a171c775518d96122dac1a68a31179e1a5c7cb4be797ae2b1c5f383ab0c7e2dac8c68a83240a2cd41b68105213e42ac1c58d82a40b05ec1e49127178e0e9438b81c10d7e0d4416182e10f3e075410790b3161146361ea90b097cf3e8c1d591ed17ce2fa61b78b3497cf2f5c90b8fa307562fa4783807723da0d341ea8ac7240a1c5c16981c11f7e33dc83f8b6b07922f9a5f4c0bb0d1e48747d784f11a812f9e16181c105a60eac1d285a51e0e06147df80f117ce2fa483482df0e461e7c67a81d505de4632049c3b501254a0e75e8b2aa28316841da808f22814a067c49202a4ff3c9c7aa527d8792482a93dc7a105bd46ee1e691baa16b42d41ff527983822b1a843cd69210e1cba93bc6f9028949d62788048a26344c413e90eca4e70eb47f9527184d2384a937c39b05c549b60488182a4d743dc8c5424984920aea786cf0d166949a61cf8728a1e73bf487b91451f4e43ca35bc6530d6d47de107829d23ed499e10783a10f393d561d58f54a4cb1a5c924526387461caa8fad0cb21ee045216bc7890f3a0b5c116426b8ef21df43ce8797058247d4135526197ae487690e8ac689570edc255510f876e443a92fc3b7072d4976127866724b7189c34451fb86fa0b048fd826aa4b3005c00880b2a4af0d4c18f5255859e0d12929c2c305c13e5e1e4920b0dc204747cb508f8792423c192525187be17f4301869f2421493e2fe86030d3d493682a8bb8a4971afc2c880f32021482e2da920aa46b1b7c91a4f1387aa3c4a7f9c59f1fe541461ea9050a49311ec26b84cca48f2f6434b8b08a48b047491d50a5859a0d1a6c5cbd91c962f3a3dcd0a50f71202e41e82831e011a0e33986bd0e6919fe2d18d8b0e6219fc341880aa48719243045241870a0d1a91fc6d30e5947c61ed91f0a47b074404b828a9e1b0d3c5b54285850a3c3291dc3c90dc23e5c72551d3a1da04bc8e99130a47308447738251006a09ce31081cc84df09cc1bd826e8a4f1be409b85272006151291bc62104a548d635e870c9fc700f47f14b13a46a2c4c1ad8b48a46b0d441aa8b1ea4671b5c304523184aa09447ffc0351ffd48be208840b0a391b2601a803305fd1b161d9908c8bcb1b242f286c4a45b0e74116515f8d36457a915c39d046148a6148828d00a63e22913c00f000a0252912c3b1244704146c1909e892b1254762881093eb27d45a48359140948860fa8d04a43f2ff43918bf8a43b19dc5dc521b897a35f290cc2170106378a90bc0611461459e8b38b90a42b3d5c71e521380ae0a3a908c1bb03720a326b0ce351b8608a46b0520f96a20c6a906c6270d15482e37087409eef1c7c7bb5209827a04e40105207a406015c14542cb8e3a0b2a902c2a7158d480e148828b0ca20d2a79ec59d1e7948061f1919285f30be44ba4f0d80e23c328d5c5a720da46ac333883ca3ff1b544ba42358b4a0ec411a51fd8a0216128fdc1d10685360e8fd8d8305fd42161ee9084a3f70bfc3158302a3f301640a451f7879a027434b85b909ae11ec3cd5159858e45621c0c77f070109c61388786a3070c0431391828f8301e433b822e8f1f083c7dc456d846236bc3c7856d0f82125a8fac1d106890c561e68793062909c63c98270a3e701440a14271879a0274138515387aa0662837c59d095d3ee61d2906f1f72454a8f8c5c70282066a706c2011c19474e8e98346a3df33ec674820119fd414e2c085770a3d3f6e3228fda85f30be48654dc985562e42675cceb1b92414c6864ceb99d607dc1018db4a01f16e4807481f8f4e207a7e1c1331f8546ae38c9135107a172432691aa9d373a6c1fe4cf99a26384c0f48dd099d733ac0f58cf8a3db0f541ff46a18ca21a828f5c00f03b547a61508b08a3cf15ec0408074a3cb351c0fe8cf6a3c701841ac8d18a3c3112c69951df832e01440cc51dd875e04340478180a3b7211c8ecc8551c95475e7d58192a3ab31745f7820717ed31765f68c5d041631928decc5d188607cc5f64fdb8c8e1d32186c30d1fb515a68de8d0485d30ebc174824305ea15a28e9c65500a6077a8d7d1af1ac947463918d209fb70f1418882631fb5473e7f78f9ea39b388468281ff1b81472e3d68320a39327f48608efea38f1bd489a51c58a16396a8ddc7930d2e46ea8e1c7c310aa3a228e0c00503b5) (ReplayFast.packedGroup 6 0x4a147ea506fa3da1fda2bfc59d0a3a15fc83780d5096d175e27485d6a5174a2c22e928d9bd207fc72d528b9a6233dc691844903ce34f48018d049d370acc74d47758a161dd2944c5d709d24a1e81490b305713a6e1d48e9a9fab0f447ea528587520f5c2b283fd055a1a8a673cce702d6117472d4ce79a62348c224815d1a7a14f4673520b874e482c1ff50098b2a40227eacf090dfd175e2cb8fd50bad49b61d6872ea4d7165476152458586491290ac6d5242949961a783f4a4ab0f8477f524d8c9210f27a2c0531e8949261e7818ea47f071c0e480050bda0d2a342c3b70d09459e1e39166a4230eac8f651a181fa4682744c3cd1d11442e1d8910aa26f16548a3504d875244da735c5bd1cd5407e1e2901ea05748448155031874240c23dfc3c90f7d14ce1e785329ea70ed4826425980a20962140c3c915ad044e36d922f02263d4c140852295c30f0c1df83bd15c146ce0d08892a33b0e7c8ce4ffd86e246ca7a7c0fb1ff939761f283969cab195c3044671806e10aa256c4ad1e9d086e10d8670889734542258d16889b39542268e5ca4671ca442483c3242f1f141fa521587661cd2905c38b07060c02902c01700120252128c1b704a10bc667582f118ca2fb48eac1f7188531768ea8c5c9f0b0e9c7c2407180e20e5a8ead1d5040a082463b51f3a31e0612128c1bb04a147be3138690a3d323fc8e7c55712d13ff62808ffca377162c2c4897ca21b4434486505d8b4e3bf40359144885346ec2144325a0ba0c925c1d1cf140215445c151cf8aae15245014a27a39e289c2a88bc4a39f155c2a48a2ca38724c44a0829b12e146ee1d8810d006e0602043c08700413ff61648ffca35f45841f1853d032d1d361c1874ca31300cc8c4516d853e33aa8b1c625084d3d3e312916c8df70f7437d925485e30bc48b14dd78e360b1c7a74dbb9b7646bc6eb81eb040647ba8d7cdbb041607d48f74dd799da07dc6db4dbb9b76375c0f381ff23dd375e70c81e91a3536ee6eb8dbb03e633c28d5c34d02ed249e098854092432484493517f87622a3e774917f072d249e4938a8f054e24d2490c2ab124137ae0458dea947346ac51c82a3121946ae14d82a9121d468e1de831ca21b204448e503b878a40ea4d5c58d0b1616245d948f58b9626ac88688f4a31b15cc077510d834206b448948f591ea069c47f4921a21a0a94490516b801e45aa493c2a10532249a8b4c5a11d65459e2db811f031d1b3636692328b3f167c91f513187061d22136c29904d944ae6e4819a9feb25d47fa906ca233188c346422d8f1208b2884c2b31e29412612a8039209109b6107826ca05b1e4c3d4902ca1730d7c5184f939f263d52851c7ad063941ce77887289f5f0b0c9334fa98d2a1d126c5c2711b153e7609981d706910ba67df8e97030109c613882e906e63e8a6c5c2e91b1521be2d0886e9ca316840c3427184e239161d590a29b17362c5c84dc986760e5a057c0af23e50ba67ce82e9188304141f4c37102f10ba613891c7107a0ba47aa8dc91e02011489a83e91c262c4c71e87051c9207dc68943e984e21c6c89a883d07c63c042e486951e1a0ba47aa8dc911d23e740cb812706763ea41da8399238e01141f4869b188224044738e50988302ec3478bb91f5e13c45eb8ac70cee39121f4cb6b1b922e445eb8b35158e2c241f48715041e074c620901e9f533ba41cb866f1f520a127cec2e91eaa3e7282ac5a10a3d3ec610780de9e1b0f8c38d83b91dd246aa174c27101760ba47864fa99ca23e6e0478f95820606023f0c3e3238e0a4c0a4433b86761f82243d1af1af90ba61389135107a19341f185c901760eac8f68f0123be202c7c9848705d2473a7c9d135075647b41f185c9032e0cdc8ef8f01107a1c6c3f08397050a08e40c082931e7d3d5e13787af064102be00b8011015d3c3640582bc9dd73ab431591089dbb0b441cb46858d0a1b443974e51a31644623f0c0eb0d731ae416844ab868e045c0c7448790160ae2138cbd9090e39440d18eeb20da19cc13884ab1dfa020403b90cb01f20ee475c90f711ce23a45419169178e1f4c2c7924d0fc21fb44148b0924d63b72414c5b9013a4992138c4871dd641b433989751ca2068c41491671dfa01dc86580f921ee0ee438c88e711d22a0c5638271161236bc1ef926b05de064c1cb82170fa509c6107827120cd3bae7cd8e509dab0f24370920b1f2a40ea763d0551f624922728c829172136be86580f924d643b2414c487075a1c5c414863f16d60f241b983ad0c7e2dac20183ff052e0f541e98a83161241b47938efd156e05ec3398ac700ee2cd410783a1058636ba414c3ad1f460f541ff8401069a0be414b897520da3c9c8658efd166a1af43398ac701e201dc93c83a120e5121e5eb8829090e362e0d18a82890f121c5c848299052121c7ab834d172206a41e1839f146239441ef90e91b1621843e38dc907e9362e6c5836b16d539461cf83c3069a2c2415591c307e9387e1b88b349adf188c36e4d5f83021afc078901099571afc72849018b4a040c9364815902a392a414c4871eae02ec5c888e711d206a40d183c314622a0c4808b6b10523af46558ed51f5e13c47868e6299573c7c5e383b517ae2e447ab80bb05562c245f48b35020a427c76b80810ae232ac17f824306aa4852655c38b1f692fa61cf834f12ae)))) (q (q (q (ReplayFast.packedGroup 6 0x70c16c827116e60d8430542718e021c14310861f0c3641b413882d906022e9c6f281ff1a550c0616c87050c421c04330861b0c3e41b41388301089211742858d3b1a9633d467381e70df21b8c68144438b2e415a180c44908ba188403181c305b213841aa830116be3ff43f443018e021c1433086210c36018c836827103860b6427083610df21bd41638301088634f43a88bcb1ffa28d23f4c36113ed13865c38ffd140e0d645a586f90aa62e3216cc4e10e021c1430d861f0cc21884031906d04e2070c5b982d9174615743a891d10a9a182e8708a148abb471473844e18e021c1430f831d1c0e345a18ec4e11cb50b660e187010e0a1884088830483871c0430f806303862c8418e860b0aba0b62305c52306c2041c4f3455d8c3e19840e18b270e0a186c8368de104e1138622e8d22863b070c0318b210e0a198430d861f20da09c459784e1063a142c68a431d965e0c7459344e18cc2070c593806316420b6418ec355162a1be42a58b3285b319840e18d21164d070e38087050cc2188430d861f00c641b4138860b0dbe0e8c16c8b7306b6070c5d186bf1cb23774738850d0ea22eb437a8b53077a0b0c171879f0f520c740f484e083870d6c1d186df0a0a148c078855d1cb2377473881c30eaa1d445788bad23a21f4437a87fb16a6158c161811d05c6426c3f4455d8a0a0d6c6f48ce50e46377c0e18fd10fa21fec5d5855d035a157a5d5c523175615440838a1499cb0d6c736875517571fac5d442d98e021c14310861b0c3e018c8368271175638546728de905b2395c6f342d98e0a188430d861f20da09c46f4872319fa1c0430d906d04e20b646a14de99a2a0b646f487231bc933966728e5786a22d2c37c8b8d0a9e1fac5c84e158e021c1430f835b1a2e1c1430d861f20da09c41ad8de19bc2381e382861b0c3e41b413887231cae379e22e8d1c9bc3396c7368cfd88ba33f26a1c61f0c3618846f48e0308ba350a690c61f0e0a1c0468bce5908ba345a5d5c7010e0a186c30f806320da09c45d58d21170e37841a88b4b0df2152c5c64de188ba1382690c7010e0a186c30f806320da09c45d5835b08ba345c67e8d1c9a2f1c043828d2097572eac5c3835b1cb2345672d87231cad33f63918d2299cb396422e8d2097571afc72c854b06b60d445c686f9169515fe2aa8b868a731d4c59e44f5a4f22cd2221c383070a14f4221834284e3018c30f86210cc21c143808b97175609c427a8bc91ffa2cec29c8b6d0df22f442a787eb17ad14e61ad8bab061614e46f3857e8a73378422e86e31ba607a470a44f59756152c5e886f916da0d542708de71bc1138668a850b1a4109c65d58a330ab6154c2ac8bd717a240245e440638c3e186c31086610e0a1c04936827109ea265c5d5806309c228cc672857f0ab6154c2ac8bd717a214e45e44ce586be0d6459d8f6316d9138613887010c3649b4382862119ca13841e890b089c32db41a884e099cb09c4380861b24da19845d587050c3e13d44cb806319fa2f4437c8ce519f61b8c2bf4cfd8a9e152c5eb87eb179133969368b6d03a642cc58645398a72165428e45d783ce33f22bfcd150892345a27ad26d175649b48198bd709ea2f242ad9127146513d693690330aaa2f5a270d20b167509c630f861b0c4219842f785f10e0a1c0432390c109c215fc5d3850b0bae3a6c67284f51c0e3cd41388fd52511381e70381ff1ce133966a18d2103ce340c02e8ce502ba05dc50a4f358a921d3c8e84e9b8a16112422e8d3b1a8634840f38f251a05175e5d3850b0bae156420a844908ba287469d8de78a7a05da5d3d1e30e4634bc6f381ff1cb1175e5cf8677156a0ea4837457f9d3615fc819921d0aaa4a322bfce9b0a0a175c2bf8ba9158e15649428177241614f459a8de10382350a2bfc5570aaa152450a8ba722921fda270d0c10c3e186c31086610bde17c438287010c8e138474d857f20ea4a4a2bfce9b24da15fc79a9261044a3fda79ac57f1d364a2c3a78f350cee2e7c5e0854f0de62eda2bfc57f08053cd655a8acf0a9e3cd2945c40305660ac42bf928b251b2e7c33b8ab4a3c74a3469844e1a51e449c27051d1975a1bcc5d34de188ba114c72981ff1bc1339e6738d4303ce47446914d4399ee1c8c67a4ce799ce1c8c8e68d310886112469e4ce79a5e340c22484431a75138627084f523c6339c515854f1a85339e673872319ea34840f3815d1a06017467251e3942a2e9c2a88d438fd609c227ac4f500ca01844bb44f5920e018c50a44e18df21bcc27d851d0b2a167413884f509c2350c50a897723c62d4a6a1c55b120e28d4031874f1a854a3e5d1898900c64a3c512855319ce2f0c39186f91a420d645af528f93122e8c94882710a9e2f0c8a4928ea5234a4494492929ec70b1c7b14e5187563942949cac10cee2ec2948cfd520494a3e0d28a7ca1831c14310861b08064a3c15683a91b7a40748604ff78b2a3fdc28e44e189c225dc26e898089c3138426f8b9ea51f1c0438286610c42186c30f928e84e309c44c845cf8b9e0122947d20b25224a549479293142a379422e8cf2a52b4a3c4f35293a51e07044e150b9a1722cd2948c17700ba36f66de8cf31a3a079c6804dbda52207fc0f98dbca52337640f48e1aa51f059c0b48d1ca50b28945188555142947b610281ff1b953f561d485972086) (ReplayFast.packedGroup 6 0x42c1ca838f018629c41468af30e362eb44bb82a118da1ce462d81ef18dd033601786210f6a182c08581b7019a31a4277c4b109dd033638f871d019a21c40f786090c96314a305c6210f6a00bc30580d31e92192c412882798d207bc62948258c16042c38d88250d2e2eb2412c7f701522bca305c57d071e042c894402f8c4200bc29d853d0e3e1c6c30584e7220e188438f83950e3a0e3c0db8bfb098e2f8432f860922de00348ba827306ca2fbc5f68389180225941f7460b97da18840858395071e1ed45388bfb17d60a34305402f97f22fc430a802f17fa2fc4310871f0e3a15dc38c8581036e20945ff86470c12300428e921f0a16237a412cbfd17e21884218810b0e3e1c742be85770b0206dc36f851d0a7e142c2968ba111b217a632f8608805f2fc40858fed17c61c1c3808bef17fe14b4017453b8e3e1c64344410b904a14ec25c86470c963f8c2238cbd0bd215f41c783930b02209c805810b068a14fc4dd89dd08a62ffa4eec45317de2fac2968169062227ca4ddcbf3189207cc639453b8bd214ea258c5830aee14f42ae84b6895f160c2bb84b1213a12ba413c5770b0244ea412c8250bd22fdc2298c94904b17a4232845117e51be63f488348bd31be42f448138d5606dc3168765100b31340f78c648fd3160c2bb875b063a12d237cc4650d561fa464481b70c5a1d946268447197a20d47f188050df232ca402c2f70bd51be62c086bd0f9a0bd42f5c1f318ed17a63f486ab088e2fdc5f88fe3197a17a430786db17f917a63558bf70df217ac2f487e917e206dc316876517d6111c65e85051fc60b4c3558bf7100a209441881f50d8e2fbc17b8bfc8bd706dc3f48bf10c5a1d945f581b30972193c5fd857d081a15dc38f85830d6e2ffc3178447007a1aac5fb846117ea448c4028bf90f4e19942f586ad17fa3ab40fa8bee900b12e43278bfb106a12147e9821f22461ba45fc47ff97d61fd60f88bec8fd3116c355845d17ed1aae0db86210d551db632b805b08f311e47974769942e283433b89ba8ecf00ac7a847658e3e1c742068e548e871c6c34f47338a3a19d62858ba2800719d400188168df311845fa46ed8c22117c7f844e18e3e1c6c27046ab8e3e1c7420692428d5300d41218643819e3e9a31dc1f518a1182e12f8af2804b00943068f388ac7123c7b6453d8e3e1c6429e455f8e3e1c6c892453d848a483229dc53b17e2114c642453b889211745f9404f98e6013c6224515975213545cf44e39896013c64944e18c9e1aa225cc71f0e3a06dc205862d0c111286309850b0912105a243c3ad0e6111ae3a98a6088d3265c33b898088af0eac0c0442d85ea3efa19fc3b30b321cca191c3d70e9107862e183d5032d048e17b8ffe81971f6c29785e70abe1b1c7c587fe8187018c19f407ba39a07cc0f38cf680d301a474884571cfd01a6218844f05b1010e0f38e128053018c32390070e0a348c0f087050c8e11ac6d6815b008601a46b280250052019c06581231cc500a6382846b1b5a00a4730852f02b607843808e7100c61d8c3b48f6b0ff61384026855f1c4218ec25c8e6f08da398c022921a80d31c140148e6103c21a94731921b0e0a0784641864700d2388434c80531fca38f40fd8dde80d307a46ef81ef063a38f2014c70503c2191c234802900d21a9473180c3061235f2034cd65090e032c0aa8e6280531c140f0870108d636b40ad846909c600a4242804300c6191c1918e63102643f40aa8d651cda35f4012806900ce1d943b6807b04523d246ef43238c8e1c04382806303c211ac2348dad02b6138c01484d10a7a10b46418323094214ec198432383c2018c23487010e0a11ac6d6815b09c610b432380290a7a14542ce8c830ac60c8c29dc53b0879158e0318647096a1fd4799847d0dda3e0a29ecdad02b6138c216859d1d8610f2271ce71007600f418281751b22377c16e89dc89731414287842d00763642235c1e10e0a11ac73084690a7911ae0f087050e0239c4031805d1c4211ac282850f1b2200ec217842d08da12e47318d650196121402381670ba20bec271876688d71c14023805d1c42078423588050ed6059c17d8d650d4a12e673184bd097635f473780510972158a235c70500ba3884382846b0ac707bc71e446b83c21c1432381231cc612f46be81670ac6172c2e88e6308da034c279431d84863f4a17dc02521f507863828d2303c238f406682fa8603056c297855e85f71c140f08e3d1cb61c047388d231fce1f543b5802b060207bc710831d00860bea18ec31d00cd07863828e5b0e0239c46918fe70faa1dac015830103c2398c2358dad02b6010c03380c3019635f46b286991c4207a46ef855d848645da235c1e100c60cfc7a68470867f191c33141e180c6191c33187051cb61c047388d231fce1f443fd87cb1ed60c042ae806308d639840f084e10abe388418ec15b05f701746d641e19a46011c7f387d50ed61f4441886171906191c294852f1b5a017471081e91bbe182c01c81cd03960b4c17d82ed046e1b1c1cb86ab067e1bfc1f0874307c639bc0f0831c8c17348c0158d9102c2019c05d860b057e0ae470083d32121182e6918243018e3592270c6431ef9089e247802d104e089a18ec4c71af90c06382831c85b33a0c2248e9084e30f8c0cb41c39bba142c6e9406380c6188433087050e02)) (q (ReplayFast.packedGroup 6 0x322c65c86310a7a2fe4015810b0e3e1c740db80cd03ee314432b86e319de3bac1858335187232ec01185310dcd032e0db81590eca189c065415982ba310c0fb815882bb07c42b1402f8e3e1c64257802f02b905d61038c62805f009464986ab19420ff40128c930d5632840ba8ca7190e1844085802f18961b8c3fe830b066a30d465486ad0c66197440d882b1ec100be0128c93005e321c3558ca10c22042c139881d1e1e00b4605824303e2318a139c6370cb905d60128c930d56328438e8719036e18ac7f687650cea312c0fa8c74805f009464986ab194212bc0db802f181609cc6518175194e18ac3b2848c84e71c7c38c91ee82eb321c24781750d7a321c2bb87190b0214742858bb282eb1c8c656402f804a324c3558ca1190e042c01a8fbf03960b4c3158ca702ea0bd40178c2882eb009464986ab07fa3282017c6111bee1d1c78785e71e4500960858025095e05d40178273194218d4308848b194e0c041f785e918163efc1fe82f505d630a22f4c025095e05d4017827319420c04651863502161844092802c8603091418043ef843e05d4012802f04e63284308810b194617a4652866507de00bc01282730cfa32822f4c02f004a09cc65085e9181619f612183018602318a2f4c02f004a09cc650871f072a0e2438d80770bd20952245c61102161c7c38d862b0602318c1228fcd1946302c247802d0f9e1e9c245821f0dd232942f4c15b091b312c0fb8bf4891743e41fecc7504162fd2180c20917e909ce01284af0c4214ec310802f02ea0094218810b0e3e1c740db8ca304e61824323864b1952312c2718301181645dc1218c6303de2fd2180c615005a1f2c7b58fde84e700bc0128ca304e6329433281750c2a1884085800d1ff6087c1808fcd07df302c247867d00590c060178025195a00bc0128ca318c600347fd8395071209541c7830118ea0ff41f74301805e05d401285770e32160480581231852149465385110e46237a139c71f0c8a1d0a017c71f0e360c04883817504e61224245802f195e4274606402f860212340ba82730912122c01284af048a303c354802e84e700942578431021609ca246c48d097a305c1048be0891b01142468c430ac708245f5448d83ee1fd2237cc1d182e07c460a4301897600940ba84af02161c7c38e81b700ba32e424483011962188446b85e9173d0c060ba84bb004a12bc02e8cb9091210c4085865b04e711bc5cf4175804a12bc38f87190ac632243108301004a321c0ba82730ac632243108025190e12bc38f871d036e191430487b5180e123446b47b58ac632243108045188e3f3462f81ef17e109ce0128273190d091638f87190c4e09143484563804a321c25d84bd191a30640228c4703ee2fc2180c689191509ce25e8c1882eb12ec646415da4b6328a016c02d0ac5017638f871924b5013625d8cb8805f12f460f4025805e10c4085871d0e3211d40128c8917ee011c026862b1fda414c61586dd141e058428682f702ea1d6463b8cb503e60174626404d805e00946448bf7086211d408585770e32160428e8cb30a163f9c5d287cb0fa23dac3fd841b060232d461b805d189a07bc632853d196e1c8c65740258c6a042c0128bf103ee08246238c5f04e614f46468c8b22a2206c7b5841b009a323c02e8c32804b057431a802f086211d438e87190f6a0094350c62b1fda19d617b90530db90096017843108ea18d40ae87b50c22042c01286270a7a044c33a8bfd0d422f8a33ac2090c3231aa012c5810aee1474017843108ea18d408580250cea2ff41048c6a8ceb032c38c850b174a1c8c30c8c0081972fe41048c66804b18d40128cbb0c322fe2012c5810aee1474017843108ea009433a80cb17f919d60858674804b16042bb851d005e10c423a810b04e6009433a8bfc804b042c3ed8cbf22a220747878025098e304461e8c208fb718d430c47b598ba2fbc29e80cd0f6a186463e47b58216160c2bb862b1fda3f348298c25096e1ed4602415d8c6a00bc21884750216160c2bb834d041607d41038c5d17e22fac0ac853d02ba18ac7f68fcd20a62f8c25b8bdf0f6b14342478b9c82bb2fc41a68bfd0a1605745f2805d0e1d05760ae87da8ddb1954360c1f318991a860928df68c2f002400283330291182e085865c80071844356865d103a3c3c7c586ed15e2105c360800317f117ae2f58c4c84e71c7c38d815b84fe1a820accbf90a7a2fb2089c03902b1033663c820b17f1032e0fb8c54805f033401784eb0cbe06dc38e871f0c42182400d8f830aee003413981130e361c64065815b11de23cc46e91810a161d3c648415b836e1c7438f86210c121c6438d815b0e02332c277c8ef11e61d3c8c0415b998e323c7f68c2d0a1a2372017c0cd005e188438f871d036e197c30480cb8afa10c42c086df220900be27780cd005e1884085871f0e3a06dc32f86091f06003413980cb18be323c382820518e1032e169860b0e021c14065805d237a08140f78c448197056c1028c6b185e05ac30b850b0195056e63e8c310c2e142c0ad80ca8c1731b4305834b06ca081463f460b98da07bc62b44ef896214f4066802f0c421c7c38e81b70cbe182400681cb04e6090c218857d0b0221ec46b8061111e13bc29f88e30a5a323c011848f182513be1b883930e0240d2066c02f0c16033427786210f6a) (ReplayFast.packedGroup 6 0xbc01280030082204c630820518e50106175802f804a016c001862d036e1d6c64b8c790d561d9431d8cae804b016c2688003097210c401286f90eb601343228476804b10c4268800309723f8c31685770b0200943258477197a317417b802e804b000c25c805d0082319432280248083000c25c805d024604943228040824b07bc092412397ee1914091402d805a3f8a092c4bb18a5017632d80031fc600b43ff405b800618b40db805d00b604940ae815b17e505765f68bf70eca05720adc05b00ba04945fb8bed02b605760f88bea82b70174001862d08161c7c38e8f7902450496001805d024a12e202dc05d000612e402d81258d5619145f9812389762fea02dc05b00061344065c4770df102f67a18fe280b7000c26887e91e623f8c316840b0e3e160c2be8577036e1adc02d405d8ce6134400184b900ba032c409812308ee02f2091c6450c96209c09181ef09763182091c4bb1891032e00184d10fd23cc401e86f900ba12e431681b70cbe11dc3b285ea80bb19cc268865b00ba02f6001862d0b0615dc2c08835197a1be425a8c5d0246044c3e6405d8cb613440018fe30c5a06dc23b876500ba0c74016405d8afa000c20581b70c5a15dc38f858309a2196c23b86b70ce63f8c25a8f3100b73d0c01ec0030c5a00f42bb8581222900be0898520805b0e541c78c5d04120bc2012c4bb18d1000e01684d1004a1aac3b68003004a1aac017880503ee0824621404183de3132017c041004a1aac001802d021606dc0178c89189a00ac30a848903663db43e581f318ee122c65980bd1962017431e805a817b103438f871d0e36193c779860880bb307425f8cb080b7322430a840709a2015402d8cb10cca1d5c3568cb50ca611e202dc28309c100be001802f03ee311a017c02d0082000c26884af091207dc1058c45091600ba020c0cb004b000c01684d1095e00940208c9500b6325c122815880b700946428041192a00b4001810b0e3e1c6c3b38f0f041207dc40e8c611892056c8a88c988083000c0128c85005600b426884af021606dc310805b192e18542448f6d0f9e1e9c020821f00b901060128c85005a016c64b8489000600ac08586151eda1f2c31084070e3e1c740db8e011ff60034304864b024a312464d81f305ee31ca001c0250082000a02ec71f0e3a1ba464c864511ae1822001c02517e600b426884af000601745fc405b805a1344257805c805f00bc62a400380061034016810b0e3e1c740db8bf717f62fc432786090c562ff402d8f37103a3c3c250405b97ee18dc3198beb17fe016c417877118b9000e016810b17ee2fc4318800317da05745ef80bd0e21057601684d1095e1aa425f8be0800700b45f88489080e2fdc318860d0d2a19cc20684d1095e042c1ca838f0e320e4c2c0829704e6089c57c8bdf177e0574146803518ba01543fe87712056122c0778bff17fa0bd400186bf1659057614b8695072a0e3c148900315f2098423740bd9e1e02f2064d151103e1ba205ec81d1e6d00be2bb85810a3a142c5d8402d804a00b40178bf700831aac5f9402f805a00bc064802502161c7c38e85770e3216040db8041190a325420386150c4202f4805848b184e149464d8df70a221f2c092860911be1c8c64f41258c5e1914323864b1932327462486650d5a06cc3ab40bd804a049432f802518e603240db871d0e3e1884304800d1ff6007c00d8f83004a321410281f318c2312425886991f9a200c60d8c09055e123c05e8872824b3d24033cc730c9607cc6244041805a1aac644812502ba31dc0f98c4d0d56400c13e8c1d008206dc3b2862b196631dc015810b02d63f9c3ea876b017e019a0aec02f01921aac016855f196219946448615091632cc7f3850b0f9e1f443d38831196e1c8c33c867b0bca123c10f82d31f7e3032092c02d0d56319462e81ef06023132016c025005a0494642855f19190496016812502ba157c5fd415d804a2fca092c65b004a042c092815d0916326c2bb858108ea1cca0aec02507dd049601681250916157c65f815d18a618dc30c415d8dc60cd466086330c310496016855f041631ea016c02f0cb605740928c5d005e05740928631019200b41858f0f07fa082c6388c7d0ee63fb461243fd805e03240ae81250c6200b41858f0f04163f9c638430b8c6218340858f22805b0324306810b1e462fc4064860d021615dc2c08f0f1f1600b45ef82431f9a3efc31582d317fa142c2f2851d0615049609286310192183408583fd103a3c3c20b848b060212345f88bfd005a37dc5ef842d17c512362458f0f0192183408581f7188e31540168df71806308c216c2430859122e38e87190d41105e5f6830123a90ff6064860d0c15049631880c90c1a00940858c8518c22fcc1f78125021600b4604824302463efc64d82f51bee309a1f7c20b18e50c2e20b8677158105760ae820917e10c062be85811e310576017815d01921834339810b044e0c041048bdf02462ff420386310216142c0018bff03e220cc5f54301852e0bae32d8c5c84e7096c12f900317d50576012820917e5032601280cb192e2fcc0648c950a7a05661048c60819314f4630909d1812189c38f871d036e14ec5f980c903de31243258a710c12139c43d40cb836e1aac0658caf0c4e14f43b28c65189a07bc5fb40cb8e3e1c6c89280cb0a7a))) (q (q (ReplayFast.packedGroup 6 0xf4026844c883b069c44d404d809a18042fd801f002a0dcc20182b102ee1a8c20e403d9e020f8c01e887b035e42c4467403d8c0217ec01e444d9136069c467444b87ae42c2216c4551a4d107628b814c84e31f84138441b80ee439a20bc755237110260d781a710d1101e1f1829287fb367c04a909e868737ac81e8342866b041c19a4245881a104412243ef9e0200f601e883c876707041528dc285ef0bdc2268d1a872b40f434643938d1a42ba0c4c5a5011606221a1c68d20d90cd6205841120a90cb61dc8188863b0f8c874430b8b4a431a180c3b306050bde225845508be394a178cdcd1b7e07bc67a42eb87c63ed213ec39f20c909ce1d18ee512ad09162e38926844f0f441a1420787aa42320efc6771d1505764248956818f16bc235403d81521a8a015c5df007a21ec2ef816b09ca00ac2cc801b0bb6170c44d81a3077245cc4678f27005625d40ae80bf8e0e100a02ec47b09ae14ca01ec4eb02d500ae01e802a808f13ac2ef403d8b3600f2015c05d081a102c469802b10f613ac238402b91de02fc479805d11a618042fd869f02ba17cc206840b08e200ac27286970d12235c455919b1146011c447819d0352226c46783df03c20ab46ad883f1ded011e1da859b081a104476b8f1f116a23744ab884710aa011c46781a31136170c493902311c6392c4604047855a48e2015c0bf0c0217ec34f815d0b960174206840b1d1a3a746a881670056011c3ba85611d6a1c0475b40bf91e616e4477805d11a618042fd869f02ba17cc00a801b0ea2177c46784e509d61a2446b887b0b26081c05f81750fe20ea405988ab03be407404e8d7103a6230205fcd49018e02fc763420790f6235c3a888cf0be6003400d87390d2e22ac3f881cb02ea228c04a802300f21c1466741ed9d3e3a5425e8d8083671b74389417591ae19dc451416b80ba234a0aec05d2202234a0adc3d5200905661e98f74824b170c800412387be43a2085c57103090336229846508ba39d2065c44908a234a2064c6010bf617cc30284ee817b23cc3a788ee80cf12a477e404d8b8a013202ec0670892114c205845100ba34a2049c45b1a69019e205840d088e17ec2f980671a4a116c3318d3480cf102c20684470bf617cc232845d0cc639d202ec4470bf617cc331405b87be0662027c45f23c101362068411222101062a488dc807b1c6c2e08ede805f0cb420e402d8bda43fa012c3ab2285000e2cc84868003000c012803d008231d400085051e621fa4631802d040e3282016c03d004a000c00085051e621fa4631804118ea12e432581ed1895000601e8025008231d400184b90216000465086ab0c8e192c6498ca909c61d640b58bf4800300f4012804118ea000c25c810b005a3fb461481630002329432786510c9a324c271875919510006012803d008231d40ba8025007a010463a802d1fda30a40b180031fc60b4c085875b1946454440e876f000100b601e8025008231d400184b91fc60b4c0858ca70c1e00b4652804d22a2081c0178ca2809b009401e800309723f8c1698ca70c1e196c40e8f8b0d8e1ab465486530caa312c0f880cb18c50106012803d00063f8c31685770b020bdc0898ca70a4230a4287837102be2892016c64f0ca2193464984e3005a32a201ec04100063f8c01e84a50db63cc2020c04d0082000c7f1803d05ee3f4c10f862d0816042c38f871d0db63cc424280cd041607d43068beb1ef203245fd404d8082000c7f1803d05ee12e431681b7009a013c355876500b5013e5f98067192901360208003007a3fb425c810b009a32f4798846d094e30ac5fb8c0d02c6011c0278c4d0caa32d420d87df0ed60bea027c1f317ed01360018fe30db600f2020c0031fc600f417b8fed0972042c6128bef0082058463b86ab0c8e192c236806718fe013c65e85050eb101060018fe3007a0bdc0208c7308ce1b6c65e4041807a3fb40018fe305ee30945f781610c5a102c085871f0e3a011c0208c7f08361d643ee850510423cc40fb84a5188a03347bc915118f5010601e80031fc60bdc02684b8807b000c7e9803d0c5a044c2bb85810a42024c798403d800612e401e8cbd08da010463b8bf700ba1b02020c003007a32f423684b900822fbc0fa8beb00bb19543874041800612e401e8cbd08da082c026870e807b000c25c8fe305a6042c282803d08da119c0208bef18ee31f4639860f008e00b40268c7e8083000c01e846d0972010432a80bd0416017205ec0030972195402dc6c117ed0106001803d08da02f201ec0031fc612e4020803d00b63d0c10580030972195402ec1f517d5016e01e8bef1e86013632a81f71889010600191210a0a12e4317810b0d561914323864b00822fbc6398c7918f631fc62284090cca106c0d987d918fa184c356881680830e4c1c786470c960d14020857d0b0214fc5f58bff17e60c442968b4e8083192c323806703e6011c62b816b0eb100f663b8bf70dda3d0a017c75b18c500b63568fdf1f1a1b1a012c05b00060094020802d005e1aac409875b195d00be00184b9192e32543ad864b18c207bc624402d8082000c012805b005a325c3ad8158805b00bc2688003005a1fa401e8f30805b06dc001862d0eca196c01680418006009402d862d036e2fe45f9875b009900be01280030c5a06dc017804117e60136355815c8083) (ReplayFast.packedGroup 6 0x41d455483ff07a60b9c58a82e90382377c17e906d005a077403d42fd96b22aa45b6868f0cee380a173c5e505ce2dac19f85e512ea169c1d582e716d6061417780f11b2601dc35e906d0ce61c6458a82fd07fe10041cb8239069a0a5c1068aa9074208c40e0907085fb0b9c5b585e50b4e0bf47b48f0920522d7c5b2854d13ed0bf61e985e51e4e0ae42f382e78bca25d435e906d0ce6169c1d590cb1dfa03c403b85e912be3cac81e8adf15520bf48db8b150742070486b878b0f460b9c1a6840301aa173a2f4c563034a296a2f2cb6d0ac6296c2f2895f0bd242c42f5c19d13ed17a64af856314b60f5c1e98b6f15be02642f48b591d7a2aa414e80b7016a1a5c15c8d768bd30f5c5b7874f16d6166c7848b6507a62b7c2b18a5b0b2601760bd805c8bcb2db42f283d716de1d3c2f3d03316d517961d58f2b15be41d45ac8b6d0ac6296c20082b315521a3c33b85e516d635744168b6f016e033c34b809f1b0117962b18a5b0e9e2dbc22581a113ed158e45f81e10ac51606050800c83c30eac2cd882d03c206122b1cb6b0ac627dc1ea83ab117e16045af85830b8e15445b245838332477c20845818ac6155c4fb456387563ae48a48b5f0ac315245b245438a0204ec2a141e183c214848a5455f9dfa2db2020c21105163b9c020824e8a7b0dc40b9406780ce1f0a29dca5b033e27da299c5c3108600340cb45318b4e41b44ba83b722310cd62e085990e920cd43a5452d8a92152c5b5804716a50c4e2e080b6861f0c4c1878e108a4b36a41888da08a4301ac019800c8a270664288c383030d143e1d390a0876f0edc88786851e221a0419243358c9a3c4433383348a171bd489e44f380aa10fa277c6b30a261b72271c5bf0fad138641d8e6689af03447d344ad806e12b421786290e690a26334806f090500360068288804b003401244c7801a47ca25fc00d151d12f6006917e897700348c444b5801a463a257c00d0d9912960069208891b00343e9448b801a19fa236c00d1b5d11ae006915e88cf00348c5441d801a3d9a208c00d2285103600690588817003487a4405801a3c7212cc00d04b10e4e0068f8686cf00347bc4335801a1012192c00d0c1100860068020848b3cbc2fb8482845f17143798744840b019c42341f9894a3aa20b5cb3b153e19dc59640ed96061a5c5e94001800230fc0768c8303fe3002076c00d000230fc38f871d0afa15dc2c08c01040607a465b8c5b037220fc3258c3b0c121c1c30f8ccb19221474061850b08ba33342a18531174103a607480ed070606120a2c0630cc5021e0e0822e80ff003403f8086817b0034042884480372e0c00d4041801a189c881402b801a1bec8af401b970a2e2c2a68a04801b00ac474800d083a006a006c00d048a238c05e8040809b08440264113815243b205ec3350019019e42a8e88809b0f7c6b1403d8b8e016a00fc5c10e890036006802b028a23a200dc8cf001b019c00682b30c0217cc0449075207a115c3448fe10226094a00ac2b320a1003643d800d0056122c474400d805623a401e800d005612f4474400d80ce0134006816b002a006c1ea912d1f1e019c01588e9017a452425a83d5009a00340b580151dae3c148eb8117025e238c47988ab079a230445a81d30dc20b0c192400d80ce01342fd800d07a60ab4108846b22e9003600f8015001a006c40141cb9af249c4727416b87a60ab477b40c98112093a05fc74f1021019e30085f3017e169c1c980bf0b4e42bc0b58067017f032405f907500561234474417582ea372c6ec820519e505d60ba8d1d03f638d20bad1ed03f2343a05fc175005605ac1b384f10c0217cc34580bf019205ac00f8015001a006c15880d50396200c22b8dbd06de04521b3c02b02d613b40ba802b11d210342058475017a18042f9868b001a3fec7018d4f03f6393205ec03d017902fe0b583670b423c1406a846708161044257851d017e4402233d07506cf05ac2d083ab0056103420584b909e60d9c23a43fd8ad207a41018e2686cf1c1c91741fd90720d9c0fc81fd03ca38621b3c46d03ce3832064c4bb0192070e1b3812f02ed032619a802b11d212ec896914906e60324020800d0be6072c302840b117623641fe86dd115e119c1a881c2897700ac47484bb097b069444d44bb819221ea1fec00d00360ff225cd0b5080512d62d785ab11c9032601588e9007a05ac81480d50192034c77e86010be61a2c026840d20ea05d46c28eaf098e3a62064c16b205203540158efd019112c61eb8efe895f05ac01584ec894343c41b990b6891b21ec245c1ab111d12261d5897282d705ac206840b08e1121e1e68697013a403a23cc1fb03ca07f467f446f9b6e370c0f78cec88db38240f58e3288d70d9c6ad4467915e070444f445f854e07046ab405b8152016a22ad073214d05d60ba88ee809b18042fd804d0d3d0566156815887f70eac1fd404d805623a401ec01f002a00f402685c904e110260548f00828b223c0d688ce809b00f40268145206e221a0a2c1ad23650136026803d07ae0a4c00f8015028a102438d8601003e181400d83ab1e2a3cac1ff82b306de113610e8edc88130f5c37a8369068e0e14204404d807a0132204c6010bf61bd428b836912ca3dfc1a4404d809a21fc0d58868809b06940d08864807b00f40268409089621b40d28892809b)) (q (ReplayFast.packedGroup 6 0x38ac214465787ae0a4a2c0cfd70b023c022f5c2cd02523eda128c8a10bd6094231ec84d0f46194231bd0cf01610946450829704a117ae0dd81bd0bd618da0e5c2970396361c12e8e2e8c7706ec0de871b07ae0e5a31bc71924bd18ce1f0839681930ed40644611858629122f5c383068511be30881b9036e11bc0f281fb19f50fbe1f784a9919a0eb41a143ef8c0617f42fa860707de18d48c043ef87ce0cb425483ef0bcb069c44c43ef8c0617f41f743438952180c2fa8342895321e431a84a90bd6179431983e30c6d18ce05d8635095218ca2f2c63d0bd612a431a80bb0c6617940d783df07b60f8c55b88b1114e22f4475839b05460d3c7b787c310aa18ea328c34f058649ba31ec8cd095318d42548395034a226231dce89114d18de6c5832d865a233231ac33f016112a638c84a88c6718cc4488867035e225a319c633034e069443546339196068c43b452786d6149a318c6030bea40f475e86888c5f1d5447643458b7e0d122f2c5e5035206b443b462d8586492a2f2c863035e222a20bc58d082d14962d7873e865b1d4c47843198b4e0cb212fc85f04bd0c3e2f2830f0a4a368a187c319061e38222f2ce3b061e36a2021c1b9036e37440218e3c84bf17941ea825f1131098634b809f1d7d097e0589029111a180c2fe85f50c0e06848c041cb8d2a072c130825f1ae518ae1078f708bcb17941c484008c330bc4450461589d61a4a178c8ed0cee23520f8c1f119e1089e17882271c1e07a468844a987aa0eb477443958c0617f42fa86072301089e0fd81e51a0502c6058888d01620e54254800b003a045411385fd0bea198c0dc81b704e3057c0b38cd519ba07ac66b42278032011c11385c307aa09c47da85db24a215dc77483f90c27057c0b3816919b1089e2f38013003a089c1b48142844f004c00e82270286179a254c0b11cce170c254860d911a21e40ce88988bcf057c0b3815719a512a68198395872a23340cf861286f7213c429878d0f8e48ac1bd83f4872b02c444643458c0617f41a24271802600742e18270868b1d242548744854f23341ca88ec81630a9c30680b1002600742cd91470bb63c242be834506e6179c8614345868a068c466434591220d1444e42a78c1a02ec0dc81b70c2a22841539287057e33e230ac60d016217f42fa86070b363af48568f1f076a3c2430a86dd0c7e1bfc1b9870c8c2b233447682ab11660d6c47888d50786466c13988a11e3e236a128c6030bea3af41da868904a1183643c860d0c2a0dcc46646158bfa17d40dc81b71b76011c331460d816223b43068613824a2262308c1b9036e370c70481e91a0d183e0338f6e8c1b18341ad88b28c1b0d141e088790c1a18261cf83f50f8a212445982731682182446d460d854a2d04450460b8b2a415a304c73b1142204446a4345a15a0e52113c1b9002600740de83d1068a06e40de82268c0b1b842e744a987c21a8a1cac75111e102c62cc8019077241b47b48605228e415c2ef818709520e548a28f272052226405888750346231a1cad06d0c0617d41ca40b18772166478481b9002600640589145249e3c9c14790290c12068c43c460990d6232446888c50c022292302cf69003a47d2125c17b0b76092a28cc5191b3118062c7805c8bf7163c125c47b049517de29f85410dbe045c82f45f389ca177a2f5c71907723ba22f4c74f207d0d1693b83448bcf0f442f2c3ab1dd1173e161925688d311a4496456189b6241a2afc5cb1fd22872299c0cb1a490c0e163836306050b9e38a85910f7505fe0bf8b4b05ce2dac29981af12bd14ce2af82e716d614cc0bf8b4b0b9e27dc84f8efd21b22c545b68b5f12ae211c42a81a714b6179456f8e8916de0f8c87485608bcb05fc5a582e716d6069c52d85330b9e27dc86c8b5f007a15822e7c2e716d605fc0d68b4a8ac70f0c1df8b6f08122b7a2afc53305ce2dac0bf8b4b0eaa157a299c2e716d605fc5a588bf0a66296c0d681af13ee257c042808900fa022c2468aa916b214ec56f829b09aa3f645b7853314b605fc5a582e716d606bc4af807d035a27dc45f8085091a14ec56f856301a2033c05b86971c8d158e1738b6b21d6064c5b283831d7215245af453b87be02a40c942eb8b920baa299c2e716d605fc0d38b4a8a5b1bc434e925489730f7c29942e782fe2d2c173895f024a068c52d449985363dba173c59b05ce05fc5a585db0b8614ea173c2e709322d7c2cd817f1696177c2ed90ad09a213a42d485c30b7e2dbc5ac8a5b16ca1c5c3a8858f08f605ec27c8b6d10123bf483687e700ee404a24cc17f16963ae41dc90ad16da1d445b742e796822aa42cd82e716be3ae486c81070e760ee403b8b5916da164c408867708f6213c3f38497093213442098ff885cf166c296901884870814408417f85ce158c52d83ab02fe27dc0ce81a112be2dac6ae82251e56166c5b785dd15be0c4c2df8b65028e1a5c08d8db282ff0dcc1d583ff08060f5c1e98b6f15be05fc1598f2712be2db41218b1505ce158c52d83ab033a27dc75c8b5f05fb08144ab42438ac6296c1d583ff080605fc159895f07160bf412182ff020a17aa17ec563213e364c7d1417f8ac6296c17e817f213e364c4fb81a116d505fe17e83ab097241d45ac8aa907fe0e2c1738d8302fe04144fb91b716da1a3c33b8d4f02ca39b217ec3ab0972) (ReplayFast.packedGroup 6 0x16067f584a48a6b464c78345318262041429e452f90220a6c5f345018a0204ec07f8df48a4304a409980bc8a37468426381630325144626385108a174a4c3944493830e0e0c26381930a2604b42498162898f029405080208977041c75c890121b20e1404191a102c600841c191a7032512e61ef8121032512d625783db0b42064c0cc81390af602f419684a4895f02941bb44ad819e259211dcf5507aa0eac836927f04760ae41cb80e7024112a62358f00894b02c42a344938af60cb2235c0a508d512361d583d503dd0c661dc85a7095a0c6401d851b085e189433d430186ca0c02245c2071f250c860e9832088df083c3cd446d9e02009c32d446b814202c41854467a33a2162208c43d087e17b4002842a881f10ac8044227876a3c840408185011e089a206cfc90a821bdc184440b8d2a20f2202c599228d091e123849283fb0f740fe43ef8b8e409a1dbc09d0136291a11ec23d01290d267348d4703e6389a180c2c706010d161dc85a721e50cd652a8955034a2d22196c0bd1e7601d2192c0f901790c3e2e181b7032d03a60748584860f0ee482e43058ce641b217fc35105e70b0c83142f187163bb216ed03d219a00b483642db81520a3a005c00b0cf90a9e005858084bf002c290425980160eda128c00b0a61089e00584b883fb002c19a41ef8016160a0f0c00b03c102f600580bc80ff002c03f402b801600aa006c00b00190096005802483cf002c26341bd801612ea0ddc00b096906e600584ae836f002c2524163801612320b0c00b0915054e005846c8287002c23541218016119a088c00b08210386005840a8163002c202404b80161032021c00b04b1008e00583248043002c01040138302060c1c18571032d002e011800b002618d2005c3ef0015008e254800a803b07ec682401983de33da005c2f104be002c4668013854a0942005c00b002618d431786f30689004e17881b9036e0a9c67c400b8086038409080b106e2002c4448895033e2322005c01d0c0e0484058804b01c2010c1b88365223e0444281859b05e617f40098f1b05e2180c2fa800b037606dc00c85e51bd6032420786910c320bc42fe860718ce369472185850a6a170437f802282430bc40dc81b70c5e33e2021c5fd00263c6c07082f1008604840a1862f05e206e4009801d036e0a9c285814d117e0d54464852f1b2e079c6d0414385e211ba070c2f101c2010c092862e82430bc40dc81b71b8a382c0f38e3081c3038431a8fd9054d038600e8013009605b43f0832d0c69012e31a862f009618d4009801d016203841b8836502861f8419640e1816218d417881b9037a06dc0fe82ff060a0e0c38080c10659012e02581b703720bc4675404b8c6a0bc40dc81b7009636246c681e71b1e1c1c382867e809718d417881b702c2365c0b1804b0e0e3732025c15301c21c140db82f1037236d40258ee31b9e1904356812082c706dc1788d9702a6370c18383051b9a0b6c18741618c6a0bc40b08227060e054c0b18da2844f06dc182822705ba0c3e058863a860f0bc40dc870106920c3c44188b9118618dc3aa88bc844f0bc40dc8e0f03ce38e20b0c63505e206e40db8161060e1c1c11343078d7a0b740de81b70d0a22041d883068d0b0dc431b863a82c3054c0b08cde8cff06f40db862f054e02c42e09131060d18ee45688b70eaa22c231ac2f1037206dc67c460d8de64582304c3cd1d99179643e886b10c6067c433456589ce03721fec59b1f950e5686f81eb83d638940f48d4483d7080c0f58d0086870ec46f542f18c1a0d0c15888a90c0617f435182f10d520ff434b84b111e10d0e1a1860d0c0617f42fa800b0376004c3038019072a1c6c2b2918116820adc1f086a08acb0e54466860d034e22642b28634872b1824473924f119a18342b282b7072a1792304c8cd11e20f0c927860d16820adc1ca88990c12067c4464609919a23b4178860d052e433c459835b0c1118d6306863188120ada2b2c6310cfd0e560dc81bb01524552178c2f10c1a17f42fa81b9036e0cb41f78395008e1a143318dba865b0cb431a82a685e30fbc30686030bfa1a2415882b30d46159441e863b07f217d4301868b037206dc1784689a15a18ba196c6030bfa17d4303832d23010e5634483948c5f180c2fe85f50c0e18bc8c0434387720d0a33fc1bb036e022433f42f185e236f203dc07b1c42377c0f48d2287fb06dc0dc83fd0e0a01ec01442f19142239c1788899034e41d446646a9837206dc7178e0503d235422b4c3a5102219dc81043fd87fa15a46e081f71bf918be31788cc8d1323b43a788f08c1b21e430688cd035e06a447386371119183643c868911ce18dc30646898356069444688992292449c470854911b51836344860c8d4312f40584689840e02c2342c36f016119fe1da82568cfb12bc33e45239fa600e4291467d8b421014761433d867a0ce41cb4191a40a47d2085c10b032d02be2ff868c80e3014405780b3032201c22b7c59308f615ba24ac677092919ee1dc872e8a2306540c985710a2119e600480050291116689c8f52840f0e9c10340cb88a6032a027c459009d19d61a992448a87171c2a144a38b7a4922144c4a305110c361e5902c85af0e8416b426984d20c32334d1df230d19961bc91fa862b1c5c18a465d8b6a1efa263c3b1098d196e2e491ae8853))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb430383ff06fe3e4c3a5c9990ccf1d3c4cb424f849e094c30d8eb08c0f181c32b89988c0f056c04b8ebd127a2604284c3cd0c750bb603583d5229217d41da81ab05da0ffc1bf8f9309ff28d4266c74f14650bb60d5806b05da452432b8a3485db06ac176806a86ff171c1ea81970276477c8ee839323263c1422b857700bd0bb68a48ebd13aa02ce3568a1c80d701ac1bf80b312da06b43a98407121502ce1bf806b1d7a0ed487785c709fe06b447c890311fa162c05980970a12242c38d83e31e1a3f648ef89090c0e23ec03891930b5a135423d818105da3e7c3399269108e1fb4266862d8d2a1832303c3e303de24147868667121102ce87788fd076a171c0cc819501660e3409d813f120a0fac01090f7011e4774484818111f61afc07882c3069e4042284c3bf1d7a1904481417d876a168475d817d030913fe1da85c711fe13fc4b883e303de473a27fc8ff09fe025c49a90ef12aa0f1475e87370a1113fe87789550b8e06640ca80b3071a25a41f580e121ee47744b783bb12890fae04080750aea3aea1ddc3530c590dfe0358f98816745041c7406b8ba6181c75e84ff237601ac36f871f21d643bc8548531012e43a41dd838d02620c742e385090eb2020405990d100aa469c1a687050e061504078897509ee1d2c1f5875b06fe0a7c4a0437f8e2e16bc39e885908f20dfa3adc29f12650dfe3d082df06fe0b0c3dd847b12b11d661da8efd0e960a5c825474b8e96258c4a0898d12a62fa44cd474b8b5e1cf442e88610f2e1f1c3a589331286074c34b826e8e970e6c1ad83f48a1324d44b8863b12cd13fe0d785d3026213fc0bb406b8e3e43ac09885450a863f2402a8573004201ac75d44ff8e3e43ac87790a90262171c27f85a721963bf44ba8f6504b203e404087030e0e196402a802089ff0d3487590ef215214c4303831d1d7a26ac27f8b9b15de2e045a68b89164a1c5416186bf12ae074c2d6847b2022211c62c850889ff0d3429890e9071a181c75e83b521de1d643a5875b0e0648c47e4862309fe1b723a5cebd0a621d6430389ab069a43ac877809702620a5c3a587650e0615147e480550ae63dcc75d474b96862b940e9874a8eb726ac3ad87658eca0b0c3568ad68eb72dfc572875b16ed1d963b286ad15d91d962d787170d5a2b9c23d86bf12ae332480888470a131424403475b854232aa3accb1b0d5a2b423abc697202d1d2e34b8b511d11007600e8dc08acf159c374865f0e8f40a479384a0815f0e5c177827b0cf617c405746fb8022001408a46c19456155c5e1423ba1ee169c768871924e647fc11d91f501ca37e232fc6c10df6263a21cc65f08711d1686485de8d831b0420286e88e87023c01047338e662e3239ac3b923fe3fcc08a47338ea62f4a397cef505a11bee37d8b8c8e530f7c10883b50e3e042c25c812102c6479c0cc410b824e03e40854713a396216a374c6e917a11c462f88dc68df31c3406187128dd31c4437483d32162159a374c6f90ace1c4485681e106e6263c86783ab0c7e02dc05a86e901da35ec5b2835116651c961c191928e231be42cd898f171a068c8a38a808df7068c54046f9979e1c944c781a50d222a042b386c107ce1bec37c898f0e021c42392c6c10896159a38ec4b90af203e46f946c1979e1c745c644b387861b02210c42109651c7e1da8f9a8e3b06bc4c74711958a466c5db470186e6356a37dcb8d179e263c0d286fb0e011b9e37382d08e032a042b386ff87560ae482846fb8ace3af44c7844b176e1a445e986ad16051be62d28f0712023b4404180f902c612e2376c77712ad1ba604d809d148509061059220846f08dc12083968dcf17e42ff86e38d46458236dc103011e115a2b3c5671455089e2cd82268d9b1d445e945678ace06a44c746c78ea21ab22b3ca2b0ace263c0ce8a808d433d046b68840861f0ec418745678d4207845c642d790921c5493487250ace0b5a360c3bf160d173e1e285ce8d77048490c46b78eaa2e32359c2c320751a863508bce8d5b20a43f98e888d573c1c4068f91010606dc25c46a9a2f244ac92c82d08d4328ac0d5898e8d231d3c5e9468b87ae4232344c74f17a11a1616391d28cff42a40ed80571bf10c3e2cd882d030a00cc1ed830f00d6210a33ed0cb04be3bf2333c6bf05860d3c80880f12326060232dcec521cd190604b863b8d2e135480b4439887211d2291c1c71ad2148a31bc2ad06de3e122f2c0bd1f29127e329849e802b0ea400a449f9e363d3402a849e859f0b3c35d43ef87aa171c2f2815a826704cc048417d82fa043c1c7825f022201541f74635836e064a0cdc5c701c2066a317cee10ca118967ac85368c3308bc836864f02c30ee411781610cce0942048c08301220082303ceb9070643a2301c46d0a7d0a9e1f182a68a37434401044ef9d7243641c28383010a01f428d44938616022c2d2890101f2124a21bc1051e9e427c0b881350179108e1b690ba8027004c875810301f2131a1c4c5c71c5613ec2d084371d86061428f81830dae0e0c1c4842309de065c03780e0886f171c27d8101021e0e3c7f580e1004210dc1f7438f8b8e13ec2d081950332144c070838f0f0917f61da9038802704c487490eb00260e2c1c180a5030a463405e45838b8e131c0ca85830a2517d62e3815b07aa3bf486585e584be065a2c1c07d01c1) (ReplayFast.packedGroup 6 0x293c0bf90bf147902e60d5876f0f963bf403e8001207a01dc86585a7079a1c5c0d083ab0b1628f4107927323fe42bc80e8a4f0df602dc05c867303b605fc1d082c309aa072c2b647cb83561dbc0d087cb040a17da3e5c1a122d21f423d6c15b012e14223c5c1c10ad11d0e3a78b0c8e5f19dc5ee46ef871a03261d580890192412422b468b879a1c5c7d7466187520acc4b24641932e2044496463b9f5a0602302c697151517de5448811147917964e18811146515be1c591828a83150429f4563946a155c5e544e18802034c0ad448189b612021f5c39307d508ee896823a899f00242f243898e2a15ba1bdc4d50e5d0b3e26d866083e30f240f842698782133a12bc6ef059d094e1d3868a848b1c5c134421b873a0dea0f8c11d0c0906662ca84e082fb0ef42b1400182fa00040d6855e82fb000426a8b7c827f0a6c4e140e9869e0b0c6af400182fa069c0d68001135903860d381ad135900060be81ad035e171c87780e903e21f2c2038ae101c2275c4e789d911f2272c2d6848713920d3c161813f13a213ec2d08191071217dc05280a10002091209fc39f04e61afc4ab829720222134427850d0f461f9c82d880f05c219cc33b8077037e094c4d940e1880e05f40d680e90f9643bc0d780e1120628844f78a1f090e3a244ef885910c20d3c42487c712ae126450c9169137903860be90ef080e2b840d680e90f9607c40d780e1121619043a140e1a1de171c243878b027e064405280a1022212941c1808501c2065a09fc48721de171c31d8097033206541c1838d027604fc05e821b0302038401c80d7052e1eb43df8e8910b2212440892690ce6095c4db834f13691eb61cf852f1ede019c3d6463b8f9a18ec3df47cd8a5e18ec3d6c9fb13d628a44e386bf05860ed4044907920211e2e4fc89e9146e0d3c1cd82c30c763a2404b885b10c206543d687c7022e1e2a3e5c7530eaa101c51b478b934a3dba24cc39d0931160e2e384fb03223fac05280d1094914be1cf852e8ab746dc902811482fb05f41c7c735140d06462d085c7071e0214289417d8322101c0be878b080e160c3e683890f96156c57147cd8f96155c57347cb8d2e059c05b8d508f1706443ec4583835643bc4b88b4d1736121c3ec8b2507762e241c4855b16e9121e2e38501090e021403e84c701c20652243c5c70a020a2428880e1098e086a0bed0ef0b8e27fc4e689ed1412282c1e2847b0b5a1d3c34b873f090e18ec42c88ff012e21240cc819510220e0c09d813f137202f40be8213030228040dd895713b506462c180e903211cd60d08a6a83233bf403b83b920da3fcc33981910342155c5324191a1c627fc4e689a31416439c23d809f1f6503a677e83b90b4e03a48db8ff300d606422c1c7190b8a08bc2d38efd219643dc6cd91fd0e690a261d8810d030103a62e3871920da169c77e90f7051203a42c147438b8e01ac0cc83830e8616841c7800722e51d0e3e587cd23d206b447b88f91206081405f448189aa259a10dc199071a1e2c28941b98b42147428f81b90162120410d46f783223bf2358d0a90d61149e29391be8d73080c6e846b1a3e247ac358467d8d7219f2104c6f70cb107ee10481fb1bf91cbe2d6902e8c37186c91b42559fde0952358d1f12382066a12ac2550d4515060f185408baf175c68c81e91c2d175e0ff85d686931d3c5df42418692090469181f71c41126e2f68f5c86cf17e4331415999de03da030c06102b107c62c6858b143d06ce35881b282b333ac23c81f119d100461e983a9093605640088ef51de63ddc1b3401187a60844901849b00221cba385c6450e150fae010874300e9084e10983ea8fb741f493147d98fb21d4c3aa8bdc8fb32e643a78b968faf2e1c2ab8a068fab026c04e8a3e8fa713ec29f80591f9d133e1e183bd14bd10c621884ce881b04c42e3840c8fa326b42ab8a7c8cc313544c04255842a0952319c71b042218ca238c35b06aa250a217c47108ee198421747b58dca1ed4351466d8cda01cc24147cf89be2df2168c2d10bf20d2a3e6c90b0aae26323e5c9090aae262a216c42f08e909061208348809f3a04027842d1ce50a061e183cd05011efe3df89fb069e27aa3dfc35706ba2c623dac2d122f1091612285848f4f255c5c3478b8aea01d2013cf25004e3bda3b9c1350ee51d0e04087428f0b2dfc5bb895716351dde1c691df07251dd62e383df0332065c09d81208e071c0c4ba437f8d7e29d2055c1d3063501ae03580ab0ede01ac3ac80ab86fe1c040558775034e25b2248c47b21a612423bac0ab00d6246a055c37f0e0202aa3b9c12b00410dfe035837f0c0f1d643b7437f86fe181c3b98657128e1d2a3b9c06b0c0e0dfc0d28657128e1dc654586198e9e2a221bfc06b0c320dfc3b7c91b0342241a3b6c90f034223e23b5c9030342245a3b2c1a112210dfe30386db06fe1d923b3c3cb013e18ea3b2c607224e18644c48619127a181c30c8657128e265c4a7875b85fa26623acc5cb1f4519f61c983968c33069475e806b14f201ac3038657034a291c3568a8a8c0f01ac0558607034e246a303c0ab12d90dfe0828f4f213e020401081350a790bb637986190a8902ae0d281af14d601ae2e390ef076a3af403583df042206640cb80ab0cfa038404791dd03023aec01c857704ae0e5c750827a80d70ed403585f507aa)) (q (ReplayFast.packedGroup 6 0x270c2de820f099b1a5c266466b946a4534519462385863b522eac9cb0dc2274a2e6c7810711155e1c3821722e512f625e843c8a6702f40c344f3a4f61f1225ec4f3097913860668532897b193c792828e896b28d41e2ca070ea228ca1a4c7af02b50a2638d83e30b92010c7ec91df1e0245ac33c84bd050a20f208ec11d01561c6c03880010eda0f8c2e48f01035a122c14485a10cd219b441e428996f215345bb41399fb212bc7808139017a0a2426340ab80e22f0403880ab035a2df2055c0ab0eda0f548658efd21ee49cc93f91ff104617547d680cf032502ae0388349000204745db8b590cea2cb471580aa823b0004038876d03562edc4c08111015715345d84071835a01c400083c501563c342ab40ab80e202ac000855109c102ae1e283d501561c641d68f55242249fc836897521963bf487b86230c861a340c9866b072e0ca417740ab878a01c400081ab0b9a122c908822d0e96081c1b4904d04de05fc08e80ab17ba2cec58686e10586074c34b908e81571d3c5878b3d159e19dc05543c5800212d434883b90d6e06845338ff307891ade1eb863320821752319c3d70d8a18ca348c4b50e6a0f5c00081a107560ffc1b4814706de2a045448607149e05fc884811d0d1e28f4174867703823672270c6b7171d12d603884e1000212d43b581a124e6153453e45578aa2155c399927317851a261d3901c896b01c40d08770845b1a243488bd4836f0f5c37a901d06d24902055c20f05860e840e080ab053208b43d54111895e12d40508111094a02c41c28085017a06dc27e456f8ade44ba038c1ad00e11eb61528a3c8ccf033c77e4043876a022402145cf823a173a038c1ab0cce1db478680710eda1eb433380010aa217241f191df1e02162c2e5898f155a2e3c05086771022213c23d84d50fce125c00d807709491eb624586668edb00042a8876b83422a02330d293179118ce1d583d70e3641b48658efd2036453c16e8fef047e12c41cb832b212501c603881a10cce00041da86330cbe244c1f185c903de15344b44633a2d21f5a1e2c54d14c901c63338001078a0ea41eb871b0ed6181c2e48f011fb2477c0a480eb0c6601c21e2c6670cc2122c30340439fb23c0433c8043030102ae1e280aa8c7702241da8fd922d219e431d476b87ae4422333c1ad0ccd1d0e1548ace86cb169c38c83b106c91ac6054805b095e14ec2b8857b02720cb40f3439381120ed48ee8ebb030212bc2bb80ff072645621b2c6d506ca48521c8c6b115250df61cd82a5038248b41be82de86cb45641b2866b1d960e4237bc1ab12d90c0636a830081570d6405546678cce00042a885668d830eb480e46678cce00042a88bd28ccf199c000868b8aa22e32333c0010d16199a34fc3d501123acc15984570ae20fec8ef8f3f032d199e2a8817f07920eac79585af01da1b0439f916924e6199c42c468b8342000434584af01721a7a358c81116091a7e2a886c08d171544540466797a221244088ac488630f6c218819289ff02a4903853a886312bc09c80bd01ad0a4e87b8fad219500060648a1d019206ac4c081a10002032401e8a78819310c406484ff0526101c2faca350ea6281a149c43109fe000406483df0bea0a4a283c407223510c606484ff086200042838775120e466c87b8a328a0f01ac4e144ff89aa03240008775035610c403585cb09e243dc347846902ce3502218c0c90b8e016c00040c9819210c44d640c98862069c0648a0700020f4c3f882932036156a149c29309fd03260d38431140e195c0d38431140e0694218890700020f4c06482b1104503260d38431140e0694218890700020f4c21882b107f60dbc06489c3146628d42af86771022213c42887e70e2e16c40bd858b08f6439c82d87bd00ee141c7288a248c33070493a4431886206840d5891a8ab70ee42d38efd21ee432c7f9855a8bd328f433b8a888bab49cc36286f68adb0f647bd44e183421382218c1ad034210c2087c10f0202158e05180a7004113865358753151510c6535800104df0f4c1588f1481930ac4064424f84321a7a064c211019102e61d58e511f2202f2000c0010cae02e20e5c6770cb5056e1e284e08173000405c81cb02b6273c0d081ab148224dc2fa84870b8e43bc57d8ad30e86123456c83bb15e9072e05c8bc082b702e4000815b00d6072c1278903137a17d42f48a1e849f06ac4c041cb8ed606940d589a682b7072c05c800102b61d3c2fa8bbe82b700040e585f5039600040ad83d50b8e065c09d84c7012e43bc8ef83cd0b5e02e405e869708ae1cfc01c803b10ba1e5c3af824f1eaa0a5c137888503a62a8a127c3ab0b960acc12780dd09a213b4218847489c3074c13644cd813e18220e5c1cb017228720e5c0b9034229e205cc0b9161e02e40e589d5035624f21bdc76d034a06ac4ce41cb817200044ea81a1148e171c2fa90ef091a121c3a18b0d15be2bfc1dd8ad48173000405c81cb0bea056c27f80970a1228d20e5c0b9146a02e400083ab0396133480e85a723fe26b430389f71d66279c0bd809f13861a2c34b87ef06f5072e05c8767135902e600080b90396171c2468562839743bc2fa83d503560eac3d685d50e9e199c2708b6d016e1ac434b81d31c4502e60d08a8b0356068400083ab01721864836897521963bf43b786730daa40740788077207a) (ReplayFast.packedGroup 6 0x47240f590df0392071c2f885ef000e002422646358ade008a319ce651a3a07dc70d46239a7e1144699460f807610aa2d9c16719e5168e37284450db915be5c8819f150513f6003911286bf0d7c1b08b1e88cf2e4414f8b08875b0acc81443059dc20fd20ded0eb1e9e131a0cac1630ae615c40cb81950716029426381bd01dd03ce81e80f285df0bbc6f642d78742083c18240fd859a03f427e40f381e6119c2ad8b9081e715bc5ec846717220eb459a80f306e618fc80d84f5210e2dac58480b706a20b5a079c467172249cc5e38ac7166a0e842b78bd9146203cc27a90b90d822dac16182df0f3e1e4c80d8b090d2e056a2b7c4670c662e422adc36f075a1b1436a856e8a570dac361452187b618d228ac5a3236d119e23390cd177113fe27380d8895702a4876835b13c9127e1fa8f6f07862c2a233cac7073a0f9c2428023029e169c1dc84671506432c77e90f701e201dc24f8b6b12ea46dc7f986bd166a3eb4328853b04622c2224fc46715060f9c2428023022243bc5e3854d179d119e1f38485033e008a206c3b9210d0e2620690ea86c711ec0dc43058d2e1972118c20f05361e943c6830504610b5e34b8dda84af02dc757416186c6095a089c39f069e0b5c90b402397722e4401187370956446c0018161093e2f5c54185930246044c1c48bcf16d649842338e4a87130abc1088388893f058401187370956446c0018bd715062c241cf829f093e183a1f6c3ed1cdd13de1ad897a87d702242638511025a0faa0b0c02307861cdc255911b000605840ba8bd70b260e7c9308ac7054a25ec1a6835506b62dac12b8b3489a7040c0c1416180461cdc255911b00062f5c584816122d244e45e382fd166905865eb926102c22b1a255cb91000640f425544cd8e2e13e4384927c896b0f0c40a44ab958e0a9477e90cb156e01dc0788b35061a2dac1829068893f0d341aa835b16d62cd41ed8684861b3bf40dfc36b037d0946161834f148906fe29081768047008c5c840e9a1b2041c043c52102e5008e0018023010e09445ec817517ae2c240df8b6b01d21c8c1868a831e023f6489a883d012e045c36f869506aa074c14f8f56861b06fc5b58b09053e074c1aa8eb3076a44e404481810ae22cd407882c30ca21e7c3d491a30dbe3ea418640e9837e2dac5eb859301d111be1ad827284a309445ec438982260f7c27f425197ae164c0df8b6b073e45a41da913901122f1c59a81810d7e03c431e872a837f1bd40a58eb282eb0844157845881d345a41da913901122f1c0748b34810f2f6401192610d1e000c5638bd7073a05d42048a8302f606fc5b582a506aa16ec1288371166a13d416190c50d7a1afc5e390d900ee3f1c04384f70f220e22128cac704a242ec59a42d587e612d2135c46f1c9906fe00180230d1e4984563836b04ae094459a417580462b1c930868f00062c241df829b041e09ac541831d1e022f3c04b85b308f644d441e849f0d2a22143cd879509a2134c28a878908ee48b438281bf056e05d2135cac71612083c14d802317ae1c541ce92610d1e000c135817f056e074c1aa87b71c6a0b0c70f426b86d60f740bd83bf17ae1c5437a8517210a1a542d4809f01be09ac16084aa82c305ec107829b077e164c38a839d0a5e49a42b48847109e07543c682d520ce058459a44b587e238d2237c3ed1cd9095e163922484a30b4c0e0835b1bb23a5c0bc416180ee427a011d03d0045039e1b88ece8047000c5ec80e707c2008c12840e7958e2c2414d85a71e1a3bf48658ed701ce0b748368975150601dc0788b3516d6058433986bd013e0d3c5e790310ef2459a128c5a721963b5c1dc82dd12ea094407c86b51eed03ee07d81090041039e16e906d1fde145a011d0850dea145c1b585790ae21a7434d825700461b448be872c800728c4073846f21aa000c50e44978136459a001c0030dd2241c51990ad146a0eac0f089ad203a27dc08f809b04c2128c4ea87790fe21f8c8ae89c28007287493990830ce610140019047075a364c2b380770daa156c80e8f270fe2100c1a685df09a228d424b89a913a209844f844978e2e163c27c84970496267224bc69709f2163c38b824b133a2684311899e88df039c8198a3088ab083c14d90e4821f19dc0878810883b1a5c04f846e84ef083c14d85bd099907668ed8810821f455c42740e79462039c092810e837316cc80a410f96821072073ca31024a107450e80e70e421a3c5188691140e270c4ea859b021e415c25a410f8b3626b40bd8677073e164c38a8811108e213442788550f461f9c23d85bb100e13dc13b84d109d6125c82d87f700ee104c20a8187108228941c18387076203c408789e720ae147451a86bd08aa194434a89f7052a075c0ec81b884ef09dc7e58a35145614ac89f46918e421c5409f866b079a0f1450389c3135a17941cf8677041e15a4297817b108e213c0ea82d50f1a279c53990668cd742b451a40e7943a039c2ad86b6883b3e8448340e7946628c433587170d221c642cc8a07135a27540bd85bd0772432c078833f1e123da44ba82dd13ce47d45158a250d7a1b4436580e709f2107489983d90ec219440bf46b7941226bc0d189088d2319ac519813f135a1a444e1833f079a281c4f383f10d2e027c77e90cb12ea41b4442807701e21af433990310f2904fe09f8a068d23))) (q (q (ReplayFast.packedGroup 6 0x38e0738263090e038a073c03f04f2080413f810901ce0a0e5c68549170d0806100827884ff0f548554201820a3b4c2b883b106e2023c100919684f300fc1318207140e0d0c0554263807e081c122c6f7140d087e2a68988840700042d28ed107de061a0cac549144900fe01f8ad5040600fc0ca8245043e3c04596826304462a7a131c47b09aa16b404b83bf0536083c205879a848b080c0ca803f043e02dc59e853900263a2434b88610f8e098c1118efd21ee091403e849902c646aa131c53904461a3c0b58eae848b2a6c83585491531088e2fe8eb30e3e03e42ba83ea843f080c2498194837b12dc2368440836b02ac4f34195807e06b44f3403f807e080c0da8195037a038c0fbc0ab13a906f6084800081f70f8c2e480fa836b0d0c101403f840600fc2e483e3036a03ee78091df014203ec1f441b586860004071c139051101fe27380a5098e01fc210403f840600fc81e8ab707ce038c0fb85f481c7038c866811d1469038e36a90cd023a00041b2867b1dfa19cc03b89c320ce28ac0bf91d90f0d00fe1f387d9040606540d68a35043e080c0de8ebd00020e4c2fe808923ba03fc28884c723f2052406b803f00ae036414b839f0b1a16bc38b81ad077e172c05b84ed088e3a2434b885910c23a746a88e2f1ad6361c66188490f8e130c17d82630f3a1eec20b83f5048a1d8c07186af0369087e10181ad043e1d4c3aa8195146d087e0ca81ad043e121c7158a2f0a9228a210fc1ad037a087c2438e2b138215244df421f835a0d0c0008e2b1d12216442488111436152450c41bd890e38ac51341959dae427c042807d032904260de8109043b04c40b8420383ea06bc101821d156e24ca10ec203035e07d41f38ab71e1a41ac4a9894b0d2e087c491806b0439087e3a985af07ce0a6c1078609012e43ac10ec5490cbd080e0d781f5040624cc2988e2b0dd2152449c4203835e07d4101894f06e2023a105c29f06aa12d2101c1af03ea080c4a889230eaa082c4a98f0b00e62524238852e80e73f640938f01063a172438d85a509760bac03985850a0617e42ff86eb0dc5082e107829b12a21d5410582431291082e2d789510eaa1a5c304809721d61ba42a484bb1295080e0fa8ed70ae20ec484f8371232608061c59222811f041484f808f0102058c0b741ff931a392c4ad41f78a2a02aa0fac1ad035e241a0f5c1ad035e23ea0f1d17d1df506de3478dca81df24041858deb01f20e147e180ee83230f2c5b8415187560ba2015c1170cc9001e0159075000d05067f785ed1df500ae0158b90827b047c9079166805f04a4852402b966a03cc5eb835b000e00ac0178141055e0a5c09e4141805e00ac14b82b702820d742558b12828300f4204839b17b22f3c1e184b504e62dac0888bc6827b0e6c58483bf1ede09cc3e18bc710aa12a47448bd881d71694759402f81d600ba077c02101464862017c2970056001c237802e81d70f04541402f978e15bc39d8a3080572cd401580071d7a2b1a015c0f32236087c15b840901e62f5c07780f32236087c15b90db03820d6c0038a83005e421428b85710af609fc13c828301d61bd41b585eb1f3a00ac03f84b71bc61094010402f878205ec5e78715043e0e6c0038b6b033e00bc161811f14621c8c3dc82230116240418581c71ab205b46a940ef81e6087c0e0835b17ae19cc079911b150600bc37a85171df645f41b580eb833e28c2017c39b000e2dac0cf82c314621cec1858bc701e200bc77c82de805f1afc8c2402388d60642003c0eb000e0acc5634007966a008c1af80eb005e001c14b80f3027a0abc9308ac915762b2c55783a301dd04f615b802f000e0a5c011835f17220e6c24f87c5109204f40798bd6827b255c8b48bc681d700bc003829701d62cd415880f3052e07045eb8bb90ad2083c58440eb81e6087c930868f0046053c1af8e6d06ea03ac70181c1166e2cac58f8b391f8203be2c9923281d73a5c7008d951d56353c0a881f71b620ccc716402f800e03cc88d82b305621a3c93080b7248e00bc27a8dfe805f38046a68ea71a9207dc7144009870a03ba002c009000a0532003c1eb000e3f6407980eb0566102434792611e0200bc70086991b7900be0f9802f232217b40e440eb800e471c00380eb107a3f640db82af0b920f8c7ed9191027a008c1f181410a860ed43da4141829e18ea09ec0070046053c0f58fd907c61c6c079833b046e01ec283863a81d7001c0db82af03d63f64075813d0282078c41791608283001c7ec81eb004606dc075813d02820d7c0fa83e30e3636ec7f182370676458478b82f708e62ea2075c2af1fb20f8c38d88191b7608dc075833b0dcd07ae00381eb0566008c0a791c706e907ae00381eb036d07d60698f0083d73f641f1871b07f23c0489a883d050a37220dbc631000f18d415981eb1c02001c079868f24c20ac46de864b03ba46440db41f38c6607cc0fa820b1a0107ce71281f31a8900be017820303fe08046a242039a3a080c73241eb800e03cc31a82b324c21a3c15884f5005e072474b85ed0bde1a8c7ad85711da100be6ec8dfb041633ca003c0f30c6a0acc930868f09ea001c70083730b66000a003c0f30c6a0acc15883f924c21a3c1eb871b03d600bc1ca81c9038e17b42f780070d46087419584b0805f1c6c508802f096219bc7c041eb8e36) (ReplayFast.packedGroup 6 0x2164424850a8463466c5524217a336093a0ffc00915722ddc1d582e90c31054e0098029009a02545e440bf802600a4004804d012a02bc0918567125225f44c580bf108e215403381fe8263252c54c8b2923362cc2057c98d179a2b0c8cd8bb4812b002404a4029802602bc014813102a615242b390eb21d20e0c8b88573012e43bc8a48281002a16bc7e486df0e7a21644248957009a085c0d78aed0d5a1e1210bc93f0a12260a0a9c01300520c1c87581e68263004c09181e680cf04bc1b58067020605ba085c697127900264808009024e1aec0b1400987be12e40cb80f9021615e400440af802600a40578131229243ac0918b8112e22acc5778307217a2e6a098c01303cd02be01480130a92159c875812321de0c1c00a81af07ce266c4a091c317d2258a04ac3df0e32432c87b8efd02a60ee404a8217015d00a600989010b4a01340f3914921d604c4874812324b20e0c0c3809121a201541a68545056a071c014804e83cf15242b340678d4e04bc38e401380262b0400981e7025a005424983a100ce2f2c1028231017e2f22118c9ab0a162eca033c067002644b45c341e7825a2bfa009c067025a0054009854904c6079c5e982fd17a1079e009912d1719019e0f3812d002a124c009839b15c2019c1188ac315222afc55c8aa51d121b8428482c3069e032442d825d214508c60f3812d002a124c009824316ba2bf45d7834f046214bc5e2424383ce04b400a849315fe08c41668b6316aa090c5b042cd85360e6c1a780c9179a14bc5da40678026019c2a48ac480cf079c096801500261524131823100ce2da417e8b6680cf0a6c1a78be90932019c5ea4263825a004c5814231825a00540f390cb1dfa03c403b817f0433083c14d839b069e08c424c86510f8a1af43c491ad0cf5079e09686a7095e0f6c1b5857123a60e141668532825b016c29d80a90ae215ec0968127017a0cb4269802081f70a6c064c34f09690236026894e80d30b0c315405185860d4491d404d84c6013462080690002197c08e8e2b00a206bc046405184c6013462080690002197c08e8e2b00a101a671582d300e223d42e580c90cbe01a400d408d8a922802034c1ad035e01462a48904809b31041a1811d01f626b462082d300e21ac41698c4100e214ec1a1800122d619e402d8571023a157c20485cb076238ac0f3818700ae0164026806900a20354217405180b2015c028808d1de610b2034c68f085213b403487691d450136169807100b615c420483b1030e38ac05483df063248540168f29052a0b6c10c80d5223a0132195ca63035e245a131c2d3084601c4119826285f71c4c72542638846098c1d382030ace38ac2a8819485972154144ce4b02fd098e169842300e20e9c131836f2141098e211826301f7062c0d38289188203ec715800117050b060e580be851306940c582d3074e0dbc211807121421dba13fc5f714f1093e5558549155908d653e85491501050e01b8a1280a3014490940cd86960a3a065c6cf0285024e27080cd0196024a119c36f0a1d07ee08e80011455050e36c81431079013602684731429066e77880c6811b02a41ef82db05161914127404f809e07ec8f2404f9c921ae4689404d89b2013a020c0a907be0abc10883af009a0234165804081930f7c2808235024248640cd4071819200540388e2b032908b62e68190836b069c503407180e2094c05581a104fd01c60d681a111ea0d0c0388a62819303240da803f002a2a040d081a5131e08b489c8a2a845b2a040d083cb02f60e9c515836d0ab608b45628bd10e2a367c082909f176e01dc119422da1560f5c11640c9836a00fc00a8289090a03241b682f7058206941e5817b090a03241b683a700d6195c55b8105213e1d2c03b8999132e24b438b8233841e08ca160c48501920db417b806b090a032455b82fb058108ce40883a50cee08ca17dc36d156e39143b842c1923628f485e8a88851306d414482c1034a367c1b6898105ef041484f807d010a1dcc0b742c1851206d4160907500010a7614e8884858306840d2890685130054160828885d71fdc2aa8a7c8583367c53c4289836a0054000827fa0ea098e2e58fa3123508ce423884f03aa1e3416091990465090608e8a1a847b20dc2a041f7a102056a0dac015036a2e340d38a80836b00540da81f7034e000421b8237835e246a0fbc01501f506d653580fb000210dc084c1a512d903ee1a18d9f11e900fe56a8c41007d021e0828087213d039e76b8577020a0db41d383d1058e122411b8fba80db1b24036823c807f2b5400a89d5023a0d0c1bd4015807e00540738ad508462baa073c03f002a042456a834301ce094c0fb40e7939a01c4572401584820052071c9e700e22cb200ac0e3167a098c0da80e701c603ec13f80151d122164424912d050b2a7c5968811167503ee89680fa84ff039c83a8262836b098c07180e720ea06d2073c0e70212038c01f8b2106e63c4a13cc71f076a042c35391df24021ddc33e8181072e4584372827a84271b6c10981631bf108561d485c9210a3d7c19185c907c61c6c8b282150d51098e071803f16410426084824181c600fc2458b2084033eb437d91d68213038c0738ebd036903ee59e874f1675039e071803f16420ae47aa405380a60dda03dc07b1c020902071c0e701c603ec07191a901cd)) (q (ReplayFast.packedGroup 6 0x6040788f1f227240f409481a702622a2453e89570d7e15244268a810f46194409ac52b02fd04c60d38a4e80cf0b0c03341298446004a093c6e105f504761e3813c8087164417940178446010a007c00f002d04261cd82b481eb000412040c78756080a057c55f000502ae1d590a080e30b4c038408d829e02aa01bc14f023900461568010802f005c1964013806e449c009403f9d920082009c03f002602340d2892c811b004c01f803708960eac1b9907521422af45678767152900fe0948013807e0694046801314f900fe046803f13110236057803f018e069404686bf12ae21343d18549131e072c295895e818f02bc063803f034a265a057c037007e004c05780f512ae213c3c6884d0f461afc48d844b1516042481f8a4682130e841b983ab07a60fec14b81c10f8229e42d28f07030a01dc07882e5045503d60098a89018f00fc250803680f7083c3c5403f806e0eac83a801308960dcc850803f179629f45d8876715fd00fe01b837302f203c483a807b13560eac850844b002601342a480c70e2e03d401f81090a5605fc17f83a1161a083c0934109806e41d45db8767160500fe026803f0ece2cb207ac04d002600dc22583ab06e6428403d8549018e16bc38b8179020603e407890750d1e26ac5278235151229e4523827f0742146c2958677041e0f34423807d02fe215478282c305e61cf42b9857103aa0c4411e8c4e818f2a2c5e98b3d17ba2c3c0bd852b07421c544ab820f07963e940bf407b806e0eac1b990a1009a0b7480e81dd00f500de01b80c7156100de01b80f5026a031c098801303fe04241188217020e21bc2a3841300ee120424a4231802604c40638135006e03d40ff86771022213c3f388470e2a162c118817b0b6212042484231a336244a10bc969034a29920ffca6d034a25ba093c299025900de0848037018e04d407a804d16422e1c5cb86bf102221343d1852b03962d2a084c0f502621a3c09a80c7009a07fc08385471f7e032459081c11c0503d607a80c7002603de0848a6a81eb3bf486580f121ee41ac026840d026a031c098801300fa0c94093817b042e14ac3b982ed02ee0d3407a87f709ba155458e8b89168a0e841618717079e070402482df01aa135c3cf885503aa149489f820f0d2a1b7c57380f7051d085e83581ff818e0a0a093c0c7024d072e1d081c1042d04d60988b7d018f069c09481a7018e004c11b40c7834e031c1278013009a293c09a817102ee03c41a6836b0396204433b884d109e1e8c3c6837c83970e7452e825d077a0b0c152830505bd04d600981cb025604d405e90d914fa0134009824f149e07fc170881083ff08c4063c1a721963bf419281cb00fa41ac009804d21ee1dcc77e8077219603c41dc85a705da05dc07a836b04d20d341ce80c70fee155452c82a520d21a0c14040f58e0603d2063c39d14a6293415283f50f862154063855503fd093e1278131009a004c0e581a70656098c01bc10710de151c01b807d0ee605c2131ca7b149629d413182e1909a1e8c35f839d054a07041ad82e106f209ca127c1a70262004c19581310026013452581cb21963bf40788325026a093a140c62f0569093e1ce8177069a0dac52b82a503820b0c27982b48397069c12781070a8e01dc0d782811ed2004c17e891d0396443217ec24f020e151c03b804d00260a0417e8f6901d22a242fb817f0cee0d3c3d6821a85fb3da45288811109e1f9c33b81070836151a175c32521950b361ad837c856b0ef493242818262004c53c40e986d603a2131c811082e0dfc525425d83822942127c1a7002608d2121c1a3147908c60098a88842f0d4492941ff8dbe03d43fb41e7894e147a098c1e7026204240098a6b03cf04c40098153834e08da098c1e70e7604c45c3801302a5079e098801301161cec27f857f0fed04c639d81a7011604c4009873b14fa054e2aa87f712020c2c07c856301160adc2b241318026069c27f82ea825b0b0c1a8904e8253004c51e40fd825203f2093c01314d502fe1ad83b2815f004c0268a4e812b0b0c1a7923a80e7041c2d08fc70a3e1b5c338401380e6004c2e5809520d6449c05784f1017e06bc55840bf8d1e02fc26f8ea3035e032633b8b96817f06bc5be40af8026436403b906b012a01cc23489810cb6190204ac4bb002501ce277801280cf0d4476a402987360322009c013063a01cc786802900ce122c5e48095015e085c4b440af835e262204ac97d035e2dda039c09500263c347858067025a00547ec81271e02131c08183e30b92477c05e845700e62f245c3817f069e14bc5604095802600a40338bb080e7004c1f185c923be3f640938f01098e133c1cc8103017a115c09680151e1a00a44d580671e162a4457a8b0115b62b9c33b834f077a0a944bd406780260c740f380131e1a0c74785802900ce0054245854900e60f8c2e491df1fb2049c78084c7099e0e640818bd112ae1afc42688530f461f1c0bc834d012a2ab472f8b46812b0a7c7b740738b122b7457b8ae9160a2a4c1a782f3072211ec26a86770a1a4182033c013063a10240f34029892600240394013817e02bc033802900261bfc04a40bf80522f2a057c0290026262204ac1af15ce40fc5554067817e136c01480090026048c2b3804d012a26ac057815302620e8c03380bf0b9606bc0ff82311c96) (ReplayFast.packedGroup 6 0x3c7c75e806b0ace2e5c0a881890426025c2a480010ba607720c4c1a51511031606281a1017606c411d8758818b06840c481ab140e02ec00085d30b96004c78f8ebd00d61f3c2b381c7037a02dc27881c5018a07fc15e8e46838b00042e98202837b174c3948012834306840de81b5132d06f65cb81a180f6068411d81b100f6181a0d0c07b12d906260008bdd0312016c0d281ab017600040d8823b1361062600081a1031201ec0d0c001133625c40d8890b034208ec48f41b18ba6251c0094189836a2e6a0aec03d13c5054e1d586aa82a3174c3808012829326b401e8a2a827704bc6f7412194063a24011885902ba2802063d149018d03de1ea85a507563c1c768880d0401032e0008bca80ff174c094803680b700045cc404f800228d201bc9990003000438d85d3006e013402785c907c600547ec8f010f92102476d85e3024201ac0a4837101960712027c0370ba6013c1a18030809f013c0a980f6806f000401b805b0812005202dc5d3006e04a4000805b034e06b44cf405b8ba600dc0948001009e29240d089da806f00042e9805b006e004c0f585d30002013c02d8037002625140d589da806f000400a83e30b92013c75e806b076a1ca401b865f03de15244f0405b8002013c02d8945034a292202dc1a7035e2442005c09b02a100062e98001001604a4018808b035a0c2c03d8ebd0276172402d8fd900823c0415380e5007628ac379860d028201fc8d28602827700040d381ad0ba60974005c001001606c40fa401b855228f2005c15300030b4c2e98001025200c404585a500361714379800b03f63c3402d8fd91e02183475e830b02760504400807f0379002e37985c50e3613ec79e853f08fa11fc3e9800b0162193c3a681888037174c00080310252013c2e581fb0952006a0fdc5d3000204a4027838e8003013c2e981fb0b8a01ac000801311ea0f8c7868fd91e02477c87782150276024410b84fb0b01085e2e980130bc223fc4b483bb12a907ee02781fb0362091210ac96f035628220fdc04f0cbe174c47a80131e3e071e2a4821683630f8c2e482d30e36174c009872904f101ee2e9807a8003174c000806b0025066e2e980410062274c18590ef01e219444e5404f8ba6066c0d887f10916013c2e9804d038e06ac3b241c78ba6004c02689e6809f06c43f885d3002607ec7ec85c905a606c432b91c70646202c20186790e0a071c02741fb8362174c3f880130c0d06c60d881fb209a06c40fd801505a608520fdc1b50c0e41140d841b58ba6066a0d8c3d70ba60eac20082b9033741d4018419582f608b20c9c07908bd060e130895882a3027c49f413f86920d4435941139f7e3a5c0c140f587ca0bba05cd2670ef20642057c43f00ab015406b40958a922b9a039c6791f5901a603990d8808304a4034801513ce00c4020804c80d301a4204806907c6172438d8529006204a42a48a250b3a471c334847d22c901a6018854920ea14a40948069012a14ea034c0310a9237ac1c18ebd20ea16ac294812900d2064c04ac117144a044404a407ba19a00c2034c09708d626fc50089d108aa28a202cca09034e26ba018c05904de04a401b807113ce016403483d7015e00c401b8129075601ec4e78a1f0e2a0e8c80e91091e2a27bc4de8297041e04b203dc059025202bc03483d7006e442478a8297146601ec4ea40698252000401b8a2b00b20eac03482b1015625941b7834d006200dc09480b9146901a6094803700e2279c0948037143a00dc09480f5146a02bc018817b006e04a438b83cf14660e8c089813f13ee270c03485e4827f26cc0ec89ca822704a401b80af146601641d58965052e044c03dc07b138503d60949169043102e601b80e30c2227da057c059025200dc0579273032902be09481fa80b300c401b8129036900c601b8129017603d40cd83e703621e0c78789ad025200dc50e8129006e000411e8129006e0acc0268241015e05442828e51017201dc06a80cf027e01246fc84130062016416c42418cce37e49398292833700dc094824f033610244d6419b81ea093c157804d0252000401b826303360902131c03704bb04a44d6419b855e044429d83750cf2045c0e389e703363ef40e08dde849f093c07a9169056d03d607a824f825209060008037047b28ac10cc037032903d607a826f01ea04a401b89ad006e04a4204853b022e38ac08889e7000200dc04aca2b140e28d404a817e81eb04a401b89ad025200dc11a8f5501e904fe51984951385044e01b89d481eb04a400080f50e363c042e483e3014202942d08111094a19a46cd883c81eb04a48b48111043203d41208037146a00dc09f80370226273a10cc12922d209040888001006e3bf4865807701e208f44e989c1043227ca11ec12922d209040888037047a28d2120c037140d08f64ea813f827e00a44fb4237854a13da0cdc9c7138226e404a89b68227000401b89cd13ae26cc2ea819b102103d6000803713a6280c4e08a2d01ea12cc4f9820f0cee0a6c089423580e200544cf42318c0a291a0d9c1b306ce1b72115c69700cd080e5758b990a122df20ffc69715d507765e68bb30a122c0209ec1d3026104d61cd829f12f104c61618351023904a600983ad002640f40449139076a060478f80f102522c845c38b970a922e3409a8351008504a60098089076a)))) (q (q (q (ReplayFast.packedGroup 6 0x2aba009c04d0b36451c005c013002a002c04080371e3e28e452390ad011a3c7c48d8a8b147a00a485e8a5b00ce29e2040c013002a002c01b90ad011a0204523408d8ea22a2a040c0150016004c09a87c51092255c53e403780022a0a009c015034624f40058015006e068c85680950102002c00a80371e3e0f9c15d8921020e21040d190ad0e4214a40468067133209dc0094067820e019c420408d8d1e11a49029195244e35d40c68da5029a0dac0bc406786d6019a040c015034600540058081012a023449e40958ea22662046c08113121d6c0054081800242b44c8407f82f60e8c38a82c30702459a03dc27314fd019e07e813302e5005600a8a47002a01ec038800b02f616dc03383ab224e42b45878aff09f218fc1db817f1d7e047c37091670ef21dec173875d098214da033caeb002b01c400a807f215a0eac545863f0c0a019c52d407f94d6005603d8071001600541b983ab0c7e1f9407890ad224e0f2c04c85b702ee045c0c7877902fe01fc1308bca80ff0b0c3d083a30d7e0d44171401580f60264038800b0e4242b403f89210576020486c8b9915620124347801516f902064908b9915622e1c024820f0d7e3ee45be407f9e3e3af45cc8b8716fa164402e407b923624f40bd807100160e8c4b683ab215a0dcc31f807b1332042c009820f0cba257a03dc3ab0c7e42b489385b71d7a262427c8177022e01ec0ca818280f706544c24071809a016e0008d8a809b00044c8400b8016013402d806b83462a2202dc997009b01345238051215a2c3c38b83b9105a01dc835906d0ce62bfc27c87450bbe2be402cc4d10b1e092a028c001161101361dc800b07ce0134416805100b21cdc02d82a320da09248008313016a18141db8d7680b7014448d40598016013402890ad151501461dc882d00ee41ac0bd85b70346014438b906d0ce61d142ef84d11312260427c85fa80a3432c1dc882d0e320f9c028897520da42b407a4051877207f44cc404d8002002c54180378002068c4c8401384c22492005c051009a1d145868013006e01440268745075618fc544869700163afc5b64051806e1d1c58680370e8e2a240288013006e1d1c89383ab013218fc5e486971d7e18045ad4051806e1d1c4cb404d806e004c00083ab1b160132027c001178d0136000893b123218fc130895c806f004c01b80499d7a248415d80418e6e02d405b81ff1aee1f544898737016e24d40859096806f004c0118b9714d63bf483590cb01f241b411f82490ce625d403b90f707721c6439b82d3006e40043658313006202d43ea836b007e020449081ff1aed00de38b896912ce13e42c785df09a2092a018c27b1cb9004e00980310e8e004a018c44b17b900960008bd8802700040098023229a2e62011c0011721005606491951ae9004e5c990ad1735000601b85d3004a00c40098015035a069c1a18001046a05744cf4001804a00dc0098015035a069c0a480490ba600940188037002600540d6804d009e00040118a2a8003174c01280310b4a3af404580010b5e00dc0098015035a274451189bf0b8e0102027c001004a004c00a81ad0ba6255c35f8847109a21543d18e890335013600980e1002901262e980250062169475e808b00f600042d78037002600540d683e700b228b44e2803d0b8e275c020c513012e1152000c0370ba600940188013002a06b40d38001136228bc03d83430616008c8778a3713d603c451489fb0f7e010a01bc5d3004a004c00a81ad034e01044d64025802a07d4009c015035e174c0948013034e0094394891a804b009400a81af00fd00962e98129002600540d780010b963af416780b709e2042c752401580d6031400a805b036a00042e98189004a02340d58ebd009a253c000808d036a1c8406386e90356174c2a680370cea26240a9817e804b174c0128ebd009a279c01283ab101a06240da8721018e1ba42e98549009e28940a98f910972045c028817e804b06d400085d3004a012402689b511f627ac03889de809318dc0714025836a06242e584f10ac21c8406386e907560f4c1698549004a0ba402480950b423944246855722e645c4913857d1bf20e5c8b582c50672175a04ac0011432241451489bf00e301e41604025875600041568965002202b40128a2480b7005404a8151007a2e342e980010196023475e804d1642032c0a8809500b6174c2a68675170e04445a5401580d6031409081b50e42062406386e90aa2062400a83a3018e0f540da80710166169407b85350af2013c4ea87210dd216342e98e8910b2212439386bd0a9e147420f8a148167013c4ea81b50ba602cc4834189836a181a090c12100b6054404a80c515d6174400a85d3079a1a5c29288591092255c00080b71d4a2e1c2c1868a8243016c2e981510062025400a806b018a010409089cc82a31bdc065c06b140d02561c7806b812a174c09480c50e42004c03586e900023c7c75e8151037a084c00a80970a92070c0658af5176a08ac5aa40cb8ba6032c2848afe82a303140c481a50ba6004c78f815114f906262e980131e3e04a44c480c502a3174c00981290e4201ac2a486e8812b03142e981290e42004c03586e91e3e025439481c6812b174c0098ebd02a23c7c094872100d61ba40e2809d012905462e9812912d903160d080c5035628cc05d85d30026) (ReplayFast.packedGroup 6 0x2a7c58a809d07722cec3a881d9165a17cc39d8028813b1b8408f87170132279c00485b702f63ae46f58b2f165a163c27c847b0f7613343bc87f92362128a024c001166a02644f38009215a0eac1378b3d0c7e012456a40998002025454f8b350b36067c0ce8b21129e42b41d58225167a0f3c2ee8f2b0b7e2b54599809f04c21a5c08d8b1503220f443be8f150f2e0a5c442409580022cd45a0800b129e06744f3404b90aa012c7258b2d162a0dac077409184224974773408d8dfa3d2a041c29f12d901ee1f080c080f30e0c7ee40758b363b4a035c2670f6d010608f8ec10f520102029c29b2129012e1b18b2e807f13a42ef4029965e152c593401b820e467c86c886f028624040b88df101061dca009c0f9025605c2005c0090ace435403840099882002c85980130036002c004804b1641006e0098029007e014c038859b215a01ac59d81a3167a1d448a3801a80db211c142406b8026253a029c0710016089c009804b812a253a014c071005202d404e4029a0d6012c0149024807f004c590401b94a228ec8cd8a4a8027002c8598071215a166c01f91472002177c2bc80531d7a43242f9806d00d6004c04c8751003501b62cd810703ce4362035cb870a962dca029c0710b36451c01f800b00a6155c0628071007e014c04e80790b36451c8568013016601aa009c06d00ea004a029c07900e2166c8129147007e42b41da804b1e3e0614078802900a602cc02980bf069e05fa029c08d04d202445ee817f0556014a03cc0710b36451c01f800b00f6155c03c80c59d7243641c19227057e4a0203cc071007e01ec04e90ad0b36451c2ef84d117321c5c4b68b97170e2df45358ab109f216440648079049502760058efd20da3fd41839227005a0afc066407b80e2166c80085a9228e00fc8568f1f17321c5c0bf8b8716fa29ac16186e107920d4427c817b023e0c7c3d991328053166c12c83190871006e00d800b00123af404e80288027004c134806d133205fc3a18053869e068c03d401380162d345cd8b8912e2014c009895680d701ac00d809c817f02fc035809d02fe068c0218a7c813b03841444029813a006e0bf81a3003600a205fc0bf172d01ae035809c817f1e9c1658846813b2584128891c8123258c238899b0086263201fc36b013a01c4800857b0bbe0dac2cd800b007e3af486485f3057e02440bc817704be1be420c90dd096d02ce3a8809980d6265a046c06d00eb02340d1899880db266c0d18a8c807f01c4800857b06d6002c1ec9023215a166c0368557016a044c15f80b3108220b408180f9070a00fc03a8097018e026405f824281330afc347846901320b5406240c7857e25b45be8193156102ce1b583d9244e3e24914828b1dea3bcc36e80b30e1902d600583d91fea0afc1a2409d820e05e2048c36b215a027405a8091070e20b2062c0c5018e032c070c8591092255c4c440cb93121bb473540c7817e2432062c0bf125d02d61b583d905160a4477a8ef310961b7438780b3868205da048c09101f205e204ec3d903ae0cbc7e1409992e202fc498408f8aae489c8b88067872e09ec1688ef505e101662b5862480a725c4537872900122acc8cd8b808083459c91e831a806300045634013908e3b0424b400b8026433c0058ad50026433c005803103c20eac82183d10082293c024c261162900c6009859b228e01040188013219e002c02980491d7a01640338a490d8e292a033c1a304c22c42024c053008200c400990cf001601243a881a3207e28ea024d0cf152e45ec0248b1a80b30dac036801280a7004c867800b129d010600990ad219e002c59e4031802642b4867800b006207841d5904307a21d1c59f8a5104c22c5a018c0130b36451c0298013215a166c867800b00820ed4790808f030a019c1da859b0e32443c836823f0061010602c80530026002c86789210576010404ac1a3149d023e1b5806d9d92012a033ca5103462c8a02cc053002642b4867800b14a6068c5924053802642b4867800b12a2254c83584051dfa1c5c4a5891120da1d142ef807709f219cc02c894880270144000800b0026108c59a401580022f5a009c01300da02541b88d9f213e023c76b80770ae2161c8d48099013a005402986bd236a40d2029c39f0546019c3a8805323b61c9a00ac0011b3e00545ca409d800225ac4ca897f12561d4408740998002367c55b899317762b248fb8bda812b002c056406d8016004c056804d0762367c75c806d012a068c01b409580020cd45348b7b170a047c2db84f9032901b655b80948027002c00980ad00bb039c0b040138002002c02e86a71e16004c2b886df1dae2c7c1df809c80bb000400580ad07620414885830306021af404a806d0132367c02e81a314ee1b1c543405d8002002c056910b0762041418186bd0602025403680991dae161c6cf8a69172a01745bd4099800225ac4ca8987073e1d442c882050e4d01b61d8810506d60b1c7dd8dd7213e367c036409580022a1404a8098815b000459a409d8002253459c85b5013a1a5c3a0885d0f2e1d7c14e882925062a7204cc00117262adc58f40958346264a040c59b0b862104392818480cf00045de878f1595004e353857106d643b409783db0025014e0008b57217a2a9a009c13b068e014c1c28fab030d002e005812500b6004a00acb7b23ee)) (q (ReplayFast.packedGroup 6 0x38e407380eb0b4500ae015802f805e0174004810f0cbd00be0668086805700a40388043000e1c54074804f0b22255c423802b04463af42958037005e02540bd83628057010c074804f12ae211c3c988551d82122401183a30e2a0334018811307ba3c2c01b817b078203bc028829b041e027c0c8802b03a903be7858037078200c402180e9009e16441d180b5019a03bc04e82368227122401180b5019a0094744805101de027434780e681d703bc04e40cd86d2008c1b5806d019a0dac03680eb02230444877804f0a9a0252075c11306d203aa08ac19f00d9044e1b5806c821f041409b853c821b3cb4797401d838249ea00cc01d19f2079400c403b881e402401d926a821710d42ed401d803a384a080c09d0d1e000412b40ff800e059c68740a981521ac4003843081fb026477740ed81da118c230844f1a6903b6311846508a63a3a04ccb41000e0ebc07682b3013237ac00180eb804602960cf8036813302647808b41000e0ebc05283e31fb203b415791650fc20b248bc409996820acc05a911b055e000405b8cc5000e0ebc07691dd1d6602242fe80ff072614442b88777013203ac7378e2f1aa20bd40f48e0481ef05a468f40f583fe2e62079c16702ae338a076cb412272001a03ac07516e503ae19e908881cf0b541354083833e06740088083004602d4137868900a205fc0e9811906b203ca041c0e701060674008819f044a43545c640e7833e020c073868902fe04640ce8011074e3cac0758095160642b45a080ed158a07dc0c840eb833e020c073868902fe04640ce8011074e3cac07585a70b3601441ac81d301e70dbc20182b30d1e027484540eb80963c1475980771f9602d40218051013a00c41d2835921ae1e1c3c687930f52213c0ad83211022195c39c802481cf008c1fe8b8c81c7074c0008e1c815b38ac2a6804e81070674008819f1c5602b4041804301c60cfc5cb40e380860e9c3448f2b02fe42b42cd91b717ba098458640ad809e2e1c85683a70d123cac0568bca81070674008819f0106008c2a5804716e5020e08d8529033a00440a7818b0d12051c390804b06de100c15980690d1e19dc6d5816519c1012e0408b7d01c62f0402583a701062edc0738a7906de40741ff8b5907a6098457c404b81ce29e4014802f000603ac025819d0021012e0408b7d01c62f041d5817b009608942ee85bf176e2d041378abd15f20b5c80e8b5881d7166c02540e7810200345be40e3a15a012a066c1a9002102060258081005e067c001402f809600bc8678028811f0e242b98f08805f012c0178081824a29e2017c081009605ec1e081a300222d0455e8083176e16dc8568bc10e2e023c5df875104a209dc5ac8af901d20f641b58bb10b22255c4238ec110aa06e4530873f098a1b7c735802f1f3a0e1405e882c811f012c5db8f690bbe2ec4275854b173d020e86a804a8103012c86a8b7d176e012c819800880eb2e342a58b86809b433c1a18002808702d400a4011809a010c4cb85990022451c48d4043809a03344b680430ea2023a021c043131e0134008891b0b860024483854d1cce2622021c04300520134008891b080e266403a810d0eea24f474480111236010c014804d00ea04343ba893d019a25b4071840713320f0c1cf88610f8e020c1fa40438022246c877895f009a03344b6834f01ce26241dd8043120e03c4091808081cf013400891371235038e008891b009a0c3c867895f06ae241a066c011001a246a008c04d0022241c00490d5131d0046075804d0022023e856899880231cdc071898f019a039c4cb83a305a601342cd87e51b260eac078901d12be0b0c1a9854d03e23e5c4c487ab0f62040473387a10efe15f42ef82e322ce042c35e809707a6004404784a70fd5039e07380eb833e25b2073c0e3131e49cc10f40e3a1aa0132066c029009a433c066896d033e241a066c04d01c6241c2cd8e2b1e1203344c440e386de05dc02690cf009a062c34490d5028d03862e1861481bb0cfc7b4811480d300c40348125147901a606e89c300622b14004859b0bbe176c27484eb0af201a455a854b15810376018819d033e24b48198ab081b703c402140cf80b60144158804c819b15344c740cb952a19dc57c40c7959e1cbc5e040c58bd229e2060c56d000a12fa050cd77031a369a006c00d03c2028424380071ea9003600680a183c201c2006c3ab001a030406281870ae2454c0698964801b00340508df8801b003403e80850d3e41d40f081630142454c78085711da203948fc80c701aa3d52063c0b501b60ac405b8001013a1a3c0f640a1801a033c7aa400d87aa0eac0c081870ae2454c0cb80a1001a040c33c40c583c20eac25780c10302061c2b89153014206ec00380dc81830eac042807d095a1482048c3e1042203ac04483b5012245d2056caff04c205fa014c0ad0052049452740018002491a05fc00108cd001e0008006816b000407940038002000a059c00109e902760009260813300044fa409580022f3a036c0011461012e0008bb8809300045b5402980022cd42cd80291e122cca014c001166a00a48568b3c805302644f3800900520c3404c89e7001200a407480491642025454f817b1676012c3a8827715a9012e59d87510e2e0024597859106d6012c077806c805300040248b21166a02644f38009012a) (ReplayFast.packedGroup 6 0x67c01b80410002014c02d8011016a141c7ec830b095201ca029c02300560124017801500da00c414d819f006e00041f185c9077a0d4c24c87c30f261ea402e80950b9e1b7c8b0869500a501763e18793004600ac024801500da00c414d819f006e00041f185c9077a18b4029d15b11090006011802b009200bc00a806d0536083c12d839b06a6009402784990f86000418a404f80e202d488d4041804600c414d802f05a60054036805b002202d404e868f01fd00be014801500da00bc011805b0022067c01b8487015a0252017c01500da00ac024802900b60044017803706b20dbc1298233016e014433f80e2802b002c00a804106e200a2020c04100ba010c38a80b50056012416982c30746001c035804f224e13bc8b48eb90e764364011803700620e0c1c3809d00ee0ef40bd828d00a60142035c07d075a01aa03ec08700a2010405a8015069a02241118081006e446c04f822f00fa0252044c0230056012402183a300821c5405a8031041e0a6c5f4911b107a04b401b408780861afc0ba806b0056012402e804105a6001c16d8037078e05ec0ba804307460b0c38a80b5002a0d3405980870f72446c10683e10a5a45d2035c0430d7e16441d1802b00920b0c16980b5002a0d3483a80b3013a1f6a020c06b00861c5405a8015069a00ac024837306e2008c0148007077a0e7c044911b21b610241f08095006e05d401880b3054a010435f808d009d01060bd82c30f72072c10680410f3d023600380b50e76148c04e81b6811301ac043c01506e200a41b98023005601240ba8031054a033476c810880d702dc035864d0dbe014434a8015005601241b88029000e04fc01883b501120952035c69500a244d401b806b0b8a025404f807d802a00ac0248371027a00a2035d135006e05ec02880430e2a005401580490e920e341eb8023073e0dc40148007017e407c107845900610176043805d0a4e025202ec04300fa008c1cf8087017e00ac4fe90a9002a445c02e8819006e01440e88715069a01241b88029000e0b0c098806b0141021e02e80150056021c2e2808d0de60562043c0950152017405a801500560dcc1b8852d0046001c0488cef006248fc05982a51b2d01760e880b5002a0d340158049004a017404a80870152049c1b9911a815300ac0248117023e14ec01b4087804a017404a802b0092010c05a805100fa008c88d839f0415017602e852680fb0dcc00a405d802a0dcc01280b52236010c011839f005601241e48015069a10dc0ba80290062033442987c7054a0fd200ac05d010e0144054827500b6004400a840907c2001c38d81050762427c17b816f00fa015c06040a980ba016c0088099000e02d41a1909f013a1a3c6de855d03e5021e043805b0022017404c825b056d021e02e805b0022001c129801480bb017403fc0bb00150176008805d188200a202ed029004600ac024834f002a017471e808100620a6c028807f081200da03fd029004600ac024834f00ba02040188c811c7a01fc00a4081808600ac024808922d20ed40c080db009d01fe0158049069e0b0c021839f0e2a0ef414d80cd00a2211c1f090db03aa0254106804080bb40a401183f30056012400a90290046017401b80b500fe436c04a811f02ea00c41a782d30086368c002808101ce1c8c04e8e390116073c6b04081a052008c0158049069e0b4c02180b50d1e1c4439d804f1ade1afc71c407f802a40a4011805d006e01440bd802b00920d3c16182d300860ef404f8081045e025403f811d07e6099471b408180a2010c05a802b00920ef434a8081006202248b483b504aa168c378870a81030e7c38a829b1f61017605a82230812124c41e8141013a0b5200ac071004a005404a802b0092017404080a9019e001c10380868103017404080ab00a1020602e8015012a00940158049010200c407e83d5010f098401b4081805601240128015012a017402181d920ea012a02ec043016a009400a809500560124011911b073e01740288087006203ec0ec80291b3e0202043c05d016a446c0118099016e00041f68e4e80bb009400a8095016a446c01185b5005601243708a6110b221240218175006203340ec80290686020200ac02b009200941e48717002a014402e80b50086048c01b817b0b7a021c011911b073e0bdc0ba8029000e00c4161834f1c7a0334423884d10aa07543d18a61246a0882066c0431022255c040873b009d021e00a80510156017600a80510022048c01b81a30046033c1e983fa802b005404b90eb013e00da00ac25b002a0a5c02e80a90002021a054c0b52052446a043c015010e0a640184087802a017412d80b7052e021c1f68022810f03f41c6845880bb0a840084015810e02a48a4805d006e005403880250b7a05ec015804907921c5c201809903a600c4136820f074a1e643cb80df0efe217425183170e8102a6043825b004a008c054805b2236004405b85b908aa393c04c8030815302d4005408784b6000202ec0b500e100ae015806d0106004402e8023033e044401b405d8056020c008805d000e0334201408380da06a47d1800d00450176015806d016a1a24011819f006e04e41a180a90726446c080402fa0ea020a015c0cd0056016c00880b5008600bc01480070806008c88d83f107e61bd428b80e90296013c75986bf03c6))) (q (q (ReplayFast.packedGroup 6 0x2041c841000101fe2ca800080eb170400040678b860002031c5db000101860168dd480bf023404e8d08805b00b481e849a808f19247928309051d00f601e8001008e41ec03080478002011c03a800100be023c01b405f8002011c02f406180022e340708061013600da030c00101c22e642da800715d60f342e186a70bb21a4c5a5804b09a21b8407a805308f6132202fc073170d008e0008b41156213a402584eb000a008c05380d10146210477e882d016203243478383070e1a8408680ce804700045a08ab109d2012c275800501ae021402f86a10d4a0a1c21580230c163bcc064828f1e4a009202fc001000a035c03b800714d616ec0bd859b09d2012c23d84eb09a2010c78484bc808700042cd905717321c5c5a08ab10096010c5c38f690192020a021c0010b36163c021824709f23c24007405b80c20042024c4750091016632780559e5e001402a4033806602b471f4033815a00c4685400d801a000403f80cd00b2016c05d809b0dd10036000859b1e12019c0008d9300660ab403f8059215a018c006805f07ee40042be823901120ca40a34089a15a003411880b701e5019e000807f033a0162019d07f0065017e05b823101ed00ce05d82b907a600043f28d930066166c85683ab20ee17cc8008643240a489c044857d00be019a031c0010176059c050805880c30674118405b800202ec050805b219643dc77e85df2192481406e405ba0da169c1d587310176016c34386811b261f9400580030fe23c9c031840310460be41e88f690e0e1bec0ed8060810f02340188e8681071a3c067408188f60a6404340278422009c1454065800a0192035c1250001018e313806a8043191400086631096018c010407d89d2000203dc08b0182024c73b404d99a200c46bf4041808202540188e7e808334f40488d30807f00fc69780911a7500fe04a80311cf5008600f807b0889003e00781251501003e00790330101003e856859b1d6601345158ac50052003c5e8802101d21cec86c912716ca012c03b8b8d01060d3c33b8811054a086a010ca2b001e2f445e1859b1d662b1485680052052020c2cd8eb3007e011c025868f0d42010c0ef400fa19a43dc023906d05ba19cc21e8dd500410016066800f000a02fc020819f150101060078041019a2e3202bd07b000100ae77e868e801f000400285df09d6026a002c001007e000c00780048043012442b8024801f0004020859b037e20b44208057070a040c1b5807d1f86158c010802b001d01a60268000803b39e404a8d2c800b00140008003009a005427580d501a600044208103105a40341c383990706026477e868f21b235b40b680f10b360d3405f8041052e01f485680df01863c2492680d902fe02d4062816b018e007404186e10a32047c03482291aa9007616183bd0c2200741fa40df8002166c0248f25052a3c246dc401d958a00743e2402581be024c0468d368047009401140df9a8a025474940db81b634ac04e8d4481b700c40468e8481b335b4067c0cf1a6e024469540cf8062025473b4005800a033686a8000800b000484c800480af03e442040058002000c05f8177000a010403e805d01ca158c06c84eb029a015c06686f9009a041c41690ad03660e0c1c38ef30529033600085df01aa3bf2060c08b1d0902fe003804100f902d6020809901672ac4064804a811702740488e92806f02d4001808b01660f1401b8fa1219a0042059c059000100de00080370005022e00080590116004400081251f41022e00090330002000c2ec80bf00063af44e18001009a00a418580f1140e4334550808b078613a448a867306b602cc1fa40bf940e000c75e82a5138502e67d08010816b28d40008443000502ce3e287890f420b32056c09501223422055cd47013a34c2004c0090acd01be037849d090502a60cc8000814b13ac000408381062e32050c59b00123c242b3402b8aea00aa018c45d0061027622d80308137154c018409588a600c2049c451006102462248030811b119401840878b76021a044c2110aad021e1e6841c81071b345e84081833e2e3203ec2b701320af2039c559006101b600690d500d901c62df810a80db41fc0a34059801a166c6c98003011601b433585df09a213940188071135a16f404d8f090ace1b84219811f099601648b340719b26000c045801080db41fc4fb406b849a1a32032c563051d01760bc8613000500be0b8802e80a710cc018405180ca00c2027c47701da00c2024c0930061010e20a8030808340cc000403da15a000201bc597228d00c600081250fed008e2139163004500be2f38002805715ec2ed40258da6167c0cc87eb03f2177a011c6d11e8d005e2df8000802b177c00040079e060006000804300e1000600380310056012400a806d002e00dc08c83c702f6000401782c30e2a016c008826f01720142003c001005e0b4c02d8011000e1bbc78a4017801a0006017801500da00ac024800100a2016c0088017004600940278675007a0252011c00100a2016c0088409002f008c00a80a500d9000601180150002017401b8017009e014c020405d802a0452029c02b00920054036802f06a6020200bc0010056012400a806d005e0d4c00b805b002202d42838080802f005400b80418106004200bc02b002d00060158023005e0b4c00a806d0062) (ReplayFast.packedGroup 5 0x6e00980a500a9003e052807d009e00dc0448013003e01ea003c0a5000e3c9400c807d0caa17b400784270091003e0528f2500fa013c04a80490c1e10ac017861700b9001e03e8019001e17b405280070cb20124213860f0856015c017805d066e19e2003c07d0026001406b80970032001c0078037005a17b4044804b014a13440578057084e00c4011807308da00f4877817d17960fcc3ab400f80fa004c0528005001d001e03e8019002602940028007001f053c02780af087601a4007400780fa00b42f680190026029401b801b003a001c05380a30046129421340238112004c05280db003f3bf401c401d80fa00b42f68013014a007406d80851dfa00d200ec07d014a183c41a8270803700dc00c8005051e006c5818209000a0a3c03e804b006e006c581808915d60d842f680a50ca601cc57f801f1ed200ec5878b0d0d7a0f0c3a8859304fa0a940428a948037029404d40198112006400e807d005a191c32485ed0096004c05280050036109c307807f00ba018c2bc8026803701c40678041003600cc1f98b99171a014c39c8d67091e39f200ec647003d00660528019028a007a00cc01d000a004c05286630c36008c310861f01ae05547a280188047022403e804b09a200f45358b9915d60204558401980660fcc00c401d803a001405280470026198c30f861b0c3a008c002801301ad008e052807d00c219ec00380890026001405380a3006600fc06784a5054a198456686bf007201a4014401d8112008a009c07d014a1344002807700be02642d48067002e004c926803300820fcc044804b14d605ec23d80428027026400b806700ea017c06880a5000a00c4024801d07e636e425e808914d62bac07a8012803b021c055401b8036024400e403980fa00e202fc0a500ca0234052832700fa3d04352805f009a00dc03285ef00de000201cc0850071000605280930136057c5f9800119b50196052807d0d4a017c7a083270bde01bc026803702ce2fdc04d815f19ba000619880170001017e7a080570821013603e80a5009d00c602f8e4100623432015c085005500e6062819f0165009e3838fc4803700740188d388027027c026400b800a002a007c04f1e4a001401386391e5e02140078013003600b405e809d0116020c06d80b3020601948b6803581962c32013c04f000a3c9479785ed005a07340e480350072035c03c821d004e13f2027c04f0092027486c8107064e18a4054400f85d63bf2000c00f000101b6036800080e301c4000403b8076000204ec6a1000102668008000803f007c000409589c60002047c3130001022e6c980008113089400040859682)) (q (ReplayFast.packedGroup 3 0x2c004400d80020044004808f07a6002e0068f148013000400b80090002019c05c4007800600da002c0010021000e00590288003005400d80070032029403e8013000a035c3368003009a00dc41a804500a209c467584791ada00046784003801e000c052800500820fcc019401b8036001a007c019000d000e00380190006022401e80a50042003a00cc013014a0162001c07d014a000c00c80571ad9006600980828007001c009807d014a001405780190006006c0264019814a022400c401b814a008200cc09b1719001e0358019000e006c026803700fa0294044801300563bf401c8024801f01f4009802b001d) (ReplayFast.packedGroup 1 0x1320004004800d000e000c03680f280030004004800700ce01d402d83d3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29120 : (runProg 6 (evenMask 217) (s29120,get4 s29120 0) p29120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5973 := (m.poolC false [3, 17] [12] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h56 h68 h78 h80 h84 h103 h108 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29120 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1004 20),Z5005,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6028 u68 68) u128 128),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),Z7559,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4070,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1182,(R (R Z5299 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u109 Z1917 109),(R Z6529 u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,Z7742,Z2769,Z2769⟩⟩,⟨⟨(R u78 Z492 78),Z4741,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1355,Z5570,Z1355,Z1355⟩,⟨(R u109 Z2122 109),(R Z6813 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4872 u56 56) u120 120),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1483 29),Z5724,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z7163,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,Z5028,Z1096,Z1096⟩,⟨Z1751,Z6160,Z1751,Z1751⟩,⟨(R u113 Z2552 113),(R Z7587 u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z328,(R (R Z4354 u56 56) u120 120),Z328,Z328⟩,⟨(R u20 Z1207 20),Z5441,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1957,Z6608,Z1957,Z1957⟩,⟨(R Z2835 u120 120),Z7810,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z534,Z4799,Z534,Z534⟩,⟨Z1384,(R (R Z5604 u56 56) u120 120),Z1384,Z1384⟩,⟨(R Z2185 u108 108),(R Z6836 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3158⟩,⟨⟨(R u16 Z784 16),Z4925,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1505 29),Z5768,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7320,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1132,Z5226,Z1132,Z1132⟩,⟨(R Z1814 u103 103),Z6401,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),Z7646,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z359,(R (R Z4500 u56 56) u120 120),Z359,Z359⟩,⟨Z1254,(R (R Z5490 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u39 Z1989 39),Z6696,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z2967 u60 60)⟩,⟨⟨Z557,Z4825,Z557,Z557⟩,⟨Z1406,Z5653,Z1406,Z1406⟩,⟨(R Z2237 u108 108),(R Z6858 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3237⟩,⟨⟨(R u20 Z894 20),Z4960,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1556 29),(R (R Z5813 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),(R Z7500 u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3886,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1158,Z5258,Z1158,Z1158⟩,⟨(R u44 Z1835 44),Z6460,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 Z2668 124),(R Z7704 u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4678 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,Z5531,Z1329,Z1329⟩,⟨Z2048,(R Z6774 u68 68),Z2048,Z2048⟩,Z3018⟩,⟨⟨(R u44 Z580 44),Z4847,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u20 Z1430 20),Z5691,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6971,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3339⟩,⟨⟨(R Z986 u84 84),Z4984,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1594 93),(R Z5960 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z7522,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1008 20),Z5010,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6068,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z7567,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 Z287 78),Z4098,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1193,(R (R Z5308 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1936,Z6548,Z1936,Z1936⟩,⟨(R Z2781 u120 120),Z7761,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z499,Z4749,Z499,Z499⟩,⟨Z1359,(R (R Z5577 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u44 Z2140 44),(R Z6819 u68 68),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4885 u56 56) u120 120),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1488 93),Z5737,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z7203,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5041,Z1114,Z1114⟩,⟨Z1760,Z6204,Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z7623,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z334,(R (R Z4406 u56 56) u120 120),Z334,Z334⟩,⟨Z1215,(R (R Z5450 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1966,Z6624,Z1966,Z1966⟩,⟨(R Z2839 u103 103),Z7835,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z541,Z4806,Z541,Z541⟩,⟨Z1389,Z5618,Z1389,Z1389⟩,⟨Z2189,(R Z6842 u68 68),Z2189,Z2189⟩,Z3182⟩,⟨⟨(R u16 Z794 16),Z4930,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1528 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z7341,Z2382,Z2382⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1137,Z5236,Z1137,Z1137⟩,⟨(R u44 Z1820 44),Z6416,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2604 113),(R Z7677 u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z365,Z4530,Z365,Z365⟩,⟨(R u93 Z1286 93),Z5501,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1998 39),(R Z6705 u128 128),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z2972 u60 60)⟩,⟨⟨Z562,Z4829,Z562,Z562⟩,⟨Z1410,Z5658,Z1410,Z1410⟩,⟨(R u44 Z2243 44),(R Z6874 u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z931 u84 84),Z4966,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1566 29),(R (R Z5848 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z7506,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3984,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,Z5263,Z1167,Z1167⟩,⟨Z1847,Z6480,Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z7722 u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4696 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,Z5536,Z1335,Z1335⟩,⟨Z2071,(R Z6793 u68 68),Z2071,Z2071⟩,(R Z3024 u60 60)⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4852,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u124 Z1446 124),Z5697,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2305 45),Z7029,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3355⟩,⟨⟨(R u20 Z992 20),Z4989,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u16 Z1616 16),(R Z5976 u68 68),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u49 Z2502 49),(R Z7530 u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z5015,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6092,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z7576,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z291 78),Z4210,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1198,Z5424,Z1198,Z1198⟩,⟨Z1945,(R Z6568 u128 128),Z1945,Z1945⟩,⟨Z2785,(R Z7775 u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z504 78),Z4771,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1369,Z5587,Z1369,Z1369⟩,⟨Z2156,(R Z6826 u68 68),Z2156,Z2156⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩,⟨⟨Z767,(R (R Z4894 u56 56) u120 120),Z767,Z767⟩,⟨(R u93 Z1493 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),(R Z7247 u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,(R (R Z5047 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1765,Z6252,Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z7634,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4450,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1235,(R (R Z5460 u56 56) u120 120),Z1235,Z1235⟩,⟨Z1972,Z6660,Z1972,Z1972⟩,⟨(R u113 Z2921 113),Z7846,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z545,Z4812,Z545,Z545⟩,⟨Z1393,Z5636,Z1393,Z1393⟩,⟨(R u44 Z2199 44),(R (R Z6847 u68 68) u128 128),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4936,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5798 u56 56) u120 120),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2386 45),(R Z7391 u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1143,Z5245,Z1143,Z1143⟩,⟨(R u44 Z1826 44),Z6432,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2614 113),(R Z7686 u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z383,Z4550,Z383,Z383⟩,⟨Z1304,Z5510,Z1304,Z1304⟩,⟨Z2030,(R Z6744 u68 68),Z2030,Z2030⟩,(R u124 Z2983 124)⟩,⟨⟨Z567,Z4836,Z567,Z567⟩,⟨(R u20 Z1415 20),Z5667,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2249 44),(R (R Z6880 u68 68) u128 128),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3268⟩,⟨⟨Z936,Z4972,Z936,Z936⟩,⟨(R u93 Z1580 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z7511 u128 128),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4012,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1172,Z5271,Z1172,Z1172⟩,⟨(R (R Z1866 u68 68) u108 108),Z6496,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2731,(R Z7731 u128 128),Z2731,Z2731⟩⟩,⟨⟨Z459,(R (R Z4718 u56 56) u120 120),Z459,Z459⟩,⟨Z1344,Z5546,Z1344,Z1344⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6800 u68 68),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4858,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1455 124),Z5712,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2313 109),Z7103,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3422⟩,⟨⟨(R u20 Z996 20),Z4995,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u16 Z1625 16),(R Z5992 u68 68),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2508 113),Z7541,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z5022,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1734,Z6132,Z1734,Z1734⟩,⟨(R u49 Z2532 49),Z7582,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,(R (R Z4238 u56 56) u120 120),Z308,Z308⟩,⟨(R u20 Z1202 20),Z5436,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1949,Z6588,Z1949,Z1949⟩,⟨(R Z2809 u56 56),(R Z7790 u128 128),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z518,Z4779,Z518,Z518⟩,⟨Z1380,Z5597,Z1380,Z1380⟩,⟨Z2180,(R Z6831 u68 68),Z2180,Z2180⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4900 u56 56) u120 120),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1500,(R (R Z5749 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z7311,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,Z5208,Z1124,Z1124⟩,⟨Z1801,Z6276,Z1801,Z1801⟩,⟨(R u49 Z2586 49),Z7640,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4470,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1250 u84 84) u120 120),Z5474,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1976,Z6676,Z1976,Z1976⟩,(R u113 Z2934 113)⟩,⟨⟨Z550,Z4819,Z550,Z550⟩,⟨Z1400,Z5646,Z1400,Z1400⟩,⟨Z2229,(R Z6852 u68 68),Z2229,Z2229⟩,Z3216⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4955,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5807 u56 56) u120 120),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7493,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1147,Z5251,Z1147,Z1147⟩,⟨Z1830,(R Z6445 u128 128),Z1830,Z1830⟩,⟨Z2626,Z7694,Z2626,Z2626⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4652,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1322,Z5523,Z1322,Z1322⟩,⟨(R u39 Z2035 39),(R Z6753 u68 68),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z2987 124)⟩,⟨⟨Z573,Z4840,Z573,Z573⟩,⟨(R u20 Z1421 20),(R (R Z5676 u56 56) u120 120),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u44 Z2257 44),Z6948,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3324⟩,⟨⟨Z980,Z4978,Z980,Z980⟩,⟨(R u93 Z1590 93),(R (R Z5865 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7517,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3644⟩⟩,⟨⟨⟨Z263,(R (R Z4034 u56 56) u120 120),Z263,Z263⟩,⟨Z1178,(R (R Z5281 u56 56) u120 120),Z1178,Z1178⟩,⟨(R (R Z1870 u68 68) u108 108),Z6516,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2755 u56 56),Z7737,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u78 Z486 78),Z4737,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1349,(R (R Z5555 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u45 Z2084 45),(R Z6806 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3035 124)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4866,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z5719,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R Z7117 u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3462⟩,⟨⟨(R u20 Z1000 20),Z5000,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1643,(R Z6012 u68 68),Z1643,Z1643⟩,⟨(R u113 Z2512 113),(R Z7545 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3730,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z1005 20),Z5006,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6052,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2517 113),(R Z7560 u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 Z282 78),Z4074,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1184,(R (R Z5303 u56 56) u120 120),Z1184,Z1184⟩,⟨(R Z1920 u103 103),(R Z6532 u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,(R Z7747 u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u78 Z496 78),Z4742,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1356,(R (R Z5573 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2133,(R Z6815 u68 68),Z2133,Z2133⟩,(R u124 Z3082 124)⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4874,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1484 93),Z5732,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z7165,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3470⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨Z1105,Z5036,Z1105,Z1105⟩,⟨Z1753,Z6184,Z1753,Z1753⟩,⟨(R u113 Z2553 113),Z7608,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z329,(R (R Z4356 u56 56) u120 120),Z329,Z329⟩,⟨Z1209,Z5445,Z1209,Z1209⟩,⟨Z1960,Z6612,Z1960,Z1960⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7811 u128 128),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z536,Z4800,Z536,Z536⟩,⟨Z1385,Z5606,Z1385,Z1385⟩,⟨(R Z2186 u108 108),(R (R Z6838 u68 68) u128 128),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3169⟩,⟨⟨(R u16 Z785 16),Z4926,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1507 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z7332,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1133,Z5229,Z1133,Z1133⟩,⟨Z1815,Z6404,Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z7655,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z360,Z4506,Z360,Z360⟩,⟨(R u29 Z1255 29),Z5493,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1990 39),(R Z6697 u128 128),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R Z2968 u60 60)⟩,⟨⟨Z559,Z4826,Z559,Z559⟩,⟨Z1407,Z5654,Z1407,Z1407⟩,⟨(R Z2238 u108 108),(R (R Z6862 u68 68) u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3255⟩,⟨⟨(R u20 Z897 20),(R (R Z4962 u56 56) u120 120),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u29 Z1557 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),Z7501,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3974,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1160,Z5259,Z1160,Z1160⟩,⟨(R u44 Z1836 44),Z6464,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7711 u128 128),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4680 u56 56) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1330,Z5532,Z1330,Z1330⟩,⟨(R Z2056 u56 56),(R Z6775 u68 68),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R Z3020 u60 60)⟩,⟨⟨(R u44 Z581 44),Z4848,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1442,Z5692,Z1442,Z1442⟩,⟨(R (R u44 Z2268 44) u60 60),Z6987,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3351⟩,⟨⟨Z988,Z4985,Z988,Z988⟩,⟨(R u93 Z1595 93),(R Z5964 u68 68),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z7523,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1009 20),Z5011,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6072,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z7569,Z2522,Z2522⟩⟩,⟨⟨(R u78 Z288 78),Z4102,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1195,(R (R Z5309 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1937,Z6552,Z1937,Z1937⟩,⟨(R Z2782 u120 120),(R Z7762 u128 128),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z501,Z4750,Z501,Z501⟩,⟨Z1360,Z5580,Z1360,Z1360⟩,⟨(R u44 Z2150 44),(R Z6820 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z724,Z4887,Z724,Z724⟩,⟨(R u93 Z1489 93),Z5738,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z7207,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,(R (R Z5043 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1761,Z6212,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z7625,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,(R (R Z4408 u56 56) u120 120),Z340,Z340⟩,⟨(R u20 Z1218 20),Z5457,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1967,(R Z6625 u128 128),Z1967,Z1967⟩,⟨Z2893,(R Z7836 u128 128),Z2893,Z2893⟩⟩,⟨⟨Z542,Z4808,Z542,Z542⟩,⟨Z1390,Z5620,Z1390,Z1390⟩,⟨(R u44 Z2192 44),(R Z6843 u68 68),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3183⟩,⟨⟨(R u16 Z795 16),Z4932,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5784 u56 56) u120 120),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2383 45),Z7348,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1138,Z5238,Z1138,Z1138⟩,⟨Z1821,Z6420,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z7680,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z366,Z4534,Z366,Z366⟩,⟨(R u93 Z1287 93),Z5502,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1999 39),(R Z6708 u128 128),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 Z2973 124)⟩,⟨⟨Z563,Z4831,Z563,Z563⟩,⟨Z1411,(R (R Z5659 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u44 Z2244 44),(R Z6875 u68 68),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z932 u84 84),Z4967,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1567 29),(R (R Z5849 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z7507,Z2435,Z2435⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4006,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1169,(R (R Z5264 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1850,Z6484,Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z7725,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4706,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,(R (R Z5538 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2074,(R Z6794 u68 68),Z2074,Z2074⟩,(R u124 Z3026 124)⟩,⟨⟨(R u44 Z585 44),Z4854,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u124 Z1449 124),(R (R Z5698 u56 56) u120 120),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2306 45),(R Z7033 u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3359⟩,⟨⟨(R u20 Z993 20),Z4990,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u16 Z1620 16),(R Z5980 u68 68),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2505 49),Z7531,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z5016,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1712,Z6096,Z1712,Z1712⟩,⟨(R u49 Z2527 49),(R Z7577 u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 Z293 78),Z4212,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1199,Z5425,Z1199,Z1199⟩,⟨Z1946,Z6572,Z1946,Z1946⟩,⟨(R Z2786 u120 120),Z7782,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z505,Z4773,Z505,Z505⟩,⟨Z1370,Z5593,Z1370,Z1370⟩,⟨Z2170,(R (R Z6828 u68 68) u128 128),Z2170,Z2170⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4896,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1495 93),Z5745,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z7285,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1120,(R (R Z5052 u56 56) u120 120),Z1120,Z1120⟩,⟨(R u39 Z1770 39),Z6256,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2577 49),Z7637,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4454 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1241,Z5463,Z1241,Z1241⟩,⟨Z1973,Z6664,Z1973,Z1973⟩,⟨(R u113 Z2927 113),(R Z7848 u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z546,Z4813,Z546,Z546⟩,⟨Z1394,(R (R Z5639 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2205,(R Z6848 u68 68),Z2205,Z2205⟩,(R Z3208 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4952,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),Z5800,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7394 u128 128),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1144,Z5246,Z1144,Z1144⟩,⟨(R u44 Z1827 44),Z6436,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2615 113),Z7688,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z389,(R (R Z4576 u56 56) u120 120),Z389,Z389⟩,⟨Z1307,Z5512,Z1307,Z1307⟩,⟨(R u39 Z2031 39),(R Z6748 u68 68),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u44 Z569 44),Z4837,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1416,(R (R Z5668 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u44 Z2251 44),Z6918,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3274⟩,⟨⟨(R u20 Z941 20),Z4973,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1581 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z7512,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4016,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1173,(R (R Z5273 u56 56) u120 120),Z1173,Z1173⟩,⟨(R Z1867 u68 68),Z6500,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2734,Z7733,Z2734,Z2734⟩⟩,⟨⟨Z475,(R (R Z4720 u56 56) u120 120),Z475,Z475⟩,⟨Z1345,(R (R Z5547 u56 56) u120 120),Z1345,Z1345⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6801 u68 68),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u124 Z3031 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4859,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1458 124),(R (R Z5713 u56 56) u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2314 109),(R Z7106 u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3427⟩,⟨⟨(R u20 Z997 20),Z4996,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u16 Z1626 16),(R Z5996 u68 68),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2509 113),Z7542,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),Z5023,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1735,Z6136,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z7583,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4240 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1203,Z5437,Z1203,Z1203⟩,⟨Z1950,Z6592,Z1950,Z1950⟩,⟨Z2828,Z7792,Z2828,Z2828⟩⟩,⟨⟨Z519,(R (R Z4780 u56 56) u120 120),Z519,Z519⟩,⟨Z1381,Z5599,Z1381,Z1381⟩,⟨Z2182,(R Z6833 u68 68),Z2182,Z2182⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z776 u77 77),Z4903,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1501 29),Z5752,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7312,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,Z5209,Z1125,Z1125⟩,⟨Z1811,(R Z6292 u128 128),Z1811,Z1811⟩,⟨(R u49 Z2587 49),Z7641,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z353,Z4492,Z353,Z353⟩,⟨(R Z1251 u120 120),Z5476,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z1983 39),Z6680,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2942⟩,⟨⟨Z551,Z4821,Z551,Z551⟩,⟨Z1402,(R (R Z5648 u56 56) u120 120),Z1402,Z1402⟩,⟨Z2232,(R Z6853 u68 68),Z2232,Z2232⟩,Z3233⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4956,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5809,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7495,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R (R Z5254 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u44 Z1832 44),(R Z6448 u128 128),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2628,(R Z7696 u128 128),Z2628,Z2628⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R (R Z4658 u56 56) u120 120),(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1323,Z5525,Z1323,Z1323⟩,⟨(R u39 Z2039 39),(R Z6755 u68 68),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u44 Z574 44),Z4842,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u20 Z1424 20),Z5678,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 Z2260 44),Z6951,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3326⟩,⟨⟨(R Z983 u84 84),Z4980,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1591 93),Z5868,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z7518,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3647⟩⟩,⟨⟨⟨Z270,(R (R Z4036 u56 56) u120 120),Z270,Z270⟩,⟨Z1179,Z5283,Z1179,Z1179⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6520,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2756 u56 56),Z7738,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z488,Z4738,Z488,Z488⟩,⟨Z1350,Z5557,Z1350,Z1350⟩,⟨(R u109 Z2110 109),(R Z6807 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3038⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4867,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1474 29),Z5720,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z7124,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3463⟩,⟨⟨(R u20 Z1001 20),Z5001,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1653 u80 80),(R Z6016 u68 68),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2513 113),Z7552,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3732,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1006 20),Z5007,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6060,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),(R Z7563 u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 Z284 78),Z4078,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1190,Z5305,Z1190,Z1190⟩,⟨Z1924,Z6536,Z1924,Z1924⟩,⟨Z2778,Z7754,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z497 78),Z4744,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1357,Z5575,Z1357,Z1357⟩,⟨Z2136,(R (R Z6817 u68 68) u128 128),Z2136,Z2136⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4875,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1485 93),Z5733,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7166 u128 128),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3814,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,(R (R Z5038 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1757,Z6192,Z1757,Z1757⟩,⟨(R u113 Z2554 113),Z7618,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z331,Z4378,Z331,Z331⟩,⟨(R u20 Z1212 20),Z5447,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1962,Z6616,Z1962,Z1962⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7814 u128 128),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z537,Z4801,Z537,Z537⟩,⟨Z1386,Z5607,Z1386,Z1386⟩,⟨Z2187,(R Z6839 u68 68),Z2187,Z2187⟩,Z3180⟩,⟨⟨(R u16 Z786 16),Z4927,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1509 29),Z5772,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7338,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1134,Z5230,Z1134,Z1134⟩,⟨(R Z1817 u103 103),Z6408,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z7662,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z361 16),Z4518,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1278,(R (R Z5495 u56 56) u120 120),Z1278,Z1278⟩,⟨(R u39 Z1993 39),(R Z6700 u128 128),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R Z2969 u60 60)⟩,⟨⟨Z560,Z4827,Z560,Z560⟩,⟨Z1408,Z5656,Z1408,Z1408⟩,⟨(R Z2239 u108 108),(R Z6869 u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3258 u128 128)⟩,⟨⟨Z926,Z4964,Z926,Z926⟩,⟨(R u29 Z1564 29),Z5841,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),Z7503,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3976,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1161,Z5261,Z1161,Z1161⟩,⟨(R u44 Z1838 44),Z6472,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2682 49),Z7718,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4692,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1332,Z5533,Z1332,Z1332⟩,⟨Z2067,(R Z6776 u68 68),Z2067,Z2067⟩,(R Z3022 u60 60)⟩,⟨⟨(R u16 Z582 16),Z4849,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u124 Z1443 124),(R (R Z5694 u56 56) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2299 45),(R Z6991 u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3352⟩,⟨⟨(R u20 Z990 20),Z4986,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1604,(R Z5968 u68 68),Z1604,Z1604⟩,⟨(R u49 Z2492 49),Z7526,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z5012,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6080,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z7572,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z289,(R (R Z4106 u56 56) u120 120),Z289,Z289⟩,⟨Z1196,Z5312,Z1196,Z1196⟩,⟨Z1940,Z6556,Z1940,Z1940⟩,⟨(R Z2783 u120 120),(R Z7765 u128 128),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u78 Z502 78),Z4769,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1362,(R (R Z5582 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u44 Z2151 44),(R Z6823 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩,⟨⟨(R u16 Z729 16),Z4888,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1490 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z7215,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1117,Z5045,Z1117,Z1117⟩,⟨Z1762,Z6228,Z1762,Z1762⟩,⟨(R u113 Z2558 113),(R Z7626 u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,Z4426,Z343,Z343⟩,⟨Z1229,Z5458,Z1229,Z1229⟩,⟨Z1969,(R Z6628 u128 128),Z1969,Z1969⟩,⟨(R u49 Z2895 49),Z7844,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z543,(R (R Z4809 u56 56) u120 120),Z543,Z543⟩,⟨Z1391,(R (R Z5621 u56 56) u120 120),Z1391,Z1391⟩,⟨(R u44 Z2197 44),(R Z6844 u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u16 Z796 16),(R (R Z4933 u56 56) u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1530 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7352 u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,Z5240,Z1140,Z1140⟩,⟨Z1822,Z6428,Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R Z7681 u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4538 u56 56) u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1292 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2001 39),(R Z6712 u128 128),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z2975 124)⟩,⟨⟨Z564,Z4833,Z564,Z564⟩,⟨Z1413,Z5662,Z1413,Z1413⟩,⟨(R u44 Z2246 44),(R Z6876 u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3263⟩,⟨⟨(R Z933 u84 84),Z4968,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1568 29),Z5852,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2445 16),Z7509,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4008,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1170,Z5266,Z1170,Z1170⟩,⟨Z1856,Z6488,Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R Z7726 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4714 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z5540,Z1341,Z1341⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6795 u68 68),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z3028 124)⟩,⟨⟨Z594,(R (R Z4855 u56 56) u120 120),Z594,Z594⟩,⟨Z1451,(R (R Z5703 u56 56) u120 120),Z1451,Z1451⟩,⟨(R u45 Z2310 45),Z7087,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3373⟩,⟨⟨(R u20 Z994 20),Z4991,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u16 Z1623 16),(R Z5984 u68 68),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2506 113),Z7537,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R (R Z5017 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1723,Z6120,Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z7578,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z296,Z4230,Z296,Z296⟩,⟨Z1200,(R (R Z5427 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1947,Z6580,Z1947,Z1947⟩,⟨Z2787,Z7787,Z2787,Z2787⟩⟩,⟨⟨Z509,Z4774,Z509,Z509⟩,⟨Z1375,(R (R Z5594 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2171,(R Z6829 u68 68),Z2171,Z2171⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4897,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1497 93),Z5746,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R Z7286 u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3850,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,(R (R Z5053 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1789,Z6264,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z7638,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4456 u56 56) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1248 u84 84),(R (R Z5469 u56 56) u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1974,Z6668,Z1974,Z1974⟩,⟨(R u113 Z2928 113),(R Z7850 u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z547,Z4815,Z547,Z547⟩,⟨Z1395,(R (R Z5643 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2209,(R Z6850 u68 68),Z2209,Z2209⟩,Z3209⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4953,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5801,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2394 45),Z7489,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1145,Z5247,Z1145,Z1145⟩,⟨Z1828,Z6440,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z7691,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z395,(R (R Z4606 u56 56) u120 120),Z395,Z395⟩,⟨Z1309,(R (R Z5517 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u39 Z2032 39),(R Z6750 u68 68),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u16 Z570 16),Z4838,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u20 Z1418 20),Z5673,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u44 Z2253 44),Z6930,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3280⟩,⟨⟨Z962,(R (R Z4975 u56 56) u120 120),Z962,Z962⟩,⟨(R u93 Z1582 93),Z5862,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u16 Z2455 16),Z7514,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3641⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4022,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1175,Z5278,Z1175,Z1175⟩,⟨(R (R Z1868 u68 68) u108 108),Z6504,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2742,Z7735,Z2742,Z2742⟩⟩,⟨⟨(R Z482 u14 14),Z4734,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1347,Z5552,Z1347,Z1347⟩,⟨(R Z2082 u120 120),(R Z6803 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u124 Z3032 124)⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4861,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R Z1460 u84 84),Z5716,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2315 109),Z7113,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3430⟩,⟨⟨(R u20 Z998 20),Z4997,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1628,(R Z6000 u68 68),Z1628,Z1628⟩,⟨(R u113 Z2510 113),Z7543,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,(R (R Z5025 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1736,Z6148,Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z7584,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4246,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1204,Z5438,Z1204,Z1204⟩,⟨Z1954,Z6596,Z1954,Z1954⟩,⟨Z2831,(R Z7793 u128 128),Z2831,Z2831⟩⟩,⟨⟨Z522,Z4782,Z522,Z522⟩,⟨Z1382,Z5601,Z1382,Z1382⟩,⟨(R Z2183 u108 108),(R Z6834 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z782 16),Z4923,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u29 Z1502 29),Z5754,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z7315,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3856,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,(R (R Z5218 u56 56) u120 120),Z1127,Z1127⟩,⟨(R Z1812 u103 103),Z6372,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2588 49),(R Z7642 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,Z4494,Z354,Z354⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5477 u56 56) u120 120),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u39 Z1984 39),Z6684,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2946⟩,⟨⟨Z555,(R (R Z4822 u56 56) u120 120),Z555,Z555⟩,⟨Z1403,(R (R Z5649 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2235,(R (R Z6855 u68 68) u128 128),Z2235,Z2235⟩,Z3234⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4957,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5810,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),Z7496,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3884,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1154,Z5256,Z1154,Z1154⟩,⟨(R u44 Z1833 44),Z6452,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7699,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R (R Z4660 u56 56) u120 120),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1327,Z5526,Z1327,Z1327⟩,⟨Z2041,(R Z6758 u68 68),Z2041,Z2041⟩,Z2997⟩,⟨⟨(R u44 Z575 44),Z4844,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1425,Z5687,Z1425,Z1425⟩,⟨(R (R u44 Z2263 44) u60 60),Z6954,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,Z3333⟩,⟨⟨(R Z984 u84 84),Z4981,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1592 93),(R (R Z5871 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7519,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3649⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4054,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1180,(R (R Z5294 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u109 Z1905 109),Z6524,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2757 u56 56),Z7739,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z489,Z4739,Z489,Z489⟩,⟨Z1353,Z5566,Z1353,Z1353⟩,⟨(R u109 Z2116 109),(R Z6810 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3042⟩,⟨⟨(R u78 Z714 78),Z4869,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1477 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),(R Z7127 u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3464⟩,⟨⟨(R u20 Z1002 20),Z5002,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1654 u128 128),(R Z6020 u68 68),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2514 113),(R Z7556 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1007 20),(R (R Z5008 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6064,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7565 u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z286,Z4080,Z286,Z286⟩,⟨Z1191,Z5306,Z1191,Z1191⟩,⟨Z1931,Z6540,Z1931,Z1931⟩,⟨Z2780,(R Z7758 u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4747 u56 56) u120 120),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1358,Z5576,Z1358,Z1358⟩,⟨(R u44 Z2138 44),(R Z6818 u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u124 Z3093 124)⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4884,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z7169 u128 128),Z2329,Z2329⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1111,Z5040,Z1111,Z1111⟩,⟨Z1759,Z6200,Z1759,Z1759⟩,⟨(R u113 Z2555 113),(R Z7622 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z332,Z4402,Z332,Z332⟩,⟨(R u20 Z1213 20),Z5449,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1963,Z6620,Z1963,Z1963⟩,⟨(R (R Z2838 u103 103) u120 120),Z7833,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z539,Z4802,Z539,Z539⟩,⟨Z1388,(R (R Z5613 u56 56) u120 120),Z1388,Z1388⟩,⟨(R Z2188 u108 108),(R Z6840 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3181⟩,⟨⟨(R u16 Z787 16),Z4928,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1527 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7339,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1135,(R (R Z5231 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1818,Z6412,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z7663,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z364 16),Z4526,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1281 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1996 39),Z6704,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2970 u60 60)⟩,⟨⟨Z561,Z4828,Z561,Z561⟩,⟨Z1409,Z5657,Z1409,Z1409⟩,⟨(R Z2240 u108 108),(R (R Z6873 u68 68) u128 128),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z930 u84 84),Z4965,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1565 29),(R (R Z5843 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z7504,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3619⟩⟩,⟨⟨⟨Z163,Z3982,Z163,Z163⟩,⟨Z1164,Z5262,Z1164,Z1164⟩,⟨Z1845,Z6476,Z1845,Z1845⟩,⟨(R u113 Z2708 113),Z7719,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4694 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,Z5535,Z1333,Z1333⟩,⟨Z2069,(R (R Z6778 u68 68) u128 128),Z2069,Z2069⟩,(R Z3023 u60 60)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4850,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1445,Z5696,Z1445,Z1445⟩,⟨(R u45 Z2301 45),Z7007,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3353⟩,⟨⟨(R u20 Z991 20),(R (R Z4987 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1606,(R Z5973 u68 68),Z1606,Z1606⟩,⟨(R u49 Z2496 49),Z7528,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z5014,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6084,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z7575,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4108 u56 56) u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1197,Z5420,Z1197,Z1197⟩,⟨Z1943,Z6564,Z1943,Z1943⟩,⟨(R Z2784 u120 120),Z7770,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u78 Z503 78),Z4770,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1368,(R (R Z5583 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u44 Z2152 44),(R Z6824 u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z750,(R (R Z4890 u56 56) u120 120),Z750,Z750⟩,⟨(R u93 Z1492 93),Z5741,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z7227,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1118,Z5046,Z1118,Z1118⟩,⟨Z1763,Z6248,Z1763,Z1763⟩,⟨Z2575,(R Z7629 u128 128),Z2575,Z2575⟩⟩,⟨⟨Z347,Z4448,Z347,Z347⟩,⟨Z1230,Z5459,Z1230,Z1230⟩,⟨Z1971,Z6656,Z1971,Z1971⟩,⟨(R u49 Z2902 49),(R Z7845 u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z544,Z4811,Z544,Z544⟩,⟨Z1392,(R (R Z5634 u56 56) u120 120),Z1392,Z1392⟩,⟨(R u44 Z2198 44),(R Z6845 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u16 Z797 16),Z4935,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1531 93),Z5796,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),Z7390,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,(R (R Z5243 u56 56) u120 120),Z1142,Z1142⟩,⟨(R u44 Z1823 44),Z6429,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2613 113),(R Z7684 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z382,(R (R Z4540 u56 56) u120 120),Z382,Z382⟩,⟨(R u93 Z1293 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2002 39),(R Z6726 u68 68),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z2976 124)⟩,⟨⟨Z565,(R (R Z4834 u56 56) u120 120),Z565,Z565⟩,⟨Z1414,Z5666,Z1414,Z1414⟩,⟨(R u44 Z2247 44),(R (R Z6877 u68 68) u128 128),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3267⟩,⟨⟨Z934,Z4970,Z934,Z934⟩,⟨(R u29 Z1569 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u44 Z2452 44),Z7510,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4010,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1171,Z5267,Z1171,Z1171⟩,⟨(R Z1865 u108 108),(R Z6492 u128 128),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2720 113),(R Z7729 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4716 u56 56) u120 120),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1343,Z5541,Z1343,Z1343⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6798 u68 68),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u124 Z3029 124)⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4857,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u124 Z1452 124),(R (R Z5704 u56 56) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2312 45),Z7096,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3413⟩,⟨⟨(R u20 Z995 20),Z4993,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1624,(R Z5988 u68 68),Z1624,Z1624⟩,⟨(R u113 Z2507 113),Z7540,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z5019,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1733,Z6124,Z1733,Z1733⟩,⟨(R u49 Z2530 49),Z7580,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z4234,Z300,Z300⟩,⟨Z1201,Z5432,Z1201,Z1201⟩,⟨Z1948,Z6584,Z1948,Z1948⟩,⟨(R u39 Z2807 39),Z7789,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z512,Z4775,Z512,Z512⟩,⟨Z1376,Z5596,Z1376,Z1376⟩,⟨Z2179,(R Z6830 u68 68),Z2179,Z2179⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4899 u56 56) u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5748 u56 56) u120 120),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2357 109),Z7308,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3852,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1122,Z5056,Z1122,Z1122⟩,⟨Z1800,Z6272,Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z7639,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4462,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5472,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1975,(R Z6672 u128 128),Z1975,Z1975⟩,⟨(R u113 Z2933 113),(R Z7851 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z548,Z4817,Z548,Z548⟩,⟨Z1396,Z5645,Z1396,Z1396⟩,⟨Z2215,(R Z6851 u68 68),Z2215,Z2215⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4954,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z7490,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,Z5249,Z1146,Z1146⟩,⟨(R u44 Z1829 44),Z6444,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2617 113),Z7692,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R (R Z4608 u56 56) u120 120),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1316,Z5521,Z1316,Z1316⟩,⟨(R u39 Z2034 39),(R Z6751 u68 68),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4839,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1419,Z5675,Z1419,Z1419⟩,⟨(R u44 Z2255 44),Z6947,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3318⟩,⟨⟨Z979,Z4977,Z979,Z979⟩,⟨(R u93 Z1583 93),(R (R Z5864 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7516,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3642⟩⟩,⟨⟨⟨Z247,Z4030,Z247,Z247⟩,⟨Z1177,Z5280,Z1177,Z1177⟩,⟨(R (R Z1869 u68 68) u108 108),Z6512,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2754,Z7736,Z2754,Z2754⟩⟩,⟨⟨(R Z485 u14 14),Z4736,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1348,Z5553,Z1348,Z1348⟩,⟨Z2083,(R (R Z6805 u68 68) u128 128),Z2083,Z2083⟩,(R u124 Z3033 124)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4864 u56 56) u120 120),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z5718,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z7114,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3460⟩,⟨⟨(R u20 Z999 20),(R (R Z4998 u56 56) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1637,(R Z6008 u68 68),Z1637,Z1637⟩,⟨(R u113 Z2511 113),Z7544,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z5027,Z1095,Z1095⟩,⟨Z1749,Z6152,Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z7585,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4348,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u20 Z1206 20),(R (R Z5439 u56 56) u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1956,(R Z6600 u128 128),Z1956,Z1956⟩,⟨(R (R Z2834 u103 103) u120 120),Z7808,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z531,Z4783,Z531,Z531⟩,⟨Z1383,Z5603,Z1383,Z1383⟩,⟨(R Z2184 u108 108),(R Z6835 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z783 16),Z4924,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1504 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z7318,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3563⟩⟩,⟨⟨⟨Z88,Z3857,Z88,Z88⟩,⟨Z1131,Z5224,Z1131,Z1131⟩,⟨(R Z1813 u103 103),(R Z6400 u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),Z7643,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4498 u56 56) u120 120),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5488,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u39 Z1987 39),Z6692,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2965⟩,⟨⟨Z556,Z4824,Z556,Z556⟩,⟨Z1405,Z5652,Z1405,Z1405⟩,⟨(R Z2236 u108 108),(R Z6857 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3235⟩,⟨⟨Z883,Z4959,Z883,Z883⟩,⟨(R u29 Z1555 29),(R (R Z5812 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z7498,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3885,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1155,Z5257,Z1155,Z1155⟩,⟨Z1834,Z6456,Z1834,Z1834⟩,⟨(R u124 Z2662 124),Z7701,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z406,Z4668,Z406,Z406⟩,⟨Z1328,(R (R Z5528 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2045,(R Z6767 u68 68),Z2045,Z2045⟩,Z2999⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4845 u56 56) u120 120),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u20 Z1427 20),(R (R Z5689 u56 56) u120 120),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6960,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3335⟩,⟨⟨(R Z985 u84 84),Z4982,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1593 93),(R Z5956 u68 68),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z7521 u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3651⟩⟩,⟨⟨⟨Z277,Z4056,Z277,Z277⟩,⟨Z1181,Z5297,Z1181,Z1181⟩,⟨(R u109 Z1906 109),Z6528,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R Z7740 u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u78 Z491 78),Z4740,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1354,(R (R Z5568 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u109 Z2121 109),(R Z6812 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3051⟩,⟨⟨(R u78 Z715 78),Z4871,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1478 29),Z5723,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2322 109),Z7133,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3465⟩,⟨⟨(R u20 Z1003 20),Z5003,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6024 u68 68),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),Z7557,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29120 ok29120)
