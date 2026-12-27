import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s8983 : Store4 := (node (node (node (node (node (lf 9518673074317735018500) (lf 810742501865848876) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1253401) (lf 8264916049926136627228) (lf 1253401) (lf 1253401)) (node (lf 1679563) (lf 1008905279020384308) (lf 1679563) (lf 1679563)) (lf 15906480301)) (node (node (lf 11208351879) (lf 702640711002193936) (lf 11208351879) (lf 11208351879)) (node (lf 1044928033423917192) (lf 918828887084204062) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118761685926038) (lf 101165136543766) (lf 118761685926038) (lf 118761685926038)) (lf 1933532)) (node (node (lf 112710479126669) (lf 963849490866225168) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362461201) (lf 810742494416715820) (lf 4362461201) (lf 4362461201)) (lf 6510321693) (lf 3424565)) (node (node (lf 5435957261) (lf 6641602569237720039448) (lf 5435957261) (lf 5435957261)) (node (lf 101716973658265) (lf 98960341893166) (lf 101716973658265) (lf 101716973658265)) (lf 1990887) (lf 3252619))) (node (node (node (lf 1335429) (lf 10939187246) (lf 1335429) (lf 1335429)) (node (lf 14765236364) (lf 85767544487964) (lf 14765236364) (lf 14765236364)) (node (lf 1704078) (lf 918844280247222336) (lf 1704078) (lf 1704078)) (lf 1900752)) (node (node (lf 7379382255801213173892) (lf 810727101253795856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611177100) (lf 3624255518) (lf 11611177100) (lf 11611177100)) (node (lf 6510288981) (lf 1507384) (lf 6510288981) (lf 6510288981)) (lf 3449251)) (node (node (lf 7527046286980976582794) (lf 1008885487811084304) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 810742495222071340) (lf 3691421747) (lf 3691421747)) (lf 1810637) (lf 3408193)) (node (node (lf 10134659219) (lf 810731500105793560) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 112155286749230) (lf 4362575917) (lf 4362575917)) (lf 16443613413) (lf 774708755769425936))) (node (node (node (lf 1335435) (lf 10939433024) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 918820090991345692) (lf 1351843) (lf 1351843)) (node (lf 53331750363153) (lf 76974940848136) (lf 53331750363153) (lf 53331750363153)) (lf 16443662517)) (node (node (lf 13624270987) (lf 8264898028930557345808) (lf 13624270987) (lf 13624270987)) (node (lf 3154436111) (lf 123151745138718) (lf 3154436111) (lf 3154436111)) (lf 123159866687640) (lf 3375389)) (node (node (lf 25840603766799) (lf 8265060158517142978576) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737953558581) (lf 918828887084367916) (lf 35737953558581) (lf 35737953558581)) (lf 6510338079) (lf 3539285)) (node (node (lf 46732801187861) (lf 85764994220060) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 117653516058670) (lf 4094009373) (lf 4094009373)) (lf 15638241449) (lf 89620398587928))) (node (node (node (lf 9463472261) (lf 684626313834856464) (lf 9463472261) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 7896125283639350624284) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712273) (lf 101164599672846) (lf 1712273) (lf 1712273)) (lf 1892567)) (node (node (lf 42333143965709) (lf 7527046280379342618640) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362461229) (lf 92362600988712) (lf 4362461229) (lf 4362461229)) (lf 14765670602) (lf 3359007)) (node (node (lf 1140973581) (lf 702645110390882328) (lf 1140973581) (lf 1140973581)) (node (lf 4362543157) (lf 8265060173910305767468) (lf 4362543157) (lf 4362543157)) (lf 1585320401457348688) (lf 3490145)) (node (node (lf 47832447049751) (lf 963856087935860764) (lf 47832447049751) (lf 47832447049751)) (node (lf 1728707) (lf 117653516222510) (lf 1728707) (lf 1728707)) (lf 1941733) (lf 774711505823563816)))) (node (node (node (node (lf 1106053) (lf 94568939175980) (lf 1106053) (lf 1106053)) (node (lf 1279072875734867988) (lf 810733698323693596) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1925323) (lf 918833285130879028) (lf 1925323) (lf 1925323)) (lf 15906709713)) (node (node (lf 110511187370117) (lf 7379400270195359711248) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154485291) (lf 94563637493790) (lf 3154485291) (lf 3154485291)) (node (lf 53332287348821) (lf 1343524) (lf 53332287348821) (lf 53332287348821)) (lf 16376496348)) (node (node (lf 112711552966797) (lf 1008885487811018768) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362444841) (lf 94561624244268) (lf 4362444841) (lf 4362444841)) (lf 6241820701) (lf 3359035)) (node (node (lf 79724190736521) (lf 774702703086764056) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416614552) (lf 98961684070446) (lf 12416614552) (lf 12416614552)) (lf 1990819) (lf 3449251))) (node (node (node (lf 1335431) (lf 10939269166) (lf 1335431) (lf 1335431)) (node (lf 157232243326990) (lf 963856087935991836) (lf 157232243326990) (lf 157232243326990)) (node (lf 1654926) (lf 112155823800384) (lf 1654926) (lf 1654926)) (lf 2007283)) (node (node (lf 1006739467) (lf 79169132412944) (lf 1006739467) (lf 1006739467)) (node (lf 15839109284) (lf 4295344158) (lf 15839109284) (lf 15839109284)) (node (lf 6510288969) (lf 1769560) (lf 6510288969) (lf 6510288969)) (lf 3547567)) (node (node (lf 7527046286980775231620) (lf 918813493921579024) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 810742496564248620) (lf 1482805) (lf 1482805)) (lf 14832738461) (lf 3506497)) (node (node (lf 14161191059) (lf 83567179120664) (lf 14161191059) (lf 14161191059)) (node (lf 4362575901) (lf 117653515976750) (lf 4362575901) (lf 4362575901)) (lf 16443547813) (lf 89619861717008))) (node (node (node (lf 1597579) (lf 684626310210977808) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 85767544635420) (lf 1368227) (lf 1368227)) (node (lf 1712333) (lf 78074720927756) (lf 1712333) (lf 1712333)) (lf 16443547829)) (node (node (lf 1155085) (lf 774698303832293392) (lf 1155085) (lf 1155085)) (node (lf 385063) (lf 98960341893150) (lf 385063) (lf 385063)) (lf 778323) (lf 3391773)) (node (node (lf 9961448974183116652550) (lf 1008885487811330064) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3825655861) (lf 94563637657644) (lf 3825655861) (lf 3825655861)) (lf 6376054815) (lf 3424599)) (node (node (lf 99516339658901) (lf 810733698323562524) (lf 99516339658901) (lf 99516339658901)) (node (lf 175926223011896) (lf 123151745286190) (lf 175926223011896) (lf 175926223011896)) (lf 15839617226) (lf 89620398653464))) (node (node (node (lf 13221568645) (lf 702640708720492560) (lf 13221568645) (lf 13221568645)) (node (lf 126455045701766) (lf 94561087356958) (lf 126455045701766) (lf 126455045701766)) (node (lf 5839167571) (lf 107761669537806) (lf 5839167571) (lf 5839167571)) (lf 16242229462)) (node (node (lf 42334217707533) (lf 8264916043329066860560) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154485265) (lf 1008898681950552104) (lf 3154485265) (lf 3154485265)) (lf 1810525) (lf 3408159)) (node (node (lf 44531361898509) (lf 774702701744472088) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825639449) (lf 1008900880974118956) (lf 3825639449) (lf 3825639449)) (lf 15101296848) (lf 3514795)) (node (node (lf 84023517546404981246148614) (lf 774704900902060060) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 46734412161093) (lf 123151745450030) (lf 46734412161093) (lf 46734412161093)) (lf 15906676909) (lf 92369915854888)))) (node (node (node (node (lf 1138821) (lf 94568939257900) (lf 1138821) (lf 1138821)) (node (lf 1279072875734867980) (lf 85765531222044) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1704138) (lf 1008905279020466228) (lf 1704138) (lf 1704138)) (lf 1933544)) (node (node (lf 110512261177481) (lf 702640712344371216) (lf 110512261177481) (lf 110512261177481)) (node (lf 3020201997) (lf 1008900880973791262) (lf 3020201997) (lf 3020201997)) (node (lf 5973401685) (lf 101166210285606) (lf 5973401685) (lf 5973401685)) (lf 3227907)) (node (node (lf 7526974222789667537028) (lf 810727102059282448) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362444817) (lf 963864884029014060) (lf 4362444817) (lf 4362444817)) (lf 6241755165) (lf 3440955)) (node (node (lf 114908697043081) (lf 83567179055128) (lf 114908697043081) (lf 114908697043081)) (node (lf 172627352502314) (lf 1008905279020367918) (lf 172627352502314) (lf 172627352502314)) (lf 8929278100447367282850) (lf 3416479))) (node (node (node (lf 1597575) (lf 109962102112320) (lf 1597575) (lf 1597575)) (node (lf 157236471259158) (lf 1008892084880785436) (lf 157236471259158) (lf 157236471259158)) (node (lf 1712209) (lf 123151745450048) (lf 1712209) (lf 1712209)) (lf 2007157)) (node (node (lf 9597722763) (lf 79170474590224) (lf 9597722763) (lf 9597722763)) (node (lf 15839109260) (lf 5637521438) (lf 15839109260) (lf 15839109260)) (node (lf 6510288921) (lf 1933420) (lf 6510288921) (lf 6510288921)) (lf 3244303)) (node (node (lf 7527046286980976582788) (lf 79170474868752) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93091568025198314593337364) (lf 8264952087519248678956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810589) (lf 3522881)) (node (node (lf 46731190509587) (lf 963853888913047576) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074925) (lf 123151745204270) (lf 4094074925) (lf 4094074925)) (lf 1908967) (lf 89619861864464))) (node (node (node (lf 1335443) (lf 6641512492847125954576) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 1008892084880932892) (lf 29140078370853) (lf 29140078370853)) (node (lf 1712329) (lf 90169349013516) (lf 1712329) (lf 1712329)) (lf 134706416615604)) (node (node (lf 24740957888523) (lf 6641602564839673528336) (lf 24740957888523) (lf 24740957888523)) (node (lf 385039) (lf 5637668894) (lf 385039) (lf 385039)) (lf 1810635) (lf 3440925)) (node (node (lf 79174434898054) (lf 702645106767003672) (lf 79174434898054) (lf 79174434898054)) (node (lf 4362543159) (lf 963864884029161516) (lf 4362543159) (lf 4362543159)) (lf 1843297) (lf 3375457)) (node (node (lf 810731505810817156) (lf 85766202179612) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1614019) (lf 112155823800366) (lf 1614019) (lf 1614019)) (lf 1941739) (lf 94568939094046))) (node (node (node (lf 10000375941) (lf 702640709794234384) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 810742494416699422) (lf 128105521160329) (lf 128105521160329)) (node (lf 102762974726248130400632852) (lf 1163278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1999084)) (node (node (lf 42334217805837) (lf 810727101253926928) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362461225) (lf 918826688061112360) (lf 4362461225) (lf 4362461225)) (lf 6510321749) (lf 3440927)) (node (node (lf 44531361898505) (lf 83567178924056) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362543145) (lf 8265105209906579554348) (lf 4362543145) (lf 4362543145)) (lf 1892581) (lf 3539297)) (node (node (lf 118207768879239) (lf 6641602571436743295004) (lf 118207768879239) (lf 118207768879239)) (node (lf 8412634141899923931268) (lf 1008923970718318638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941709) (lf 92369916002344)))) (node (node (node (node (lf 1204357) (lf 98959536537635) (lf 1204357) (lf 1204357)) (node (lf 14765236372) (lf 85766202310684) (lf 14765236372) (lf 14765236372)) (node (lf 13960298638) (lf 123151745286198) (lf 13960298638) (lf 13960298638)) (lf 1933520)) (node (node (lf 110512261243017) (lf 8264843985735028801552) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234853) (lf 98959536537630) (lf 7315234853) (lf 7315234853)) (node (lf 6510288983) (lf 1359910) (lf 6510288983) (lf 6510288983)) (lf 3260675)) (node (node (lf 7527046280383705464964) (lf 8264952072126085890064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362412049) (lf 1008900880973807660) (lf 4362412049) (lf 4362412049)) (lf 1843421) (lf 3375425)) (node (node (lf 1543675923) (lf 810731499434704920) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 4295409710) (lf 4362575925) (lf 4362575925)) (lf 15638241477) (lf 3383707))) (node (node (node (lf 1204363) (lf 112161125400640) (lf 1204363) (lf 1204363)) (node (lf 157236471259150) (lf 7527082315773431414812) (lf 157236471259150) (lf 157236471259150)) (node (lf 53331750395921) (lf 1008923970718318656) (lf 53331750395921) (lf 53331750395921)) (lf 7852433461)) (node (node (lf 13624254603) (lf 1008885487810887696) (lf 13624254603) (lf 13624254603)) (node (lf 3154468903) (lf 117653515911198) (lf 3154468903) (lf 3154468903)) (lf 119311441666201) (lf 3277079)) (node (node (lf 1171471) (lf 1008885487811166224) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 1008900880973873196) (lf 134702591025301) (lf 134702591025301)) (lf 6510338135) (lf 3547567)) (node (node (lf 46731190509573) (lf 774704900767727644) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094074909) (lf 5637668910) (lf 4094074909) (lf 4094074909)) (lf 1892519) (lf 774708756306296856))) (node (node (node (lf 1409392645) (lf 684626312492679184) (lf 1409392645) (lf 1409392645)) (node (lf 99517413531813) (lf 918820091528314908) (lf 99517413531813) (lf 99517413531813)) (node (lf 1843409) (lf 1146892) (lf 1843409) (lf 1843409)) (lf 1990871)) (node (node (lf 24740957921293) (lf 774698305040252944) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485289) (lf 123151745286174) (lf 3154485289) (lf 3154485289)) (lf 1728715) (lf 3522845)) (node (node (lf 1187857) (lf 702645109048705048) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 1008900880973955116) (lf 3825655833) (lf 3825655833)) (lf 1585320401457348696) (lf 3408225)) (node (node (lf 30238650343447) (lf 918820090991067164) (lf 30238650343447) (lf 30238650343447)) (node (lf 1663171) (lf 963882476215304238) (lf 1663171) (lf 1663171)) (lf 15906726061) (lf 10939121694))) (node (node (node (lf 1543626759) (lf 6641530507245635469328) (lf 1543626759) (lf 1543626759)) (node (lf 828755251310133384) (lf 94562295316510) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12617996333166656897046) (lf 91269531746326) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1999068)) (node (node (lf 95118293082253) (lf 918813493921431568) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154452497) (lf 1008898681950699560) (lf 3154452497) (lf 3154452497)) (lf 6510321741) (lf 3522847)) (node (node (lf 5435957263) (lf 83568521101336) (lf 5435957263) (lf 5435957263)) (node (lf 4362543129) (lf 98959670804526) (lf 4362543129) (lf 4362543129)) (lf 1876131) (lf 3285391)) (node (node (lf 83573018345606) (lf 7527046286976412385308) (lf 83573018345606) (lf 83573018345606)) (node (lf 128106595131529) (lf 98960341909556) (lf 128106595131529) (lf 128106595131529)) (lf 1941677) (lf 94568939110444)))))
set_option maxRecDepth 524288 in
private def p8983 : Prog := (q (q (ReplayFast.packedGroup 6 0x4f4149400381a203d408e8009005205ac00180a8804b04bc012407f821e0212018c221023e091200cc1a5003201fa012c115006100660128086801b06640cb8019001a05c40c2408781be0364133407f804a09ac06d82fe80fb0444096407b81ce068a034c1dd039a04d2018c03100fa021a030c12905f1003e083800f00d20c3c06082fc80bb0174098400f837e024c007806100d1003e0248069001e043c03f400f812201ec06082f7055e00e4007402f866e007600e81c1005e042a049c02105e101ee145808504f1000603d8117000102460a0813f0531023606480d3018d011e023816f02ed02160a881c280ff030417b406180fe0b5406082c480b3003c02c8061035501fe06281b480d30904010c0b501660c74010832680cb03ac03c81530119018e0bc800880a7063c07e404b835203ba024c17f02cd009606a80d701a609a200dc11902fe061a004c00900c90036004800c8033002407b4015801203ca008c0090109002e07c80098016082c00480b70029002e00480c300290026004814d0022014c004807f0036002c0c1816680170244049800b0142009400c80888037062400880530012012403f8025013a0404005801b066e051c0318069013e0494025409f81260c9418c83210162056a024c01100a600240488093013e0124071407f82c206ba008c0110011012e108820f041a082c07d80b5063500460af816300e6065407f400982c2002404880110646005405280a7062e0cb40be804a80a707f40b081f9017207ea015c01f0056014a003c00700e901de06c80138026055a00ac015015605fc00ac205002a07e405e81fe802b05941948203015e07bc049800b002a07fc0fa807f00ee02cc18f40af840a03841018103040208140f281c70192024c0ff80af064d059610280d50405056e0ad81f082c305fc05540ef81de06f20adc1f700ee0822092c0df01aa07ca08dc11b01f9011603c80448207039c074820081a305d408140ad81a202b2022c125008902360dd808c820b04a40824143829e0412032c199032e0192090c151008d03f60a1807101f9041609e8156801b003409040f7801a056a079c00d03210216006816080cb00340b2401980ca0062007c0eb0282003c042405581d60792009c1cb01e5003600680f70026042c0828054826304c41954105823204120d6c17d02cd041607b8104823b05fc0ce40fd823e03f408e40af815e06b20f2c0d501e504d6073813483c7053c0938156812f054c04b405f81e20212028c05102f5011e028808e801f05440d881b30666075c047805f02b1001e0078007008d02ae04880aa838b03c40e241e181d602120efc13f027a0bd20e4c1c90495076e0a0813f027a0a5a0ecc141027a08920e9c03904dd06be0d781ed041602ec10241af835e07ac05c81e8835f031406081fe825b043c184405d825a06ba02dc05b00ba0c42089c151022602320e8c03b006e09da0d7c127035d072611f80b9047106d605d82f0835705440d541af825209b2063c18f018d06960718328815b03240634075828e06bc03a4033806602b2063c0ef018e047a0d1c0d101e505a60d181690609068e06c80d3060d031e03880c6826f07240d9813682d3035418040e5834a039209bc11f05b504d606c80f2823f03bc0a180710105031e0da80cc8093012407f404d809a04da016c02d018e047a067c149019d031e06080c6823f00b402682f2819f05f40d140c781760b5a04bc11b024a01e408f4049819e051a016c17f0059011608d8153009100b605f80970155000e0168003008902fe06380be8243056c0818164805304d40854019803200a2043c087024103e607c8168839f025c0bf80aa837f05f40df417381720a92081c10302e504de16b80bb05e5021e09b8104809b030406282c6803b0224043801d009902fe15f80bf05e5022e03c808a818f031c06082ba836f01e40a9808c828b03c40a240ff829a067a00dc0ff003505160a281b6838b051407981e5036d070604481af008d06f60a281c0809306f40464021804201220c0c181037d070e02881ab8356023a0e0c039010906ee19a80f2837300f4119417b82a205ea0dbc03d010906be19b801d028d06460bc817502c905860c8819302c905760b0815d032905de0a08176834f05040bb81a902b105ee04781138372055a04dc113013505de07880370109059e0a681a0828f05340434073829a01ca020c041066d041e0a3810682b705ec0bb816481fb069c0e8403f807e0cda07ac17f0341014e07e80528037006c0b380f481fb056c07e41a7839e06da0d2c1e3038103960e280e48003069c00040fd834a000204cc091013103d607a80fc820304040824139820204e20d6c1e7038603920b7c1b30375056e0f081ac822f077c0d74107822e056a04dc101020d00c6084810500620152016c02d00a9013601680468093024c0b7809a808b00b402240058092001402641cb83b2076c0e541bd823e052e0a581bc837f05240d04169833e06840c5816902c906ae0df8159035607720dcc1d3037101a6034807e83a7079c0ea41a98366075a0a5c1a903a5010e0a58042836b07040f181b4866f053404441e5839206ce0f281b281f303dc07c813880e701cc04341cd8356073219ac1c70667079c0dc404380860222198c14101d6020a197c1510119) (ReplayFast.packedGroup 5 0x1ec00b802502a200e411a806902b20434084403980f6026c00280b9039200e418b4025802601ec02040138136004c01280c504fe04fc03f827a804b0314137401380f6005c0ec80a10436087c0a880d90026049c095800f004a088a020c017045200ac116403f81b2021201ac0170069007e00f82d3023e0b2200fc145003e0c2c0388302807702e4000403584ea0acc01582b4805f012c0ac402b823e06cc0eb8129010e014a010c03b03a20a8200bc0cb002d007e07881410105005e0108001802e0b84000802f007e0a0c1538057040e0b8c0a8802b0209000600b82e1002e0a9c01a82830002019416f4001802e00d414182c1054e081c053808105c605040a88129020a05ec044811303ae007c06a81b3000100d600b82e1002e0b0407482a7005e054402082e303be04a400980d505bd00be00b82e1002e08f401782c1054e01640248282805f005c06282e0805705040a881d503ae0ccc0d9832f011e0cc401581e0802f005c0088060802f029c008802f014e00d40398016806b029c0a8815703ba07340eb81b3006a044c0df807300be01540e7807900da01bc15c405f80be01e4036809d05d1017e05282f6806b0bc401a81d501260bba01ac333036e0b9a017c2ab055e053c017815703ba073403382a8805f04f41564017828200ba000c0f100be00d4041801700010186093806080ab0a2c02a82ea80df0374044406d85120114142406780aa01cc138402f827a0a2200ac01b037e00540338307056e00bc008830f061a022c027807a80cf00bc05c82b105da004417e804505f500be017801500820a0416682d7019e063416d80ad059d005616b801505b100be01782e501720c12017c06d005e019c176406d805e03b40b480a301720c3414a8307031e01c406480e50199019e146808d05f500be0df802e8057019c037802a800301b4000408b812e052c045407b8232042200ac015056205cc00ac07b05da0b1c00a80b1051901ee00a807b0166004405c80af050101ee00a807a8023066400840b381720b3203dc0b905020b3c09b807a816303540e240af85ba0b3c032c0d500c900be0a68049002a00ba04ac095062902ae159827502360ad200ac14d033e04640d0818b002a05b40c440a9817209c2053c00900bb055402e40a5858a051414540a181d2039c11a409f818a096a01dc03b03a502760a282c28073027401c803b04f502760dc821c8127048c0a140638006003a008c0d10022018c0ce4089828203ac009400981a206640cb8009002a00640c9819c800f001c044409182ba0672001c1bf0092000a043c13302090216094801280b3050402c40298282)) (q (ReplayFast.packedGroup 4 0x52407a800500b9007e07381d90052018c0028213003e0862018c00500b2027a014c1d901ce004a004c00900060012011c02300060014131825d042e095c1328151008d008e065800f024e00a401a81e303ae06cc0188051004500c6018824c806f005c002826101760852015c2550056097a01ac0cb0156063c15a402f823a05fc0c580910335008e0118286804f029c00dc01b0009009604080a68017087c139807f051d001600b8005029a002a010c13d003f054401f4013829e004a005c0d101fe05740054013824e01da002c1bf0042004c002804f004e054400b8025003d009e0098034804b06c4199808e8047000408f82ee8043004c13a8151000a013c047833303aa04141494013800a004c0a8804f011e0ccc0e38021026a0ccc0ea8151002e04141654021817204d400040138026005c010829d00560a8a010c03b005602e41564013800a013c0098151011e0ccc0e38135002e00ec13e4013815209ba002c01700f6004c01281410136001414f823705a20b240a8810f005d001603d8013004a026c00280170042054401c8037034e0c4c03e810f00b60c0c0138023057a026404a4039800a092c01e8316804300141158021062d0096009807b044209d404d8291027e01fc14340138026009402c80c1018a0a6a012c0130282) (q (ReplayFast.packedGroup 3 0x2fa011c001049100860008242803f0004127401d8002094200dc001048d0066000823a802f00041134015800208c2009c0010029002e0248337029a06b400e400980020132003c00100590016000825280070004016822f008a0922000c0170002006c00c4001800600040028025006d0016031814f0006012407a817f0302049c09d800102ae002c0ea81d7066606cc002803303c10016001824502420aca001c025004e0024001814d0196004c00280068027012400140098006032c021814d000a01d40a3806b0271000e01180e70006002400781db0025000e01180e7003e00a40018005006200ac01082588053) (ReplayFast.packedGroup 2 0x1070002015c00a8001000e0024006802e8003004c00580010026001408e818d002e007c0118003015a006a000c0130032005c000801f038a06fc00e400380220014001800e802b009400f8021017a0052000c001004e000406a80070045009e003801e800300040b440258002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok8983 : (runProg 5 (evenMask 217) (s8983,get4 s8983 0) p8983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h64 h80 h99 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u61 := (R (R (R (R Z6347 u16 16) u64 64) u80 80) u128 128)
  have u35 := (R (R (R (R (R Z7460 u16 16) u64 64) u80 80) u99 99) u128 128)
  have u55 := (R (R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119) u128 128)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u93 Z1583 93) 95) 127)
  have u91 := (R u127 (R u95 (R u93 Z1592 93) 95) 127)
  have u87 := (R u127 (R u95 (R u93 Z1594 93) 95) 127)
  have u79 := (R u127 (R u95 (R u93 Z1595 93) 95) 127)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s8983 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4318,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z565,Z5097,Z565,Z565⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5593 u91 91),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u126 Z2780 126)⟩,⟨⟨(R u65 Z126 65),(R Z4757 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1038 u88 88),(R Z5213 u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2237 u99 99) u111 111),(R (R Z7296 u16 16) u80 80),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z288,(R Z4820 u87 87),Z288,Z288⟩,⟨(R u24 Z1209 24),(R Z5418 u87 87),(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u45 Z2333 45),Z3566⟩,⟨⟨(R u24 Z369 24),Z4953,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1453,(R (R Z5510 u87 87) u96 96),Z1453,Z1453⟩,(R u113 Z2512 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4374 u87 87) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R (R Z5108 u87 87) u106 106),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,⟨(R (R (R u103 (R Z2028 u99 99) 103) u111 111) u119 119),(R Z5708 u96 96),(R (R (R u103 (R Z2028 u99 99) 103) u111 111) u119 119),(R (R (R u103 (R Z2028 u99 99) 103) u111 111) u119 119)⟩,(R (R u120 (R (R Z2891 u88 88) u119 119) 120) u128 128)⟩,⟨⟨Z189,(R Z4771 u79 79),Z189,Z189⟩,⟨(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z5223 u79 79) u87 87) u91 91),(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,⟨(R u60 Z2254 60),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3333⟩,⟨⟨Z297,(R Z4844 u91 91),Z297,Z297⟩,⟨(R u29 Z1255 29),(R Z5432 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u126 (R u109 Z2363 109) 126),Z3615⟩,⟨⟨(R u65 Z434 65),(R Z4980 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1502 29),(R (R Z5523 u87 87) u91 91),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2553 113),Z3990⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4526 u96 96) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5139 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2048,(R (R Z6716 u16 16) u80 80),Z2048,Z2048⟩,(R u126 Z2979 126)⟩,⟨⟨(R u65 Z233 65),Z4794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1154 24),(R (R Z5230 u79 79) u87 87),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R (R Z2291 u106 106) u124 124),Z3451⟩,⟨⟨Z308,Z4871,Z308,Z308⟩,⟨Z1414,(R Z5455 u96 96),Z1414,Z1414⟩,(R u45 Z2386 45),Z3715⟩,⟨⟨Z478,(R (R Z5059 u79 79) u87 87),Z478,Z478⟩,⟨(R u29 Z1508 29),(R (R Z5536 u87 87) u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u120 Z2667 120),(R Z4066 u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4744 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z930,Z5159,Z930,Z930⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z7071 u16 16) u80 80),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R u127 (R u123 Z3042 123) 127)⟩,⟨⟨Z262,Z4804,Z262,Z262⟩,⟨(R u24 Z1203 24),(R (R Z5328 u87 87) u91 91),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3460⟩,⟨⟨(R u24 Z356 24),(R Z4914 u106 106),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u60 Z1426 60),Z5476,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R Z2459 u16 16) u64 64),Z3762⟩,⟨⟨Z531,(R Z5067 u79 79),Z531,Z531⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5566 u87 87) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u126 (R u120 Z2771 120) 126),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4322 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z694 u13 13) u16 16),(R Z5102 u87 87),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5599 u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u120 Z2878 120)⟩,⟨⟨Z182,Z4758,Z182,Z182⟩,⟨(R u29 Z1044 29),(R (R Z5215 u79 79) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2243,(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),Z2243,Z2243⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨Z293,(R Z4821 u87 87),Z293,Z293⟩,⟨(R u24 Z1212 24),(R (R Z5419 u87 87) u91 91),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u45 Z2336 45),Z3589⟩,⟨⟨Z380,(R Z4955 u96 96),Z380,Z380⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R Z5514 u87 87) u106 106),(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,(R u113 Z2519 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4378 u87 87) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R Z5109 u87 87),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R (R (R u103 (R Z2029 u99 99) 103) u111 111) u119 119),(R (R Z5718 u96 96) u106 106),(R (R (R u103 (R Z2029 u99 99) 103) u111 111) u119 119),(R (R (R u103 (R Z2029 u99 99) 103) u111 111) u119 119)⟩,(R u123 (R u113 Z2921 113) 123)⟩,⟨⟨(R u1 Z195 1),(R (R Z4773 u79 79) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z5224 u79 79) u87 87) u96 96),(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,⟨(R u60 Z2259 60),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3339⟩,⟨⟨Z298,(R Z4850 u96 96),Z298,Z298⟩,⟨Z1307,(R Z5436 u106 106),Z1307,Z1307⟩,(R u109 Z2364 109),Z3618⟩,⟨⟨(R u65 Z441 65),(R (R Z4991 u91 91) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1503 29),(R (R Z5526 u87 87) u91 91),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2557 113),(R Z3994 u87 87)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4734 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5141 u96 96) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z6886 u16 16) u80 80),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u126 Z2990 126)⟩,⟨⟨Z247,(R Z4799 u87 87),Z247,Z247⟩,⟨(R u55 (R u24 Z1155 24) 55),(R (R Z5236 u79 79) u96 96),(R u55 (R u24 Z1155 24) 55),(R u55 (R u24 Z1155 24) 55)⟩,(R u45 Z2302 45),Z3452⟩,⟨⟨(R Z323 u39 39),(R Z4884 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u60 Z1417 60),(R (R Z5457 u96 96) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2395 45),Z3719⟩,⟨⟨Z497,(R Z5060 u79 79),Z497,Z497⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z5537 u87 87) u96 96),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,(R (R (R Z2731 u85 85) u119 119) u125 125),(R Z4074 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4751 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R (R Z5208 u79 79) u87 87),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u45 Z2084 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u123 (R Z3049 u91 91) 123) u124 124)⟩,⟨⟨Z263,Z4808,Z263,Z263⟩,⟨(R u24 Z1204 24),(R Z5335 u87 87),(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2329,Z3462⟩,⟨⟨Z357,(R Z4922 u79 79),Z357,Z357⟩,⟨(R u60 Z1429 60),(R Z5489 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3763⟩,⟨⟨Z536,(R Z5088 u87 87),Z536,Z536⟩,⟨Z1723,(R (R Z5567 u87 87) u106 106),Z1723,Z1723⟩,(R u120 Z2773 120),(R Z4258 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4326 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z695 u13 13) u16 16),(R (R Z5103 u87 87) u91 91),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R (R u103 (R Z2024 u99 99) 103) u111 111) u119 119),(R Z5603 u96 96),(R (R (R u103 (R Z2024 u99 99) 103) u111 111) u119 119),(R (R (R u103 (R Z2024 u99 99) 103) u111 111) u119 119)⟩,(R (R u120 (R (R Z2888 u88 88) u119 119) 120) u128 128)⟩,⟨⟨Z186,(R Z4761 u106 106),Z186,Z186⟩,⟨(R u24 Z1107 24),(R Z5217 u79 79),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u60 Z2245 60),(R (R Z7412 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3321⟩,⟨⟨Z295,(R Z4827 u96 96),Z295,Z295⟩,⟨(R u24 Z1215 24),(R Z5425 u87 87),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u45 Z2338 45),Z3593⟩,⟨⟨Z392,(R (R Z4968 u87 87) u96 96),Z392,Z392⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R Z5516 u87 87),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,(R u113 Z2521 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4514 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R Z5110 u87 87),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨Z2030,(R (R Z5733 u96 96) u106 106),Z2030,Z2030⟩,Z2946⟩,⟨⟨(R u65 Z221 65),(R (R Z4777 u79 79) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z5228 u79 79) u87 87) u106 106),(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,⟨(R u60 Z2261 60),(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3385⟩,⟨⟨Z299,(R (R Z4852 u96 96) u106 106),Z299,Z299⟩,⟨Z1330,Z5438,Z1330,Z1330⟩,(R u126 (R u109 Z2365 109) 126),Z3619⟩,⟨⟨Z466,(R Z5036 u106 106),Z466,Z466⟩,⟨(R u29 Z1505 29),(R (R Z5527 u87 87) u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u123 (R u113 Z2603 113) 123),(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,(R Z5143 u96 96),Z894,Z894⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z6932 u16 16) u80 80),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z255,Z4800,Z255,Z255⟩,⟨(R u55 (R u24 Z1158 24) 55),(R (R (R Z5261 u79 79) u96 96) u106 106),(R u55 (R u24 Z1158 24) 55),(R u55 (R u24 Z1158 24) 55)⟩,(R u109 Z2315 109),Z3454⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z4904 u79 79),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R u60 Z1420 60),(R Z5458 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,Z2435,Z3758⟩,⟨⟨(R Z509 u106 106),(R (R Z5062 u79 79) u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5552 u87 87) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u126 (R u120 Z2762 120) 126),(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4754 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,(R Z5209 u79 79),Z1035,Z1035⟩,⟨Z2159,(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),Z2159,Z2159⟩,(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z267,(R Z4813 u87 87),Z267,Z267⟩,⟨(R u24 Z1206 24),(R Z5364 u96 96),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u45 Z2330 45),Z3463⟩,⟨⟨Z360,(R (R Z4926 u79 79) u96 96),Z360,Z360⟩,⟨(R u60 Z1431 60),Z5494,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u113 Z2506 113),Z3764⟩,⟨⟨Z547,Z5089,Z547,Z547⟩,⟨Z1761,(R Z5572 u87 87),Z1761,Z1761⟩,(R u126 (R u120 Z2774 120) 126),(R Z4270 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4369 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R (R Z5104 u87 87) u96 96),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u111 111),(R (R Z5658 u91 91) u96 96),(R (R u103 (R Z2025 u99 99) 103) u111 111),(R (R u103 (R Z2025 u99 99) 103) u111 111)⟩,(R (R u120 (R (R Z2890 u88 88) u119 119) 120) u128 128)⟩,⟨⟨Z187,Z4763,Z187,Z187⟩,⟨(R u24 Z1108 24),(R (R Z5222 u79 79) u87 87),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u60 Z2248 60),(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3323⟩,⟨⟨Z296,Z4833,Z296,Z296⟩,⟨(R u24 Z1218 24),(R Z5426 u87 87),(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u126 (R u109 Z2358 109) 126),Z3614⟩,⟨⟨(R u1 Z408 1),(R Z4979 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),(R (R (R Z5521 u87 87) u91 91) u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2551 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4518 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z5118,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨Z2045,(R Z5738 u96 96),Z2045,Z2045⟩,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z227 65),(R Z4779 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1149 24),(R (R Z5229 u79 79) u87 87),(R u24 Z1149 24),(R u24 Z1149 24)⟩,Z2277,Z3427⟩,⟨⟨Z300,(R Z4854 u96 96),Z300,Z300⟩,⟨Z1349,(R Z5449 u91 91),Z1349,Z1349⟩,(R u45 Z2383 45),Z3620⟩,⟨⟨Z477,(R Z5058 u79 79),Z477,Z477⟩,⟨(R u29 Z1506 29),(R (R (R Z5535 u87 87) u96 96) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u123 (R u113 Z2616 113) 123),Z4062⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4740 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z920,(R Z5158 u106 106),Z920,Z920⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u127 (R u123 Z3037 123) 127)⟩,⟨⟨Z261,(R Z4802 u96 96),Z261,Z261⟩,⟨(R u24 Z1202 24),(R (R Z5263 u79 79) u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u109 Z2322 109),Z3458⟩,⟨⟨Z353,(R Z4910 u96 96),Z353,Z353⟩,⟨(R u60 Z1423 60),(R Z5459 u96 96),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R (R Z2458 u16 16) u64 64),Z3759⟩,⟨⟨Z518,(R Z5064 u79 79),Z518,Z518⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5553 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 Z2764 120),(R (R Z4198 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4755,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1036 u88 88),(R (R Z5211 u79 79) u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2212 u59 59),(R (R Z7294 u16 16) u80 80),(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z287,(R Z4817 u87 87),Z287,Z287⟩,⟨(R u24 Z1207 24),(R Z5368 u96 96),(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u45 Z2331 45),Z3467⟩,⟨⟨(R u24 Z363 24),(R (R Z4930 u79 79) u106 106),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u60 Z1432 60),(R (R Z5509 u87 87) u91 91),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2510 113),Z3823⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z5093,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨Z1860,(R (R Z5587 u91 91) u96 96),Z1860,Z1860⟩,(R u126 (R u120 Z2775 120) 126),(R Z4314 u87 87)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p8983 ok8983)
