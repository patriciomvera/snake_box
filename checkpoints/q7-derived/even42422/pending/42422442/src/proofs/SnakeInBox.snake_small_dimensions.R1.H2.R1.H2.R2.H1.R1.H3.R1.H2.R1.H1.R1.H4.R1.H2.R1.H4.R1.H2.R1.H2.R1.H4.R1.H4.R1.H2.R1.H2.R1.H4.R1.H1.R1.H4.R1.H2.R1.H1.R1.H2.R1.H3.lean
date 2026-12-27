import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s41215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244303) (lf 8707610877302113878028) (lf 57349)) (node (lf 7046766629) (lf 107214061174830) (lf 9076734941847163109446) (lf 7046766629)) (node (lf 57730333745221) (lf 7527091324072197799966) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 1144046255204073536) (lf 15503777959) (lf 15503777959))) (node (node (lf 13356032135) (lf 3539277) (lf 8560027921910960783380) (lf 13356032135)) (node (lf 131403519221931) (lf 117658683621440) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040845521) (lf 7896107275837910876200) (lf 16040845521) (lf 16040845521)) (node (lf 9298240007368016167084) (lf 1130533258372415502) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1204243) (lf 3375485) (lf 7231871364596804927524) (lf 1204243)) (node (lf 100617327796375) (lf 1135039055815114819) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 9298167914032467279916) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445818464107209818288) (lf 107760394633284) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14966841503) (lf 900827138461597726) (lf 8707908129171172032550) (lf 14966841503)) (node (lf 8523341871) (lf 1144014369366392848) (lf 8523341871) (lf 8523341871)) (node (lf 876645) (lf 8855337974269622157364) (lf 876645) (lf 876645)) (node (lf 2056315) (lf 7674584199774221926408) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335431) (lf 3195173) (lf 9076861010750892507148) (lf 1335431)) (node (lf 1044931881915957384) (lf 98960543318068) (lf 1107999865461997648) (lf 1044931881915957384)) (node (lf 128107132035269) (lf 9298059819944828796958) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241449) (lf 8855446073854818779212) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 3490139) (lf 140747421188116) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 139651063988288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418185) (lf 9372080988917983051816) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 1130512368188047382) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220741) (lf 94568939094032) (lf 1107982276363206692) (lf 1220741)) (node (lf 532535) (lf 1134993975837704208) (lf 532535) (lf 532535)) (node (lf 761939) (lf 7527091332868290822190) (lf 761939) (lf 761939)) (node (lf 1675407238955417652) (lf 138002668650576) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 29140078338053) (lf 783718705078321192) (lf 1098987172541661254) (lf 29140078338053)) (node (lf 1663171) (lf 1144026463994478608) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 9372026952319524274228) (lf 1925315) (lf 1925315)) (node (lf 1153060609606975724) (lf 7305793433487435923464) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4630683653) (lf 3522861) (lf 8781388847497343172622) (lf 4630683653)) (node (lf 59926403964941) (lf 1135014320561684532) (lf 140753461166168) (lf 59926403964941)) (node (lf 1663115) (lf 7895981175048344272936) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 1130481580922486792) (lf 1941613) (lf 1941613))) (node (node (lf 11610988677) (lf 3178857) (lf 7305658333195195957270) (lf 11610988677)) (node (lf 12282388627) (lf 1008918477656555596) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 8264952087519248678956) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 1130531060825522212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963857191810515078) (lf 112161125400592) (lf 1153030367264423972) (lf 963857191810515078)) (node (lf 1548467) (lf 94562295316496) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 7896125293534955274286) (lf 6510321741) (lf 6510321741)) (node (lf 16443547829) (lf 1130537662458789992) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412490009117514285188) (lf 783720904101576748) (lf 1071984266475061352) (lf 8412490009117514285188)) (node (lf 13758931077) (lf 9297915704756752678942) (lf 13758931077) (lf 13758931077)) (node (lf 6778560549) (lf 8265060179407863906358) (lf 6778560549) (lf 6778560549)) (node (lf 9445881521099733975230) (lf 1044909887320686600) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 9076734911060837531662) (lf 4764803079)) (node (lf 130304812884133) (lf 1080963977066709046) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 9371756729744811786280) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 1130485979237498892) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671480971) (lf 3482023) (lf 1153029266813255702) (lf 10671480971)) (node (lf 134702322458773) (lf 1080981569252753494) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443285653) (lf 1135001672419377196) (lf 16443285653) (lf 16443285653)) (node (lf 141303419363537) (lf 138001864065092) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 221203) (lf 139646432993296) (lf 9003074047650059616292) (lf 221203)) (node (lf 8389107757) (lf 819754091852234768) (lf 8389107757) (lf 8389107757)) (node (lf 2089183) (lf 7379517383576880857140) (lf 2089183) (lf 2089183)) (node (lf 140204310421687) (lf 639585919782993928) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100617059360903) (lf 1008900885470511148) (lf 1153035866970128452) (lf 100617059360903)) (node (lf 15503777927) (lf 7527055295275178770462) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 1080973869248479296) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 792716007184711692) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548871) (lf 3522833) (lf 1071953477733564428) (lf 548871)) (node (lf 92919941079177) (lf 1008901984982138926) (lf 1071965570348023878) (lf 92919941079177)) (node (lf 48933703852041) (lf 9297978755151535980574) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282160193960349040712) (lf 9298077857433082495048) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 4899086345) (lf 3359063) (lf 882802293920530452) (lf 4899086345)) (node (lf 105015240155279) (lf 123156241842240) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040681615) (lf 9371846801737359360040) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007367613317292) (lf 1130511268542185492) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 3506557) (lf 8560036937906308562980) (lf 12013707411)) (node (lf 135802505322663) (lf 1144046259834699888) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 9372080991117006307372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852679219) (lf 1130534361507938372) (lf 7852679219) (lf 7852679219))) (node (node (lf 303139) (lf 963857187447791646) (lf 1153052357631524902) (lf 303139)) (node (lf 17114325175) (lf 123151745286160) (lf 17114325175) (lf 17114325175)) (node (lf 942147) (lf 8265060178308352278580) (lf 942147) (lf 942147)) (node (lf 2072827) (lf 7305658325498614562824) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597579) (lf 3326245) (lf 7231799294908138962958) (lf 1597579)) (node (lf 7181033515) (lf 900818886352986164) (lf 9003056057440805912656) (lf 7181033515)) (node (lf 1044949476249747652) (lf 9298077834343338311710) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789159081) (lf 9372081008709192351820) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 909820592747806859) (lf 3408225) (lf 6125057705276382412822) (lf 909820592747806859)) (node (lf 132503030849705) (lf 963880284506996808) (lf 132503030849705) (lf 132503030849705)) (node (lf 62127843418129) (lf 7379481350381815316524) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 1130533258909286422) (lf 17114734831) (lf 17114734831))) (node (node (lf 5838725143) (lf 95668450738192) (lf 882795692824231972) (lf 5838725143)) (node (lf 434217) (lf 810740295393411088) (lf 434217) (lf 434217)) (node (lf 1007711) (lf 9297978763947629002798) (lf 1007711) (lf 1007711)) (node (lf 2007283) (lf 1130534362313244752) (lf 2007283) (lf 2007283))) (node (node (lf 88255274414891845003001860) (lf 107213658521640) (lf 1044949474571255888) (lf 88255274414891845003001860)) (node (lf 11953940561512800755778) (lf 1144031961552699408) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1597603) (lf 963870381587300406) (lf 1597603) (lf 1597603)) (node (lf 1139548161054703804) (lf 8707745983091911983112) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 7674593210272011567118) (lf 11074084997)) (node (lf 11068532857727317475340) (lf 100059853537315) (lf 9076861061328427384936) (lf 11068532857727317475340)) (node (lf 59928820162629) (lf 6715398561528040243240) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 1130494775062216712) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171471) (lf 3342697) (lf 891809493309505558) (lf 1171471)) (node (lf 1482805) (lf 1080976068271767619) (lf 1482805) (lf 1482805)) (node (lf 1080987069898653896) (lf 819749694476828716) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792662171752) (lf 140754334023716) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1543675913) (lf 117658683621392) (lf 9076734923155465437220) (lf 1543675913)) (node (lf 1564843) (lf 1080958476085461008) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 9371864819434403758126) (lf 6510338135) (lf 6510338135)) (node (lf 69826975031351) (lf 1130537662727225452) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30239724216359) (lf 819749701120606252) (lf 140753327489132) (lf 30239724216359)) (node (lf 12027736550504451858498) (lf 6715389548831227346974) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241445) (lf 8855401025763917086774) (lf 15638241445) (lf 15638241445)) (node (lf 141304359002353) (lf 8707908112678497615880) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 6051207677487115059220) (lf 2617434119)) (node (lf 8707655931444491223180) (lf 1135014320695902262) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 8264961092519480180776) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1130512367516958732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222791) (lf 3228021) (lf 936831191771381782) (lf 11745222791)) (node (lf 1098977826827436180) (lf 1144031964036055126) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134154513055892) (lf 8265042159511796252716) (lf 134154513055892) (lf 134154513055892)) (node (lf 132507057856721) (lf 138004279984232) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1548429) (lf 878296495940796446) (lf 1153052357497307172) (lf 1548429)) (node (lf 1548461) (lf 963869282075574288) (lf 1548461) (lf 1548461)) (node (lf 12986944728738600517712) (lf 9297978767246163886132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310192311) (lf 7674512142180183867400) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8486322024707362447522) (lf 1080971124496269356) (lf 1107993268392230980) (lf 8486322024707362447522)) (node (lf 48933166964805) (lf 9371729702649489375262) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 1008918473160097856) (lf 7986798663) (lf 7986798663)) (node (lf 3416479) (lf 1153003977374351372) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 1153029266142167052) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 1135002771931029550) (lf 9076861042636729712710) (lf 128104447402121)) (node (lf 99135754527523827993837576) (lf 963857187447767070) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13282160193960348811304) (lf 9298167929425630068808) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 92368171745412) (lf 3490135) (lf 7674728321559367811092) (lf 92368171745412)) (node (lf 131403384971407) (lf 131948912074816) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978771065159878) (lf 9298077839840896450600) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826572574823) (lf 1130531059751780372) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161436819) (lf 3408255) (lf 882802294994272292) (lf 14161436819)) (node (lf 1107989974220161174) (lf 756691601501437968) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108007568553853078) (lf 7527082325669036064814) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443662515) (lf 1130517868967493702) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351843) (lf 1080950779504255006) (lf 107763951403076) (lf 1351843)) (node (lf 1144019320927797406) (lf 918844280247222288) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1990885) (lf 8265105214304626065460) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 882802293115224072) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3260711) (lf 1153003977508569102) (lf 1089541)) (node (lf 15772000427) (lf 963869282075697204) (lf 1153051260938453072) (lf 15772000427)) (node (lf 1044949476249747592) (lf 9371909846634584522782) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960491) (lf 9372026971011221946454) (lf 7449960491) (lf 7449960491))) (node (node (lf 42334217707533) (lf 3514795) (lf 7674584207470803320854) (lf 42334217707533)) (node (lf 131953275027628) (lf 1135017065582231619) (lf 131953275027628) (lf 131953275027628)) (node (lf 62128917192721) (lf 8855220876281263800364) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485231) (lf 140754333909014) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488019) (lf 107214463729680) (lf 9002893903664964468772) (lf 100615985488019)) (node (lf 499755) (lf 918826688060915728) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 963865983540789294) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549861) (lf 138004279394392) (lf 16980549861) (lf 16980549861))) (node (node (lf 125905692598437) (lf 1008898686447255592) (lf 1107999869354557520) (lf 125905692598437)) (node (lf 11953940561512599404548) (lf 6346436652957855711262) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852597349) (lf 1144014369366474806) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902398014) (lf 891787498916200456) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 1044931880103510030) (lf 13221601413)) (node (lf 97318390292621) (lf 900819985864613942) (lf 9076870070726705397868) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 6715425583125804515368) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 1130517864806744072) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603750411) (lf 3244397) (lf 1062946279149895702) (lf 25840603750411)) (node (lf 64324987412501) (lf 1135019269370642508) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 8855256905078282829868) (lf 1990867) (lf 1990867)) (node (lf 1657386792527921232) (lf 1130517866820010022) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 5972877321) (lf 123158389325840) (lf 1071946878650351652) (lf 5972877321)) (node (lf 2056363) (lf 819750793317302288) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 9371909855430677545006) (lf 6376054815) (lf 6376054815)) (node (lf 16577880247) (lf 140754334629998) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811084653856798556166) (lf 107213926957100) (lf 891820484265033796) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 7895981169550786134046) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 9298167919530025418806) (lf 16443547845) (lf 16443547845)) (node (lf 17249050865) (lf 1153051256106614792) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 8707538824106122330132) (lf 10134560903)) (node (lf 1433647) (lf 109962102112320) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 900812289283194920) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091597) (lf 1130533258238197772) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361898509) (lf 3211639) (lf 9076734915458884042774) (lf 44531361898509)) (node (lf 3691405335) (lf 1080987063388209219) (lf 3691405335) (lf 3691405335)) (node (lf 48934106488855) (lf 8855355984270085161004) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057660081) (lf 138005085290612) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960965571011592206) (lf 810737553727979550) (lf 1062946280223637542) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 1144013269854748688) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 963869282075672628) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249001705) (lf 6124994647185017716744) (lf 17249001705) (lf 17249001705))) (node (node (lf 1384489) (lf 1144008874291871788) (lf 9076861041537218084932) (lf 1384489)) (node (lf 57729796874311) (lf 7527082316872943042590) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1008923970718318656) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 7305649320498383061004) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 1153035863212032012) (lf 1335429)) (node (lf 128104984289417) (lf 819754099167117364) (lf 1044949469739286608) (lf 128104984289417)) (node (lf 110514274869385) (lf 1144001175226941470) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 8265105227498765598796) (lf 15638257865) (lf 15638257865))) (node (node (lf 109962438189190) (lf 3359067) (lf 936830092259754004) (lf 109962438189190)) (node (lf 7010555477762724118670) (lf 138546787147840) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065127054) (lf 8855446054063609479208) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826438291503) (lf 1130493676490096662) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147925139) (lf 3539327) (lf 1044931881579905060) (lf 12147925139)) (node (lf 4362526773) (lf 819741997224149008) (lf 4362526773) (lf 4362526773)) (node (lf 5973401673) (lf 9297969756748374245422) (lf 5973401673) (lf 5973401673)) (node (lf 9224480056519836713138) (lf 1130534361642156102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351717) (lf 1144003926154002462) (lf 936857585956028486) (lf 1351717)) (node (lf 614467) (lf 1135017065582231568) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 8855446060660679245876) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675216444) (lf 1044931879700856840) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1409392645) (lf 3375405) (lf 7305649321597894688782) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 1008913530995081268) (lf 1099005860212703320) (lf 8633859947400709554314)) (node (lf 1679563) (lf 6641602578033813061672) (lf 1679563) (lf 1679563)) (node (lf 15906726059) (lf 9372081028500401651824) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797121270128132100) (lf 3228003) (lf 8781388851895389683734) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 1144024269602144328) (lf 3691421747) (lf 3691421747)) (node (lf 16174948557) (lf 810742495222071340) (lf 16174948557) (lf 16174948557)) (node (lf 16040911023) (lf 1130511269615927332) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532423) (lf 4496818192) (lf 891802892078989348) (lf 118208171532423)) (node (lf 1007679) (lf 1144006672784883728) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 1144009971319963694) (lf 1728715) (lf 1728715)) (node (lf 16443547829) (lf 138005219033176) (lf 16443547829) (lf 16443547829))) (node (node (lf 125906229502117) (lf 1134999473396146216) (lf 134152230699096) (lf 125906229502117)) (node (lf 15369576645) (lf 756691603112132638) (lf 15369576645) (lf 15369576645)) (node (lf 7315693637) (lf 8855337975369133785142) (lf 7315693637) (lf 7315693637)) (node (lf 141304358887615) (lf 936823495189987336) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1153029266276384782) (lf 1105927)) (node (lf 97318390243469) (lf 963870386754863158) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 7896017203845363302440) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930162339885) (lf 1130534357481406472) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9961448981879765196810) (lf 3285391) (lf 7674728322658879438870) (lf 9961448981879765196810)) (node (lf 64324987297813) (lf 1008923975214694486) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 918828887084367916) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107185) (lf 1130534359494672422) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 729109) (lf 138549404860432) (lf 8707908128071660404772) (lf 729109)) (node (lf 4362575917) (lf 963865983540641808) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 9298239972726016966702) (lf 17114603743) (lf 17114603743)) (node (lf 16577781975) (lf 792710509358055432) (lf 16577781975) (lf 16577781975))) (node (node (lf 96218610196615) (lf 918841537910636588) (lf 8560226106682844512324) (lf 96218610196615)) (node (lf 127008023060679) (lf 6641611579735509680158) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 9372080996614564446262) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 792711609138135052) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 7231862348601457147924) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 112161125400640) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027415695) (lf 1080956277062369320) (lf 14027415695) (lf 14027415695)) (node (lf 139104127590573) (lf 138000521609230) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035389073414974177288) (lf 3342711) (lf 9076861016248450646038) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 1144037461594194016) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 8855401020266358947884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419117745) (lf 17181925552) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12819095703) (lf 89620801388574) (lf 936839987864404006) (lf 12819095703)) (node (lf 4228309039) (lf 963870381587218448) (lf 4228309039) (lf 4228309039)) (node (lf 17248821471) (lf 1144013269854847028) (lf 17248821471) (lf 17248821471)) (node (lf 17181884660) (lf 675614716802023432) (lf 17181884660) (lf 17181884660))) (node (node (lf 2751782921) (lf 819750800632234030) (lf 936857580050448454) (lf 2751782921)) (node (lf 57729259986953) (lf 9297969747952281223198) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1080987063388209216) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 8781388846397831544844) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 882802293383659532) (lf 155653)) (node (lf 57727112224777) (lf 918829992434565166) (lf 1153035867104346182) (lf 57727112224777)) (node (lf 48933166948361) (lf 7896026205547059920926) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 1144052852273938496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1122313) (lf 3178833) (lf 8707601874500905631764) (lf 1122313)) (node (lf 105015240155303) (lf 117653516083264) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730767) (lf 8265042157312772997160) (lf 16040730767) (lf 16040730767)) (node (lf 8855504637150434525356) (lf 140754333843470) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1543675923) (lf 3391869) (lf 7305658340891777351716) (lf 1543675923)) (node (lf 135801968418983) (lf 1135039060579942512) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 9371954890327439704108) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445818464106941382832) (lf 138001863344196) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 999903581552427150) (lf 918823944785068062) (lf 1153049059096592422) (lf 999903581552427150)) (node (lf 8523341855) (lf 109955995140112) (lf 8523341855) (lf 8523341855)) (node (lf 942181) (lf 9298059832039456702516) (lf 942181) (lf 942181)) (node (lf 1024123) (lf 8707601867903835865096) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597575) (lf 3227941) (lf 1153051256375050252) (lf 1597575)) (node (lf 1044931881915941000) (lf 107214463828020) (lf 140751447720016) (lf 1044931881915941000)) (node (lf 114912455598217) (lf 9371846796239801221150) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 9371954907919625748556) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476770955) (lf 3539291) (lf 8707908119275567382548) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 918844280247222339) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388905489) (lf 6641611587432091074604) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735783) (lf 1130517865746268182) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1482901) (lf 94562496643088) (lf 140749300858916) (lf 1482901)) (node (lf 450601) (lf 1144001175226662928) (lf 450601) (lf 450601)) (node (lf 761931) (lf 7896026214343152943150) (lf 761931) (lf 761931)) (node (lf 1675403390463279156) (lf 1044949469739221019) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 55528894341157) (lf 810740302842593320) (lf 1107994371796418630) (lf 55528894341157)) (node (lf 1728707) (lf 1008923970718318608) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 9372080995515052818484) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345131196) (lf 7674728314962298044424) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 9002749776382260445198) (lf 4630814725)) (node (lf 59926403915789) (lf 1144013272338382900) (lf 140753863868504) (lf 59926403915789)) (node (lf 15772246155) (lf 8264916056523206393896) (lf 15772246155) (lf 15772246155)) (node (lf 62129722712141) (lf 1130484879457419272) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13758472325) (lf 3211625) (lf 7674593214670058078230) (lf 13758472325)) (node (lf 16308953267) (lf 1008918473160097859) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579145) (lf 8855247897879028072492) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 1130534359360454692) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870386419851410) (lf 112155286855696) (lf 936838888352776228) (lf 963870386419851410)) (node (lf 1548459) (lf 900814488306286608) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 8265060175009817395246) (lf 8389402717) (lf 8389402717)) (node (lf 2023543) (lf 1130538761970434152) (lf 2023543) (lf 2023543))) (node (node (lf 8412526037914533249156) (lf 783720897659125804) (lf 140753059053672) (lf 8412526037914533249156)) (node (lf 15369543813) (lf 9371702681051725103134) (lf 15369543813) (lf 15369543813)) (node (lf 15906709733) (lf 8855355989767643299894) (lf 15906709733) (lf 15906709733)) (node (lf 9445881521099197104318) (lf 1062924286098604040) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1543626759) (lf 3260741) (lf 8707908115977032499214) (lf 1543626759)) (node (lf 130303739076749) (lf 1080963973643788342) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 819747495453573160) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 1130493675819008012) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222795) (lf 3539313) (lf 7674737329858134196246) (lf 11745222795)) (node (lf 846776247694688404) (lf 1080981565829988419) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16376283332) (lf 1144008871808335916) (lf 16376283332) (lf 16376283332)) (node (lf 141303419363505) (lf 138001998282822) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 221195) (lf 139651063988240) (lf 9076861023945032040484) (lf 221195)) (node (lf 12685058221) (lf 98960341893136) (lf 12685058221) (lf 12685058221)) (node (lf 1826975) (lf 7527091336166825705524) (lf 1826975) (lf 1826975)) (node (lf 135805995245751) (lf 1152999579059339272) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 127005875364007) (lf 1008913530458210348) (lf 1044942872669519940) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 7895990176750040891422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 1135017065582231616) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 7231799293808627335180) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 1098975075497836556) (lf 155659)) (node (lf 128104447402149) (lf 1008913530592428078) (lf 140750776631366) (lf 128104447402149)) (node (lf 57729796874249) (lf 9371765731446508404766) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040680) (lf 8855401035659521736776) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 79791760605864921497911300) (lf 3408215) (lf 891809493175287828) (lf 79791760605864921497911300)) (node (lf 131404458762415) (lf 123151745310784) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845511) (lf 7896125290236420390952) (lf 16040845511) (lf 16040845511)) (node (lf 1957999) (lf 1130512368053829652) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3539325) (lf 8707610890496253411364) (lf 14161191059)) (node (lf 135801968320663) (lf 1144052854756982908) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 6715425586424339398702) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986896947) (lf 1130537660042870852) (lf 7986896947) (lf 7986896947))) (node (node (lf 319523) (lf 1008895937332641822) (lf 1153055656166457382) (lf 319523)) (node (lf 12819226783) (lf 131948912050192) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 8855355988668131672116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089211) (lf 747672310840082440) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335443) (lf 3162407) (lf 7305586271203111387150) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 918833285130780707) (lf 9076843033735778336848) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 9371864810638310735902) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638012073) (lf 8855446079352376918102) (lf 15638012073) (lf 15638012073))) (node (node (lf 1155085) (lf 3440993) (lf 792723704437309462) (lf 1155085)) (node (lf 132503030833321) (lf 1080973872671359048) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192777) (lf 7527055302971760164908) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 1130537656955863062) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838921751) (lf 98959536447504) (lf 8560172045895129923620) (lf 5838921751)) (node (lf 532521) (lf 819747494782369808) (lf 532521) (lf 532521)) (node (lf 778267) (lf 9371765740242601426990) (lf 778267) (lf 778267)) (node (lf 16443662517) (lf 1130537660848177232) (lf 16443662517) (lf 16443662517))) (node (node (lf 88255274414894044026257412) (lf 900812295390167080) (lf 1062963873080770640) (lf 88255274414894044026257412)) (node (lf 11953832472922519257092) (lf 1135039055815114768) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8929278100447367282850) (lf 1008906378532094006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089087) (lf 9076680864566774104072) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3473723) (lf 1153012773601722382) (lf 13221568645)) (node (lf 11068532865973856059404) (lf 100066497396790) (lf 1153051262549065832) (lf 11068532865973856059404)) (node (lf 44535388872717) (lf 783718698434543656) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564993069) (lf 138000521560072) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 17043571204107) (lf 3359083) (lf 936845489583292438) (lf 17043571204107)) (node (lf 3557187621) (lf 1080976073842098252) (lf 3557187621) (lf 3557187621)) (node (lf 1728595) (lf 7527091331768779194412) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 138000521805862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 188437) (lf 117653516083216) (lf 1153035864822644772) (lf 188437)) (node (lf 2056383) (lf 1135001672419213328) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 8265105211006091182126) (lf 8523620447) (lf 8523620447)) (node (lf 13798700558169410289718) (lf 140754334613612) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30239724199943) (lf 94562295316515) (lf 140753461706862) (lf 30239724199943)) (node (lf 12027664485213765386246) (lf 774706001621647390) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443613413) (lf 9298122883533751631926) (lf 16443613413) (lf 16443613413)) (node (lf 17249067249) (lf 1153049057083326472) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4764917767) (lf 3211591) (lf 792716007721582612) (lf 4764917767)) (node (lf 8707709976289488486540) (lf 1144014371850010678) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 8855256902879259574312) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104396091621) (lf 1130517865075179532) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745353871) (lf 3277173) (lf 8560226081394077073430) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 1144031961552699459) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16376168596) (lf 9298059827641410191404) (lf 16376168596) (lf 16376168596)) (node (lf 132507057856689) (lf 138004548419692) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12617678988) (lf 783715955963707422) (lf 882802295128490022) (lf 12617678988)) (node (lf 16980091053) (lf 1008905279020367888) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 9371765743541136310324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372058511608756486326) (lf 666607517547266056) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8486285992611741450374) (lf 1135001675037114412) (lf 140750642413636) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 6715425577628246376478) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1080976068271767616) (lf 7986798631) (lf 7986798631)) (node (lf 3449251) (lf 6125057699778824273932) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 891789697939456012) (lf 1106053)) (node (lf 97318121808009) (lf 1135014320159031342) (lf 1153051260267364422) (lf 97318121808009)) (node (lf 99135754527527676485861384) (lf 1008893184392560670) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960214593576) (lf 9371954905720602493000) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 109960357789828) (lf 3539287) (lf 882786896731209748) (lf 109960357789828)) (node (lf 105015105872015) (lf 131954482479168) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480043151502) (lf 9371864816135868874792) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856897071) (lf 1130537656821645332) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 945853788350218387) (lf 3441023) (lf 891809494249029668) (lf 945853788350218387)) (node (lf 1107986125593821334) (lf 774706000279355408) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798001593970114710) (lf 7896017207143898185774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 138001997561926) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368227) (lf 1134996726899245086) (lf 1044942877501489220) (lf 1368227)) (node (lf 175926223028284) (lf 963880277192015888) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 8855401024664405458996) (lf 1876163) (lf 1876163)) (node (lf 68727329366077) (lf 891809492369981448) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 872488965) (lf 3309863) (lf 6125057700878335901710) (lf 872488965)) (node (lf 11745452171) (lf 1008905279020367907) (lf 1153055658985029712) (lf 11745452171)) (node (lf 1044949476249731208) (lf 9298167906335885885470) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 109412288176133265261412394) (lf 9372081014206750490710) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 42334217674757) (lf 3539297) (lf 738672808166719510) (lf 42334217674757)) (node (lf 131953275027624) (lf 1135017070347386952) (lf 131953275027624) (lf 131953275027624)) (node (lf 12396716465226405969936) (lf 9297942734051098345516) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16040943791) (lf 1130494776941264932) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532435) (lf 100066497314832) (lf 9076680879959936892964) (lf 118208171532435)) (node (lf 499739) (lf 963862685005709328) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 1008901980485582894) (lf 1827027) (lf 1827027)) (node (lf 2072821) (lf 138004547862616) (lf 2072821) (lf 2072821))) (node (node (lf 99517145063557) (lf 1008913530189774888) (lf 140751448440912) (lf 99517145063557)) (node (lf 13758963909) (lf 6420223629252828135454) (lf 13758963909) (lf 13758963909)) (node (lf 7047258181) (lf 7527172402059630149686) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544365527102) (lf 8560181037701221892104) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 1071953477867782158) (lf 11074183301)) (node (lf 130304007577771) (lf 900827140072210486) (lf 1153056760375722092) (lf 130304007577771)) (node (lf 100344237589254090412032012) (lf 810740296198815784) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 137997836812296) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25840603750407) (lf 3162479) (lf 1071953478404653078) (lf 25840603750407)) (node (lf 3557072917) (lf 1144026466477916236) (lf 3557072917) (lf 3557072917)) (node (lf 1728659) (lf 9297978762848117375020) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 137999850078246) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 729111) (lf 131952334995472) (lf 1098968476817227812) (lf 729111)) (node (lf 1126004373065187498) (lf 95661806960656) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8523603999) (lf 8855446057362144362542) (lf 8523603999) (lf 8523603999)) (node (lf 17114783975) (lf 1130538762775740532) (lf 17114783975) (lf 17114783975))) (node (node (lf 88859811120682653817520134) (lf 900814488306286627) (lf 8560181070686570725444) (lf 88859811120682653817520134)) (node (lf 14430052551) (lf 8855211861385427648542) (lf 14430052551) (lf 14430052551)) (node (lf 16443547813) (lf 9371954895824997842998) (lf 16443547813) (lf 16443547813)) (node (lf 17249050849) (lf 1153052355618258952) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 1153003977911222292) (lf 11208302727)) (node (lf 61026049810447) (lf 109955995164736) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062963875027648652) (lf 918826688061112360) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139104396091565) (lf 1130537656284774412) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44531361898505) (lf 3228023) (lf 1153035863883120662) (lf 44531361898505)) (node (lf 3691307031) (lf 1080987068958376032) (lf 3691307031) (lf 3691307031)) (node (lf 65426915254295) (lf 9298077842039919706156) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419314385) (lf 135251742343195) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10551960982613777399830) (lf 810734798842003486) (lf 140749300875302) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 100059853537296) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401323098192) (lf 1008905279020466228) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17248985321) (lf 792716006916276232) (lf 17248985321) (lf 17248985321))) (node (node (lf 2751782949) (lf 1144008871808360492) (lf 1153051260133146692) (lf 2751782949)) (node (lf 44535120453641) (lf 7896017198347805163550) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1080981565829988416) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 738667310608580620) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1062926485121859596) (lf 1597573)) (node (lf 792726454291169416) (lf 819754092724666420) (lf 1062963868517204048) (lf 792726454291169416)) (node (lf 128107132035271) (lf 7527172388865490616350) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257833) (lf 8855401037858544992332) (lf 15638257833) (lf 15638257833))) (node (node (lf 109962438189188) (lf 3391835) (lf 8560226080294565445652) (lf 109962438189188)) (node (lf 8781505959783715651750) (lf 138551552344128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978770662473870) (lf 9298167911833444024360) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503521126143666995246) (lf 1130494776001740822) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1220755) (lf 89620801110032) (lf 1062946280089419812) (lf 1220755)) (node (lf 3691421737) (lf 86865713807376) (lf 3691421737) (lf 3691421737)) (node (lf 6510288969) (lf 9371756733043346669614) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 1130537660177088582) (lf 2007157) (lf 2007157))) (node (node (lf 29140078370853) (lf 1144001175226966046) (lf 108863463030854) (lf 29140078370853)) (node (lf 680003) (lf 963882476215304208) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 9298167918430513791028) (lf 1892547) (lf 1892547)) (node (lf 14020088513050138345532) (lf 1062946278210371592) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 7674584203072756809742) (lf 2483134469)) (node (lf 1417261) (lf 1080962874132160564) (lf 140753058463832) (lf 1417261)) (node (lf 15772262603) (lf 6715389554328785485864) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 138001863180315) (lf 16040943819) (lf 16040943819))) (node (node (lf 11610988683) (lf 3260771) (lf 9002749780780306956310) (lf 11610988683)) (node (lf 12282405043) (lf 963882476215304227) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 7379508371979579588652) (lf 15101206729) (lf 15101206729)) (node (lf 17114718383) (lf 1130512369127571492) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782210711) (lf 13086752784) (lf 8560181053094384680996) (lf 118209782210711)) (node (lf 417835) (lf 783720896249823248) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 7527172397661583638574) (lf 2056403) (lf 2056403)) (node (lf 2007221) (lf 17181925464) (lf 2007221) (lf 2007221))) (node (node (lf 125906229436549) (lf 1135014319756378152) (lf 135251742343256) (lf 125906229436549)) (node (lf 13490495621) (lf 7379454321087469649950) (lf 13490495621) (lf 13490495621)) (node (lf 7315693605) (lf 9298059833138968330294) (lf 7315693605) (lf 7315693605)) (node (lf 140204310388927) (lf 8560226073697495678984) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 7674737325460087685134) (lf 1006706695)) (node (lf 130304007577765) (lf 1008906383028650038) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 8264952085320225423400) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 1130537656016338952) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961448981879765196806) (lf 3375473) (lf 882787996242837526) (lf 9961448981879765196806)) (node (lf 99517816152213) (lf 1008923970718318659) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443400389) (lf 963864884029161516) (lf 16443400389) (lf 16443400389)) (node (lf 141303419363561) (lf 1130537658029604902) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 729097) (lf 138546787147792) (lf 8781695104366632828964) (lf 729097)) (node (lf 8389140541) (lf 1080959575597105168) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 9372026949020989390894) (lf 1827031) (lf 1827031)) (node (lf 16577781943) (lf 630578720528236552) (lf 16577781943) (lf 16577781943))) (node (node (lf 127005338443943) (lf 963864889196724268) (lf 8707800059272789360708) (lf 127005338443943)) (node (lf 118210990497927) (lf 6715398556030482104350) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 918844280247222336) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 7305649324896429572116) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 112155286855744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14966988999) (lf 1134999473396121640) (lf 14966988999) (lf 14966988999)) (node (lf 130307497500845) (lf 1130512367651176462) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023080250851340) (lf 3449251) (lf 1153051257046138902) (lf 1225023080250851340)) (node (lf 65424633258023) (lf 1144037459110920259) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 9298122878036193493036) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445818464107210014928) (lf 1130512371275055172) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14966579351) (lf 86865915412510) (lf 8560226090190170095654) (lf 14966579351)) (node (lf 4228309023) (lf 1008906378532012048) (lf 4228309023) (lf 4228309023)) (node (lf 17248821457) (lf 7527172400960118521908) (lf 17248821457) (lf 17248821457)) (node (lf 16510779624) (lf 8707538817509052563464) (lf 16510779624) (lf 16510779624))) (node (node (lf 7046766631) (lf 819750794189783086) (lf 8560226107782356140102) (lf 7046766631)) (node (lf 48933703852101) (lf 9371756724247253647390) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 1135030259721961536) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 9002749775282748817420) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548869) (lf 3408145) (lf 936845488912203788) (lf 548869)) (node (lf 7046766601) (lf 918829986596020270) (lf 1044943972181147718) (lf 7046766601)) (node (lf 57729259970569) (lf 8264961087021922041886) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 7896125307828606435400) (lf 1908841) (lf 1908841))) (node (node (lf 1140924421) (lf 3211601) (lf 8781388850795878055956) (lf 1140924421)) (node (lf 97318524477583) (lf 117660831105088) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040681671) (lf 8855337967672552390696) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368015970476) (lf 1130485979774369812) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3422740499) (lf 3416479) (lf 7674593222366639472676) (lf 3422740499)) (node (lf 135801968418967) (lf 1144046257687216240) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068439) (lf 9298239971626505338924) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445818463007429755056) (lf 1130531062973005892) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1843359) (lf 918821190502998046) (lf 9076861025044543668262) (lf 1843359)) (node (lf 12819292335) (lf 112155286831120) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 9371846808334429126708) (lf 827459) (lf 827459)) (node (lf 1040507) (lf 1153011673687425032) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1204363) (lf 3260709) (lf 6051198666989325418510) (lf 1204363)) (node (lf 1400875) (lf 900818886352863267) (lf 8707908152260916215888) (lf 1400875)) (node (lf 128106595131529) (lf 7896125284738862252062) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 9298239989218691383372) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476787339) (lf 3318163) (lf 1153049057888632852) (lf 11476787339)) (node (lf 97318524526761) (lf 918844288233209928) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192781) (lf 6715398563727063498796) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 137998776336406) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 107213926793232) (lf 7305793448880598712356) (lf 1237015)) (node (lf 4362510377) (lf 774711497837576208) (lf 4362510377) (lf 4362510377)) (node (lf 761883) (lf 8264961095818015064110) (lf 761883) (lf 761883)) (node (lf 1675407238955302964) (lf 1130531063778312272) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 88255274414894044227608610) (lf 819747502097350696) (lf 140750777352262) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 1080981565829988368) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 900819985864589366) (lf 1990851) (lf 1990851)) (node (lf 1153060609606975676) (lf 882780299661443080) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 9076536752677232869390) (lf 9463472261)) (node (lf 11068316684945203691532) (lf 1144013269854871604) (lf 8781713156148537688168) (lf 11068316684945203691532)) (node (lf 1679437) (lf 9297933724652820332584) (lf 1679437) (lf 1679437)) (node (lf 62129722712109) (lf 1130485978969063432) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13758734477) (lf 3228009) (lf 1153012774138593302) (lf 13758734477)) (node (lf 16308920467) (lf 1008918479804039244) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353741) (lf 9297969755648862617644) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 1130537657895387172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870385950048390) (lf 112163272884240) (lf 8560226089090658467876) (lf 963870385950048390)) (node (lf 2056381) (lf 963864884028997648) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 8855355985369596788782) (lf 8389369933) (lf 8389369933)) (node (lf 69826975260759) (lf 140754334580840) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8412526040113556504708) (lf 878297596391964716) (lf 1071986465498316908) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 6420241643651337650206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 9298077847537477845046) (lf 16443580645) (lf 16443580645)) (node (lf 9408965512754617893054) (lf 1107960283043397640) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 9076861011850404134926) (lf 2617368583)) (node (lf 6936768500368374268044) (lf 1135007172595253302) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 7379517376979811090472) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 138000521592844) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911367) (lf 3178869) (lf 891795195497594902) (lf 96217938911367)) (node (lf 1098981675319574692) (lf 1135024764781297750) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14094467220) (lf 7527172396562072010796) (lf 14094467220) (lf 14094467220)) (node (lf 132507191877809) (lf 138002669371472) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220749) (lf 756694358199435294) (lf 1153051257985663012) (lf 1220749)) (node (lf 1548469) (lf 900818886352863248) (lf 1548469) (lf 1548469)) (node (lf 17114587295) (lf 8264961099116549947444) (lf 17114587295) (lf 17114587295)) (node (lf 140204310323415) (lf 5534689829625983565832) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 127005338427527) (lf 1080958479508570156) (lf 1062957271447437380) (lf 127005338427527)) (node (lf 1646665) (lf 8855220868584682405918) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1144024264971190336) (lf 7449927751) (lf 7449927751)) (node (lf 3326211) (lf 7674521151578461880332) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548875) (lf 3326231) (lf 140749300662284) (lf 548875)) (node (lf 97318121824393) (lf 1080959575597277230) (lf 8781695123058330501190) (lf 97318121824393)) (node (lf 57730333745161) (lf 900806791725056030) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807456308923179341512744) (lf 9298122893429356281928) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261111943) (lf 3424599) (lf 96766956077076) (lf 110512261111943)) (node (lf 131403519221903) (lf 123158389325888) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966907023) (lf 8265060171711282511912) (lf 14966907023) (lf 14966907023)) (node (lf 69826572574827) (lf 1130517865612050452) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 3359103) (lf 9002758795676143108132) (lf 12013723795)) (node (lf 855784546461073558) (lf 1144052852273938499) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108007568553951382) (lf 810743594733699118) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577896691) (lf 1130538759554515012) (lf 16577896691) (lf 16577896691))) (node (node (lf 352291) (lf 1008913529518686238) (lf 891820490170613828) (lf 352291)) (node (lf 17114325167) (lf 138546787123216) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 9298077846437966217268) (lf 1892581) (lf 1892581)) (node (lf 2056435) (lf 8707610875103090622472) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597587) (lf 3211559) (lf 7674521152677973508110) (lf 1597587)) (node (lf 11745468587) (lf 918833285130903604) (lf 1153049061915164752) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 8855401012569777553438) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 9371954913417183887446) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 24740152582149) (lf 3473761) (lf 7231862349700968775702) (lf 24740152582149)) (node (lf 97318457409704) (lf 1080973869248479299) (lf 97318457409704) (lf 97318457409704)) (node (lf 53331750363153) (lf 7895990184446622285868) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194287) (lf 1130538756467507222) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832447049751) (lf 98966985670672) (lf 8707745998485074772004) (lf 47832447049751)) (node (lf 516157) (lf 92363272028176) (lf 516157) (lf 516157)) (node (lf 680011) (lf 900815587818078254) (lf 680011) (lf 680011)) (node (lf 16980549875) (lf 1130538760359821392) (lf 16980549875) (lf 16980549875))) (node (node (lf 99517413531813) (lf 918826693899681832) (lf 1071971072335528016) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 1144046255204073488) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1080963973643763766) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902529118) (lf 1153029265873731592) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 936845489046421518) (lf 10000375941)) (node (lf 11068532865973856010252) (lf 100060054945846) (lf 1153052362060709992) (lf 11068532865973856010252)) (node (lf 59928820162573) (lf 7895990182247599030312) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722662957) (lf 1130511267736879112) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 25839664226311) (lf 3178861) (lf 96767090294806) (lf 25839664226311)) (node (lf 7852171315) (lf 1135019267223158860) (lf 7852171315) (lf 7852171315)) (node (lf 7718232147) (lf 7896026213243641315372) (lf 7718232147) (lf 7718232147)) (node (lf 1657386792662171728) (lf 1130511269750145062) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5972877333) (lf 123156241842192) (lf 1044925280483475492) (lf 5972877333)) (node (lf 1466539) (lf 1144008871808172048) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 8855401021365870575662) (lf 6510338079) (lf 6510338079)) (node (lf 17114783987) (lf 1130537662861443182) (lf 17114783987) (lf 17114783987))) (node (node (lf 56628540203047) (lf 94568939257900) (lf 140753864360052) (lf 56628540203047)) (node (lf 12027736542807803314182) (lf 7379472335485979164702) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 9371909859828724056118) (lf 15906676933) (lf 15906676933)) (node (lf 17249067233) (lf 9003074032256896827400) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 7674521155976508391444) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 1144014369366499382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 9297978760649094119464) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507057823949) (lf 137998105247756) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 783713206178758790) (lf 3309941) (lf 8707800033984021921814) (lf 783713206178758790)) (node (lf 1098981675319459988) (lf 1144031966183538774) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1761367) (lf 9371846803936382615596) (lf 1761367) (lf 1761367)) (node (lf 141303419347153) (lf 130853695766555) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302559) (lf 783713201077731358) (lf 936845490657034278) (lf 1302559)) (node (lf 2072765) (lf 1080962874132037648) (lf 2072765) (lf 2072765)) (node (lf 1585320401457348696) (lf 900818886352961588) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249001717) (lf 8707529810309797806088) (lf 17249001717) (lf 17249001717))) (node (node (lf 8486322021408760414342) (lf 1135001672419401772) (lf 9003056050843736145988) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 810734798640676894) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1135019264605519936) (lf 6912794663) (lf 6912794663)) (node (lf 3482023) (lf 792723703766220812) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 936825694213242892) (lf 1138821)) (node (lf 128104984289445) (lf 1144009973803499566) (lf 1153052359779008582) (lf 128104984289445)) (node (lf 114912455614661) (lf 1080950779504230430) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145191) (lf 9298239987019668127816) (lf 16175145191) (lf 16175145191))) (node (node (lf 900812293645844612) (lf 3211609) (lf 1153029266679037972) (lf 900812293645844612)) (node (lf 131404458746023) (lf 138546787123235) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071971074081079438) (lf 9298122875837170237480) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 69826572574767) (lf 1130538756333289492) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1220629) (lf 3473791) (lf 936845490522816548) (lf 1220629)) (node (lf 1107989974220062870) (lf 783713199668314128) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348809) (lf 8264952088618760306734) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880243) (lf 1130531063107223622) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400995) (lf 1134993975838007326) (lf 1062957276011003972) (lf 1400995)) (node (lf 565315) (lf 1008916274136809488) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 9298122882434240004148) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347548) (lf 936845488643768328) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 792723703900438542) (lf 2483101701)) (node (lf 15772016811) (lf 1008905283517022260) (lf 1062977062656868440) (lf 15772016811)) (node (lf 1663051) (lf 9298239963929923944478) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 9298240000213807661152) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797105876965343236) (lf 3162467) (lf 8560027923010472411158) (lf 9887797105876965343236)) (node (lf 131953275011240) (lf 1144024267454660680) (lf 131953275011240) (lf 131953275011240)) (node (lf 14027432137) (lf 9371729710346070769708) (lf 14027432137) (lf 14027432137)) (node (lf 17114718439) (lf 96768029392923) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782145171) (lf 100060054863888) (lf 1153029267752779812) (lf 118209782145171)) (node (lf 516139) (lf 1080956277062172688) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 1080959575597252654) (lf 1827019) (lf 1827019)) (node (lf 16980549813) (lf 138004682096728) (lf 16980549813) (lf 16980549813))) (node (node (lf 125906229469349) (lf 1080956280485314600) (lf 127555160834136) (lf 125906229469349)) (node (lf 125907840344261) (lf 6641584558137745408030) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 7896107283534492270646) (lf 7047258149) (lf 7047258149)) (node (lf 141304358953199) (lf 8707754990291166740488) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 140749300678670) (lf 13221666949)) (node (lf 95119232770189) (lf 918834390481076278) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827885064449117683724) (lf 7379508369780556333096) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792429645) (lf 1130531058946473992) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9961376916589078724614) (lf 3211631) (lf 1107982275423682582) (lf 9961376916589078724614)) (node (lf 7852171301) (lf 1144026463994478659) (lf 7852171301) (lf 7852171301)) (node (lf 16309215443) (lf 9371765739143089799212) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 1130531060959739942) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 172041) (lf 131948912074768) (lf 1107975676206186532) (lf 172041)) (node (lf 1548349) (lf 900815587817930768) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 9298167915131978907694) (lf 15101321431) (lf 15101321431)) (node (lf 17114783959) (lf 140754334679156) (lf 17114783959) (lf 17114783959))) (node (node (lf 88859811120685952352403462) (lf 900827139401121836) (lf 1153030369411907652) (lf 88859811120685952352403462)) (node (lf 15503794375) (lf 9297933719155262193694) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 9298239977124063477814) (lf 15369543845) (lf 15369543845)) (node (lf 17248952545) (lf 1153055654153191432) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355786375) (lf 3375433) (lf 6125057704176870785044) (lf 13355786375)) (node (lf 61026049777679) (lf 109964249595968) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415751) (lf 963862685005905960) (lf 14027415751) (lf 14027415751)) (node (lf 132507057627309) (lf 140754333827084) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361882121) (lf 3252619) (lf 140747555405846) (lf 44531361882121)) (node (lf 7986405415) (lf 1135030262339436640) (lf 7986405415) (lf 7986405415)) (node (lf 65426780905495) (lf 9371864818334892130348) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419314353) (lf 138005219508342) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10551960982613777399822) (lf 819744752982736926) (lf 1153029267886997542) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 900819985864507408) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 1080962874132135988) (lf 141302345490641) (lf 141302345490641)) (node (lf 140753999134952) (lf 7305586267904576503816) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 22542605918217) (lf 1144021519279570988) (lf 1153052359644790852) (lf 22542605918217)) (node (lf 57730333745223) (lf 8264952079822667284510) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 1135024762163740736) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 8560027917512914272268) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 140746884317196) (lf 1138823)) (node (lf 1044931881915957412) (lf 98960341893155) (lf 1071971067906162768) (lf 1044931881915957412)) (node (lf 114912455614601) (lf 7896107270340352737310) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145189) (lf 9298122895628379537484) (lf 16175145189) (lf 16175145189))) (node (node (lf 1138699) (lf 3440987) (lf 8707800032884510294036) (lf 1138699)) (node (lf 8781442908838841073806) (lf 139648916504640) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 9371954888128416448552) (lf 1712209) (lf 1712209)) (node (lf 13503584176538450182190) (lf 138000521674774) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12147925139) (lf 86865915133968) (lf 1071953479344177188) (lf 12147925139)) (node (lf 450613) (lf 900806791724777488) (lf 450613) (lf 450613)) (node (lf 1549291054346977352) (lf 819750793988456494) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 68727329415221) (lf 1130538759688732742) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 24741763391493) (lf 1144021518340046878) (lf 1044943977013116998) (lf 24741763391493)) (node (lf 1614019) (lf 1080976068271767568) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 9371954894725486215220) (lf 1892515) (lf 1892515)) (node (lf 114852565098911132447113276) (lf 1098975075229401096) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 738668410120208398) (lf 4630618117)) (node (lf 24741897609229) (lf 1135006073083625524) (lf 1108015258624950360) (lf 24741897609229)) (node (lf 13758980235) (lf 774711499179786280) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 16845045787) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758472331) (lf 3309923) (lf 9076536757075279380502) (lf 13758472331)) (node (lf 12148170899) (lf 963882481382768716) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 7527082324569524437036) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762366017710) (lf 1130517866685792292) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782145159) (lf 109955995164688) (lf 8707755005684329529380) (lf 118209782145159)) (node (lf 94905178124558540946620442) (lf 810742494416699408) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 7896107279136445759534) (lf 2056395) (lf 2056395)) (node (lf 16980549861) (lf 1130533264412213352) (lf 16980549861) (lf 16980549861))) (node (node (lf 6641602578041397330052) (lf 1144006675268616232) (lf 17181311064) (lf 6641602578041397330052)) (node (lf 125907571875973) (lf 7527028273677414498334) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 9371846809433940754486) (lf 7852564549) (lf 7852564549)) (node (lf 9445881521099734106334) (lf 8707800026287440527368) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 936826793724870670) (lf 1543577607)) (node (lf 103915728511117) (lf 1008906378532118582) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323595) (lf 8855247895680004816936) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016382146554406048989228) (lf 1130538755527983112) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961448981879698046982) (lf 3408241) (lf 8560172038198548529174) (lf 9961448981879698046982)) (node (lf 134702322573461) (lf 1008923977362178134) (lf 134702322573461) (lf 134702322573461)) (node (lf 14161584277) (lf 1008900880973955116) (lf 14161584277) (lf 14161584277)) (node (lf 132507192074449) (lf 1130538757541249062) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261056275651919880) (lf 138551552344080) (lf 9076843009546522525732) (lf 1261056275651919880)) (node (lf 4094074925) (lf 1135002771930857488) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 9372080992216517935150) (lf 17114587351) (lf 17114587351)) (node (lf 16577650871) (lf 1152998479547695112) (lf 16577650871) (lf 16577650871))) (node (node (lf 100616656707719) (lf 963864884029186092) (lf 9002947964452679057476) (lf 100616656707719)) (node (lf 15503909063) (lf 783713200876404766) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 963880277192015936) (lf 7986815079) (lf 7986815079)) (node (lf 3195139) (lf 7674512144379207122956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 7674584206371291693076) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 112163272884288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040730823) (lf 1144006672785080360) (lf 16040730823) (lf 16040730823)) (node (lf 139104127393965) (lf 1130517865209397262) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1225023080250851336) (lf 3187075) (lf 1153052356557783062) (lf 1225023080250851336)) (node (lf 65424633258007) (lf 1144037463741677664) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 9371909854331165917228) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445818464107210014896) (lf 1130517868833275972) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12819095695) (lf 107212987432990) (lf 1153035864956862502) (lf 12819095695)) (node (lf 8523341879) (lf 1080963973643681808) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668560) (lf 7896107282434980642868) (lf 140752589668560) (lf 140752589668560)) (node (lf 17181884648) (lf 1153003977105915912) (lf 17181884648) (lf 17181884648))) (node (node (lf 57727112241161) (lf 95668450885678) (lf 8707800060372300988486) (lf 57727112241161)) (node (lf 57729796874309) (lf 819741997895434270) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1144037459110920256) (lf 16577781959) (lf 16577781959)) (node (lf 3162383) (lf 9076536751577721241612) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3457297) (lf 96766419206156) (lf 90119)) (node (lf 97318121824421) (lf 963865983540813870) (lf 1062958370959065158) (lf 97318121824421)) (node (lf 57730333810761) (lf 8855256897381701435422) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129453998121) (lf 8855355999663247949896) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2751602697) (lf 3244369) (lf 1153011674492731412) (lf 2751602697)) (node (lf 131403519221927) (lf 123151745286179) (lf 131403519221927) (lf 131403519221927)) (node (lf 13624729743) (lf 9298059825442386935848) (lf 13624729743) (lf 13624729743)) (node (lf 9298226494919463764140) (lf 1130493676355878932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 3473789) (lf 747687704002871332) (lf 10134659219)) (node (lf 105015642742935) (lf 1144046255204073539) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 9372026947921477763116) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 1130533261996294212) (lf 7986913395) (lf 7986913395))) (node (node (lf 1835166) (lf 963859941058854942) (lf 1153051258119880742) (lf 1835166)) (node (lf 12819292319) (lf 117653516058640) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 7896125296833490157620) (lf 843843) (lf 843843)) (node (lf 1007723) (lf 792724803009429512) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1335435) (lf 3309861) (lf 6051207674188580175886) (lf 1335435)) (node (lf 3154485291) (lf 900818892459933748) (lf 8781695128555888640080) (lf 3154485291)) (node (lf 128107132035209) (lf 8855355976573503766558) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145129) (lf 9372026965513663807564) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624270987) (lf 3375457) (lf 9076861015148939018260) (lf 13624270987)) (node (lf 132503030849709) (lf 963880277192015939) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395921) (lf 783720897457799212) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058031) (lf 1130531059885998102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3691241495) (lf 95660598910992) (lf 7674728330355460833316) (lf 3691241495)) (node (lf 532533) (lf 783718697226534928) (lf 532533) (lf 532533)) (node (lf 778315) (lf 8855256906177794457646) (lf 778315) (lf 778315)) (node (lf 16980549875) (lf 1130533262801600592) (lf 16980549875) (lf 16980549875))) (node (node (lf 88255274378863047984037892) (lf 92369916002344) (lf 114361021169744) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 1135024762163740688) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990819) (lf 918834384642506806) (lf 1990819) (lf 1990819)) (node (lf 1153060609606910140) (lf 8560172030501967134728) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 1153011674090078222) (lf 10000343173)) (node (lf 11068532865973856059428) (lf 1144021519816441908) (lf 9003074085033454960744) (lf 11068532865973856059428)) (node (lf 59928820162635) (lf 9371720700947792756776) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792478797) (lf 1130493675550572552) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891447050372) (lf 3309929) (lf 882802294054748182) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 1080976071694614604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353737) (lf 9371756731943835041836) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 1130538757407031332) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870386419851398) (lf 117653515821072) (lf 9002947946860493013028) (lf 963870386419851398)) (node (lf 1564851) (lf 1008900880973791248) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 9298077843139431333934) (lf 1826911) (lf 1826911)) (node (lf 69826975162455) (lf 1130534364192292972) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1368103) (lf 810742495423397932) (lf 1108015262517346412) (lf 1368103)) (node (lf 1630279) (lf 6641602572536254922782) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 9371864823832450269238) (lf 15638241477) (lf 15638241477)) (node (lf 17249067261) (lf 140746615881736) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 1153051256509267982) (lf 4764852231)) (node (lf 8707709976289488486564) (lf 1135007169977540662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 7527091329569755938856) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 1130511268005314572) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671480967) (lf 3195253) (lf 1153030366324899862) (lf 10671480967)) (node (lf 1098981675319574676) (lf 1135024762163740739) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16376283284) (lf 7896107278036934131756) (lf 16376283284) (lf 16376283284)) (node (lf 141303419347177) (lf 16845766744) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1548437) (lf 774708756708950046) (lf 9076870031144286797860) (lf 1548437)) (node (lf 16980091061) (lf 918833285130780688) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 8855256909476329340980) (lf 1843297) (lf 1843297)) (node (lf 140204310323383) (lf 792714907404632072) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6715398561535624495238) (lf 1080958476085649452) (lf 1098986069003272260) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 9297942726354516951070) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 963882476215304256) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 8559964867118130970636) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3375385) (lf 882782498684698636) (lf 548883)) (node (lf 128104984289447) (lf 1135002774548742190) (lf 1153049061244076102) (lf 128104984289447)) (node (lf 99135164195684672269221896) (lf 918821190502973470) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282128667113555558440) (lf 9371909869724328706120) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110512261111941) (lf 3473751) (lf 140749300727828) (lf 110512261111941)) (node (lf 131403384971431) (lf 131952334995520) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040648847) (lf 8855355982071061905448) (lf 16040648847) (lf 16040648847)) (node (lf 62129856929839) (lf 137998642118676) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161207443) (lf 3383707) (lf 1153012775078117412) (lf 14161207443)) (node (lf 1107989974220161190) (lf 1144052856904466556) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108003719927611542) (lf 7379508373079091216430) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443662547) (lf 140754334285892) (lf 16443662547) (lf 16443662547))) (node (node (lf 417827) (lf 1080953531370700830) (lf 936856486444400708) (lf 417827)) (node (lf 17114325151) (lf 139646432968720) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 9371864822732938641460) (lf 1925349) (lf 1925349)) (node (lf 2056427) (lf 1153012773199069192) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 675618015336906766) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 963869287243235380) (lf 9076861048134287851600) (lf 11611234443)) (node (lf 1044945627757707400) (lf 9298122870339612098590) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 9298239994716249522262) (lf 7449976939) (lf 7449976939))) (node (node (lf 42332338626565) (lf 3490145) (lf 7305649325995941199894) (lf 42332338626565)) (node (lf 1080961229026328744) (lf 1080973874818842696) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62127843385361) (lf 8264925065921484406828) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718443) (lf 140747554906134) (lf 17114718443) (lf 17114718443))) (node (node (lf 84023517546408279781031942) (lf 98960543219728) (lf 8781532974780047196196) (lf 84023517546408279781031942)) (node (lf 499763) (lf 900812289282998288) (lf 499763) (lf 499763)) (node (lf 614427) (lf 918829986595995694) (lf 614427) (lf 614427)) (node (lf 16443662517) (lf 140754334384208) (lf 16443662517) (lf 16443662517))) (node (node (lf 95119098552453) (lf 963862690173468712) (lf 1098992670099800144) (lf 95119098552453)) (node (lf 11953940559313576148996) (lf 1144052852273938448) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 1135007169977516086) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902529086) (lf 7674737322161552801800) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 96766553423886) (lf 11074117765)) (node (lf 97318390292645) (lf 107214598045750) (lf 1153055660595642472) (lf 97318390292645)) (node (lf 59928551661581) (lf 8264925063722461151272) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1130512367248523272) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25840603766799) (lf 3195245) (lf 1044931880640380950) (lf 25840603766799)) (node (lf 64324987412517) (lf 1135019264605519939) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761491) (lf 8264961094718503436332) (lf 1761491) (lf 1761491)) (node (lf 1657386792662138960) (lf 1130512369261789222) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 188425) (lf 123151745310736) (lf 1062939679261392932) (lf 188425)) (node (lf 2056371) (lf 810743593928343568) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 9298122879135705120814) (lf 8523604055) (lf 8523604055)) (node (lf 16577880279) (lf 1130538762373087342) (lf 16577880279) (lf 16577880279))) (node (node (lf 88859811120685952419553314) (lf 94562496806956) (lf 7674737355146901635140) (lf 88859811120685952419553314)) (node (lf 98531217821732469624815622) (lf 7527046288075924013086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 8855446061760190873654) (lf 15906676901) (lf 15906676901)) (node (lf 141304358904033) (lf 9076861008551869251592) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9597689991) (lf 3260743) (lf 675621313871790100) (lf 9597689991)) (node (lf 8707709976289488437388) (lf 1144021519950659638) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 9371765736944066543656) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507057823917) (lf 1130531059214909452) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9346855575561) (lf 3162487) (lf 9002947939163911618582) (lf 9346855575561)) (node (lf 1499191) (lf 1080987066810892384) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 7896125292435443646508) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419347121) (lf 138004682637422) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10551816850382935736334) (lf 878297595452440606) (lf 1044931881714122790) (lf 10551816850382935736334)) (node (lf 1564735) (lf 1135006070465789968) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 918833285130879028) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16577896681) (lf 1153002877594271752) (lf 16577896681) (lf 16577896681))) (node (node (lf 8486322024707295297670) (lf 1135014320024813612) (lf 1153049061109858372) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 7379508364282998194206) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 1144026463994478656) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 7231862344203410636812) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 8707800028486463782924) (lf 1204357)) (node (lf 128104447385737) (lf 1144021519413788718) (lf 1153055658313941062) (lf 128104447385737)) (node (lf 128106595147973) (lf 1134993975837982750) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 9372081006510169096264) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900812293645844612) (lf 3277145) (lf 891794095985967124) (lf 900812293645844612)) (node (lf 131403384938639) (lf 138549404860480) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065159822) (lf 9371909852132142661672) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826438324271) (lf 140754333892628) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1243022085866012676) (lf 3506559) (lf 96768029818916) (lf 1243022085866012676)) (node (lf 9076653868811560468630) (lf 810734797835190288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 8855247898978539700270) (lf 6510288983) (lf 6510288983)) (node (lf 16309182643) (lf 1130533262130511942) (lf 16309182643) (lf 16309182643))) (node (node (lf 1466531) (lf 1135014319085289502) (lf 140750643134532) (lf 1466531)) (node (lf 581699) (lf 1080973869248479248) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 9371909858729212428340) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347516) (lf 96766150770696) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 7231862345302922264590) (lf 4630585349)) (node (lf 15771984011) (lf 1008905279020490804) (lf 1071984262045827160) (lf 15771984011)) (node (lf 7181279307) (lf 9372026940224896368670) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 9372081019704308629600) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017446539126980612) (lf 3195235) (lf 8707601875600417259542) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1144024264971190339) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 6715425585324827770924) (lf 15101206733) (lf 15101206733)) (node (lf 140203773452463) (lf 138000521789476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488007) (lf 10939269136) (lf 7674737337554715590692) (lf 100615985488007)) (node (lf 516123) (lf 1134999473395925008) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 1135002771931004974) (lf 2056415) (lf 2056415)) (node (lf 2007269) (lf 138005084799064) (lf 2007269) (lf 2007269))) (node (node (lf 99517413499013) (lf 1134999476013858856) (lf 129754184122456) (lf 99517413499013)) (node (lf 112713432342661) (lf 6715371534432717832222) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 8265042165009354391606) (lf 7852630117) (lf 7852630117)) (node (lf 141304358953183) (lf 1153030365385375752) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 7674728318260832927758) (lf 13221798021)) (node (lf 130303739125925) (lf 918834384642531382) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 7527082322370501181480) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 1130533257969762312) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961448974183116652550) (lf 3244399) (lf 140749300744214) (lf 9961448974183116652550)) (node (lf 7852171285) (lf 1144026468625399884) (lf 7852171285) (lf 7852171285)) (node (lf 14430134419) (lf 900814488306450476) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 1130533259983028262) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5972860937) (lf 131954482479120) (lf 140748494929956) (lf 5972860937)) (node (lf 4362575925) (lf 918829986595848208) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 9371954891426951331886) (lf 1843423) (lf 1843423)) (node (lf 17114783927) (lf 140754334695542) (lf 17114783927) (lf 17114783927))) (node (node (lf 100617059377319) (lf 918828892922937388) (lf 936856480538820676) (lf 100617059377319)) (node (lf 13490512007) (lf 9371720695450234617886) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 9372026953419035902006) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1157564759124345056) (lf 6051171644292049518604) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 10134610055) (lf 3424585) (lf 792723704303091732) (lf 10134610055)) (node (lf 11142112669538808283150) (lf 112155286831139) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040730827) (lf 1008898681950699560) (lf 16040730827) (lf 16040730827)) (node (lf 139104127590605) (lf 1130493675953225742) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1224988445433233416) (lf 3277175) (lf 1153049058022850582) (lf 1224988445433233416)) (node (lf 7986405399) (lf 1135030264486920288) (lf 7986405399) (lf 7986405399)) (node (lf 103366625961301253300994070) (lf 8265105209906579554348) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132506789224625) (lf 17181311003) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671546511) (lf 86865713848350) (lf 1153030367398641702) (lf 10671546511)) (node (lf 8523358271) (lf 918834384642424848) (lf 8523358271) (lf 8523358271)) (node (lf 15101321425) (lf 1135006070465888308) (lf 15101321425) (lf 15101321425)) (node (lf 140753999134952) (lf 7674521149379438624776) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 57727112241189) (lf 810743601377476654) (lf 1153055658179723332) (lf 57727112241189)) (node (lf 48933166964745) (lf 8855247890182446678046) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 1144031961552699456) (lf 16577847527) (lf 16577847527)) (node (lf 3195149) (lf 8707601870102859120652) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 8707908114877520871436) (lf 1204359)) (node (lf 1044928033423917192) (lf 98966985769012) (lf 1098992666073038928) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 8855337962174994251806) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 9371909871923351961676) (lf 15638241481) (lf 15638241481))) (node (node (lf 1006739467) (lf 3473755) (lf 1153035863748902932) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 139646432993344) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395977) (lf 9298239969427482083368) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 1130511268676403222) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147925125) (lf 92369915805712) (lf 1098975077108449316) (lf 12147925125)) (node (lf 4362526761) (lf 963857187447488528) (lf 4362526761) (lf 4362526761)) (node (lf 778333) (lf 7379517380278345973806) (lf 778333) (lf 778333)) (node (lf 68727329300533) (lf 140754334302278) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 55528357437477) (lf 774711505823563816) (lf 1062958375522631750) (lf 55528357437477)) (node (lf 1630403) (lf 1135019264605519888) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 9298239976024551850036) (lf 1990891) (lf 1990891)) (node (lf 141304224719085) (lf 140749300629512) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483200005) (lf 3506477) (lf 8560027918612425900046) (lf 2483200005)) (node (lf 59926403964965) (lf 1135006070465912884) (lf 140753326932056) (lf 59926403964965)) (node (lf 1925323) (lf 7379472340983537303592) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 1130480481410842632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835723) (lf 3342691) (lf 1153011674626949142) (lf 112711552835723)) (node (lf 16308936883) (lf 963882476215304259) (lf 16308936883) (lf 16308936883)) (node (lf 16175079633) (lf 7896017206044386557996) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 137999715860516) (lf 1974385) (lf 1974385))) (node (node (lf 819742003734659206) (lf 109964249595920) (lf 9002902910864219226148) (lf 819742003734659206)) (node (lf 1564861) (lf 819749693805658128) (lf 1564861) (lf 1564861)) (node (lf 137453853360330) (lf 9298059828740921819182) (lf 137453853360330) (lf 137453853360330)) (node (lf 16980549813) (lf 1130534363923857512) (lf 16980549813) (lf 16980549813))) (node (node (lf 8412526040113757855906) (lf 1144021519011135528) (lf 1062977067220303976) (lf 8412526040113757855906)) (node (lf 15369609413) (lf 8855193846986918133790) (lf 15369609413) (lf 15369609413)) (node (lf 7852564517) (lf 7896125297933001785398) (lf 7852564517) (lf 7852564517)) (node (lf 9445881521099734106302) (lf 1153035862943596552) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 8707800029585975410702) (lf 2617319431)) (node (lf 130304007577741) (lf 1008913531129298998) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 9297969753449839362088) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 140754333794312) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96217938911371) (lf 3457393) (lf 8707745990788493377558) (lf 96217938911371)) (node (lf 103915996881045) (lf 1080981565829988387) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443400341) (lf 1080958476085624876) (lf 16443400341) (lf 16443400341)) (node (lf 132507192074417) (lf 140754334040102) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 253979) (lf 139648916504592) (lf 1153049058962374692) (lf 253979)) (node (lf 8389107765) (lf 1144009971319816208) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 819754092523339828) (lf 14967038111) (lf 14967038111)) (node (lf 140204310421719) (lf 792711608869699592) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 127005875314855) (lf 963877534184423468) (lf 9076734940747651481668) (lf 127005875314855)) (node (lf 14430036103) (lf 7379481342685233922078) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 1008916274136809536) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 6051207673089068548108) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 738671708655091732) (lf 13355901063)) (node (lf 97318524510375) (lf 117653516058659) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027382927) (lf 7527172394363048755240) (lf 14027382927) (lf 14027382927)) (node (lf 9298240007368016167116) (lf 137998239465486) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1225023080250834952) (lf 3219847) (lf 792724804888477732) (lf 1225023080250834952)) (node (lf 65424633159703) (lf 1135039058432458864) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 8855446056262632734764) (lf 135804116164759) (lf 135804116164759)) (node (lf 8892402629997261095088) (lf 107758045659163) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14966579343) (lf 900806791725080606) (lf 140748629147686) (lf 14966579343)) (node (lf 4228243487) (lf 1135007169977434128) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 8265042163909842763828) (lf 843877) (lf 843877)) (node (lf 17181868264) (lf 792723703497785352) (lf 17181868264) (lf 17181868264))) (node (node (lf 2751766537) (lf 95662008434734) (lf 8781587036667273412678) (lf 2751766537)) (node (lf 44535120437257) (lf 7379517371482252951582) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1135039055815114816) (lf 16577781927) (lf 16577781927)) (node (lf 3211535) (lf 1153011673955860492) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p41215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeba8a5d14b22914f5e11a8352a7ab00dc9dc53d3831617b40e953d190e24f240e853cf909e21cc9aa53cd872e17a427783cea2971dc48a553cb850e4c1a9d7d115050e07aa12ed3af1069094612e825106a54ece47f93b2a79322944195371a6e221729e3c8a51066231c0ea860904e21afc15953c58b3e1af29e1c25f08d2031a9e0c5af0c1d4efe9dd860ea77b0f349ddd34111814ee61ca85bd075d14460ad914287970e5c1e5450f8a1e14cc28853b7899e14329dac70d0ba216aa9d9c85f075d4ec617f82eca75f213c464860aa75b17a427a83cea75705ec9bd47f3914a1fca9d4c071012d0c562fe807507c50c4e189834706294e9e022936aa663062499842ed83160bb29d2c049274701d404b53a183160bd40fd81d326921842400c8f510014e7e00b8013027d4e76009814085db178403481d285d30bb41a082e8a737057c3c2854b07061ec49318172a733156c1e98508a55b020495653978ac21aa43de52bf871a4afa9cad3931aee0d8465c539386b60d5c1ac8cc4828f0114048801d018d050e0a3801f02854c2e3ab930aa723064402781bc8d1310e424946858d12163c342538f898211ca9c6c7830a8a02c498f865b04964e2e483883d91c220f29c4c4990922029c076484190b621029c3c5df0c1d4e16113827aa70717540e25381861608729bfc4dd0a7d4df61c2830ca6f7041c0a053798b1a163c35e53778b9a11a43445375a43a4864360921a922b09ec3c28914a6e7173494f537191fa21a41e641a7831200ec12181a6a6df048c173536d814203b29b5c0a1018d4da68d591ad0d8246a29b3c19303df17fc0f753658952193c918484d92320cf442d884ca5db046c976536389a21c629b0c8e710d54d7e46188e791fe239a9aec195045e00ba9adc7b50d791fc603087f0a6b30bd40e95357804216aa9aac5ed079b0e5c1e6535385161ee435e5351872e01b41e74825904a23ae46c88eaa69f0aec1a9534d832617ec2d5534b8aae124a996c06f26594d2642c88c08fe30e5c1e6808b10d223f43f84e9385a63a4a937c78324dd4d1e2d5878d0e2614fa481c189007616d40d547e992061fa4454856ca68b0d6c3cb43ad872a0eb29a1c39707914d0647e8868a67f0bd4632533d8312069a3cbc7830f2d4cee0388092a673087411181d901251e563c18794a66f1e0c1af87968e1f1e343875335872a16cc1fe83ac90471fe4411533384a60d4a387c70f0a7d4cc616985b5007e06a2997c5b30802183a996c22d014a03b2995c73f0f494ca62b2838f0f85116622c856ca64f0ecc23653258f1615743b487c0a647057c1bd812702e54c861b992f68e5b1cb42d5531f86c2196c3cd531d86b6150c2a485238ade11661c988af1162215a22ac4550a46116298dc7890e661ea298cc5450c9e49ba98bc55102be04a40b887df89f21e9e3f5881680171e243d287a70e1a172c2d540038016000c04dc44b0169026604d801301311f7600887df0fb94c563c5874d0f8214cc38c53138ade1ecc988d261114d204647d8810a61f0e343e2530d8b6a069a985c3890f7d4c2626d853ea60f064c2fa820f03d54c160bb81412607043c980c487091a14fa96fc00900024b7a97fc2c306a54bf639d877aa5f70e7c20d85f307c54be615d830ea5eb05dc97a80eca5ef0d6c1c952f5804a0502979c8fd11814bc60838144a5df15ec0c347c58f161f12976c39d0322015c01752eb899e14fa974d2e50c1d23b646088d391fa234a3f1c7e311d94b9e23a847b09fa14fa972c82111854b8e2ea805707894b864528864905305dc09f802501d9208647f88208fcf1f9c41452df8b66183c96ed2a3075d225e46c8896912314fc1a2816a9027224440952db887212dc23652d588fe4b52962d2c510254b66345829ea5af173c34152d588fa0a7a969c78b03de17ec2ff87c4a5a317fc0f652cf832607ba966c3d323354b2e083813ea59308b4152829ea58f03ac14f52c5921e229a961c121023600ba960d2ab0add4afe3c585610d761f0a95ec1930c0207ba95dc4b508d94ae6260846ca56f061461352b58f9a1f1c6fd52b38c82091a3fcc8f50ff1234647a88d0a5631e243d352af91fe217a956c60103d9222648788889077241441d52aba4d622a2448c90f1201223645888908fd71fac44652a990ca229441352a78c5610ca44ac85f11fe22523dfc78b0f7d4a9630792a390be23fc461525d8b16497446652a1810e3dfa94fc6350d01237e46f86cca53b08b414d529b8362099a94cc4df0a7d243636788df921a243c46d47ed8fda237a94bd26112014a5618b9293869a0a8a948c195032e0d4a947c22d04d54a3641588fd10b94a2e3c4836b0cfa1ea2944c7ed100e03ea943c1ad06c60992942c35b06b233aa941c3a1074614fa936d26d0da14a06328824aa4ff0aec93ec22d06c60d4a93dd26b10a549e6265853ea4ef0d8c136826b035a0aca45ac81f10b323f441547ef8fde21623edc7db116a162a48ac7b3122a21164708844a4eb09ec46d8843921e210a939c107005d49c626784e6a4df1b343cd926d91ba49ae4828902a4d3057c1ba839302ea499e4289265921e204a931c917103722c440d5261921e243292fc58b1182497647e88b4a4b70e4c92cc90d121e214292bc15f0a9a0dd40b94573887611aa2b8c5730a3e15c292ac43f0921) (ReplayFast.packedGroup 6 0x23d4443422b91fe08aa3fbc8ff0fed004647e80108c67232c319458b917e162a450c8bd0b15227e45d858a913b22e42c54531914614c244dc89d0a61226644f8530909722642984849914214c241bc89b0a610cf6425833c8fb3212419e422b906e08aa008c7d900211f863f080108fcb1f94008532580ce4fca989c071281d4c1603693d2862b0e7c18a52f387ee4fba971c19127054b463c69362834f16ec0d352bd8f164e5a8a4c06d26a9450e10093308e331e3438c4239832a08e23dec78b0f791f063c587c08f871e2c3e141eb832607aa0f4c19303d107160c881c4838706440e141bf832206fa0e0c1910381079e0c981e68c7f1e3c31f47a58f121e923d1c7890f451e863c487a087c70e7c1f142c7832e0b1a0dec19103791ea63c487a8878b0e741e2513780fa4b42893c56127d144562fe9312a20b01e4a0050b187124c9283ec78b265140ee04092bc9f030e749714ebd80ce01b4819486588ca0f123fec34d06920c3a288c02f0b3607aa06ec511284a01c4a0c80dd226e42c4036910528ea14421e4c5df072e4efc1e441d3899e142206ec511284a01c41cf81d310ca450c0ac907d020e064c023802f013a3e0420c91270b660f9430083d3088251c49bd93ab229205b40bb85dd2076125c9d7860f118223f43fe8ebd01ba09c4a414ebd9f021444a1281d310ca450c0ac907d00e20f4ca3891490bba0f9420c91270c024eac1cf81070326011c017844126f605dc24b93af25bd2196288942500e250a2415d44310b9074e88281d3222a07c4288948b0832449c1f2942500e23af41e9948125e641f44158065260a40ea415cf810b6617840c5946f278e21920e9cf810a22522c20c912722860f9488285e1284a4ecc997907d1182041c47e882b1f0217840c58511284a01c41e994810282074c0bb80652075522ea1291431f0244142f0851100e207ec049804b008e449c83e948988024ecaa43c5810d35521639987d6a90751d40f553af83261444a12807103e24eba386c70d0ed551862f0818b28c2074a979c511284a01c402392f2a903144420c912722860f941e98f810bc20bbc288942500e2051400b810720fa4bcc9d9426f80e6064c106828503d509a6134834304dd51fe35686fea8fb1b0430443af88020ebaa3dc04b0832025aa3cc09f01ad51be02083aea8db1774a3093b0a83f18d433f541d82da061a8a3c07328d942c68a1941f1f02451ca0e90b1020e144402380711f0244dc8a183f528de21a4979c1f1012121a62ef886925e64e1a8a3c5b10b66451a9fec5cd27f949fe1c2927ea8e704340a2546fa20a51cc288907d008e01cca375471820e51c2a3bc04b012151d61069114a8e705648a14835909e20d2a05c1fb28154f761c5818690d3062c1cb882b10d2074c9ee83cea8e30c2c0a2546fa22a51b61068090a8d710e423754698096519e0378092a8cb18d492a530f8aba4c3a9d9c04127664cbaa31c1fb26b251869a4860ea5a3064c18592d0a8bf4eec306545d8a72144aa2dc43909210ebe1ca85b3075d451e8a39126a8930e5ca245459887e19fa9bbc25f26ed515e12f82b4a8ab062c13a81d0a767230c1ca85b32765514e242853ea8a3062c0e9540b83161784a0553d183164fcc13a93d0a89f03bc04541ef80fa064c18581eea89b1604306514789c2451aa25c0e3005d512627883cea55b064c18592aca88316c49c353fb8bbe4ef296ec6370a7d00de1ca803725b94fa635d930e8a0314049fd5313873e01fc28383e2916f18bc34d858b11aa23fc45b4f819f02144403a914302b25104023907ca29707e402f93e8a28b152c9894f81a2963e048a29142a29744dc8a583f7228545168a2807102a642c2467c8ff119d451689b914b07ca45148a183f707d23e04893804b222a086404a4499887214fa24ac4950a6a1262a23c16d028151160258096a88723f43fe48d791ea235aa20d14b287f0f94049543d808e025aa1dc177028150e60258092a86f15849414847921e211c19e54318c4216aa8a5d431229550d61b182eaa867155c2be54318a2201c4a1245118a223e02406c84f101950be2bf83cca8570bcc9e953ff80da041c9ff8144a29714447c091452856452aa16c193255950ae20f9429a286507ca13c04701255096a0e90b0a7d317ac9ac87070e964fa441a54238eba0c4aa10c04709d5452e2888f81228a452c3159418a827027ca09514ba26e450ca1191052842450c0f8914b280f01b4a035423a2860844a10c097008e507e0ac907ca79f4f3c9ac541d82a6450aa0dc75d0a1d50668a1815920fa505e0238090a827504c9e65415879a504e06b9411900221b29f1c5390a6a142242fc85f11fe01b49f1540f808a0242a06c0450125502e17981d2a81314e428453fd873a01449fe5407a79a4f249ac54058872125a9acc18b26b1500e317865ca8030a1498353ad872e0bfc9d693d327934f2443853ff85de4f3c9e953fd88d20f129fdc4fb0a7d4fe60bb8142a7ef156c29f53cfa79e20d29fac395075d4fce2f283cca7e31d342d553ef80c24f329f6c30306120d4a9f5c4170c594fa642788f8a7cf23fc45b858a83db064c0f647e38fc621929f2c74b11ca23be47e88eea7c721ac9aa53e18316017c9acc5eb26b14f7e31a8682a7bb13b49edc2ef02894f661ca93d88a07140c29f53d9806e)) (q (ReplayFast.packedGroup 6 0x4f3a001d2a5072a441c83f8ff3229a062c032803901e2027c9da885d10c200443fc8002a54b056483a8fdb2102178495254bfa252056483c810726f605140b682ef16c952f603293daa9375094225942b80ca3fd49edc5b328c12d9689591011fde01942f0945101e2027ca1548bba76a217442c801128a204049ed47dd96ca22ec03987dd204e4f4c04b8047297d1f7645d94bd0fb920ae06b882b075550be85790ad1fbe019c04f844b283350bc06b47dd8fba026297ad079029a44a23eec0dd16ca4bd445d949b041a5062059c0b30fb9530e08e8112a97716c430753b5807a4ed2a4dc07325a652ec04b804b008a526aa5dc20d215522ee5b288bb296f42aca0cc153222d22eea5588baa083410460e81271b694106095812917fd22ee45d903f16ca4bd406e8099204e40cc820903903e2529a820c06900ea0c549e8904520821b148a548bb81320874a0c92f516ca531497a8b6501ba530ca64804501260074a61806303e21254a6394cb0ac6060c344849307160e3c063863b02ca0aac35e94bb0bb20f344398835117652daa65c1f1183a04ac0b294bb278e52daa63c16d0252033ca638d3ca99303c40f8946f294e3fc2a63c2a5030e4c6406354c583e2037485790b5215245242ef93c726822304a6280f11fbe4e1c9e085b3216e4ff485654c586422e0aa0cc09925ea2d9406e807527a20f8c2ec81f1289a018c18a8313281a024c02594c501e251bc7fa8fef28323ff2a62cb9302562dd2a61cb93025604a45ba8b1d2983158c1c38182a97f052c0a9907ea89b42d485490b900ca09d436281d1105e216446b88c1289a1a6aa5ec211013152ee0a5907aa9730cfc18b54b7829641d2a5ac04b2967171c1e254b18d5a1252a57c5e10bda44eaa52c2bb05c94c7e10e8098a5eb037498f92f529565292a56c153227152ae10c8098a63f4c7ca54c04b00ea024aa53c2f3278d529688b83ef2225528e1088073012952861608112a93f10e4236549d841a01cc995549b9fbe42d485790ad26e3177c033803d26e24ed2a4cc88710c1525e85a90ad217a42a42d98065120950662d98904a63f4c7c03a9281283244a41fe914c8c270f142e884e68c23184c2bf8610a92b062c179940b03f6518441685850fb9524e2e6946aa92345340fd9106a91f01d4940548d8aca060aa45c43d0151520e75d853ea52b0e1494a548185e60bd485e4b6596ca0262a3ac067276651c489b85f503d609c406d87ff10024abc43683cd0afe17a48998ffd08960eb2a38c0671fd64404a12809f01aa50be3ff8801255e21b4a1783aca8c7170c369862c96cb2d941088219267607c40388017028a0bbc0a094632502011402580dd22264f1c819946f284a2e442b18688a8c701c45b292812676012c98f80dca88303c47f64b6596ca02629d9c067288245225b2d33b008a012c018801700e203740f8814505de2d949d9903f20723f5c81b93b510ba2164982903327a7083481a53b396ca0374038933b009601140f88017028205b40a282ef27664f4c9e3946f0ac61a24a31546f81e23fb41068feaa8c707c403882ef27664f1c0338b91284a083488c85df079a5106436880101aa027c7f654259fd6112c88053d3806244ec7f8912501e2027c22593cfa76a21843fc80b496cb0374038933b009601140f88017028205b40a282ef27660e1c01883e3222a4b4c9e885d916ca40fc7eb9041206e1b149da93c9a5464f4a5b2c07103e20bbc9d98b6501e23fd47f58ff91fde0194a2886c526924f4a5b2c07103e20bbc9d9830f05762d941938b82a7674f3ca1280f1013e4f249d9913b07fa44929e4c3e325a617649e4806528a250ae417942990020352a12cff507fa3fbaa0cc40707f644aaa00d2af27e94fce17792f0a7df49940b953ab820e4eac01793e98882125a9e9c5b30c194f462fc83e2a79f40fc1fe9036a79344241fe9100a78f45249e49304a76b112c99a53b387e20f9c89553afa20e4f3c8aa53ad8072112c1d553a18b9a0f129cbc0390fb94e362ef9488a7070564840536382b241da9aad13902b241ea9a9c5330a72124a952c44b007a16cc9529334a5eb4bd489c83f122994cc688c81fb21fd4cae14393298bf607aa98fd31f22720f9c894531f87f60fbc89253198aae1a22986c8d70d354bd620383ef22754b4e30083e2a50317cc1f1514b8bc24e82487c783263124162f0946291ff17949e848fd86c24e32414c077105123ee03b92f491ef064c96948f586c24a02432c39d10c9238603e947091b30fd4a2048cb85ea452a45fc39d276922f603693ac917701b4a1548b98dc64d4a458c189261922be3c1931e914b1e24995416f82be05ba0bac15f02e91e763c1879c834b06240d241ab831206aa0d4c18903510ea61ca83a887570e541d543b1872a0ec20b9c15f02e505c60af817083ab062c0ea43cf872e0f3a0e8c18b03a1073e0c581ce8f5f1e143d747b18f0a1ec23d6c7850f591e663c1879887a30e5c1e8479b8f061e6a3d9c7850f65216e200946e903b216c40e480990b62022424c8b1109121fe45888ae909f22c443f47e5909e1f923fdc84f0ff51fd642787f48fc322943f04871914a21c243ec8e110f921e64708878900f2384403487791f621da41bc905106d1f6648287d890f7241443d4633921e18ca425c90f1095228e46c88f6910f) (q (ReplayFast.packedGroup 6 0x53483a45b980e24c4c8848feb002e00c4078814102da51c20a3c7dd000615fc1f280dd106a452443592af0fee20bc0a3809b1fe60114a07801d225e059483f8ffb00821bac1d685b9229d3fee83f8041075a0ad42dc912c813703c404d414781ba1f741f2882f229221ac3fb92af1ff641a407890b701ba1f741f2914910d64abc3fb882f1ff641a40788146a0d3037404d9069216f059483dc1531fbd41a63ee83e501ba051e83d815320d201041d584450892051c12f90b6a0f744ac83d4ffb90d61fdc9579313221200c40238ffb01e244960ac8fda9ff74ee404d8ffb0ee63ffa83dcfdf275a41a2417c7dd07ca03748a4886d10020194212882f01e23fbc98990ad02ca4bd2417c7dd084a44a44178153215920be038931322123fbc00b809f105e050241ac7dd0006107c89c857f106a4c4c83d90aea07f10e423548358fba000c20f8425224a44e41f280dd1fe220d40a990ae906b00f4032818b00e244c2001c835000640f2439c38906a5000e41a800310e61f7204dc09f007a026a75ec6bf056921ce1f29107227252bc43948bb8dc60aca439d10722924d044608065229a524430793af0b62455c3b69152906b000c2bf87dd07ca10a402588bb206640fc81c94af1d7a442481384f1079e21cc41a940a91771f740018429009615fc45d910902a642a2884c071012141ee0b2814d20f522ee00187dd0852012c2bf88bb012201c48ae48bb8fba000c214804b0afe024403888baa17716bc363860891770f940fd88bb2175000e2bf87dd01ba01d420c800320664424880940f1fd6509407892a480071f7420c80750afe0374001903f207a40dc2f081fb265e230c95793b5281e3f5a89ec069281544ae0a68fdaa103216c9aa401186d205aa001c00300ca062c3ee841900ea15fc1f280dd225607eca078ff5227a42d40089417210144f601e9131872a03c404f91308023010404f844b002144ae0fd912a80230e540818011227944c62259131227b21741d55131a886004406a8101288d000e03287dd083215fc1f280dd0006453489e91290bc20bcc2d990b30c1e230c95793b526263fca001c0dd0fba0f9420c857f0006458403a80650122011c898915d82a642d2898c5e122ba4d248985355a76a3f6a8b0c00302a6525a5b2c5b328d9000e03a8091002e01140238141028a05b4177800316c945762f0940b215a5224834457f8fba18ac2bf502582b240922bfc57f043944fe890911f0eda448a821d13b0c2115fe2bf904302a64532821c57f03e21f741f29043206601a42f0940b05e620cc438946107ca16cc81b8419207a512481c50438afe1f74821913ea2b70f34362945ea27f054c8835043a086018c0f883e505e6054c89ed3db225144c630785b10b6644c43b69134a0870f9420c88bb80c6502c4198871229252b22bfc7dd0afe409c819903f117640e40f883e5207a410c89dc8c1208b4d048a45043a80e411446c90430eda411a45dc5e1011a07c41f28419207a40dca449025020e051417792df27b515fe0f887dd01ba15fc85488bb21770f948579149268223049e39481216a42cc46c90bb0eda42fa45dd0b5215217840328e9903e20f9420c90b3292e42b42fe93db29120bbc834944d090a122c29f87130ed61ed426f877e8aff1f7445d857f085144362ef83cd0b664efa2bfc8bb0afe1f74046808f03e20f948868ec1227644248a68067280e452447f94af278e4574439915b05de17dc41a814502860744012810d021e09c42b186890a7e031c31d82ab04a20e3c35e510d83e20f9489e9103220e019c2ef83cd2682230446c86112782443435f910b26ee1e7c887513d811a023c0f883e501ba52bc89e913922924f1c9a082ef1182051401293c3229e16bc363860ca27b02340f883e5227a0bbc8b08144a27b0194a309451227a16c4419885910e223048a48611227e1afc9bb879f2281458604781f107ca0094086810f278644f417782f502864d548a4934111824f0446c916322c21db48b253559d7605e40bd8251018e1184a41513d80ca5184a2885af106644f44389148917715fc3ee808d011e0f9420c88baa10b0bbca3048bb83e2037445d914d02b2059484048bb9176441c0ac907582ca41d245dc0650bc222ec89485b327b60bbc0a2860f004a041c461912f20fe4abc020933491771784032815911764f6c842932e917722ec9f99078a25f111422480c7225b097c8a7508585de23040a2814310b2041c08781d11d0e09d4842856328a522eea3088bb0b6244c245dc5e128c251442d685af10b244b4460825f0c221afc362912f226a18d43cf86808aff1f7404681f107ca03742bf946f26aa4ffc45d910326e2440245dc18b285622ec1ca9124a7ff3fc47f58fef229216cc9a088c1270d22ee04f8065295e50ac892803d11754d561f281f128de0234a4d815926aa3fc47f593ff1fb54d56078809f26aa440c83a80670bbe0f349bd886d02da50a29aac06528564d54083814505de51842d884e1227d526e89c910728563fcaa37d13b22123fd4a15c065013e03c48a493c710da0bbc4008143105f05b406a457f8fba02340f883e501ba1064a5f8003020e4dec0a2816d05de07c4a4d857f01e250aca37457fa97a44247fa8065013e00f406a87ff10024abc41783ad0afe5142a5ed2a5297a3faa952c09f007a) (ReplayFast.packedGroup 6 0x8ec9d34fdb890649442ed804507ca1074908923d1fb64d048228283230a43e410693129fb701bc4608fda9fdf1b149289253238e0a347f781f111753fbe8e3806f0d8a4944a4e9185091e48441f8914910e2231c2f080451fb702447ebc21322c616d43074ec181222cce0248047008a458c8539021276a219c3f3914291a748bc8f881fb238e16cc2f0860f11864abc9da9021281e084c8b1886180864fd242ec5e103fa0742415c6750dfd0a5e14b85fb259d1f7614b93288aff00bc09880ec87974f249da409b870e0c42003c76b09b21c5408940038006001c039903d27a6026a141c06b2891026ea0b9024800f000c03987dd07ca037404d841f042217d421281eb04e2503c00380f1288202447f88fef166600c42f2932510d621b495788d707564fd42549486800f000c04d821100e6503c2fa81eb04e21f74212841f07ca03744308067000e0a0c1e58ff3013e112c01e9418879701cc10885f503d609c4a07828320f6019c04f803d01ae50bc40084f110da0f2a141c06710560a0ca0883ca800f218403380dd0006026c1088073281e17d40f582710fba10941f2913710ba4f2c0038ff322aa027c2f49414800f019c469857f26f605b40039475100200f443693cd1ff915fe89280670afd234e0338fef282644ca430c00301361f7420f8073092a4f2c889485d8fba026c20f8494905744a427890ac8fff18e483446098ada20dc454457f813e00f4225882a813715fc04d806701ba0f1c00180730fba0f94214804b0c12446488b85df079a21bc9a08897118202440f8861111b212c489f84ef0a3918262bf911901360f1c3ee84290afe445c30480030bf6037404d80670fba0f942ef83cd2682230443788a300960e742bf8073032602440f890bb270e23642c185ad227e446c88f84ef0c6a1d2c2d5831d0e562da2304c3c709291606362911c8aff026c1e3800300e608349958494813b0b0c968409b8136444c04d809d222d0a0e8568fef00c651e204ec09d01360a0a245c2350b550a0e00180db80e6505c9b140d58a6614e424b409d8fba023c00180730832026c1f291171ff607c41cf819301ba0274a2091192222035414191210bba0366a44857e81ab4eac88e90770bb6522204ec1f10c020e7c06c848509160a0c04e8ec127064a643bd409d8326036c9bd810702da00bc04e91112242177499788c128864b7c06a42838c02122c242830b03de051435d810f0ed61e3429f40dba0f20a0c2ee912081b3064c9d5938301ba16049678145028609c41c5829f004a05b40bd822d092e10e4063911121022174a21800781b6001c06c458183e20c2c83c82830bb617748b34283a91241da04dc00300e6083406e809b01e20a0ca078ff28507037404d80f10506000c06e80f100e60834a07907a860713cc3a54283800601cc10694170fba0f9406e931316663fc47fa8fdb0bb61b14469814790b616cc080409b800608340a3809b00c60a0c81b91388507026c0318007028e000c039820d282e4cac3ee83e501ba1ffc85e90b5215e42e42ff8419285a234c2ed828303d5026e00187dd01ba3f5c85b915d028e000c039820d265612540018073041a4cac3ee83e501ba1064300942d11a607aca079147008e420443087f901363fe47fe85db05070c0c1c282710b66083436285810c1212cc4618449255e216c14190831d0e421c1289026828f000c039820d26561f741f280dd028e440400380630ffe125485a90b90c02234c36281eb04e21604259844b281e3f7a3ffc00300e608343ee80dd2626442400b804b008e05140a0842902da18040f5827101b21ffc95790b2828f083403983e5028e40e489c90a90c0207ac138903322ad440685b800300e60834995849522ba000c8a38047041a01cca07860103d650b43ee841926560f9406e85dd11a60a0c2d98861255e1fe4461809b0c121b147fc50b78006083403987dd01ba442402584290c0207ac85b8fd7828e3f5c81c50b780e608348848017028205b413880db0ffe4abc0a2804700964c4c859d3830507420414150a9a22e4cac8a8507f8b2e19fa599c0732656503c7fc48d3800601cc30087dd08320374888820d285a07ac14180f1281e3fba141c20d04fe0a0c75c907f16664fb40b390a89107158c0c145818bb6220c44388d3118a1602854d1350eda13aa599d0ad22660c4427982bb16662da41928b86a0ff0834884804720f3056483c50758c7a41a605182388b031a6c2c08608a07344e420f914c9faf01cc1f29117041a4caca0791511fae3fca81bd155255a42ca819c6c50bb616cc30488c311824abc46993b50d363fcc317914f04be409e37782b49faf1b149da844b0b71040695186088007000c81a8003020243fa2bfc16520ed04067eb800301ba1f741f2857f020252da7fdc15321553fae2b3818682034524435818b00ce0e5c038931328824ecc7f6816d013e4dec0a0907702024e5a7ebc0dd0fba15fc0019113083e01d420c940f288244447f6844b013e00f49e79118906b0e1c0c3482f80ea02423fbc449266916e6a4c84b2828f44e420c9128800715fc3ee83e501ba000c20f8425028e40cc81e9039206e16e40a990268b734c4c8848fd70062112c42f83aa828f1f740018425083e15fc1f280dd028e440c883910100ce16e485484f1079621ac3fb809b1fd6)))) (q (q (ReplayFast.packedGroup 6 0x173c0e053838b324f129bbc5450f354dc638a90a6a5b3032496c5363a24647240dfc5cf037d4d563ab87c0a66b02c422b53298a3e1e6a992c5d30b9e1ea2983c22704954bd632d85450f394ab61b692b0a553151445752a58fa6229294cc68b0f6549ee09284f8a4e707849be52538fc22282928c66f0cc616aa924c3770f6148f62e5867e911b223427c522f8d2a243a908c1ad05c547c634a87b2a38f0aec1735185909224228b3c743024a0c4a8b1c1dd0619458693d879aa2bb43e4228515ba4c21eca8aac2c109a6044a8a9c26522a3173c0e1514f835a0b928a6c4cf0a1544fe03c802ea2731a5489551338c9e1e52898c4a9121d44be484887f0ad144b603f92caa257237c3d9512987061ec4892d26302e9447e1a68266a20f133c27151038e921ec2880c2b9108d226644c8450911b223448b50f9909e2422860c5d3037d42f6483887d08ad42ee27190b980aa4e820dec05303793e26092874306213dc60eb829880d7201c40c405d80ba3e24036806b1ee13e2602e8f8900d23dd202ec05d00be018486050b7883e523a859c5c727d542be021902725524ee2854c07724e5429e08482c6852f01e414b433d84f6211419e50878ab21f02841c6dd0c591f7603c87dca1031784997507b908e20e41255079809e0702834c851072521862e08860a0cb082c0e147118e220b1a081c5d500ae040a822c0530ba60b840e1485d8c7a08e2157c285055d016e019805b289d123613a885c890f121c246937ea07b105443250398bb6456a81bc5c7084221960288864913321f444c41478416051a819c5c71fdd409e16a9026875b17041d650278b7e06a2812c2d318a93ff62f28ffca0431bdc210862c9ffb00cc07a87f09ff310ec31f4ff585760c427e7c3e504dd00e601c8fcf02b648f27f8c07d028d3fbe20b83c49d7b18040f548d38ba6070a436c04307d606a4972938690cf0aec1c283108aff17240e04041808215fa400c4cf27ed1f9e43387e7035100e601c91c68b73411440f43af8092024a137c5c1267a4aa49fa41478bea1724081c1ed03d6070c93f81c081af17540e1403980720f940819185041a026201cc103230a5274928807304de41940a3921100ce4c94435886d255e20042dc9021013e00e491780f101ae09c49839249276a47c40259146807348f4081918500e6083442d91f111a6429c2dc9021007209bc832949d24a2051c908932510d64abc1d793f5249216b42fa84270dee18b242dc04b084602522dcc26f20ca040c8c2949d24a2051c908932510d64abc106807311a6429c02280950b72109c2119249247a216c8f845b982064614137949d028e12520e8c5d50381051e0819185293a4944106807311a6429c0e89021008a025420c841f083a47c491e9249245e176c362814683a3040c8c2820d03a2107404c41d182064614a4e9251041a234c853826f20ca48bc07880990832107c8f8923d2492216c22586c50b71040e7fa8fef11a6429c081924903a201c47f891f100823fe4213841f245e48448a4886b255e4fd41d585ad0b82112c8b19021009209640e041d1a1f2234c853814d2479040e7fa923d11a6429c08181f722c60124884814d21f1040e2f08ff5247a3fbc137906500ca234c85381d122c60124a4491f10baa070412c9021013e00e488490f9020652520e8c5e100ca00fc2da8ffb116208ec75e88c110b2074413882ac9d7b3af43064ffb8bc24ba27fcc0991feb3fbc46990a703e20864109924922c617848a185b525d13fbe7f7922f07ca09bc832806511a6429c91e8ff524920fd42f08401242247c403a804b012a07c410991632286207c42c81d104ea11f49284ff587ca52aa7f9c55b28093fbe1f2809907ca086492483f107fa4844a5491f091a7234c91e4fd785e65182469c04704de41940a990f900e2041c469921100ce024c04883e503e208641068213249246148b185b510d13b062ad850891a701c48a391090126461410c83e508321074469924890bf01d420f80948aff217c9fa426f84de15fc8b1806f04de07c4599c049012115fe10081f3249244148c2426f9d820864924826f23e215fc1fe83eb1fdd15fe13791f11d82084c8b18219249208348c2857f1666011c91790a72286207c8228ff284df3b0410c924904de08348c2946907ca1064908913b1fad3fbe7f9922e9d8301bc76090a71fde492488291851fe247c40208ff50092458c2e0809907ca107c9fa885f24213fd6037809507ca15fa7f8c04b084a02527f7c26f247a3b04853948923e23f6e03794769d8301bca0b426f8bb2178413791848aff01bc04880930432083492491850afe17848108fd7118623049579045276a484420e922e8aff01147ed922f1fde3fd42bf820d042646148b185e11d8247c41fe8ff09d8301bca1f85b50bc201bc30688c1208a484420c80928aff3fd47ed922f1fde0284022806f012a0f947fc91630b6a3b048f8839d083248f490885df0c1a23049a090450506461487c8193050a15fc0f34ec180de3f6c760922e9ff301bc02280951fb648bc0508259018e07041da8ec123e13fd67ed80a1008a01bc0f88201012a458c12c80c703820ed481f4fdb814201140378fdb03e20254100916304b212d40634fdb80de01147ed80929fe711fc9084ff1808616d430688c3255e20841d6933d088a) (q (ReplayFast.packedGroup 6 0x53ce20094f2a21b0fac88655198e7654da8f8c38123e1524e21c9492a9e30a9ca8c547d8bb651f2a48c5bf29e150ee2a89490a10307ec840514f86c6453a810c5c720411e1e03b943a891b017c24646338f0e18ca115c18d045554ce2a99532a2070df4881552b8aae54aaa85c5572a15415e1b390568f7715843dd54d380ea534a1d6c0430759538e2fb94e2a9b3083ca6c50b38be642ca9eac40327a9549e038937aa5eb0d8497a50658b924192a7dc5632a4d0b7616e94fa83a3015c0e854b5884a52d2969c08125a54b8e02b92e2aa871e241b687a90cee199429f84d50b5555061c1926524c2154ca9981730e860494286553f8a8212942b7553d9f024ff4132553b8af61322a9cc12102d554de15d936eaa6b242c3f79320aa670e0c3d8553183ae4df2881c54f220554be3a8875b291d54b62ac83890f8154ae21c84b7092d54a6262857c8c1b194c30642f78aa64994930817305ee1ec2a93c38b01d6060aa92d1a702a2432aa91c5fd09f60f8aa90c54b0ad9547e091951d8e76139aa49d49308d9546e15e886aaa33076c353929caa2f1aaca8ac7cb20f9544e736853ea98304eca60550b896e15f23efc7df02e5540693087b30f5e14ac17d8846a6cf05d403580fca62f15440948172a4f3145c2b8513f8ada447e98887b09ee30e147b8506186ee44e282dc565071e1f0282bc7350f4540ae354907ca0530d341a081ad04cd21ae14d829f014244fa422c363223e0b923dec363035a447c8a747bb8d6a1d4c3de46cb887212dc237426faa16377c3e6826f2a16377c2ac838d1a5a0e3c6068b83019e0e246d2836f06920cfc093816f1032201c6968c0d1706033c2be849d096e376c07d80fd015602c40438cd718e209b40d6831d1ad911e6093816e84fb12fc2be426f84de09f4a858ddf0f9a15643aa87bc84df09f4a898ddb2a16377c2ac8b8308f209bc2548de10f9e15f2137d51304fa11e41c78c0d06de0e346968b83019e37742a881751032201c1c48da5025a0cfc0a1826e8bd301e49b3426f9bb603f407d90cb0066021c05580b102d6335c85c825b21b209bc06e4479871e30341b7838d1a5a2e0c0678ddd0aa205d440c880707123694096950b1bbe15643c5849d01fa15ec0a187bd0e86056c817931708f249e213ed5131bb61904a858ddf0ab20e34696838f181a2e0c06783891b4a0dbc19f878b0d161ee435487bb1bc212a42f48ddd0aa204b40ba8819100e21143f680fb01fa09f436580ab2a0205ac0a190b90afa120c23e9029006e40aa2f4cb831bb637842548d2d181a033c27684cf0a7e11dc242848920b6144c82690610bd24d0c15882b304b64e7c435823b03e203749d08821267a415aa89d50b1bbe544625b950ea6db4db424b550f8ab21f342be550d8cfa4ac2a85c38f1fd5542635785aaaa0f12e4a35536da6da01ec24853f18ea64fc2a82c2e32a0704649ae548d871e5232a80cd2d03923692a7fc073041a02529cbc04904264e5aa7ec45f0a7d00de2d98037270d53ee0848710a9a71074a6954f9a55e2182a3ec5af28f953de85b855b083e52d426784989fdf171c20b8fef01024a04a7ac439100153ce0fd93daa5e301c497854f185b206a2a77c3b3086550060219400a9db12d434454eb88c619faa74c06f092523fe03688fea67b010c2e0933ca6af008c9ab54bf884252faa73c48f053123669a488d8a9cb4b9445854e38c6a1ed436a86bca9c31054a5f54df882a5372960d2c10f3553762318f80a9af013ca6b54db80ae4e5aa6cc6eb0bea5332a6bc5cf04c607029cbc25b272d53561f293f4a9a7011404a54d18aa605d275ec0811d79533e41e88549ffb0fcc7fe54cd8b8618b2a5bc5cd0096108ca5b54cb873e1242894c5532251502e029940aa9932084461860aa98f18d49a654c5873a0e7c21754bf8b9a52daa5ec5dd0c1d52de23183c4a963165c34354af906621c41e854ad85ea3142a4dc6c10c154b860d58827a5c2209aa4cc04b008e1392a4bc72b05cd4b8697083b0a92b0e7c24d5491825205c2452c3671149040e30080810205523e330866d0b55521e1d1839f0a1552062e685cb09c551e63e892aca8ef157c3ae813b0a1951d625e83d301d652c2a38c78f0c7614faa37c19503260a62a36c133027200baa34c4cf09c9502e170940aa8bf08cc14f46598cd6197c2d5464b810e03fa306c6590c961832a2ec5490a9637daa27c36d0f1219c425c84390f524c24235544da58a15c2a24c57101f6511e40488b2a887185c1ec8428a883030c0b545358a7214d4286424da58a15b2124c24d0662092292fc2a924bd50fe930926507064eac0ba868b0192126aa17c55b28ba126aa15c4cf0ab60f4c9cc850b27371d0c092939aa85312e4a025425887211c2a0cd1d91f760fb48fd53df8dae4f7aa0ac7d328271ccca08525f83ae0a728c2c7832309183692f860ca8230db43d2510b86b24c1a0fecf8322b207f4885540b8ba607129ffc55b07be126a9fbc6bb05390a863aa855d0f810a76150834905394fce3028222a57b1f2c3aa92bca7d71d5489348af8a8244bc45753d38ce211aa9e7c1d7062546168c2879aa79715643e6838d0f854f2692c87b0a78b210c13b53c3844e23f29dfc4d702254ee603c81e6a76750b424a53afa22a4b4c18753ad8d2a4eae1c185530f654e9e22080a8a72f) (ReplayFast.packedGroup 6 0xd1c1a6951aac7754ccb1cd26302e53e26a998f8902e558ce2b186ad2c6558de29c8470ac6b214c1c9563381d650a2b18c1972bb958be355907ca0530d8c1529028ac5b32649bb8c8cac574eac96c94d0abc71aecaf156298f1e08c41a9562786c606e439c82e485f3057c932884305f2211ab12c55b285157162a995c4aa03540413c56238f6a50a2b10c68b0dfd02560378094ac3f0d8c1559029835a40a2af6c7572bd958763288227048d525e15f9496ac3706e439c82e8ac3315843e15289a5122062b0bc62705591ed607387b4a0530b8c17490290e3658563208796ac27499c0b956118c4e0aac0d6821cac1f0dfc0ba560da4d61e6aa25c0e9289549f615e927c8f6f03943db517da2fa0bcc879560b823e5102b04c19905c5581e067837f2b4956560c395952b9e0952b00c12305c557e6060802eabe71c6c3cc5469876651a2aead37f05cd56c613686ef04c94f1603e81eaa6df0dcc9908227278a214252fc119023e00ba47bd26702dd232693383928f730d949b7463f87ca1a1494f85ad0b9e0ed42e195f284ab18fc464959504aa56c4aea876d0eae57bc1ad95cd0726214c935958106b64ddcaf347b581c200ba364c1ef11ee01e4a464255ab2a232431f8a5f0f721ed4345835b04aa5804ae6839310aa1fb4afc92fd0c0a18ac3648651199e0c7c6215605852e23dc03e8182ac0718ac3bd560185760c4418785fb00fa07acad7c62b25f909563dc87b50d160d6c3c595af2c0257341c9885310aa49ac3f693770e764bf4302862b0d920acc32088450566579cacd82552b3d580615d8311061e17ec03e81eb2bff1cec8a755af86c61a2c6a983732642214442195af2bf31cec3bd862b2bf156be15d830f038e09e4112835294bf297c2c985950b1e1ce4ad755e78642370252fca5f253e061c158838f20b6579c2fb95ff2392194435795f4abff1abcaf555f99b9e0c7c64c4a5f94be061aaf6c5610f81297e1b1878b071e416c94895e70bee1d5c35785ab0642297a31fd5f92b2a2324893863f030d57961a68343091518fe95f876d261e57941c6863f01d653ecaff82b5036a0ba4a4a88e1054552561a6834305c91ede06f802e8c7f4afc3db95e5071a1e2caf680eb292a4fc411a843f0c7e125c25a8684a92b0e84a4a55ff853e0a741a6834311c20b9aafec0e503b20a8aafdc2bf0e3157e635d959483830b941738053038157de1b88392abeb27844f185aaabe7448c8cb91c3075a010c10087e6abe30c8466755ef8642373aaf6c365252157ae5778af30b5557a6710959319fd579e15f872b2629579635d81872bc70e34adc822d01d653ec9649137054557861b1812302d6098c174530f8eaa4c3aaefc43f0c7d577615e802eabb70d8c93e9291057e16aa17cc27705f205baaead5b9030d1c4e1b29291250616ac15f871306a6575429f55d9815605aaad6d4d705d51d9e3b395acabaf14e424855d18536574414f476186ca0aec3b055d5887610f411c4761871a1e2c3b387610915574e028843289174a442458352ab9b0dccae655d180f207b2ae7c7cb205557361b88d24ab970afc1a955c9873a0e7c21455c78a8a2b02ae2c0cf02e9532e1d094caab874a0c9ae55c1804a0512adfc7130b5556f6037948caa07047ca8155bb876611aaadcc565071e1f12adbc72311d6227aadac3652b67048c0b546b78d6e16aa464c8c92b2956c683e8186ab5b1d842d555aba056061aad0d2bf056123266cd8d73119256b468a95a12b563662ad0c6411ae60d6c51a8a392642214c42a883b24d61fb49bb87971b121c6c1d984e30a6614e4ad08cc1260e02ac95d55ada24e1d5c1908d64919356ac464555b8cb6556aad5c7cb1ae60c846b2875720b6061aad4c7cb257d23266b9835b1b3256a468a932110a649ac9bb8d892b6235cc6cc95a911923452accc4b508e523261ad959926411fee30787fb119156a66b98d9906b656ac6c495ad2b5256c66cc8cc10ca235cc1ad87970e360ecc27584e30a72059423855adab5656b46c455af8efe1de430f93f0ab5b08b41c6878b2b360da406282a506a609b40b580530386411408485910b920b1c3ab877aab570d6c9bb95a992161fbc1c983711aca569e3ab9126ab4b15440ba55a3896a4c9aad0c6410cd219ec06293f1030e4c9c1c7849d0f8a1a2c366559f896a51aaacec8a3113d566e1b480c504d55666429926b26ee362425a9597818a51aaacad5751b39564e1ad92a911fa242c19a95918fde0e4aac7c38706a5563615581ad20520b8aac5c3b3207d5626096855102e549b632784a924da4ddaac3c36302465616062816aa6ef193c9bb5583815651aaac0c1232aed55fe15587bcaafb1d0c3bd557b82ca11baabcc68b04f155de1d984eaaaeb37f4ab8956eaae718ac3bf557186ca5462ab7c3211ba555b609182e8aad716acaae81e3061d55a60da85aaaacf0d34136556585b609b2ab1c65123915586267951eaabf09a4136822d056555763a8875b0b55556e058824aaab30aec6e955578d3e1a942d5409b8576026aaaac1990445554e25e8702aaa306b4111554f8ab6125aaa6c363054e06e41168266aa9702c4325554987a6143a353c6a10d4e16aaaa3c381227145163c29144aa8b155c13e403787d600daa9bc427294540e61f8903890db17044364ff184163fc21e5c3fd0795))) (q (ReplayFast.packedGroup 6 0x4ee42fa807d20a2033c4418c12ad6b30ccb5a8dab030e493615d830d15122a3492656b58bd25b2c0d6821b030e59f6b3e8c3315122a34b5a904d835a0d8c82656cb9866587e1918c76aa0b1ed4441504dac3e4a1c1a695049fb3088c2fa9277259d3d7e7af8fd901ea4132b58c3632d6141468288f5ead93392cb63c2051dd149de03c92769eb33d7c7ac80f11f295b1621c849aad6701ccb595051840a4142b61c77305d15b06038813ead7f18ac04956bd9d9607e472556bb8be21f12b5cc3d32d6f156c24856b580e259d2b59c363282e503c04881b705c60d34132567d835a0d8cb3e5671ace23e3aaebc55b2bad5ac60dc85c505c95abe7a282011d915ab67a282051cbd5aae1a9853d01515aa62ff807903d5542600a80ec8f7715843dd95090f8504b62a88383220604b4b1c56a786fe5a42b52c2db06a55a8e25780fcacdf12d46465503836e0ba22f4c5e9030d46267c781ff221d17a661985e915122a348c49503057659bc18885ff03d601e4441566f85764932b0dc363228e06dcb37550383ce4ee493bc07d110546266198a89151a462415d830d249b04dc920c13106c648549ae802f06a602ec29e8177015148561b181b7023e0b8a8c4cc330bd238de63b88e3864636aa2f4c18711c6083c61982ab1bf234cc54681ad06c638dc6fe87d70d2a17a415d81dd03be0b8cb1486bd1ea2540c1a945e98efa07bc2f488829c6f2a245468e370d9145f687a90fd829e3f1a486c2bb0eae0c3a471c18718662a245468e37186606b4b5182ab22fa1eac3eb8c331bf234cc34a8dab06f206b4471821f1f1e181431582f51bbe1ebc257890c91c70aac8be87ab0fae30cc10c877d1bf234cc34a8dab035a07c41b1823b0592238c8b49189249a16d40d282f3039a208487e88c32cd25a7c283860f24820fd490a48e39bf234cc34a87ab15122a340d683630bee158c35e82312c5218d415e927711c6587c0388182a2fb30cc6fe917d186606b4b0d96a38106022410f862b1bbd586e2b28c332d3a1f1434582ab035a586cb51821f0ee655b2b51ca89151a06b41b196a3069a08bc171811f02324bc4ade802ead471e2c1b18353057a5a7c471948cac3715943e2878b18662a2454682ab035a0d8cb518353057e586c10f86210c361dcc2d582e90c6a059493b561b85560864b0d56a386c60d341178231292a0b8cb13872b023e16aca3685f90a1d586e2b287c50d161e2c6198a89151a06b41b18353057a238ca4681392c3e49dc31a96a30126047cb0d95850cfd5a8e047946d0ef602a421e87390cfd238e6fc8a89151a06b4064806f2d4603f440488e30d9a190493b961f8182587ab51ca89151a12bc6ef808f0f695a760d6876d2ad945f66198dfd1a66416c3aa8df11b560aac6fc81ad025645f410f969d0c5602246ef517d835a07c41b1823b059208648be96a1acd25a7a8bed0c5039a45f2b4fc071028945f683e948d21ee42fc2da81a51042230c30784af090645f2b4ec21f0c56377c28c8fc6ad3730cc6fd5699808a0992b4bc0eb05315a561168299253a03243459263a4c65342b49c01702895a1603981ecabb71e34aed561f86c6059405d95dd05c557e694380bb2bf157368038f9701de413a814c3e50c1d38de15d914f06c6589c395968e986740a4b428d5506e65734b0f8e3515ee2bd41b183211ba20aec8a796270e565a3c1c483871c6e30ccb48c6952b8a498e93193aaad1f58a42d5955d03be0c3a8b1c13722c55a168148af715ea0c84b2e8dd0ab9b40a4b4255958eae416a814d59506ee57341ad968f20525646ac8890aa053048c814568fab9a31a44d9965d2bff0cac4d8559585925654ae6822d2c3e0d8cb4781ad054a099c94380c501824ce42e1867f0b42168c31a951b2bfd5a3eae68c69136649fcb2e878b15f15a3632086d0ac5b021cb16568bacfe03fab3cc0871f3d59de2a791f0ab9b0d8cb3b81ad2cf2587c1ad95cd2bde0e4c429926b26ee561caf356898cd216aab31c2a7045a598aaa6c66f2a9926ce19589b2ac3f587c153822d2d0f061cb31c38b2cc5596e0608264ac3f0d8cb0f8af515ee5a1c0d682ab0c4e584411180730642596c6e85687ac3e5a161958c9aad071d74b40c13b062159fe05595b2ac3f0d8c1ad9677035a0aac31396110446064c039961f12161fbc9908a0b06423494b2dc2bb03be453c171872b023e0464928935d04cd587e0c982ab2cf6587c967811f0232166c017935d2cb559f60608047250e0d34171567b86c606b4b3cc2bb2c0159de1b1951918d159d60378882a647154c9915673a6a6142a641c0870112320ab38cf8503ee3f2ab2ec2bb2c4e49fc3c6965cacdf011c1714c6986560c84634566d904a1c8a364c565071e1b22b35c853264159a615e810705c555661909558accf0d6c3cc56658e6a1f44a0856638d5a4b1ab30c6730fa2415aac1c4b92b05597e80680ef20a9597615d927f070a1e3cab5565b81764a1ab04d609048959662fb876aaacf0d8cab382e2acaf189421856558e7206d417456538cea09a2b28d10b06b220ecb1a564f89523862b26c2352bbd575eaeb850aac970f4c215527b8e8649ea005d283001559260d982e2ac0b06cc17446c98d925814adc5647869209b2b0cc6a92c3159163e492beac871584a14564183ae0c3ab1fc3d3092958f61ed850eaa37) (q (ReplayFast.packedGroup 6 0x21542578089256507361b28d332a320732959c8072d1541e611b87cb036708dc0d987d69c4706440cb82e4836706cc1b296231c330c846fd41b3836641e411388fd1c3237f4711932110a620ec39d83612ab24aca70cd5711c3158261c396829c33061c0d990792ac63862562cac1158a00ba70cc22711fa0d841b295610ac61cecad981230f7202ac1748197069e0af40cc804f250609143da883b1c32214cb044e198ac60d8411387830306386441c885124a637a425c92b30d120af4b795609a4a636aaab1c3472a031cec3dc4e19a4c25404881868b2852386283cc3652a3235527c4d5ab20f20b8a6aac1dd2be233720d9c3652a3235540ee8caf046e061c1b08d332b26350c5048a0b0e76355c692837d0726214493091031a9641342af8439097206cc36a96d6836712e421c83652a0e11ac0b282e903660742389c553070649949308f88846f0d9411b878b0e264ab40c3838f20fa4a4431a800a8e2708dc0c395952ac61c4cabac3211ba11c4eb04823703ba061c83e905b0bee0e3c2b2878b06ca1abc38995750576048cad55575846e558c0ee95750562061c83e905b0bee31a40da8621109d582611b81872b2a077411b9563030e5824ac995e6ac135654af8535587124d52ad5c2e30ba60b9aab1c23703ba55d40c3907d05623374ab1929f0b96173cab655639bf6558c6fc5575ab5608de4528236a6f31d0c2894237846e55d28e5c3872dd908deb3f83810f0a1cec0c381dd046e0ac477b91cb26f2089c1ac839310a2211c15b87b8a6f33404af8932105760e1c42892612d01472e6fd8cdd1bf214be34a96f126f2472a11bc1872cfe1cec29781dd046e58241b283212c4754646e85609844e0e04ac9835924a6214c41d885124c2158c19583212dea4acc0cb834f05764a0cb118c68a5670d94172960903324acca8356f5991a370431387770e861d743d8854f1c3114beb3f81870e7637ec0ee823715122a341b281dd0a5e37a425c962318ee0c8c6d582bb05ce07040b29492ac470d9409181b38ac60ba4173965503660afc15e95572c4514be1b0822707021e1405885450cb61ee415b82bb0a5e36ac25183231bbe55cc63b56f380fe051211bccdd13c2278c1b295f106565bcc15d8c43292a0b9c313916300a606d408c8777005e08dcaae56f393c2278c1b295f106560aec62182e505ce458c029811902ca1ed49d3802eac130d9405581652c115bc6328869523924a7c8e5567f830e355c39d967ea2c70e1c8b1567f9a660774657835924a6214c41d83652de659fc0ee8caf1a660d64b78824503325252b79c365044a59fcb78cd3306ca5bc40b282e705760732b78ce7506423494ac7c2bb2b1d5bbe5058a0906ca059406180bd05ce0d1c15d8d252206352c2af946d03055bb6172835303320894123556982461ee417482bf2ad11e762a2864f0f395b4621c96d0a59f0b942e781c0a0f7021c64d484f843a088c03992ce907f0d94b3f452f849641ec41f852f109e115ab75c78929e95ba62e7929eadcf06d4172555baab61e6aa80c38110865402929c377072507361908d24839707340e59252adcb01dc09f56e3823a0b9ab40ccff1a060e0434a96770f5e5a0467b56e180de0242b40c7432d015b7e3ab8310ac2f0adc15d884706f236aa380c4b90e02585c37d56dd810e313ab6dc4af01fd556e28f87b2a7171ce43959556a5eb0d8497a938b2ab55b662b19428adaf523c1ee8490adab0de41c08dd2ada712e43138704a2df08048b75657897a595ab68c5d108d55b3629d84e483bb07741b196cd2bc21ea2b67cd251aae440c6a595050f6a4e9ca3656cd8e7e0772b65c80701fd5aee2f796ba8fbf15443ef56b5845a0a9413356b3a85a126aae1c17b026e04c4ae148c591a223120f2c1e505455ac6037807305315ab62b1928280171e2482d907d0aca17dc005569b8e6a1ee2b4cc73f0f515a5e15d873f229d59d68849675012159f67cf917303ea448ab1dc363036e596ab0dc363036e5a62afdc5fb0d79577e3a181252c75576e05d80a898671a2c9d541dd986606b40ee8363068e5802619cc3303ba31dc0c3838711c549361ea8494a09b13543a7872b2bf5304e92895df0b5507760c38c3315122a340ee965d249a07741168c331b5659f414f8c132c3e17ec5448a8d045a0d8c0d681d904ce18d482696272bb549360c38c1303ba0a1414382a5249a523489b95b8a49b30cc0ee82a518ee304c1538a89151a5a6c1b187d7249a0aec0f1927f2c521e342d5961b2d625ab2926c2a5285a0a9c3eb8df918ee0a141438a89151a53ec2b1807d09365b140f6853d088210fc6f4858d0bea49f4327867f005e492c0db820122c9490635d82a2982730cc0ee924d253a490460986bb2b7a37f2920c1dd249a4902b1cc3830aa658e49d5524da49a061a899c54522654936619924d186636ac0ee82a52c3d5a5607582a2aba31aec89385ff2ba1576eaed934cacfb03ac0ee55f987d63ebaadec3832d294ee6247850ea4ef0aec1865241845a5a5a828c0712b7941361a682bd2bf13f6625484568bd305347b741e99202079e930910283bb17a46198363151a2a24b5a81e7035a07a415d81dd05c6047c82641e9830e30cc2f496b503ce06b4b3e8fd883cf5acc0f3818724ee0aec5448a8d03d617fc920831083cf34cc63b81e903ce) (ReplayFast.packedGroup 6 0x5fc9f953dd8e7e070299cc01d0026031a939c8a5038106d60da8682a497154c1c18172a3970d9cb4c506787060bda6aac04529fd333e1c194d095fb11c429c84e895ef115487c92a895e7156c94149b3ad660a8a2bfc6ad285107060d98ccf0576061c6e8838503820d948048af715ea15fca988c4f02622bf40b2905305cd15fe66782bb03ba3e220e0c365199e061c0d98385057615fc0ee81c103ae54c4154817702f626cc48687d693670e1415d81d7061e1d443ad900913660b948e58191036a497c2d595f525062bbe3288f4a93670e1415d830f0ea21d6c80482ef2a861ce43b78aef2bea19447a5924b230e48fc833929100ca53cc45f91f283832bcc0e089b315192bceaff8a88838306cc15d8dd1070a07748049053038206ec173811902ca2bf2577c38515e62bbcab54ccf999e35526e9c4a9016203fa6e0d283005d333e0d9857f030e49cc15481dd267236ac66795931b82374c9eb87d69ba736ac0ee81b305524f7495f8dd2a7bb373c667865106b60ddc929885110a64984935873b0f36147c3d8874302461ddc10a82e8a67315fc0c3933924e54f5e2b280eb29f610e435d91272767125cb6284b522294ce619081b315122a341c580eb0e76048ca8082e92caa0d34963c2bf040e40141514e3799ba37e46f4836101624ddc25496cb120d31a66348e36a4ef08cc05e948aa4e706cc0c381dd0afe0ad4b1992731b56333cac98dc0a4e731a4b0f507987a63d662ad96729c331904345955a82df03ac0b74c83a366278664180872cdd05be356829c80d701ac0b74741a7660a7231fc3b309c915fe0d981dd06ca18fc15d8385201215fc57a8af7030e414c4f1457f8c7e06cc0ee857f030e278c4f0878b0aca4a0c0c3874113c7278c15d8dd1070a0d94173811f0232059457e8593038254c40bb817b1ee20d449414afd805e1edc11996aa93c30aec6e889e113c60d6c38d8e1915fa0ddc929885110a6498493587970f32194428f8af30f661a2c7ac8f889c330aec1b283852012414a4f1c385032651bc0bb927693c30d941c282bb2012278c4f08e190466414c9eb4e1993c2278c1c282bb2012355c1958c4320a65b9cab5457f8c7e06cc0ee8187057637445448a8d06ca0e14804905305ce0b9408f81190f6e00bc119857e9ba304dc939457f870a0d4c7b8829918ee15fc0f080912d9118fe31f8d559c32374231fd3dd036654040c3863f0d760d3496381b28c7f4f74a8c9501030e35540ee81b30e7641e41a682c90fae554cac9868518d218a431f817f29c541e615e834d032e33746d58df90ca241e454682c90fae4724191868518ee111431487b70c7f0a7cb74929f0c7e188499c50798d762a3483c55538fae472432895eeaa87172c3405519aa020d34b4381b2a9c70af41a781970c524fce94187b68377047c0dd82e8a0f30d3414d82bf032e41e4ae853dda7ba06ca9ebca5f05cd1d8611993a68e83449c3a08760a59f06540c9829aa56710fc4004f8986ca56cc0918f88a24b4eac1c185532249497e2e78680a397402417281b52bd541e683c834d057a0a7ca25811f2c0941e61b28c4f20120b9c1728119036a512c2d581db0539414e15d87390e5655aa804c78f27ad401635986b90b553d7e09b8131005d21761a680eb29f6217403e82989eb354c40bb925e85fb0df42a9953305fa05ca6abc78d2b95354e026804f05d1217614f82990bf607b2052c0a510b9350e0438c769a4b0e3c2b287c5291a141c24a40f39eb23d7c07780f32009002e956800b0c6a41f2681c7350f8e504267bd051012518a61b2960a846f18a4aa941cda82e503c0b541b3836607343e38236995f135c29f4c4f86ca047cb2441cd86ca54640e647ffa4b234020e6c1cd189e5b543ff956f1bf91ffe113818703660d9439a87a90c82077411b87d10f121e14ab187ff06b23404428885324c220ecb7682b70fb214ac8f895ee8fff0d943c487350f5237e4ad98695151a0d94948864101561ffc0b2835305d20af40cc804f2a0a092441c883b24c22374b3b86cd1be212a4a3680bd1bd1313e0c381cd03660d9439a87a90c82077411b87d105621e244f189e11a06337467f83810d2a57c415d83872c120b9c967835305ca33dc08f811902ca458c0da854f005e313c89580a5201203c482941cd83660d9439a87a90c8207740c38789195e355c699837706b23404429883b039a282e15d91ca839b061c0ee8d331aae32bc1ac81b3046e1f446a985630f120ddc6808855100e214c41d82b10fda07346a184390a7e21449308a0b14120d9439a87a90c8234948818d4b09ae550c3ac83dd20f25bb41a692b302d6047cb6752b39416282406187b52ddd41e60bc850e9a030d641c94ce98ab65b12627c6392706538c9a687fc91c74994421816f04ee04940e3830c84ab12d496941cd8162194c25482490c9603fc3688199189e020c9f941b383ba06cc0e682551a0237ec113837306b20e4c4288843030e15941c795750eae24343e281c72af109561b29519036641e40e6818704aa07741588ce90ca20d84113878306ca1b24ad9950111c602ac3cd88f50a4a20e441d966b2c2d238e1b0822706ca241c485883d0fde23d4b0e932101560664471816b18ee047c10d821d20a25afa674c3651bf25464af7425583ba1eac1b282c919fe337412a932119d2))))) (q (q (q (ReplayFast.packedGroup 6 0x550297acef929e9237e51c8a351b3635949bb910329f603ac6c48d91026604e446f485da826217294dc35706b2330294ac2c12a61217638081d708ee05fc94d8d9b06b6494c94a885129f6498409d8d910a9e492442e87432ae94a6e1938476931b04eca7d485d870a075c1bb92490f661d0c34593cf04fe05dc15145eb8bce17ac3d74777864e3592380d4130e011c3eb158d988e0311dc380817f2bde59fc1ad925310a2214c935877724c20d6c1bb870e8eef0c9c68a470f8d2a47c43d7851f0e8657cc3bc4701a8261c02382c35707251c0623b87010c8205fcb35967f06b6494c193885110a63454930926b265247c2380c4770e0a4724380817f2cd659fc328832719811c1623b82b10e030da40bf966b2cfe0d6c929885110a649849359377064e28e451a8d1510ba3624b3b83872b0a031421c8d9108e204ecb0480552d1519861ad879a88ef11dc33046a186a214fa331c74f09aa1422330c17f2b1235ca297c5fd268d11dea09852f0c4e2a245468dfd02fe11dc15481d7070a088410e80490cc208b4b7781b105321a844c680df2da9198631382a903ae088410e8049038a173cb8344778a5e1c040c38dfb0c4e19846f492f506d2189c5448a8d08ee198c337955d0ef911de1c386270dfa1c143879629253611dc3bb529b870e55740d893812d011c3e1a682c304ce06c4aab4477870e58a42b186a508ee1c3c9c185ab069a4a6a9c1c70f0e6e5a3a97acd3319ba089c97a46618c4e2a24546817f2da654bc33a86610cda1ddc9c185ab05865c22380c1870a5e189c6fd82ab19ba34cc11392f51bd22a2454695530e015c265468a892a5e0e1c18781df0e52523a97ad2f50e361dfab68c4a301fd1c0629786270efe14bc1558a89151a1c0437296d10ac610e43879556ae0f1ab437e5705844e0d743ec57038cea566aa8cc55b2a32553aaefc0c102d514bea09852ea707186c0ef8221043a01240e2452f8a5e061a71bd26b26ed2fd61c281d70706154ca9895df061d21760bf8bf510ba34523d6d26b0f2e091e41d87d9059e091a2ebc75d0ef114be0bf8d730a5e175c152822d01d63dc4ac445d79bf635cc1af8df91bfa34cc34a91311bd235ccac483691bf237f4699869515122a341c387ad27060d3c2eb47ad95122a347a885d786d256142b184390a7e042c1c3812109be1344a8285d70ef20c14b47452f8a5e37f40bf8d730f5a562246fd27729ea00bc96183c12d991eb607594fb1bf637e466e865115122a341c381d7026e04ec0988df10a9e1eb43428e3702b648fa3d6d277005e4b0c06183c102d6527c1a08343093a0c3c15187430d16237c3d6452f99ba37ec6fc8dfd1a660ac4297550d86d654322ebc1b10c4219ec2eb570186d61c9c3d256ff86d60d4ab7ec48328d55bee087853eadf3009c01080ecade30e242b096f10d5e1f12b7bc7570f895bd6148853eade315842d587670d6a1f12a78c71709ae0b1a4c6c2a50c4e5a0c0eb83852dde56f410e94f10d4226340d885ab2aba5b5e161830eab7b0a940eb83852b790a5614a81d92dae00bab77c2a503ae0e1494e56e9883a024ab73c4d90e311c363be870d0efd51be1c580eb28dd5afeb5f821aadaf1e3416283528b4b169401682c6adab55747af93cead9f0a9411680eb1ee15b2e31594eead670f4c21856998e664a2ab49c35f26ed5a2e1609504ad0f12e441548c5918a1972b3fd67f1b355a0e0c8819304395a062418882acff0c9c6fd566bac2e36629c1d3832c5259aab39c58d0d7959be05595b0acd71af42c6968ea52b05fc5fa92951b39587e9329261199e4eac064961eac9353f4271562b8632373a12ac439050e5b1412a8496ac470c9c6fe529586ee154c934839301922144932926102e654cc9d581250e861a2c94a561f8d160a8ab0bc3271bf108fe11f884c8f4319dc39887a08e5b4ac43d286650cee1cb2b06c5f30b55582e93091f0ac0b190498d55f18e661e92af6c1d7252957ae3158220ab6756cc7b855d1a64249a4429851f2c1930165fa83191809572e1c495ecab670d34a9855ad8f965652ac4c31d064e36aa148c4d309a20b1a052c291014955e60e3827886770cec1658244aaeb075c3fe93cf02ee3dc2ab7c22d251e099c02781c38b92070aab1c2c30e524b4213fc27f0ff9556e806939122454b1e3bc85c50ef91c4e93292610e260d349635559808e59d2aa9d52f0dd61df2a63c63f0a724c9a471c37f11c5175e1df85d6a7bb1cdc3bf52c7870658aa6e0c37b2b11035e02b80d693c7005c00f809090bb05fc6ce96a71b311c9639b85aa8e430e8c1ce84e2809b013c02682e28d6f1a2c89541dd8e4a160c39041c18ac64e9c6e0417f83820d9c0bf95b283670d64123417f83821e240c396ad03820d9c9ee816503ba59540d9818707160b9c1a6878925220af46a9817f0d6e4b1c17446b783820d9cad981c127ba07740d9818702ca0d9c3d4878907164a44b2a82e71aa60d3415f82bd02fe0a7c14c96ad298d1ac635886b68e834ce4b4980c683bb07040d9818703ba1d0415a885d0e6a278a42ec1c103660d9c0ee87412b660d9c39a87a9056a061c1c5885d02ca56b23a0d273030e07041b381b303ba03ac35693dd0f521bbc37689e30e81546624d83d30991538e1ac824aa9a318dc24d505da0ba40540778fb8a7e70b9c02982e482ff) (q (ReplayFast.packedGroup 6 0x148aaadc025002e031a274c3a3073a1cec27454b1832252c2aacc7510ef5554e1bb9144aa7321147c084eaaa0314dc29e84909aa7150c2a08c9099373fac07380e10ac605f439d83652a0256d41a6834f1aa64a0c64d552f89a648f2397c2bf0e5d542620291d6928b251424f893ea71b4e348f183ed2409530e7dc90e902924262a58c19504cd51be9c68fa527230fac7d8538d87f210148e84be7a5522f9a929c35b24a54e0e0a790cca6cb053c874536386ee320a9a3c563030d44fe2a5913ea53f0d94b1882e705ca064452f52978322064c10f508f8322423a939c3c5003216aa91ec2bd298547362c694b0a387012c1e242e19f020b82397c72f25a12e7e2a18541173d0b8627282e109c545ce2e384e2802b005400980eca18b129c6ed50c18e5e5b8a847c193043541ee8fc921907f23ee282ac44f19c941469628172849b1534126817290e71e2c15d8872a01b05dc08944fb89f64c0277bc5430a8230a271ac35906b627aa70cc5432ccd374e267880108ea142a6a1c5430a8237b264ec36519374a44aee8352993321fc2b74c8d8cea12e4acb4c8386b65644b334bdb86e60dc45ed4c698a72126a602cf9702aa423257ec35906b62d2a519c51b011212b420749e1803a5702392c7290e4922c624b853f09a240123bbc777260d20e61bf9316833f067c0c147a38b961a0a3bbd60b10711c4e94b879a8b73170c94f45a586b649a214bc6412b2d094eb7c87a30b5509460379509012508e60eb87fd1ee1067e34883528213061c0cf81092b2a31a20d7c1af2cb504260849273033e565483e8239291a0a5c8b990d705e61ddc6d54239833e0e3c150959504720da4939810920b641f42fb85650f161a44b148353045a07bc94189e1049f06c4310821c8473042411c824f02ce435c847814d2379093e0cf959520fa08e4a4680a520b60e3c3c5856524e60d4c23b8111091214fa005c38f0f160db4948800a847305dc08481f1033e0e3caca82a1047205a40b390552cbe40348478f9f01e24144b4f91b3002e024c315841d0846470c8de91a5271a465a11cc19f049e0e3c939905b0d2241f43c583530c7a4afc11c424f803a00941274109833e0e3c2b2907d20b61e2c08482b3056a08b4146836906a6060c9398690849f0e3caca82a1028904260cf8a33054a5654364927306d20424127821f0c42067c82d874d0f160e3c948856525061eea127d05b0e9a56543c5838f252206c412783530b4a1eea084c19f180a523451982a52b2a1b2482d874d071e49cc3c583692522002c11d81f120fa17dc2b282130432120c247848904a259fcb3585b91162094c1a9871308ee2bf408484a90296427a458d59726ca2bf22dcd0f7218a43cc7f490e7217e00ec1f885b911610946128853f022211da602c19f14660a94aca86c920b61d341c782a124e61e2c1b4929120fa17dc34883532c52093c602821f0c424fc49ab802d028930160cf8a3320fa0e3c1b492730f165654150929100161a2c97895852cfe59ac57e913106be0d6c6b94afdab123622348c3050d2128cead0819e93c31d349f893570056051246fc025003e03b242ed2832b7e14fa3d1d357005203b238bc48f090610a238ac197005600840a083168e274a441a9826d0b4a19ecb4447018cf21cc43d14691821a11de38a82c6852b066c63b426986d256120cfc17f033e367414a8c9d064a37f20cfc17f033e0a5462d832b1ae5067e0c3826905a2067a134d617052a067c0bf826908ee1a446a1907b06ee0d5c1c9885324d658b2348cc6901d653ec1c5822d06d21a4472f835306020a8cb3f83290d160d7c8988c8c8d2353ec1c583692ab24c4c0b5447784d20a540cf844508ee350c83d837706ae0e4c428885324c249ac2b180eb08722784acb8e19092d11de0cf8269052a05fc1b49585071608b42b194fb01d610e4aac81071cbe0d4c9488477250614fc38b867b058e401418082a284d3585c14a819f04d20e1c634426985661a441348f9f1a8641ecb6e83570d2a44c40438c8c84d30da4b3a95590182012484782692246099416c8639247a4732348c369088a0314ac2900d2ab23e7c07a8c828d1b0da4060953885a30dacaf84241819e4d9a0dec3812b89067e14a817f10ba0ddc15a81bd1b32316c6608d0110aa201c0cf8d9b06da1c04891817f146a28e40ff820103e6374c8e191731b1217d4396419f86ee05fc6608d0110a649ac428926106b2316c51b8a330ca24d8c3cd8797033e147c92487b30e0e1a3434895b6837b217414a9413037908f61c28712837b0d5c1bb839310a60ad43c2817f11be06f41928c42837b3bdc11e8c9b0336448c9b1955b218206f412091cd211e0b443ec423da4d63bdc32893630f2e0b64123908f047a059480648df856a05fc64c8cff1c6a066caf49123218206fc9c892e3037a2bf242ec17f1ae60a540bf8c77056a37e466e819b26c6190432892ad1bf51c3e93293168e0343040df87a288ef0da406295850ac60bde21c937f08e10a560bf82952c46367214ad41310ba1c0423b817f05ee0a9477c8187054a08b41b4870f28de0e2c1a9967f0b4a0d6c929885324d653ec0759377021a0a6414f95e7058e0314ac29277052a014c13242f786ee4e4c1c9885111be301417b877691bf0ddc9c9839310a649ac42892610e1e0c9c46f53298ab6) (ReplayFast.packedGroup 6 0x469477c94f68fc70f9404c43d189ce49c4299853b09a221747fc834d06920c343e1876a87630bbc42c930483db1d7409f41dd84b207420d5c5ed26a10676310970f00c7171c3b8806323d61dc40318fc70ee2187c82b96e300c7018c82b97170b8e170c2e485ad0ede1dc40ce815b03563f547c2804305aa5b5481341ab8ee2171c0ad8fac833b06747e8840323e506760ad86510c9e3e147d6933d0086209a031d0570c42171c2e4861f0be21dc4031970b2df2100c1f48e071f0a1d740f991891f6e02040f640638ee21dbc2e185c7033a018c8f597170b9216b48ab9243247e010c16a864f0ca24b82031c19d2e2e18842e385c90c3e16b43b785f10ee2077432883b123ee44d4b8c81f3232e45d48828d55293a44dcb429059202247d4870875d00c600ec85b81ab23aa207c27885e526820f421d8c19d2e2e0774328864f20ae18842e385c90c3e16b43b785f10ee20fec1f491870fc61d74b4291772316443c88a94d308fe11f47ff9047217e01a48b4803d05e609d42f383b1251a07523f1c3e90b5a42dcb69970d242d077682b86210b8e170c2e485f10ee247cc8b283e900e607b4909875d216d0676b88819d21f6415c2e487712df20c8c28c8df50eba36ba0cec19d20ae171c2e485ad0ede1dc4b88970b2df2100c7c28fd500860c940ee882503550676310861d0b921dc411d9721056a415cb8b86210b8e170c2e4861f0b5a1dbc3b8819d236e465488d83e903e63e6c8cf91712e0e42da0cec19d0336194c1218f9d10c61f8c8cb83fb23791f8e8d787e3231d3e760ff8f911f3a1f8e1d887e303b9218e80183b12016218c8dc88eb03b9400e80181f3008a528c8b5500b87d20ec443188eb03ba4684a69900aae430ad489150fb8b861dc495650578b86187c3b890fb20ae5c7e9568de2a0af43ec31085c30c3e1dc482b92ad190d415e3b8861f0b8643ec31083252e3e415c1958c86ae3f4ab46c150fbae2e18842e185c90c3e1dbc3b890fb2e3a5c7cb908c55063e3582b90d71f0ee21dbc30f85c90b861884b8b90fb2e3a0c9418c8c64ae3f1d5c3ae97170ee21dbc30f85c90b86188487d971d0e865c7c6c293c91af95c7e30f87570eba1dc43b785c90b861884b8b90fb2e3a1d0cb8f832519115c7e9e4832b19015c766b6832918e15c560628470a1f75c7487d8da5064631c287dcc710eba0aec6ee962705ca335cb8a8651247e484c8b284f1226e43eab8ec32106561d0c632875d0eae320464493c986ee153c9e49252ae375b8c7e35717ae2e1dbc2e4956cae2f187431097171aea31761958c5c9933152c64c9248ae2f0ca4b8b571985aa44d2b69c5c70b92455c89a96d3080642dc7c257178c4218741938c78ae2b0cfc1a0911525a60c327c9cf9107d23e4ab85d70b1f59381e703971383e63e12703d1891f5a4b4c1f48fb6973b14e42714b979c0e2e5c24f8b9c9c0f12b42538e06ae231884b87c61f0131446e0ff911aa317010c41381ab03e60b548c55177ada607cc8bb511f8a96447ab86c04305aa4b82b85c1ff2269461e06e91e1230e010c9705233895612c45c8518781ba0b549195165a2ca07cc8c35709a5a65c1e3ae942cadf3455c0ff8fc6964b022459256e782a63edc88a8f7cadc70fb4b6ec14f2416445487a56d5904a0772b69d14107d244d2b47c12706f6093296ed4810cfe1e3c96e568b8a960d6c2b788a71152498493592490f321d0c38d877aaa370afc802951aad130d6c32891611a0159fe36687ed115959d61c687bea6234c442b8566b8ce251e2b2fc6190851596e3e8950cac9b19947fc473d8cee1cf43d4484d8f0a089c42691f0ac630e0489f5193a32610141fc918cabfb0e2cafe55818e765602380c36b0e01524601f9490ac5b038c3b042c5858a5b9ab15c6b32c9921a6036886890d74b3c435518586b64612a1fc553287d4b062a192c0a75f01fc9d7562386ca297cb1882eaac2f0eeca97802eac1f0df468e560b8eba1422ae0c54b2b8215b2af9cc7d18c604b45dc55ef86ee0dcc1b88d2aabd33e941fe8fc0abcf138417155dd86c21e62288c1930a2157561ba9316ab8b4aa45a05539819e583aa62c537271714f424b53398ab6142a634c53318d1467603f83e2a0a341442b74c9b8c0216aa170c2e11fd5304e28d8cec908b146c28b8b928d3f44dc28442e198261b8c99c83630daa52c434f86e10db6158c64d919d0e764bf442281b927161a249a982e0a717158c1cf84850a5d467637183630daa52c437086db0ac6595c21994c5090a4e2c42281b92aae1e3415f95d4a327464c1f6919c9827326c60986f92bcd304e64d93392b8a158ca1495e70e761bb40919538846316ac1188c12ab8b158c25e95dca7234e347d293911f8151fe7cc8f9107d63e4a99cd47f19364ce436d86e10d5a1b8c97e95c526a6547aae2d1152b12220c11083471f114ce6a3f8563193650a4af393392b8a126a99cc73b024656d4ab084eb267240f42c683e2abcf158caeec4972b8b14e4a8f547f8ac6326c25e873b0c4a10cc1dc81232ab2125c36a86e305d206440e8947f0441556629c84e69933326448b511fa23e15baa3fc4bd0862531437f947f27161a7c9a69559207557068ad88a6ab7f152c92455a18882124aac8c347067e0b92ac4d03b29824b4aa04d409093556162a5837706b2148aabac54b06ee))) (q (ReplayFast.packedGroup 6 0x17468f8e551c92391472e85e1227a17f442c90bf118239349978e529a3f45ac68f85fd2269347e1cf878f0f1a064485f85ab0b5a174c68f91770bc2017c7eb860f1d3e3aac7529175118545de0a78ea6a2eb4abc9ea4d1f9a3e3c148b8c4031e61347e20684051e05017610b8215069e0d2c18681cf03e2347c85f83af00b93ab61fc84051df5017602e8ead22e239547248e4d05e64f6a8b8c14f1d5b1e343c58ea71d5a3a8474f90590ed613b41e793bb2015347e0e78d1f1c9245ae0a78e9a9a3f073c68f85f71cba44d60a78eac9a3f17640e7805d042e08541a7834b061a07c43018d1f05e639147538ea107f24fec89a516582b63a9268fc5370a76142c0f885d928a22164460858d042a073c3c7878922ca44d468f82a505521a040a78e551cb2395c8b4c5af293545962ec81cf03e23c548b294bb1e3e1db478d51659c9e45062068f129a3f07c42ec945110b2230410a81cf226a347c35f9141029e39541fa90a6a283073c0f88611029e395289ace451d4e0fe4a5d8eb10eda3aaa68fcd1f07ca529a68fcd1f226a053c72c51358f1645046e691351b79450634a8db9226a372268fcd1f1a4644d627890a79e620fe47294217839e088430d8191069e0d2c18681cf0442172410b878f0f1a42fc2d5839f075e18ac29b853b073e144c1a7834b061a1e2c5298aa915723b763a48edd05e63ab21d7c3af1ca63c4c1f68f02875f0ebc72683f71df50ebe1f484031c9d085e3c7878d0a6e1e2c2f8876b290e16aa0e7c213039e429c10b83af0bfa42fc87e511ba26a3c0c1fe8f20a1fb3b9c2008ee0875f446c7714217a1fa429c0e78213042e0ebc882911b1d42052c74584e10ef544d620084071df943f602490fd039d446e1fa8ee6a20b44141f583f51e05441678984011df543f61f2933aa1f752dc7a450a7842e084c77443af80ea073c1f283ae839f084c10b8ee921fa084c104821703e2073a74ec5fd0a0e1daa73cced100da3c420e7c85906960d3c76585e11d3a0c3c77a82f526b24c140e780651dc639e4024878b25be3b842ea8419091e0f146de8eef0d2a4bf46dc968703893a7642c90fb11864abc89e8e9d26821e3c29e853703224524771839f0bfa445429790bf083a173c2e98ee11dca3bac8538ef0a1f7064487d50fd8426082410b81f1032223047748ecb21f743ec77a8ee70bc252ec778878f21023b8430893c1117e3bac2fb94b71dde1b1477250fb8bc2184430793c10b663bac77090bf296e3b9c77294070d8a3b8c2fc8eeea17f1e3c3c68191073a17542d550a78b6e11241d450598bbe178476750579e2e52dc78850479e6652dc79050379e2a3c141f68e54a04317449385011894a193c960500b8b660fac9c3500385b6429a7ffc5e10c1d3fbe9698fd588ea20027cdc37307260cc413d4f858d2a45127aac3750a9a148a703c3610ca24b02470d0570be218b23f1c36725491416038943c87a3381c8058fb687631dc43f183b107a214141f288e11c0e3eb48ea9115029e4382470c15302b2438484a8825808e4cea282c7710fc60ec41e883e508060fa428291151f6e086480145058ee21f8c1d883d10806054c7be821921ad0f461f291eb2e3608648de43b187620f943b883d11ffe012c282922302a64cec87945058ee20ec41e88fff0fc608648de83b10ee20f447ff87e304320fbc41243d18ee20ec41e883e5222a1414a7b815321f9141687990f5081253dc7be447b87c653d41e243d187620e741f2819d0ede17c43b883450f1a1e3c79d8f551e5e16ac20483ef0322064c7118e5f1e3e3b2476f90b7222a0b543ae8eb105e628621d8c39d07ca06742f88771206e0ec423f847b07a20d2c1a2878d06a21e3c741847d0b5649cc7a881910326118c1368ec91dbe0a8c7a5824304ea27021e8c3e5076214147f783d08a0b0ec4a7b877100aa3dba23dc3b107ca445481b8771203a054c7f443d188f644540ce876f0be21dc41e294bf08b64dfc93892fb004211f41e843b187621f8c10c804b07ca1dc48de81532676435a1d8c7710ede3e6c0ce87e30c4e23841f28f6f00aa0f1426e845b07623e1410a8fd51f8e397c28d81530a3214fc7be85770a0a04245d14fd582b646f21d8c1f105aa3f540ad814f006a3cec905917f21ea409c29f850502f6207c1d881429fab3f1c72f851b02a6146429f8f7d0aee14146c8817f174523861f282111ede01541e284dd08b63f547e38e5f02a614fc4708f7c9fab056c0a78f3b21ea14fc470c50511c13e6e9218fd507ee485a3f1c7711f361f8c02a804b1edd3ffe7ff901124160fcc911501187ee10249014fff9f8e3efc1f78fb69edf3ffc7e381591edd3ffe0ad815521413e167c2915707ee45027fcd18903f25c4a3f1cf9b0ede1dc43f194211ff11f8e3f18ffea00746f48d283e9232d3ffe0ce85f107ca18b437b87711c0e400c8059115232e100c7ff500ba3aa100c9055003833a17c431686f70ee23e7a7fccff91f5a3f1c1fd8fbe9ff33fe4204840323c13fe68f583ff24453e6e3b885f1033a1f8c7cd83e51ff25b747e34fff829e43d27fcc3e5033a1dc42f887e31f36056c3b896e69f3b054c7be4f9b87ca18b470383c51f360fbc1fb8fbf20423e7a7cdcfc707e612e49114e079c0e3f1c1f691ea9c0f0fa41fb8fac90c710ec2374827934a269c18c89a2904b) (q (ReplayFast.packedGroup 6 0x96e72b825b1c952d961028e5694a744d402e90452d9920c62f79082816f02dc418805d00a6070c1a790450f7112362468e4f1e221024789448d891a39441f78e52891b0fcc1fb8f20816f123405b805d14a6035c1d74a538a765472418c831091a02dc72a8f1507ee429a418c0b7091a294c4188e4e94a70fe48a047f99d5a393c1f58e4c8ba71fe47c0448d87ca017404c42159e263cc41f89046816f0f9405b8f4d1a3d02de2e985c907ca017410a8f051f0223cca6d87f91e7a02dc2db8f41091a3cc2479c5c91dd11fe602e853d29b6077423740b7842a17242e98f05217e17e479f8537073e06443c7853d0baa14bc7a188c71daa176402e81d104760f947c080d729be219479e8e6f0c5e3cc424680b71e81123602e904514a502de019818b088a0b2438387230112239447487db0ff2003405b42158ba60f94205840d042a081424648c58e9618bc98688f2891b0f1c02e81911e0607442ea90bf1f0208ec46385d90bf211144628f35217e17642ea805d091a182c8b486bf1e1a536c799448d9f02111402e81d10476230c46088cf10b212345b28ed98c5e1b0432e4b6580ba2d94740cf2729b63b925b2d4df1d0123165b28ed90c5e1b044629168842b174c1e38f0300ba035c39d82149a3f174c2e4805d1caa393406b8d1f0b621cec72d4d1f8b92395448285d31c9a42fc2fc8e59032217544638e4907ca176402e81d10b9239541a8834529be2194842826b119e347c46181fb0c15421685f85f91cb23e04222805d03a208ec2ea85c91caa0d441a294df10ca09ac72b8d1f2805174e2e98401080a0f947298f4d80ba4e9264dc4bf030d174e02e85c922e239541f293a48b9306442e4825c839f11f47a6405d8322017484285d3118e073c64d508580ba421430090bf226b14ec2715085839e017464dc2071dc5231e3c7878d073e326a0e7c05d040e073c4638e4a9cff150cb4548c7918e0174103820b1dd1231e02e820703e21e3c3c685df07f239fc1ce85d5269a231c805d3c10c221afc7848f0d8f1e1e2477594eb1dc93c263628eee9d3b01849de4e7f80c207c4886815b1e0539ce3c6878b0bfe0c2c3b549059ca2101c72946f188fa3c2210ac5af0b623d2479594df1e35017610a805d120a1bc2529c1571d2124160ad8f30842b186c10a476f8af63c8210ac1910b92097410a86f10f1e1e3485f85ab1dc614dc1a5878b069e14ec48283ed0ede0c3c77a862b1572294c3a4850915511dbe29d876f09c524164828f0d0ee23c3a482cecd03e24f84419887125e63c0a378c05d039e064472a85c90c3642fc726825d0de239743b88e5e8de3393c72481f105ea4f1c1d283ae84bb1e3c3c6839f2c19017602e81cf03e21814110825d0de2392472685e10b6624147278e73000201947208e7f0c16347c2478e589cff073c2d988c3255e394c20093f49ce7073c4828e4f0bc207c43c6878b1ce6230442c935928a239741778e9c9ce7073c8408e52920b16cc2f081cf03e201b41f589051cba39cca5d8e5b0eda397a739c3eb00da4fea378c25d039e181411081f10de2018488683f90bbe231c73f8610918f0fe403093fa8de309740e78605044201740f881911ce63b3477d805f0bc2231c9f088591182402c2058efd08fa3c248b48f0704b71bc412d500b8bc2452c73fd3c10d7e096c78348c79df61e343c58f0d118e141c2fe91150b5a1dac1f290849ce7073c302822103e216cc2028e73255e230c308860f1ffe1afc2ed905904b63b6476b847d0d8e3b42739c5b3080a4f62463c78f0a7a14dc7868efb073e14ba12ec25d201644ec02e9135020e07c47eb8e7300b616c43f9c15b1e6d016e1fc8fff118e056c3f9886900b601dc73f513b89c244d2739c1cf0c0a088489d90bf0f1216bc2d88e731e92096423491cca27707c412e900b1fae0fe489d8ffea26b056c0aa8e8ea08701dc434500b84ba073c30282211c92073c85f81f11ca60fd4a038e5d0bee396468f904284bb42fc2ec85d5073a073c302822103e21e3c29e853706961e2c1a7819104ba3924727818b0a5e17e41878e5d1cb20bd468f8e530b06402c12d8dd714c6395c2d7862f22d2230c9f3874507ba3722805c1cf0556502c0ac8e428b0718143bd425d839e1814110825d0b063c5c12d86ef1e3d160e12e81cf0c0a08842c185d5073a1e3c29e8537032214bc45e825b0dde1df245eced700723ccc02f840d229509760f881cf0c0a08842c188bd217e14dc2ea8191073a1e3c29e852f0b5e17647a7825d1faf056c7694f4f82b63ce245ec15b1e25097612e93e08b0742fc1d286bf04b6085c7678f1700be16bc3608f190bee160c78e4217a17e17541ce878f0a7a14dc0c8852f0bf2085c7a786c10071085e85f85f9074a085c7a38ed90b5e017c2c1c905081a22f210bc6c102b63cca02ec2170b060172740c47f1d01160e2c1814f22c92d967688ecd1d9e537c76b425b8f1e1e2412d48bd9e263c0c79a85f9217d160e10a81cf03e239547248e4516ca160c68f8e590bf2393c45e883187ea394a2c1c1f127622164460883111460bd42f081cf0c16160c3a584f31ca5347e3c787890d7e1b0472b825b84b6497a5b2c1f12762216446085e1039e1e3c3c68191217e39342d98b652016182c1fe8e4f1ca20e7c2d585cf1cae1b0423e8e5880bb085c10a81cf03e2) (ReplayFast.packedGroup 6 0xe841ce93d2806f172401b820500360e841d18029117a1bdc2bb86e9098a24fc552853f0f120d141a880331566099c4ea80c70cb602c473848bd8b9200dc2ab8c850db615f22e4c5c909760e7c1ce842b006e008c00d88bc8b93155c01b8205073e0e842e487cd0fa61dc42bd8ab914ea2acc56e8493030a0d6c55480c91302153c93445c9840a155ca858e51154a2abc2d0859307420e8c559867f0c9e3d2c29f446395ae4aa44fa4037873e0e7401b8421897610a201bc20514ea08141cf80230036172424e857b0842118c78f8f45012624fc72f8087006d1726102839f0742155c64284930d1603240c285c913022ae41ba926293b32764565865b13d12766327865113b107760ee919a9cf31554285420580360f94011809304090f468c883ed233508161ce839f040a39b41e887730e4139b69c683f7081a100c8e94e5587d20fd47d34e518e661c82102c39f073a1c84102946f1ca23f02102c39f073a1c8410283e908023ecc728c77307a12b761cf83a31d8108161ce8fa5073e3e841fa8fa7040a0ec47d584ef0a360e7c1d18ec115b90ebe2008fb2840b3944102839d073e0ebc2104e51873a0e7c1d78421073e0e747288fa51f620f9c7dc4e51873e0e7472883f307fe4742728c39f073a475c1f691f89c8315341bd90509b6b0e7c1d1960a990b155ca6546ed8dda1be41334a538aee14fa102c205073e0e745294b65880a57e2529ca531f420fbc7d14a5387f60fa47d742058806081251cc2bb06c648424a8c0230036024a47fc8a90ae11dbe3b78f3a91e70e7c011801b073a239e2158429117b18ac048482f819250ea2e9c5270add118e2e9857b08c5174e1ce91e11dfa174a30bc95102fe28e22e9c579250517263c58559250515d63c594f488c70e7478784218aee4a0a12dc517155108161cf839d08120fdc8e741f9808a574a0eed1bb09ea4332080d3b507fa04020e8c58d0b2e1a0a0d5d19328fd02de1b086510a861e6a02fc46309b61bb43cf92dd0aea132202ec6352ce619fa02dc1030067016c0198f2114a642fc29b834b069e14ec02e8f250b9217c42fa8509061e054c0ac8ea302b63a349788e5080bb016c0198f2100ba017c82281591d19017e02d80331e42294c85f805d01ae0b2405b8f2b0b62017c79481ab28fa3a020d5c03300b602dc52990bf00ba035c1648f211e5616c41a2834f05ce181446188c111ce4d0439187071e5a17f42ff8f111da239e40a981fb28c206ac75182ef1dca13b497884310ba5017e2fc85fb0bee3c4473c805f1e5904763ac850880b7016c02e8a530e76035a02dca5303a210542108423068a017406b834f05ce047485f80b703f217dc2ff825b03ba1fc402d8e5b1ca6393c72c8e490b62054c0fd88ff1c8a410c720405b840a17fc0ad814f1e6e3c4c7698e6d1d4a16c402d425b94a607442108ee914a6074421184212d9242fc0fc85f7082a17642ea80b71c96402c7718a53217e176405b8e9c83f3294c0e884210c2d074602e8a5301ae02640fc87f125fa017452981d129ba0d441a285d510ca09ac04c90bf016e20bc72f86f904b520be3c4878b0e861d6478a425b94a642fc2ff85f700ba02dc724825b1cb207ec3608c8483f301745298099217e02dc2e4834f069617c42fa830f105e07e4632832118e120be29b853b0a12392472e8e4f1ca60bd42778db483f317d40fc8fd68fe33cc40ad8e548067294c85f80330bfa12742fb9500806700cc3028a530c2f017497e80d6842f07ec76540979dc63bd42778ee680bf1c1c9e693610e4500ce0198a5300be109402e86171e7a536c774405f893a294c019882f00ba015c29e853729d2025a019c2171c96085c0198a53217e017c3008ee280bf085c019805f11e63b8a02fc21700663b8c52990bf0baa0e7405b878f0a7a14dc0c8852f0bf23c24765805f22963bd210bc0330c2e294c2ea839d00ba1e3c29e85370322536c78b8e570b92231c2978f3d042e22f2019c617093a294c85f805d078e00cc2e981dd29b6395c73887f11e8e3ff45b281f91e7a17d476b47f18bde10c2019c3c7093a1e3c529839d0f1a17547a08e4b1d5a185c52990bf0bb2017405b8eeb29ae39940198eef2d8e1fc2777c5ef1dde5af47fe4ead8c2e017407a8eeb29ae399230bc6171d5a392c24e882f14a6017402b853d0a6e5b842494ead94a6017406b81dd2b69185e320849d14a642fc0418ead1e7e174c30b91709e7f127452990bf1e7e17242fc86fe9e7f294c24e90bf1e9a294c24e85d5073a1e340c895570dfd3ab6041849d14a642fc8ba8ead11e63cfc7a1843122d53cfe3618ee90bde3bba756c083093a294c85f85d31d5a1b0c84284310bf23cfa842c5ef21093ab6529849d00ba174c8ba90bf0baa0e740c88ead0b923d0e2f791649d5b020c3c7853d0a6e10c4463852f1d5a3d0a8bac083093a294c85f86050d8e45ac8b8c3d5086145ae52980b700ba174cb648c849e7f1b1c3618f3ea2cb1274a805141a8fa3c6289dc6c32805443614294c4905f0174024882e9e0b1be4782508582b63cd2841c35106964b5475e504780e602427a6c5ef2a013d069a695009e4f1894ae44f15840a321c6448c81279231c2786c6e51a3d3c163c4878b1dab15ec3eb406180c208148864ead9daa1d0c1a5834f061e07e417a8c6a9a3f1e3c3c582872bf5)))) (q (q (ReplayFast.packedGroup 6 0xcc76483510a7a0d1473a826d08e2090c82a439f9e963cbc0198ec906a214f41a2846f1cea09b4226824319c90e760b584e509ce01442e884610789096e9bf949e840b4c8493381bc835712c42914063869a0d0c17140378be2018c316402d802e4e72014c029005a4054224900e805b113422791d68053486c80d844b23c9008e1bb8d00803700dc39084e91ca21c6c014801b064e290200dcecb0052150cb3389011212242c930887f0fde2b7400d85470a9614446da8a6e803700a40168205073e008c00d839d0ade12740d588e704b506ae24e8ecb040a17244b18ab909623c9c0d54029805a145c7658a851542558472887210a96288c54d871b06be150c3cc89011212499443f80290add06ae7658b08805b06ac76589311536150c54688a724ca00b4014c029073e0e8424e8925092100b60d58ecb12622a6c2a18a8d114e49940168a93090225f4b5681ab005a2a4c4988a9b0a862a34454926b0a6e1bb42d48f3a8ddb150c4e895dd0e361c82240c9311536150c54688a924d60e7c011801b07420e742ad92831e7616a44e889812552190453e846b09861bcc049848114e916a69418351006600a41cf83a106d21bb4248402d9d9624c454d8543151a22b440388a724c24994550854b0ace1afc70391f10fae2744500802d1e762bca016c22d154224ec01485a9005a008c00d8a8512fa440c52796ef012226a404380fd01fe397c06480ab038124c6765893b1ce2010454984b10ae2229c93289258ab6158c4be41ab83563b2c19384e9148d06ae0d5832709d224c20d5c3770356249468087f910ae21fc2b8849d096212b47288b031e4e2aca492c9250ff227ba492ce71008227a425889c506ee49942ad856313be4c5c4b441ab835639443fc8a1300520c841958a692dde26ea3fcc3770a96150c79441ab9ca20ddc2a581ab0a862b4449f8ec1018a1fe424e8b030c8244e20d5c3770a960e7c011801b073a5484ae08459114e1a541ad9265160606f44cb832b124a26ec0498ab30c4e0aac0d54a8d80520e7c1d0856d0ae2151c24e8490942f12c42b8497d954225f43f48a8493eb16cc08049d987064c5c28b944c938b229c2b849bf818a2a324cec08701f925be2a591f092bb12c44a8c3811f0925160938e408dd3152c374492580520e7c1d08563097a1242426d4470ad51fa61c193168dbb150caee46d7810e4d9a30bd33103e645ba2cdc381109914462a5854915d9131e89780b6898b1fa43cd446386a2166a1d1c3f108163e82014c029006f00dc30b4029898a00a47288ad080830db43e895f080530104014854b0dae15ba020c041098a131c7938945094e12b455240298082131c77a84c515ae00a436d86e31dea0e7c1ce895d073e0e7424f91a9231e0fac8cc402980823bd42628ad70052129c4b14029898e46cc1d180411dea131456b85410ade22a493584c7005a008c00d839d00521b649188463190a0a9c1558259137e14440488ff88747010477a84c7073e0e841d185470a9a15244ce8aed092605dc28544c780823bd41cf839d0dba1b9426384bd12a22ae2231c463255a2c3a36bc0410d16229c93089d8898f131402086e10dae249424e868b2aa6131a492d2ad15a11b561be9144898b131402083a1073a249423586d50db246ca4a8c9510355249625c8040898b0e841ce849d08d627d402086d30cea190424e84c51dea0e7c1ce892512c612b44aec42915712496020896f122e206c492899712ba06f43568a12924b25bc48b881b122249ac02085430f360d844b48925037a1ab44e2496f8a96010434593ab0f660e04356896e8e271c4c9d549f5893a0e741d08041098a190433a846d01563bd44fa8981161e27bc3568a1315360ddcb2849818a8626043cd49f5893a0e741d080410c8219d423680ab1dea24044839261107a2abc4fa8aa1221658cc50b4aaf80821a2c2a589d98f660ddc1c086ad140126061ad836113a123ce1ba8d008ff30e841ce84708b770dcc1c945a1acfe15c22cdc03304cd164e32786cc89031fe481b404191e6120494180370c2e23cc4c084811ce21a2c10285a10b361af45578ad10b2619fc24e839f073a0d141a880330fae3d2c7878f1f1d9216ec7a189d904ce09b414381651dbe010474b4f439536554c5874aaf9ce2127425a8ab31572150c8a2837714e926063c588f309024a0a49fc3a1073a031423648f38d1616842cd8ecb0d7a00dc30b8f471d9608144798ab9155e24fc4c083831e853d1e1cf83a10ac603ac2494f438a960e841ce914522561504320846b15493d0694481749e7f05548374f2d86b64dda794c35b08b13c962a4851708b1255e0438f7c927f24fc4ab84ad155d24fe25884ab127d2e5e5cb84a524653c561fc8fa29e1315ac77ec87d11593bbe28b8eef2ba9093628b8129049913a609184e885430e3c1504ef5873e008c1d080290ac21aa424d95cf2b5203b2568c5430a822b42777d2c50ad509061bf82408ce719cca3c4ecb8f1650da760c3a1073a19d4b8a4a8d8c8211c230bc617064e2a32756c36d02d53a7639a8e8d86ce0b9a740c2bb07125b7a738c789250532168f0844f20312b761ad95f69597021c7ae4aa9835a0ba24eac3812b8124361bb913e917b0e2448646e9894e15ba2e4d2490e862b72263c6ad228a0e0450040378b9200dc26388bc898b) (q (ReplayFast.packedGroup 6 0x391c72982d507ea1fcc7279115061a39141798c50842f00cc1a783450e360b9404f840d07f23afc7898035091a409c1cf881f222a216489e8ea480d300dc30280330076087c04f8345069e31c4193960118a900ee4b18219007601a429b86f90dc64e2a04fc033040207ec7594069806600dc302931e807700dc302821900660d141a7803b042e0874034846109d2027c3b682e5132e3152274c04b06960d3c034830d0066181410e82170a6e14ec282876d09d24e8c28544e980660d3c1a282e5009613a41a5830d0c0a087410b878f0f1a1e243c5853b0ed616341e2868109ce1444232897d132e30e2288c53d2af51416302877b0a7614dc286804b09d21814019878f068a1e241a784e12a860b8c28893a30a0a25f423285f08a0b1e2c61d8c47188230e43a4893088c3086401b803b00d200cc302821d042e44d43b690fd013f1e2c644834b069e0c3463285370a76143476e8c8080d300cc302821d0a76141423084e4807700dc10c803b00d220941d096cc80d301a4100878f0f121e2c04f8ed31d4a44f441692af1042450c74784e11e06010c99e823b2a863ccc3fb88e71e41027e04f81531d35027e3c4878b02a6056474284e11d3e420446192af11ce059475193b51cc101a60198eb30bc207ec75f80691d322094743948907423ae2034c03305e601a4a798eb909c2052c743403b807600cc75f809f0173054c74c403b8076027e29d882509cd00ee01b82190076006c7828537013e01d410086f700660d3c1a282e50c0a1e3c29e877b01723b6c76882d5215e289c6c08ecd0a5e1b1c2e68ed681733ffc46188c1104221648a1913d284e3a1204fc7890f16239ca54911a80770d2c1a7830d006e080437b860504320d443c685370f121e2c29d850b11ce1f5c3bd876b0b1a17dc3b791050bea012c1e284e7088a024c03782a30b52059415885c9047600ec04f8903104602e23b7d0590c1e230442c9341119624943f8806d0ede40e479a4925a27a3a82465ced31d9e1fc614191491d3517d624683f5012d123616a8f36812f0b5478d40378fe2025ca558036873f0d3c1a5830f1da6123479c420f841e0e7c65e864f19850e7e32d86511b15083e6c68cc50ca6367a01bc7f10432025c37a8033068a0d3c29d839f1c8e083c01b877305ca396c16a87f30bea45cc31647f39cba00cc723834b069e3924187848d83e652b2107c20f091a1dcc72d448d9c9200cc723878f0f1a0d141a5834f0e360b54172848d0ee23972246c01b0e860bd41878a19127d0e7e019893b0fe2025c10c839f041e123446587711e9e1dc43f9834f06960c3c019834505ca056c76982d505ea3582465c7f10ee60862246c09704321e243c589bb0fe2025c10c85f30ee60e7c107878f0f1a1dc43109357250213b40ad8f371e72232c769439f8dea00dc3b98925093a27141cf848d08120ffc8598f02873f14ec1cf89d12166138a1cfc033069e0d141728f3703fe0e7a4e8c53b0a6e1424019834f068a0b940ff8c5519020b547a984ef1e352716019893b82b63afa492c0330f121e2c49288e701b9249637a8037124a171c859862d138a07fc49d49c58f121e2c4ddc8e7091924ee1a7834b0bea0c3c29d85370a121e2c6448c8118ca1d247a749258ee644d204bc7f1124a08643b9853b22e61e343c789bb0ee224ec1a5834f012e064c18781932d7a209a04bc01b0f1a1e3c4dd877112761dcc29b853b04ba16ac28485f5132e025cb5e8c589377006c847893e93531e3c3c485c30cfd265e0198eb705aa3bc24c0c03313023b1416b8e8693030b5474949698b8625a24bec0331d6e39941218eea924b24943f8496380de024c023804b2d99249629b853b124a14f4448804712c6024a4b4c6e70d01258e010878f0f1a026400d893f8c3650c249dc033068a0d3c3b982e4924b0114049807102ca2492498c0331d8e0b4c74a4925924a052c0a98e8e924b3a140ac8ea4920b11fc15147f18fe2241499d80471d22056479849059d4e054c7984613841a527430948e78df23b52470c093008e05aa434c53d0a6e14eca8984011ccd217e0198f051d6d1c860c28bba8def00cc2da85b11d891bb6482840b081a3c82309d10d1d7917c67748ee507e23b8a2e4ce6f1cd60fc473445a99cfa0fc473d45118a76184a274c03306a20d1413293fd08c51206a0088c288c3012c9d4444980ea50321e5c5d1118d0e86025933a873f0b5462a42198432397c0ad8f3a84333be41cf809904323d141d08f3b080250e478743a1813208647a2839f00ea3c7c1fa8f3a873f0e7c0198ec9079607c4b5781f31dbe355403994d910b60e821e5c0331d920d141a783cb1dbe0834a7f80471d2e0b8c81243cb873e071c1e58f4504321bdc24088e11ead0f2e0198ec90b6a0f2c74b8ffb22850f2e0239427267601d475894a71e3d0e7e019844908c25abc7a2877d00363cbc3c7878d09d23b7c0c98d55293a17fc2d58e75073e3d442e685db0d8a0f2c78744e980663b242da85e10c1e230c460882110b2450c89e8e971d62041c038911510d23c7a230c01b089200cc764878f0f1a14ec10c84611dbe07cc4d584811eae17c42d585c522e512061a5834f0e860c3c99f44619aaa53641cf44499e5e112478783fb1e75112679784490432012c79d83ef10be3c7a224cf45080e3cea1d0cf0f1e96) (ReplayFast.packedGroup 6 0x106423d405f840e040a02cc5dd0b62182a01dc5430a96131201bc2a90fad000600081f1013e018401d80370c0a086402c877b2e1207c429e853700be1f742498f0d2d9201cca22405f83e214f429b849b092201e4b54828510b65b2202cc01b03e2064c30280330f1e0d4429e878d068a14dc2e888c7269a016403e849b0922017c432826d00ce5114b6440678df20aba02cc033040202e2000c0610076064c00088c70ba200dc302877b00c200ec0c98001118e1744019834f068a0b942e692d3013e01a429b87890f1614ec88a805918aa360c6c2875d207653ecb5a8bef1976550448092a9077e35ea02cd1150326231c2e8805902a60b547554059806602e2000c01b013e0184034803b032600dc30280330f1e14f43c685370a760004a4185df012e04040d285ff0b5622fc2d68981270e0154460934105060f3c74c805900ce07bc18581071cee1edc96541a580661dec27081591d0d040601d809f000214ec29e80330a6e520c04b803700c201a43028345069e04043a185091afa579c3bd4101803600ec04f80010a7614f401985372906025c01b806903261e3c3c68ec70bfe16ac2d683c8812f00cc27684ef09e23b1c7398e988003006c01b803b00c201a40c980330f1e1e341a285370f160d3c29d85b50002174427085ab05c617642ff860f0a12230c410809718aa36146be81a903be00fc6b087491d29025e00d80370b6a00ec034878d0f1e064c03080010ba216ac27085ff013e24c404b84ef0791025e1698e8a8003006c01b803b00c2064c302878f0f1a00042e685ab0bfe1dea000c0370b6a00ec04f80690c0a025c78b8f490bbe4e1c16a88c3118220849a0877b03520a0c0008ea9079e13b47394097806e16d401d809f00c201a408080971302177c9c3805511824d0414182d502b63aac10b8e5a820300cc1a7834505ca00dc2da803b00d2181462a877b0e8604040d28cbb1042118c15588c31a3e4e1c8a041018f1601a46c287891b0608643288d810faa35fc6b6854b06ee1ffc924409f80c201a401d803700660d141a78ebf0b6a080404f8f13270e230c41091431d1e13841728f37091a409c62a80351ca60834773409f806e00cc75f82011c7a0184034803b032618141a287810f121e2c1a788c725a617342e88f3305ca3cdc2468d8518aa360c3c9877b0eba1d0c88a903b1ac23a94a7d96b506fa0bc45f78cbb047e54ca030c0690076064c01b821900c23c0c08088c7039e230c0f591151d4a053c04f41eb80663afc10085b5297a3ce20e7c0331d7e010c10085b50f124abc41083ad267a06a40e7848c820300cc75f82010b6a040478941cf8b963ccc3fb86530cb63b9c10a8f2080c301a401d80370432073c03085b503d63bec10085df270e230c46088212682450c141815b1d123a7c7268047042f01f404942158df238520f5c201215e16d40f58f1b29f2230ca5e876d1e3907ae10085b5020312049c34061806614f429b853b1d72520c2ef885f01ba01847238eb70b6600cc6aa949d1cc63b0c3628100839f00ec10c8033039e3adc019821702b6391a0e7c037040201a401d81930c0a073c30081eb0ef644540a98eaa83d7006c3c78724839f1c6c857877b222a054c74f4069807600dc10c8069220a073c20684011c9a085c77041cfa20a3c0c202809f842a394a034c219006e00ec03480330326027c75f8201039e231c2e68f3303d6085610b8ee683d700cc75f82010dda394c23e80351e6a409c2ed92e522d1073e3028f130bbe429c1f882151e42073c41088c322d23cd47868ee6839f3c4c30290a700663afc29e85370a76069c1219512813f00cc20683f5080e027c75d8e4f1e220804a5b8f17039e3c642ed9169118620840d38e691aaa3b8a0e7cf0d1dc5027e203840d013e073c37686131dc9073e040847d2872396204fc193118e1734040840d013e50e472b409f8bb6101c20680690e3600cc1a7834505ca16c43c4809f0dda391c10082d522d2230c41081a7034a38fc11d8e4b08ca1be4107409f842e0e7c7724069813e01a40c981eb07ea101c20081cf0796118427488c720ae4412274c5d10b963c1a230cf2b21f63c2a0e7c401080e0fd40c98461118e13a42e881cf1e5513a6378911a88c3006c3c7878d220a3c6c78c85d126990f2e0f583f50066176c1e591051e363aec27082011d1645a49729142879707ac203809f00d2064c463839f1e56174488d439f86a2085c2ed8073069611fc84192d503e256248b488c3119e326c2d786412a76111476c940d12f9085e3c4878b11ce184a0f5c09f00d2064c0198ebf1e6e080410b911b220a1804463847d0b963cd479985db0d8218bc0f588d51042069c43482439aaa3b9a0f5c0730d3609c4773820d03d5085e00d80331d7e08042da81930c0a1e3c3c685d109c2231c9a685ab1d1e085479a85d922861b04a64409f832610341fc84051e6e3c4c1e58f0280d3064c7298e5b07ea100472783cb1c9900ee01b8605043200cc1a88345069e027c01d821f00d21bb41cf821708c2391c7298e5b080239342e884e100be21941718e431cae38fc136824288c300cc1a8853d068a14dc1a7853b081a101475f8f371e061744270805f10ca0b8c7478f3304da544c121c2d3048630e21cfce49081a3b4a10bc033069e0d1438d82e50c0a087c04f834b042e))) (q (ReplayFast.packedGroup 6 0xc9c365479d8af61c9423a800110011b2e4588555282a008454b835f099e27442be818512f207b436584e5220e1c6c4ef850d024a4b2c2ff8a9d2496205493584bf151e1e74a858a7893bf1d7418e8a4a83db1554010802b229a07b42d446cb8b2a0064a708415207a1b2c1e249d19162505454b835f0aaa1f343ea857b153a2a3c0c284cf12f25504480937714f22716a7a8439000226ee31f899782ca4c9a458d415032600840158197030a050445887cd0faa265c193893712f22a0454e8a8f025a5a9c525937d13f9265e01580210282064c0cb892d143e25c451e8a2f1486081409689ba916300ac0108185028250544588997125a287c4b88a2f2baa499440d8851122e27144e895331485274650f85ff15ba28624e2ca1f12e2271452185ff120628624e2c193032e08143a489bb93ee4df450c4997830a00ac010814103260c9c4bc8a810252265c54e924b1036245c18e8a4b13761d0c18949bbaa6625e24cbc3270bfe240c525497d86ea0ddc4cc49638faa09f249fc5550af90c96260857c86370c6c1928a4a92771ccc938493193260e2c507492592161fbc3824903863a0c8450f48f7832e0644b0048cf8f120db494848cb90a2147c9f748c78aa61ac245fc769224d22c651e8327152d21ae1c282a281731d4c3a680b928f11f1635587c490d3075c97c486581fa511c2b7485f82fe2e5242dce551f411fce14f92cf05051eee2ad83d329d91e061d992b90a72139237bc67d2b351ac61ba88c92a71070611a964c804b00945be417b90a21c12012cdad0d62373c37b8c07004a37540bd8dc32b26129c66881c106ee1fca0e0c6b11b9e36b498e878082f71ac46e780251baa150c6d686f7180e158c0bd843903821fdc320946b2b3e1274000931d0a7e133c6e441c186ee0dcc6eb93d71a4d009637b8c070382214442b926110fe00946eb876f8f8e002a012cdad0d62373c2a595bf004a1d0c3dd876e838305ec1b6816b0f12158c6d68a61064e0cac6b38c6b023e046439a8d0323960abc6eb83771a02334433381ad229e19e4a4a9591057e07040c1806900fa01c430d821e8def1ac4a0e417b8d6205ec0c346f18e7e57848e546eb895a15c21d8c541094e3d520bdcdad076205ec5be80ab0d62373c6d68571115222b4459883b24d6201c3f780ff0106022404383271b7231ac6b3862b0dd634041c98cd106b655446ea825f23951bae0b280ab0d62373c6d68335065a0ddc6eb8d031baa150cb33871b05d206640d6824519a105ee375817b02ee2df40b286b11b9e36b453087bb094e12b46e18db904d2030c05e843929da334408096f306b2372408785490a2e14fc22c878b06ee375a375cb7d02ca02ac3588dcf1b5a53ec69383730dd6127425384ad1b8636e41348cd12ca21904ac546eb9b5a2df405586b11b9e1bac06483b128911bae6d694fb1a4e0dcc2b181650d62373c0c18347004a22cc3f793210e0a375474e8d668d6336b43788185180e36b4ab08dc90d6204a46eb86eb0ded216606788f690473d6424a87b7824a1a2cb1c47658a2e15b2012c7b70ae1007e012801f0a091d7e3b2875f00d11ffe2a695388fef0d6c8b083928fe70dcc6eb95e31a4d1efe39e87890ac612642688439092e1a243df85f509b61ea23f8c36d024251023dfc439092e1a242fa846a8f7715046e185431baa0db439e878914c212742568db90872158c1d983b7093211ac26884d30cca01a415783d529d91ede28b87819b921e046d6476f8ada145c28d876f1b911ed61e993388f470ddc3824793845a02ec07193a68ddb10e49d943b186560c9c1d88c6b1ace375c37687cd1b9e145c28d8dc91b721d54ad746ed8e761de4ab987550dd90ec61938d67065631ac3c9873b0ef21dfcab983b11b711e4e1938d670f2637543e98dcf0a2e55846e447938f561e443eb8185180e1bac6e48781aac21bc23b7cdb90ecf133c9cc472da55a504430587a28e4b12eca1946f78aa60e0c0b9881b122e54cc3a183270ef21cec6b346f1864e359a376cdb90a323722375cdd71b5a575493288510fa6494c6ea46b18f9a15640b684ed028604a42be84bb257e36e45be8d27011214640678f7904a240ba130c6b50d5e01a212bc25704c20d4a353c10912991a8e14582b28cb34d4c9cc46138e7e49c22ccc597057616642c681ce8bf70e1c3ab88bd1d0215943e285fb224e4f12305c36b2e021c04958866700d117fe3ab952c8bf317bca3145f58c6a17e403445f188e64b8c06e45ddabe251e41a0833f262a1efc35180b88bb31f5431387028b93154c2d643b7876e030c23645af8c821b2a2d6c38324ca498466787b30b570324345952a8b5315540e9401b803642a2297c01b2a35144600d96168a0b006c94f44e98036588a118c01b0461131600d8c9c891b006c52f448b803622c2240c01b0e4911ee00d8f5e88cb006cb78446180361cb2202c01b20a50f3e00d90048797006c35843c9803655a21d6c01b2aad0e7e00d87ba85e3006ca8242d38036512a157c01b0f690a0e00d87b68487006c245423f8036579210cc01b2cb9085e00d8766842b006c435420780364fc20f5c01b24a1073e00d956a834b006c353410380365572080c01b28d902e600d8658813f006ca47409780364b0a03cc01b26b901a600d85aa805f006c01740678dd6515a030c04b00ea) (q (ReplayFast.packedGroup 6 0xe46a14856313ad00de1b7857f119e00dc15880ed072206141c386e513ca189c00c8021252e254c04949e58b4616742ca85a7129a2bd450495f527862b024a9c4bd1c6a0e4c429926b10a249842a595bf0f661d0c345849507a6293c3bd91030e36386453246e58722060401b80ed05620d2c2a3d4290b3a165436c86e50dbe40fc4f29296872300dc07682b1119e38d41b7839310a649ac428926124ca1eac1a5859d0b2a064c1c889531392259c9548983087212e44eb868b0db21b7c3d9846b252e151c4f2c0610d11275ea9581869393498493285531ca605ca4a9c959141e06f44c94037919e38d41b7839310a20e2c1c280371326419c532403785160a241c282a9119e38d41b7839310a649ac19f89d7006e248447b89530ca2396201bc8cf0f562724a95803693af22c456293770ca2275a01bc2a9006e04224e4c2a9119e38d41c9885324d6150c2a5866113ca398c55589c88aff233c48f89b7133e269c15682b52b2626b4733838d07160e1414489bd12ca2694096857f135d399e73395a91379399e4db8193032a494c428961f2c662592732c8512c3e2592731c4b11c0d2b862d1859d0b2a169c25c92bf0d521584129940495b34af456c4ac786c621ca555c5430726214493091032aea152c570849d158e12b43d9843915561a2cb5c4e61824a4de272ec64f0a8a0ddc3fb4e5b832a06441b4826c9cb307b44a68e558a861fda729d1672a651c660d896b4846b120411a416f82de1c0e3ce81868c3b133c2ad83dd02390f0e267855b07a64e643128431229a1c0c3e2876d24e108d604b927082df1ab4267838b29f603aca3a81390266187415486cb02de0a7ca2f802f03b60d3411a84811ca61c6403483c309c5394e240855b222a1d3c24d8e5300d11876a7d8133027251d44c680eb07161ab4267855b0d3e0a8c1a68195046608d4017861d222a1d3c3ac849b00d21204729c3c317391876267855b0a120f74240871900d218743bd469fa85a1a7a728c0e501be00bc23d92949c9f189c154822100920872726c30706020d4a3e8c2c1277d051e04081468f4b53d496946158e661f44a3c866b0cbe1e943ba83410c2a4b440344e4b89a21262724c19d27b92bde32d8af69c8f0a9c9474e4586da1ea2721c01700260512465c3751a02232cb4445dd88f653ea05cc7c701721ccc2ee4e4182da3faa12bc03304ad017e019805e96cb0fdc72a482787fa2d9218dc31b104d38fe2ed91689c7b00cc7f841478066051a550c757154116e636985b88f8b011c88445ff871a1f1200fc017003d08fe1a4823e88c71f342ff4345868a118a711c0331d6d375e0198ec8848f0d7412341cb8316072a17cc37905f1073e1c281ce8e8327843a04405870a101219dc3732ca108c61d6823084ab0a1412a432f865e0cea6eac3612c39373e15f90c0847f0d4411f4db585861c626bec36d251619f40628269208a557a2bfc55b0afd35563e395f09aa7449c35d81c1042d17ee2fd8fea993f50ac51e45fb8a862cdc2a18c7b0a86354c6aa8c9f096235f46508321064e31b42fd8c5e9afb26dc1bb8d7d188a1a34ac3826918be046c382885710fe0abc2b892790a3632543dd8c869afb159c3d587d706ee08ec68082b510ae46cc43f84b51b6a15c26aac54318f6150cae78ca11aa60ddc6aa83931a020d5c622958718bd35562a195cf19420ddc6a989b70a3e214442a885724c2201c43f87b30d1635542b88d7d1b6b146c6434d7d898618941d984330852020c03a80ff0156531c993843d012d35562a189b71aa612742568c87076610e42b1942901ce03841db8097005e139626984e49a4f08b4b81471583261c5268fc7892dfd33461c68352958b0064010802b032e064401387970cc21c6c2a1854505ca07b45624c9b8d821fda642c54b2a8d287e51a8a8915f2326c4c540ed8042009c0be80ec85c30b840bf48cf919e287a635c36f14960e141c48c6a943f32140c34a1986da4c6a18dc31b143e0c7c50c465987a6196264ec96b024e27e264dc357118d3226048967c957b0ddc1b98a1494ab29545698983025a2af2642c7e303d921ae0c9819510d532062588f84919f233c1b683870e66388c4814c6b93fa24dc54789792d222a72563c4a709622b1a632c6952c7127961548523124212c44f2458b8e3e1c742c54b0f832e06441b182e296130d8c47b4b03a77256e2579c193032e1d741874aed9406260c067894095af065c0c8943495a319441b887f695734c041e9800093ef15644fb4ab38e864e62557c7550ecd2a963ea952893ef1f3ca9449c993ee2722550c193032e0e2418741499f8e43d40a490a0953717244284a93824a13da546c27522392a161ba837112e929f6000855b093129d62a1856c94df0d947114a6984ea45b252fc5170ff1293e5728abd2552276a523c36502d529062a18c82947b0004a7a4a278f160e3c94849039206289a517c9cd06422722513ca19064e292a511c4c32b75284e3d986c30add28065008aff0ca62b32500c65b0ca22b1a4fbca650ca229824f7c67f04d9263e4c19377131d27a653289c92b2629524b1d2e7281122c64f292a9158d1e762ab89628d97064c00c802103225afcb4141eda82a22c42aa86cb143e28f4267835b030a25c40f683750f3a15f43e68a432a8241a24efc001093127463e682a08d97) (ReplayFast.packedGroup 6 0xbfe3c58389252107260768b0903d906f60de95cf01da0aac18f89a713fa24dc0de878b0b4616742ca85a704a625e406782ff0392292c1c4853386d24a4217fc9370326412c37c87cf20922a2425382ff14f10c7e0de878b01da0aac4678369144e4a441b78389063e0d6c1c9885124ca14cc48d89331b824af44a44533919e03b415581bd06d2289c3c5929107120c7c2d385950b4616741298019004200ac29987cf012204fc2a3867512ca269409380cf206119d60438193032259c47c78f630dbe09d47e94547804200ac09f89a1193a255a299c78b06d24a441b7835b072621449328389144e0bfc2998c830fee1c6c3208e5b02ca2b5c2a3867514060ec44b546758ffe25d418c89708a8f28244c5960715b10c7e4db82ad863e29920dec0ed119e06f454e895f16162af417f8ad30a8a320c3fb871b0c82396c0b28ad724e207b45748af9094e4c720dec8cf01da0aac0c98019032a00840c882ad126e2a5c4fe89a707020da417f8a790a8a06f40c28a890122129c3748087228a22b440380ff01fa02ac13a95b11f1d06f61b489a713fa24dc2d1859d0b2a00640ca80210b4e06441298979019e06f440c88070122021c07b966f1ec50bee1b181ec855b233c07682ab055a0cac4db42ad81da2af415682fb030a0bfc2a3854526c61fdc2bfc71b0c82396c0b28ad703d9151e4c1820514050bee0768abd05fe0bea299c5432b8d0bfe06286751cb50bee15680ed05560bec19589ac85f70aac929885710fe151437495fe855b03b4467895912524c84428885310ae4984935887f055a25342a585431c321ecc3fb856f0e361a2c320849d06d2396c0b284e72ab214cc29d80d526da05f494842ad92522564990885124c249942d1859d0b2a169c0c28557097e094c48d924b275604a4345894901aa55020c0ce83252103b60768feb0562169c2ca85a30b3a03b412988cf030225644908937123624a44a6932110a2214c93592a912820a2c2e4895e8303060415880ed119e0ab4aa282b0855b28244f2817f15c2287a0c0c2b10b4e16542d1859d01da094c4678019004e1b8c0c082ad018e0bec504817f0516287a17dc5a70b2a168c2ce82532a5506062d1859d0b2a169c4e689eb030257d43e789f0855b0ac437c86ef0dc603b446785470b4e16542d1859d04a61f3c2bc82ad13fa283cac9940514050ab61568a9713262c2c71a88c6855b4f0c15682fb2a0e2b4a17dd3c3040a541c4c142ada80a29e2076c0ed055a061454442ad81da0be415689fc85f3233c54b42ad81da24dc156854301da0ac44e68361278629e417c82fb02fa5864a83843909722a74320803b0a364c9c53842fb8ac6541c36c942885f305940b48a27153a158c21c838105f250a43459145095a29c436c8a2285f305f40bb92911d62052c74b42ad81da0ac44e686e30dde1be49e18a7905f205a42b1843911c65012076c0ed12a623dc15882ad119e38d4507902b157a28541c9854b0df62144345915a81db254c47b82b1055a233c71a83730726214493080ed13d640ac4f8854b25321bea076c8cf1c6a0dcc1c9885510f2214c935895311ee0ac415680ed05f60bfc2a192a90fee19042b1902b12be2b4c25c8439207e1a241d283c71466288c55a42ffa0562c2a17dc37307262144930854b0f661a2c37d89590ac650a42bf40ed844e233c71a837307262144421926112a623dc15882ad0326065c064817d02ee09dc13d868b01da1e14adf8743062e1bec53282fb05fe3abc42346fb8a861fdcaba8641093a189c37d40ed85625864467895f01da2c2a4a9c185129a05fc1938a34925b061457a48f78ace0ac437786e30032009c2a38563018e50a40b4843911c705f49488a230001151e46782b10dde541c4f282f985621f2c37c86ef119e0be471a854712b22c2ca83857f959a150425395748a8f233c15886ef0df20be471a87cb157a0e4c429926b0a8e248495495071281151e2a188cf05621bbc37c82f91c6a1f2c55e839310a649aca838547094e4aa4aba89f08a8f0ac43e58abd0a86320c38d88cf1c6a0e4c42892610dea2b4c1c8d57d2b7d0be649b8a97139a27f49e1946b14f10a2e354964283032704102896681db1e0c4678e35032e564c0768181142a26649908227019e214447182f914d506062d385950b4616741298e352c321aa42b087cf2852280c4c189e50a9a1ac2076c1852b9e00640108027157a2b4c57c854319061fdc38d86410a0a290ca83816902ca260494840378afe233c19f834b006e03b4513818102fa0e2c4af8a9d161627c415895930a8e2b4a076c36f067e233c14580ed12b2248449b891b1252257c3c1835b044e0e4c47b815f07122144496910112650a2e46782a9071a0e1454e8b0b160a27c44cc8a6b024e232a076c36f119e0ac4076828b1c6a0e4c428884312a6285458589f11332564c11380cf15a609ec345839092a738d41b7839310a203b41c486a9072227a44a98a0f13d6264c11386b1019e14a417c495392a62704ac98a0292a7499471a895312ce581c95e89da92a71e0cac9822715da0be44c1428b952e273454e89fd0d524f0c1c88a78806f15fc01b88cf152e27341b086e512a60aa41c5828905162a3c6358979030e4c8ca9588151c6e29e24a9c9cd119e2a5c49b834b056227f407693c30a8e29e2372c557268d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e43085c10fcd00863209620803307dc0c9819700320c3c0104019804e064c01581910c2e00643b9959103da20d401041f7804e064c01581910c2e1dc400c402180560cac1918a4a803300ac0f88027032600640108191191100ae01386cb005507263aa95b8832b0e0448a402b934e06544de802b144e0d9419389a2832b233c01589a7030a26c42fd89b706b6009c1bb854b0392267cb448d010ff255d44da8851093a49843d9891f0d1612b428b89ab078626ba015c8cf136e25944d3835b06ea009c0ca81910056247c1c9885124ca57544d781f7133e07241b4854504ca03144d641f786ea0d6c1c988512b2626b42e48575137900ae4b289b7134e26c41ba85fb0392267cb4489b50a9a0d6c013819307262144932926102ea032448f86b1134200ac14e41c9804e1fdc3208369296106f60fe81bd230207d47e441bd840607dc7c640cb83e6460a01bc5450fed00ae34586a9275626f2013c02b006e0724356830d019625e454e8027087212e40de80c90512333c894881b0e86245c1158a8122061c5452541bd861a25e4435954f149604b45404027805600dc15380cb139a0aa44d38937037a233c2d18595032600640c880270d0e031c53c865b01623fdc81190010dea07dc80f40cb839200ac01b86ad061a25f412981bd06b60a9c467839310a2499406582ad133208ac57485511b8205d453580c910d508ae01b84b900561ab417f40cb86b61ab4186897d0726214c93588510326065417d822b2c3e0e1406589e8845727c4ac98ad28197057c93092650d5a0c344be835b0f061afc1388ccf2a664eac17e80cb0bc6211c318869b11aa08acac9816f14a90c360c9819507165a5217dc9832552259a156c1bd24a62144930803700561ab4b1984b9055a0bec14482ff130e4f2488187430e2a25d217fc4392d7228f217dc4392a5621acaa7898b12ea261c3a495be855b00dc25c8439037a494c428926124ca0ddc01586ad032606542a9961f02e654cc2e483850512553c1568a5b14b213cc3fc42ada4a6419c4284253806e00ac35681c9037a0a9c0c9819512be2484929885110a649ac95489412c6610e425c891b2c3e0e1414489332a9e04b44a441c9806e56a401541bd805600dcad488cf161600ac01b88cf152e0ddc15389eb032606546808851037a24b44c9961f06420e1453241bd805600dc4678a9706ee0a9c4f58d0110a249840c981950a961ecc34581bd2c3e0a8c0758992837b00ac01b88cf152e0ddc15389eb1a022144930854b0f661a2c71a895904e20e14144893114ca0ec40968acd2c4a2b9201bc02b119e00dc2b381c912b22bfc54b81bd054a26dc12987d705fe0bec1c282ac85ff064c18642fb92b214cc0de42538392233c015803712b22bfc0de878b071a14ca0deca9704e238d4129899312620bec0de8b0a85f7064c0ca854b06ee0e4c42880eb24c24a64151425393d638d4258854d24d20ec447980c9159a214442b926524c221fc92b857104a62c2c64f953309e62b92129c193032a0e3492041c983923fac01b41c9839224dc547803704a6072417d802b0716233c01b82530392159c0c987d7134e0bfc948830d9bae07cc76f42ff86d20ad217dc02b054a273454e854b1cc5094e0e4803700562a3c49b8253054a2734731854927d62a02129c2530056578c15a4253839224dc0e48a8f006e00ac12982a5139a25e42a68e6284a700ac1c6878b0a660ad20e4c0370ace061c1ad80370a86159c01588cf03260064010838b03921f5c12982a50a6602446eb8edf1cbe07d448f89bd05fe26d2129c5670fae0e2c2d185950032065401080270d020bec9298253160a27c457784c485f70d6c2a1885324d6198417d8651124227c417fc4b12ae90bee429926b10a249841ad854311622c142a583772aea1ecc24e868b01d6158ca024253a4a60c9c52141c9805606f61c58019032a0084013878b098a569c481418186b6150c25880ed8ca249ba01bc03701da233c3eb894d02fe28d45448aa10632296a076c1ed0e7629ba01bc037257e00aa01bc6a7119e00dc54e8b0b160a06144be835b0726214c93593772a162b4a01bc6a7006e060401582a5119e26dc4d380ed06ee0c3435182892a5615144d641818d4e00ac01b82a503260064010819703223fe4884941726fa2c3c18d40ed832606544db89a724a606147324037919e0ad40f8802b003206540108027006e03b426281ec81db16542d186811e96000429b818501da0c9450040ed832e259c5fa8a2e805700ac0c081bd01da233c0e48a4b14d629944fc8a6126420c7c4288a5b24c225ba0e4c8cf037a00ac0e487d70d4e0c8412942f98e861de2129c1bd00562a7417c8a8f126e27f41c08543190100ae17f8181037a03b4467831f04a600ac4fe42538302292a015c2ff01da00ac17d8a268057233c07681bd03020bfc18f893712f2033c46780ed037a060417f831f12f2169c2ca85a30b3a094c49b8a8f0f160084015813f0a66049c818857b117240b4254952b14f10c7e18f832114c90c7e0c28a8506b60e4c429926b061a147c2a281ed2b0e0d6c4c78aed0b490c363fb857f19050bfe076818706d2289a0c0c0ed063e14cc0de836905fe072446782b30fae00041f28dd703263b7c0f882ef032e2bcc315830d11f63d140c085b500ca518218fc1c91069) (ReplayFast.packedGroup 6 0x543213ec18504fa2c1c0158ac92a161f4c58089910f7f154c2d686e990a2494a13ec02b2a222b22015c00d0dd200ac2ac827d155a543c24e89550f9a4d540c292bf14c6264450687bf024e0224035c0cf00d603f23e7cfb923f252a48eb4531878a441a13ec02b0f9e156413e402ba82a00aa208cfc723d652a4905402b830a1ba4006879d0b120e541cd839707322ab4583899116021e141bb815f0aa615141ad85311092226c48b890910ee054c195814f064e54cc3cc802b08211f9e0448fb88f7f0dcc1ba896c881f0e541cb8089081d1ba63df815f0fce154c374941510151ba61cd83990dd1202e3f387bf001a2ac4250880b10ba208c2bd94a912b602247dc85190c162b9a411c80b001a2ac42a98375072e15ec4ad91f9011214649b38ae70192208a42ec7e7001a2ac4250880b0f560e541cb885d231a239c8e7485d8f7e0e540068ab10942256c405816d10ba02249778fa290bb01d40068093008a011c5238835864e28fa405c00d15620e541cb895b0112202c8ea8fad00ea47aca1381592129202e4ad800d156202241cb880b240652a47df480b92b6003455880890aae00041cb880b24163edc28c804b15ce4cec6e9480b92b62ac4044800129523f1c28c8ae725ce374a3f3c7e70e1e505458687cd0ab24d541908a668e1f0e541cc870e8fcf00343f347ff8aa21b2c3d395d48fcf1284254893c8f7f06140068395073225fc2509415132a1c3e1ad85450f7d1bee1ad85450fcd0036006870f0df606144ca47fb8fa615f23afc2bb2c111c3e3af870f06b600340c287fb130a15143f3879d13211fee0c2800d2b0225cc193870e8fcf0e541cc84a90f7f193c8ae93768e2f0f4c99c95d71eb2135426b86db0e2e085c1de81f68ebf0034396c185123917ee2fd888b09ed1c3e006818512f5003600686fb8fa61c9236cc9bb157d14c60af839b073214c440e8172801b1c9400687cd161a1b6457381290faa2a6458095d5064e04b4b1c9265147e299c34a8851142223cc0f589ec8db315ec00687cd161a154c1c181178db203240ba912910361d0c48b8c3309760f4c05ad3e32d7100363e6800d0a3e154c25d8a9f06ea02d43ea8b06816b5a243fb89f30c82193cacb8ad4801b1f3408b86fb06ea0d6c00688c90df100360948127024a057c3c1872d0bf615141ba835b0656054c0a7800d119205d2006c1650af60f9400680050b0e1614387875f0832105c7dc8f5b1f8203c43fd80b48ebf0e548eb8fa5201e46440788047228e252ca1189348e5b0dd41ad96348e1f0e5c8fc901301e2252ca0d89348df72a7c1c1878302be1bec93585fb0a8a046c090812314f628841af870f150604a498b963910361a2c48b87d5152247c44ff81fd2a551c3e1d991070e3605943cb8641271d1bee1c1870e822f1f343c1815f07360e6408b8a9f07061bec41b870f92222054a998173262e1d0c092954915051bee2a28a7b0df651a4480870f1505045e1ba87cd022e1cb440d8173072a0e5c0a9814f212e424c20c8f6a8e5b0dd41ad885707251c56522957114d9045e3c1815f0b12003c0028587022a052c37c8815102e499440d926b0bf61fac42889170a8a1bec1ba8add0e0a056408b86cb101623bc3a59249148a558457546fb8df629ec26083b30c7e03142758539139e1c6cadd83612c291bee3c08a7a8df3492c0b98375153d1bd632095ba8dd3151432791848dc71e0c1cd83990a621b7e3f792528db30f4c41146cb87360e5c09484f684ff157c8a6423983ae0e1411c827f05451a8e38d926b1c31028e31486a6809b028cada82bb06ca3e2402680bb055d028eada812305760d9462782e30066563c05186a3055e54ba353d52f04051a8e15d8c4f22c600ba343c22d06820b041338e47009e00ba0e0c43906da1cf43f887890a7e392c12981c109a601a40fe92772d8a0f840174675a9ea10e42b180eb29f614fc725927709a6094c1e796f32d8918c615d8e8c8c2f1514374460b8c3a0f4c30546158c3a156c26785092732182e1ef8001100210fc22080188bf70e641cd88368beb12dc98c45dd8e662e74271846b09a2199403445c18c4a130c21945a780f64a022d2c2a51ee1168e3958068804f010c01341f583ea06a22cec5410dd1166622b84350935165642f8d7e8aff05647b3454780a6070a29bc347252514ce42b887f10a249841bb854b0a86284c72a452fad1a391201bc64f006d14462ab84b728b513a631a94d085b30b6424643038e0e0c0a246d66d0351122e1098b328903172c23dc63700d108d62d887228033006411a446580323942230c0190c2902e600c80b8880b00646a943cf803217721e5c0190f7d0f2600c85f484c3006413043c380321d7a1d8c0190c150eb600c872c873f00642cc401b8032006a18fc0190a5d097600c825c86370064288430d803213a2118c01904610bfe00c885c85f7006424642f18032122a169c01909010abe00c847a855b0064232428980321182141c0190809094e00c83ce845700641e5421980320f2210bc0190759081e00c839e8407006417841fd80320b4a0fbc019055d07b600c828283d7006410c41cf8032085a0d2c019040d065e00c81ea832700640e7419180320692081c0190205040600c8100813f006404f40978032025a034c01900d100be00c802e805716c4391935f00b1)) (q (ReplayFast.packedGroup 6 0x14573871506f2002455f800f2cd62b8a007c36d00122afc39e87f10f12152c00788a724c247c433a8a06801f285c4a5400986da152c1ca83990a82010440e8ae2800b0de438a854b0f0a001454c8009159e150413e8327132a28fc190875f14cd002637c8123106900161bc8715001624ec42496eb06ee152c3c2839507360e6400280090a8215a445388a9109621ec22886411c8a138477f40098ae222cc2ff87ef0e0a28b2002c115000a17fc3ff40058a82129c24f854b0f0a09f42c4800f001200142c3856d121a22ac190832b10221d2c47c87f5101a022c097815c90930de438a96eb14f601042a0836d0a960e541cc8a91103b12942b488a910f6581422847158016003456d800d2ac228dc18e885f14b91bee0ef80688df351a451e4613a9ea10e425c878d0002288c04f83b3288517fe0918612880b53d44c243798016101437c83790aba2a0a1bcc3790aba2b9a1bcc379129615763aa861486f315742ff83790df6262438a95cf15c51c561bc8989142e22a4459926b0fde02dc99089dd2bc6281a37dc543072e1d5419c905b2b721f2c89386fb10a6215c935887f0cc215c450b8641093a12b45649597155a0ac496646fb8d16150c1ad9321140a2834258818124de0e4c4e1864106e203144fd96fd298117fe0068ac30aea2b6a2aec6fb001a157456d8ae306f2129c3e58571131222ccb1787ef2642281a2aec6fb001a157495e8af08abb1bec1bc84a70ae222a4459926b0fde4c842ae8991141a578c424455d8eaa15742ff87cb20b625b237cc00b15d610145869561148a133c0068afb153e0de44cd9477063229b2354c4d7026648f2202c40528261f1c56a96eb15d5103e2af8789099e1cccb24931a880b01041b6800d072a0e64a0987c715f62c1c2a084a526361904228887b11fd0de62a6815f07320e6c3c18543106e22a453a423d847a27240eb82b484fb0e6c1cc815f0c11002e13e800b025604942a48339081e0de449c8a7b080a2a643c18543072a0e6c1cb83990ada18244568879146629cc33ec3b31dfd101653d836d0e7a1fc43c4931b008235543208a91153e12c464286a886f30494095840f0df2150c095871506f2299cab8883486f304ac092878906da4c6c02087c706f224d44a183870fe210121bcc81d0cfa0de2202c5630d96220a1bcc14f064e10142588571115a22cc40387ef01fe0de405595b5138d207652b95710fff0c9c51646cb8d9612623f5c563289d1c56a0987148f9321fc50b47158e2a256c51f8acf14ce0e541cb9595161a0ddc382885510f228cc55883b323d51be62a486f88e2b55c44528a668df30e541cb856d064e22b443c86f9146624d4ab8892e8df31be4ab88a572b02294237cc327072a0e6c1cc8a2d14520ecc37c8eff0c111be61ca8f00881f15240b880ab2b6a1be41938a1b070e24bc19380ab2b6a02c420789c68df302ac5268939070e02c44e7840f8d1a0da40b5811b040505c60b88939126a55c4193892e867300340c34171872a0e642a084a702e1002e13e8339072e0e6c2a484f70fd622ac2b68543081e2a641cb839b0a9213dc3f588ab0ae215b42a1800b12f60db43c48549072e0e6c27b87eb115615b42a0891314f62a7c3f8873d0df2010454846f992de1aa633a89fe80172a644bd800b0f9224e42588a90881f09f41cb839b0a9213dc3f588ab0ae212742b685430a820ce44478879072a103c3c585fb132a2b3c2b2895b146612c45588b010d5210e424c9405076e1b2e26981f68bf70db46aa440f84fa15241cb839b09ee1fac455856d0a86244c44987ef081e2c341bb91030e0a299cab88a3e881f09f42a48397073613dc3f588ab0ada15042b8891311261fbc2fd8041081d17ee1b684b106f225841bb87052636248c378867d1459103e583837722061c14202c0252ae228ea1bccd0106420ddc193871486730e5c1cd854909ee224c40e815f0ffe05cc6e083390bf615042a1817306fe1be454c8a4d13fe29ec1b6873d08090a2e3eb810884fb0034015ca8b00560c9c51b41719e12114a015c00d02fe253a006c3790056003413e8a7315062a7c28c8185127225ec2a881290d96223c4498879103a103c0b884a3095e032453d828b152109f61bc802b001a0e6c1cb8a731506153c0c2897b070604a428c827d262d212658092a913cd1e9ea0694271d590de6015893910921e9c54f800d14e60224a87857b21624afc52689ff00d627444bd406b86f2049c035484980561e9c54f800d14e6212453d89f7152212bc49c48498056003442e8a728f4f00ac0068a73109229ec42e802b109229ec3c2818512f6057c2a9802b0f3a505454887a71531217625189388f4f0e541cd83990a8a1e9a3e7c43b00d11e9e32788988bf70e6c1cb85fa8e5b15549db44118e7e4a2a13ec7a709ed00ae3ce827d0e5a0614208802b001a26144bf84b7095e02243e78519000253d44c444118056003442e8aa3095e00340158aa301120c8452b84110a322afc42fc75d0c29217600684b72a16543c3e9800110ba2adc25780890f9e1464a7a8aea90bb5a9c2e4832110a223cc929832b14ce28444f695bd137110463e7857b072a0e5c20847cf872a0e5c3e74849801a28f2411c0010a7d1cb641189610e5a0ddc01589430b922144382892f0fc6494c4ad4823805654444a1480b8fa6) (q (ReplayFast.packedGroup 6 0x15c2299c04d1752152c5d180b3030a2c7a181ce4d05450c061bb925b23e101360598b1f009a06145d1404d81662c7c02683030a662d143358b87174a0ddcb4c8b9b0a821294aa98f850d162d641c5822d29f603ac68f82a30602034e08680d28a6701340598b1f0a6619ae3b78ba88a672e1c1818ba5009a02cc58f83771a02214442b856324c221fc4b7953f16b207045cd4303808201360268ba9174e150c0598b1f170e0d6c1398ba520222e6c9eb8b5906e60414b448e55093a0a5c5a242738166573c58f404d974e01345c382730dc62e9217ec533264109ce5c3854301662c7c646966317362d6410a849f172618949b193210e362144930957d249108561ad85432ae901365d3854301662c7c5a28b8706ee5a245d2821516b258cca7d8b9b0cb60e6c5b48321009a2de210ac0050a860ddcb448361128e4d8caba93211caa1fe42db88510c92196c93092490f66178c38393e7110a146c259410586e6148a069c07d028902ce0598e41174619ac5c340d18f9a4afa059cba90706154c10a8b59016603445d293ad122e246443f87ef01a62e9cb4c8b9b2a7e2e8c5c386d90725034e10a8b59175203445d293ad12321fbc9908b8681a302cc0688673174d034600280b3175208545ac855307061e140af8947170e494ca9a835b10a2214c9329261199e1ec43d985e304e61a5c17e87d90e1632345cd85450cc2599c2db93e711e21d2a059cba9042a2d645a28227170e0d641c1815f0f0a3404428884705fa49949258105199e034c068855324c21ecc3d885e30e161a5c9d68ba501921a2c1818ba7000a251ca3c966b0e9619045cd88f101660cea181c0051a02214c935894725522e6ca958ba30dba1fe472a83030cae567217ec3830f0a057c932926105fa211a37cc079274d1bb615d8bf48ce319c48e54215975208543768ba7282639043e98ba28def08b46be82a50ded1bb61c18b69170e0d5c1c9885324d6214413889470dda2e8c37c85c917364ddc3ea8ba48df3251c1388b69170e1bb45d1855307060d5c1c9885124c21ecc3459265199e214c93586f906d217245cd93770a8a2e943fb82a70c821bf4313956e8df31a2c0648b45255254ac5cd46ed800a154c1c183570726214493087b30f62178c5208e550a661c7438f88b68c7f046c31f4215975239045d182150fc62e9a10ac55307062e1c929835b064221444298b7924ca498493583850576492c3d887b3024a1d0c345831703c256d4a97817117364aa49bb8b45174a08b4153868d04291b8e29992528db30d5c3f18b688cd7118c1908b788cbf134cb79446188c219ac32f867d8eb21d3c034460984660aba2ffc4cf2651177621c95a28b1319e43d44587877e0f0413086cb04061bb4adc458587a610e425a96b688f72144015d261016900362af84b508721eec29f83b709ae07da002c00d000a00aa202c4390c7e0ecc25a84d308da0edc0b881f707ae4d4a1cec39d0a7d060e2af810103050e6e4928660873312d4add4397960652321cac4cf087226ea1bccd01067308f442840b587a61ecc3d8868b0e8602d20b8c0bd018600ba007c5c50b863912005c3df267100160058005001e05c4586851b0a2e2ac45578ae682e30db46aa851704fa2baa007c00b000a003c0b8433787661cf425a85dd07aa597a007c5170a36152c13e8aa715060c9c51895812b6a2afc055800f129509f61b6931b0f12133c30a861d100252043a7847a82e32a6428b8ae72ac220d2045c4cf0c2a182c9cd9338801f0e541cc8541094e114c77e856e8017022c002827d0a36145c005899b12fe2abc4c4400b800a022c28b800b15d62a7cab083271489002e00285170a3605c4002808b0a36145c13e800b2b9e0ce4387855d154e2afcac083271461002e24e851b0a2e002c5758961094e003c56a400b866e12c4005894a866f0cdc19ccaad155e2b8a19bc7cb066e2474150894a866f1e2c25395cf080a262213ec16d067105c65398aaf1505022e045854b0a8600141ca827d0a2e2a0c4a5837706b605c40d5851b15c62a9c3128e7f093a129c55f83b30872158c214846b1c76392c199c3d5013d09f600285170116152c2a18783072a0e6c1cb83991312057c1c1884b106e21d44538911102a15bc3d98ccf093a1a2c06480d5129628cc30b8aa7157e10e436c41718a96150c371408b800a146c2a585430f060e6c1cc808b0ade229c45488b3109649ac3f7833706661e6438d84cf09ce048c0b8854b0a8615bc453926107320e6c3c1884b066e2acc3d8417194521c14539412f8cc610a41da82168117002c267849d0ab6003c09784a7127a255430586150c4a50ac0b796570a1610a43ae808b123904be2ad84cf15922a8c0b7862507a64e64a1596570a1610a43ae89850117012c41495a10201003e26789c480170e541cb84a50962250c49e94f507660f4c77d4009844e0652002c00b06f21c5400287850a8600242a5839b0732182419b913f0e86003c2a189390ada22b443c84cf072a0e5c519939914e5003e2a1839b07321e142a58609066615b4454926b0f3222cc3f78337227e16242c38585064e2b749f28722801300245188327150500263c2854b00122afc2a1856d11661fbcada80ab02e22b7454140098a860e541cd83970732252c304856d115a21e45198aa7072a19f2002c3390016) (ReplayFast.packedGroup 6 0x149c43d880d0d4d09d61c38883106a0abc29e83512bb506a60518237009a061c0d4849d0962129c2568e1b1c1610e41db82751a9a03aca7d9277055e0bae190802484eb10e40d9c3730dea39520d4c0a3046e061c13a804d0a8656140c08e312b26386c9eb82ea8303150cb448181016e194419a832b064e241c484883d0fda21fca7181b30da2285c05685b50352176c28d92e885d701342a195852b260bac6a68e1b2642215c43f85710a361b5c70542eb8a865a240c0837306e21a2c1758d5085ef0cac1938c5884eb08dc02680a3030e09d417b86170ba633e43718cfc8ba70d6c2a185d28c2f578c9eb8cee85ef03ac1c5835b0a860bdc30b835b0dc6243c67e868b25920cac64b42f786b6578cad38cf9199a49b41b88c9b121d09d61ad804d0a8609d417b86d90ba7185c2e986e30d4f0c9c6cb45d38dc6561c70f42f78ba6013417b8327197d0bde17b83271a250bde3c5856306e6395432086a7018a0bdc13446a7a642215440383690f16361c3468845291a20d418c8dbe8ba7174c67c95871c35174e2e98cad2b0e35022e9c04d0a860dcc9908c8310aa215c38d880710fe285c28d85d319de1b5c67345d3ab0e0d941c785631c0a547c346957102461a9c4228539021e134427596f30772098424d427586b6150c13a85d30c2f55d471845d38a86193c37187f7080b0dcc6a84275880a09d41938d92880b0d6c2a1864f24de1fdc345837306e20baeadc87571a4509d61ad85431a9a0dcc990852310a6149c43d880c846f01340518543030e08dc13a96332cc6379c66d84a72552196c0588907121221f443f85d308ad09d62a18df3096209d466d8e63016e1944293945d120e4f5c43e93351bcd09d66f984b10ac6578ca2e82751ae20d7c80892c11bce19043ff80c504d210e4170c47100024dfa13ad5e31bee51743c984b129f603ac1c582752b0e379a13ac5430ade22a4935822d06d2193c8088795065a1c6c8a2868b054601f438a82fb069e00cc1754237830e028c02685431a6208dc6f9870f09620b846b8835f04ea336c15880b70ca2241c937883d0fda1a2c6ea86d12b7206640cd86050ea61d5c4278c7484eb0b846b88187009a028c2a182370e1e0e3c3c58d311be612c42b184051bce031413484390a7e042c34687ff0d964dfc1018ddd19ee509441a80890a363d8432086c91f1609d42d0440586be37cc258890f0d1656e43ab831d1b510b8669882371be6028c1708227016e241c41e883f11e90b8602680a30a8608dc6f984b119b6561c6f3864f05c2149cada80ab08ae220443d8809115203fc0ad857085c3028c11b8df3009a061c25885430e1e0e3c66d95871bce193c2b788a9115a21ec93587ed0f2a1b3438d868b003e56d42b180ab0176030422b802f03ee080c21a807f093508de0c395cf1a62061c0518563009a51746fb8381046e0d849e18de7097210e417084ad080a3772170c5430ade451445488ad0d1649ac40394290f360324320958301f508de0028df70702517453f854319b632346f38617094e229c454914524c249ac34b86990f6208dc6b8835f0f361e6432a871d113e228c18e874a846f37dc1c08cdb191a379c30b8543094e451434588ad100e1f640438c750556020c04482e1046e37723ecc83f01fd1f06153822d06d20e2caa68d572c76064414f87f3023249f415e853b201914ce06296528147061c0268df5014638bc2998e330f82569c1908dca8f83061c0268df5014638bc2998e330962353c1b987c10fea214c42b887b10fe285c28d8e0d0ffe38742a0953f0a4e20343ec48458192039c07080fb012e576241ac2af2b86207622095da901b048c39d95b509d602ac1d284528fff03142ee47f5871e0c843828dcb0656365456387571fea325415d822f189e0aba3e0cdf51a9e0dcc0268187014638bc67d8d0110ae21fc50b851b1c1a1b5c70e865301620cea36bc439096a10164cb84048a6712c42b186d71a9e0e2c075853319f61f042a08e1d2b0e1f661938d948f83554c34592c90e3f0cac64a453386ee152c2588d012b0a214442b854124c221fc70e87b3142e10e4345851b0a66125a36bc54b060225442a0835706b238746ca958719f5028e6fa80a32b9e38ca051c0a31a9e1b5cb1996631c3a33ec2d1c5412b09028e2d180a319f5168e1bb854b06d2323470e84a70a82167429188a706ae49846ca924906421d0c6e5832b070e0aecb1392f9192a453cb1481df0b45028e1bb854b0f0a0d64680822710a2214c42b9261108621fc2b192490f6616743a1868b1c3a50a4064817d01ce05dc0708277012e071c0518d950e3e14943ec82b705720c5c6e5471f86ee152c29184ad080a383238ad27d24fe0512387cdf71a6225746f9470b8962129c70d46fd86be404236cc6d9096233e236ec00524c20e0411388470f661ec4122818f0e161a6416795b68db333f4656895119f11b5e25396331c3919ae067837f0dad14ce25a8e0c879730bc6a796a71c5d081e0cb868681671584103404d81662c7c0c2804c840f1f043a68206809b02cc58f85330ede0132139c6cb079501365d18533174e09cc026866b16b101365d28ba7009a14cc5c3851f01662c7caf195a7168a2b445bc466b809a2e1c2998273174a147c1b993212d12395442b8b450c82193c43f8b9b018a565cacf849d108a)))) (q (q (ReplayFast.packedGroup 6 0x17620cac0a31bea08dc6178375009a3874042819501a238cc1908dcb052e33ec680885110aa49949308807199e492c9d595330192049434587432bda3254aa584a90f3a38ba14bc0a30642372c123d5bd0e3d06566178d4f019e0a5c719855307961ac4195833106b212fc64a819519f60aac12342978642118c6e542478d161762071c55306ea00dc2a2835b0fee320c1c986550c8e214493092492756178c383869a814702140fc80a3052e16bc11b80d10dea155c02683511a0221440718aa51c62172461640e3887212dc2ab83511a0221543f6885324d6214493092650ca25a249a2851f0e36038c34587b30d9a30c425781751c1e0324a7683b7048e49dc1eb802e81c712dc288952b00f6038c04b84e709d60f0424646f599fa494c37a88508fe714fc1db848c8b5f01340fc8297010a028c06885af030a1e743f9469b8d36235c42447f386ee0d6c026839310a649ac428926124ca20d43f9937719de30944658ccf275654cc09280c90d161d0caf6832b191520d641a9593064236fa41ac321199916be70f959319f90a5e04280a30b5e0a5a404c5b70feb1c8c3d8c8eb10691d2e3c692fe8b5f03142ab84b70b5e524c12985c18f1a392a2d7c2690f2654ac07480968b170da4062826906a6400c136429783f208dc04280a301a21e7414b835186ee0dd46184297852e0c846df81eb064e361a14bc35b0726214c935885124c215149bb87f719062b7c7188c2d0c8e19549d595330642178c383874b114620d213dc3b904a5028e042879d052e0d440fc8085046e028c6a68cad17c623cc4658851024e348c2e484631aa1028e3ec804d264209ec2c5885101461bd22c5c4b7009a0ac42c5427b809a4c84428884324ca10e425b85570fb233e46168227019e54e413d851f0d161fdc9b685ae81474c84429883b044e194447a80a30fea20222c5c7b10f9a181c23191b3028612bc82090d6852f0d44646808506a207e41ad855708720a5c0c287d917c60e4c42885c91aa21e2c2c54297846e02141a8829703f1162e2e0853e852f12dc02687b12a220a5c990885324d60d6c33087f50a3e0c046184005800a162a306c0050c191f9600287e49093001444e483d800a228241ac005113d1f6e00287da8fc300143f04351810a1e741a8480d845e0aba404c0ab2b6a2fca1a8c1f906a202123fac35b019e57423f9ce1b2b2633e23ecc37506e62f8a1a8c04d030a1ec42ab83508f6330b46a682051c62118c175435186b61ec41a8885324d64ddc6a08e1f040a30923d8c4630f9a1ec46a08dbf184a0dcc990812710b11ec61ad87098a8a193c89887f70d160dbc3e146f597a2172467e46dd81125a8a35bc64f1fb11a9e34a864b8c9e12a448786cd06620cb493a461781125b42303c4c12a1d174e04496da8b574a24667424789a626ea0fcc0850f3a021411b8247009a07e46f984b70ba610e460880d11bee172448085ab095e3774993958102ca35c4abb871b266d174e32086512b2e336a2d5cc1101a237dc2e488030aa60e0c21c84b70b560edc4dd86b7091916ae6ee8089225616ac07e45c1818a09a426e92da891b035426981fc83f337cc6f3864f009a12a42a28085046e091c608855701a237dc1c185530b821234895868b0ba6336c3428361016249b480b8605018f07e4063936b27d1174e3c9868d0ba6032407481fd199e025c269881509ce49ac38d87948ba7125424b924d07ae10fc16980972ab112360688df71bce30446ee80890aa60e0c32784a922564d9c246868b01920d7c06a951f1ae117066f3804d0976377404480d11bee154c1c1864f095244ac9b3868b019212341af83611ae2336ca8f81230e761a34634857b09d652a4a708fd0891b154c1c184a901124d9c064864f22561a2c9bb926d1202181c932926118ea492c9919533024a36a43a195ec859f15ec8f5406b811212bc03542479be6091c6f38c11009a34c4b5395111bed091e608804d1a625a9c6fb84a91822118c3e681431b52049c03590f3011212ec6ee4237830a02120d9c3b30b81021604281a983520132051d26b0f0619840519344835337c40bf83271b21028e2928246810b028c0c3804d046e06a4167849d094e12b40d9808483970a9c69341b38a86158c07596330d5a035424a8e05092e0f5c22081b31c3e4d8c38d809709cd06ce3d5848c810b01340d984ad093a150c2b195cf039610e41a8885110a6215441d926b100e198432080852b7634f2042c0050a86198432095070156195c3248e1924c210e41ad878306e6089c12281890ba6152c3d987b10d161a6438386dd2852227c0b081630192228c9b780f7010a1d2a2e9d5bb1c1d0d4699092531aa1072e02684ad094e150c6a08e1f1c0a0dcc990854b26c6214438d92610f621894abe4085810a072a0d9c4ad093a573c1a88c8d0872339c0d98cac86a3001425385431a82387c55d83732642152c9b18e5510a216dc93087b30f621a6434b913b0e0e4972167c04d0a860d44ac99585059e1236b1986ad2a2a387a167c5432b0a564c1ad87832b9e354470f83732642089c64185231caa214442988550a56190432b883b100e211ca8387090156192c07f8245010a0b3c246435186a20d6c2a196632aea545c67e435186b6150cae783512aea33f21a8cc8d06b6150caba8d511c3e0dcc990852310a6) (q (ReplayFast.packedGroup 6 0x42340a590cc916f0ee421748b1810e3e52451d4710d7922865e18bb312a22efa44fc3df0a1d173e13585cf04c9227600083529137078409e9422913314eca788352912700bc14480a8911f150c2a08d46911710342008fa2910b19047234881894a254243bccaf03f921d61b8837316a1216632083632b1917f6267850900fe4eda08ed04d099e472c42c85fd07b20472435c37706e2302a430c4b119092176267947690b3133c1b5873312764c6c94590ba8ed31da41cb484f8f960a82425c7c705410c0e21c84b90921040625e862502020eec214412f8972156c1e98625025e1612080c4bd07a6156c181810101c25682424c04b27411a6e0fb80be8b130dac3988588817f1a6c05f802e908b1e2c1168cd0907b20f4134484180ee4b2a41ec0c50872096a2ded22b2452426c8ec85bd0e0e0b6241ac2a1030d207609e8135005d0c5e3ee83168fef12c42538dea8d23159c0c395610d211fce3828b6e8fc3554c37c47a1869a559218bc2bb062d1d4e33d866900d11a6e34d802e846f454411b443d887a025a3a6c22d054a099208cc11903ed1c7e84f814b21e51c5e01996a48e1750644138f15239d1c061bb86f98702583a37bc6190c3e01a2348c68d0c2a1a442d746f586420c9c6b5469186d204cc09c817902ee0404348807901765aaa36cc0d711a6138a36bc571288e03fa355c7b500011a6e03c948a8cf312b486241af845a0a940d7464d808e3ab20d7c369035d178e0e586f68b5f133c3059338851302ec14445a38bc60d6c70c866103561c1c46245878e861852297c0752dd11016355930e86a301e440e4303897a1c5a16ec11b0df2025a163c4c1076610aa118c0ab0ba5028e03594150145034e069829883bf077c11840a3814601040354289818200ba0d1c64d034609220d0c1a103460d42115c6050ee614ba0d4c303071a0db43c48d030f8e06a4a0892ad0e4e1cc40e8822b04864c2c16e82c72ab63ab20d4c36d0f8e50443d082890e4e06a2181c7c70e020ec4b8081a984561d4cb3a40a38352061c18185af009a028c03585a3080a127425884ad1c16158c2c34405809a01ac05183030b5e168c1b6840519f238c41bb8d0110ae21fc2b8851b066e382a202c04d00d6028c18185af0b46181c026806b0cf21014680885110ae498443f8a170a361a6c4b786d71a791a6e36b8e0e8cf30db43038cfd195a581464245a38e1619e467c8e310b46386a33cc70b06da19e42cc8e1f06ee340442888552be2521498d92610fda1904adf86d10e86160a33cc70b19de33f42a0859d0db255d4453838b06ae498465f95bf06421d0c1958ccd10d23102333c74d045518fe269863e8cbf49dc157459986b212c42a080b10ca6197ca9f852708ae22043f788410b31197e1ac88a9116620ec3f7859983ca0cd4680458788720edc139c36d0f1209ca181c187009a01ac2d780a319b651746f98df70b0e16646b8878906da0d7418e8da90606181c6f34303871612c4329859d115222b441d87ed01d653ec0f286cd044a1a2c18146078ac607022ccc06b06da1e2439a91cb0c821664ac782bb0c62374411982fa8b3301ac02684b10f1236a41be912b0d16158c07594fb0b3210e4b62865f0a7d166666d806b009a379c3a085410162167475688a9023221ecb7985988b0f37cc6fb84b11a62321432092ad290a391217bc2331ba214120f2c0b10ca6092a051c18703ca37c4026817f00d60bdc05141e580d6028c37b804d0c0e061c2c381e505ef1ab4116838b1a3e03aca7d810d028a01f414c82a505ed07961c5822d06d61e248e58d570cf2199c034838b045a03aca7d825303ca1c522c3c5870f12379c6fb85410d3635c418e8da90d5b1e4c34683ce8d370e2c11681eb1b521b5434580eb29f60a8c03e87148c0f061caf180a28bfb19e43338068814701ac1b5804d0bfa37c47158d4b02fe36441b9870510aa1fb4b4c80a30c0e38b434a86f48c0f17f402681090f8e01aa2fec1870b5e17f4026806b0b0e0dac303869b0d5a0e1c15d87350e3e472a303c40500d6181c6a887e11a260d5caba85412d3235023f0c3211a460cacb4b8c4c8c0f01ac1b5804d0fc25a642b1860706ae0e4c428885310aa215c930887b100e1fb443f896f142e387c28d85412a7e383c29387332636211432086790cce1b34228868b074a2e74271849b09a20f5403447e180d60dac39a91cb0c8232141908dcd070e0aec38fc25705c91c3e3b781868bfb061c026806b0ede17f237ad6050d991ab620285871c62364c2a583570a461504b4c8e1a8bb306b415d85d92b1d181e6cb86071b0d1a6e1908dc88c0f15044a845fd8e1e1504b4c8de68b5f16bc0c345d980c6458c90a822f023200ba2d7c76f00d516b634786430d99161eb4c870a880b0ddc20243cb8f16159424c84d31c960e3c2c343518fc220f2123c5430ade4aac954423781ae11c20cac1ad2d86087a051c4b12c9d01ae0518df5010a01ac0ca8237185e0dd41a88e330aa60c846e585ad10a234041238cfa86a302140ca806b0ab21e2c25b8439224e1aec248952b00f617f41f184390fe501ae03580a31a9e013411b8c2f06a206541e58e330aa61ac4646835919f50f2e042819513ee01ae0518e2f1a9e013411b8c2f032a02141e5806b1c650d460518df480d7181c2318e0d00d6372a14bc6ad097e) (ReplayFast.packedGroup 6 0x2f4a2adcd5d255232d2045c3d301150476327865317a902d65f38bc481174984932855b287e492ca9985391cc1006613e891f023a1574449801901163bdc2a188ea8117244405a851b0116306a05ad52111661fbc3fc8d470a461a4467940199126247c08e855d1242006424e89110a9602d448c87ef0e0a133ca8f808b17e12446190885f1b8d224e4498001114716bc40088f90272110448948938aba006424e891d0bee05dc2d7487786b20d6c679471780f2224a2ecc3690bb1060625881808d6f151435b411d888a047216fc2df0e2d06a6b2281a88f430d8c3d0429785520a5a0fcc79103f121ae1ba886a90d31a44051484b883252a22ebc06f281d169611685a4893f0e14434439f870a0e7a23dc55b12c50a862ad8dd282eb1544777411d823a0064253849f123e05d410a869117322d541508b4282eb04745cb8018823b006448f847b155e24744948541094a12742b385f7019204743eb85d70a9a05d4932881b10a2245c38280b52ac236822ebcc37186a152c05a8911123249ac3f7966715ba1c6c2eb8c06823b17dc06489290ab6212c2a6817524ca206c42889170e0a02d46d08d5b0a460474683484b9252156c5f28c370a9602d448c87ef0e0a148c5fb811d17a511ee25284a7123a11ec425892288f71294253849d0d222d6c5a4892510ee148c2a5847a8bef58fc45185f70cb124a61b9837706ea2fa2492c37306ee2d7a491c69117562d6c1508b4892430dcc1bb8d48923f006448f8679170a006448f8679093e2e0a48fc019123a1fdc5c587f7094a2e1248ec4cf0ab60f4c25e86252732198c21483b90cfa085c92a491b8c9e1982475c08b1c51223eb0290608dc31cec8e3413b8d2204ea2c3c0c9092a40ec53491ac8a170d6c45488b324d61fbc33087990e0a2b74320871b17d655fc5db42a186e6161a09dc50b1709014e6d792a9199100667f5827d09da014c348813b111e05f400c88eb05de0a8437083770a96554c64c856f2556168a370cd492b2632d2150cb3b16ae1b845af417d911e351c5ae8cb30b3256146ac95cf1ab904ee42f80190276150c348805304fa05f4150885310ae49ac43f86610ade152c5a6865b17410a8629183968277014c348827d003204ec42f817c82772ebc5cf8afd2ae9006609d80190541014e13e8d4300a634bc69b869116a6329c3268453848e4aa432d85272179014e13e8d430d221574029838108a520d66f68b8d19c220d46f149159c0625446ff47279a8611dc3938b8b278637fa029c053171d23ae0be832116a1226623084770e4e0d7441489511716378441ac0b10c2d20a61138e0103ca2e3a230c4611af11c9e6f789511bd51be66d689511b611b862a582468dab0d64afb45878cb63952294cadd0049148e1b98d008a172e341238b4089031c1c3fa447799be2544671446192a235d210ac46128f105f60be92bd042a1a4423b80410df2350c22944778082014a229c587223d0ae695e83211bb108560be804102fa4af434884770a820ae410a95850642334a15cd2bd2bde150424083592b2602c468085231aba3764428885310aa149c294852b044e20ec43d880708a6211c122954b0c2e0ae40134481a57a09fe348827e88ef1a44af784771c5233d46e38d490f06150c1ad8add044e148c428852b108e0ae4ab08d8e88ef08541d6c3211b8905f634880190ace142c3c482b10ab646cc0c384c9255a50441b683d303a21cd439383ad090213a431c8caf02fa11dc1a9450b8ace1a4400c86e1106a0ac46a1850b2366014c36a84c90df2447c34583d30e864f8c28788292a311b862b38691003220d4af782b10ab63be48d9818709920f4c33186e1255a50441b681d10e6a1cc424083ad27be546429f863902fa2262370c68523921b842a088eb0b32564cac28e3891d7150447595752aa60d6c6828695196523ae683864f1a111b863708d0110a2214c930926b0fc2161cadf47e19c4e02dc71446e199e233d467982fd1955193665380b11a5d142e6648daf1b4e4f0c68e43978fc22d2a13fc32119a9014e7018d3919c64f0c6f7404f838a014c0278eac808b0114326410198e631ec9e18c4a803309f42b381870c160064080855d0fad00662b381870c1609fc305839700321b842b381870ab6126c6348441087e142c09c89128fc32b7459f47558a961f843d940198c16159c0c3801904ff20a413f40198c160e5c2b381870ab6124c24a9353088210fc352850b027200621cbc567030e13243eb875511d620a41cb49138c3a00623b4d3932ae9081e1168206827704ec3b440638092018a462c1ad2aa2018c10e80730a0a02ec4624063808e018cb0d49038d2a5702440cb35164e2cc459c8541110123fe34a89d491f31e3c95948f7851205949df48f59f0254f413348a387a6156cb1f9353114521de5d684a5174112262ad848910ed081e0f0820706a523c60ac8f68840f0b0c0f182068a271e2440044779052226423b851291df133ca4c809300e201d48a6476389aa1d8a3e8c28902ca04d43e848eb8ab6125424993e3087e23aa3b1c7631b6923ae2fb935a91cf1db427348e38f1a1d4c1a248d789623892065c0cb03f6080488748d581ba08040f9917a8197032c8af457f980a056c2bf48d38b1a41fa467cf9702a63dca465c6372a9d231ea2c853e918b06b4a4a92869173))) (q (ReplayFast.packedGroup 6 0x19043988e44847f1e242a083bd0a2e2d0458d8b8b16c612943299547063a15a45a98b73114e0e2c1b6888906522cb42b180eb29f6049420981d18e861d440cf84f909964c6c0e89481047d104e343823886a315041de8517065e129c2ce892d1242162448a88a9115a37fc670831d06ba040441d88070ca6552c6d781e50716168463d822501d61a2c0eb82a2865f2d045c5891f1719016602c9665065d0b9e15d8c4f055e54c20b7d0091ba20a0c9f982e705ca05bc282432f80b20d4400c80a3004216744539261220622a4935957100a5016600c80a306a20084a2e80410b3a229c9309103115a201c454926b094e15041de85171242014c2c4805905520cbc4578936865f129c2a083bd0a2e24842ce88a724c2440c454926b00a60aa41948c3c85530aa40eb8e4f08ca3dc430495b280b30164080c4a70c9a34dc2298ca680b3145c194859d115222b4403883b094e1afc3c28541070258c43a2874700b202c4457810106ba089c54a88350c4e092c30b84bd0c1a3c8c197970480b3145c2a083812b821a5cb1887470e8a1d0c2ce88a924d622b443c8807094e272c6708c3d06be00ec3cc86550e36580c3ed8cd71182022402c84128b1332e44578d7686a3008400c80a328ba150428b856d115249ac02089348043150400c80a3077a145ca2e836900420d44253859d114e498488187110e3a079c6d686f91a3a08b41c5856301d653ec6ab87150d16094c8a2832d202216246d74715845a0a8c96489b300fa14f438a471d86d20aec0f592152c4e13fc1c3962902064be47fa807d02620a2403c958f1a3e00cc4f744ff89fe25445ee47118032028ca2e85170a820ef401083510b3a229c9309103115249ac25388bf03ce36b46af86f92d2634746d7822d071603aca7d87931a3e390c086802f0e2201f472282a30c821a1e34585a086a3150458d8b8b094a15a4453926122061a1a010c01901460d44253859d114e22b493088072206008438e95b50e7602ac07f808718c6189c15588c48e3b008400c836905764854b138feb070e58a4081809b026e04c403c958f0a7a1e1c38b40218032028c1a8859d114e498488186730a2e3fac45f8daf1abe598c2ce88a924d615041af87990e3a00ec32a8647149222b443c8807114e49842538d1d0e021d54194869918c61f6c31382ab1182008471f84bd1b4a0224209c413089e03fa45fc0e11fd50d462a083bd0a2e2c6c45f8b630f822d4c1c0913f0e861d245b982bb070e3fd490a813702620abc0fb8350917f15041de8b1b11370c74343c0e116e50396153822d070e0da472383450176081c1a9829901ca1a1a070c68d04ea05dc07380e103ee025c8aa46318e6a18c2370c3870576589c1b1962902063fd4092808702ba0454370488d994222bc62348678e922232427c02512de2d42311c0e1055d168e4a88b5c83cf152c2a084ff094a168c28b83bd0ad22ff40f388a68b4730444a28da889ff30541de8df289c732c49548d58880b1cd4b1393f302060abc7fa4021914e22a4930926b0f6600843cd43c3a5522f221dec38304990e7e60c8d391bee0e5e1bf824c82672ddc6658dc50302009200cc13300322504ab0813885730cac1938c5684ff0c846e34139864e04e210ac37706ea30aa0ddc75d070a0d941cf82bb209a219c44d900900d204d414195ab037600bc172816f84660b7a00ccfeb0b4604cc3488cd9170a00646f6816f1bd6398c9f5854b1bdd05be7f58133170a00640b794750cf105be09980191fd626346d384051bde0df42a58d431bda1a4466c856f223e22a43a1926b2bba1c6c2af84cf24e21424271812120661dea09dcd432d1e369a09cc3211ac504ce7f580190ace04ec3488133109e3faa099c55f29f622fc89386bb01d63494a8c81330272141c27f84c9087e110401783c302de1a7c15a93f682df0ef40478623085d04ee7f580190276085425284a702de263413ec32116f9085609d8feb0032085415c898d04fe0e5cac9859904fa38e21cbc27d072d168e3c488a2857304ec2a0854b06ee15bc45987ef1a02250409d8541042a006419086910a9615bc45987ef057213b41389553193222a493585a30f4622b43f68743004a32dc39a88a504561dea2d1c3770a96168a15cc69106422cfa10ac215129604ec7f58019131a253448e9593057124764a680191fd61a4409d898d1a12335456e885710fe24746098570929b04ec2a09585129604ec2ce88a924d6150464c955306ee152c00c8feb0d22263413884ed0b470c842d18cd2929704ec7f58019042a0e5a4a4c35906ae2cf21cbc691131a0e5c4a3c32117010e5e2a0854b0ade22a4459926b0fde0e5c954894386422dfa09dc16f027612942538b8a827709f40b786911fd6159c342813b128602c422987d71bfe194c7a588a2928705bc3488ce319c2152cab0892c82772e3c2a5813a92833fac4c68018927b0d6c808461d8c3a0b4a49dd62b00d1196e5e9865b186924e60eb821e926f552c63d4935ab8a2e32499c385269d091e6ec824719a924c66808bc6925f0c845e48247181124b61238cdf0dfa32e2491c033040d142e2858c089243305c4578bca82df05bc00c491f894a22ba426c3a5085d185e28d884d0c2d24660208e289227026456544538a82114a488cb3f115e2dfa475cbaf25522d32449cc352552) (q (ReplayFast.packedGroup 6 0x148c5af41b58042009c1938b70828b0dcc2918705198d04065eb852317d10396ab8804d0a82152428b856d114e4994aea88a924d604041c2822d16462dc41ab80e5175e347c160832b167206bc0f685a481cb5a4c3cd80e51759040602685410a92145c2b688b30fde2dc4492870480c70aec1c38d1f045e0d8cb148404804f00842a08019004e0404253859d014605d464c9585115a22cc3a487ed0fde0cac03181e7179230ec1258ca504e2334cb328735114a472c012801f045603aca7d85632d3e0514b79807d09d206d410f4271894e006405183772639092e4ae9321004a599466941e7aae2009a0e3d665047d018e2ce832b0a82129caa9868b014632643a481752ae2018c37888b30fde0ddc2a58541038e077c6948c0903ce31b20e3c8a924d6071c3e0850a838f312469482ab0c4e386438d88c480c7167445987ef114e210c2a084a72aa61a2c0518c990e920ddc2dd895d26420cc4012867304e231b40d682ab2c22189c11181c700e6018c0498277097a161a080c02700420ddc2a081010492145c48695210e9222cc3f795711a022cfa11fc735047e472a124c019009905be6808cac8203009c01083770a820064080816f009a145c1de890d2a4257043a488a70d164984b30832b109e2c640f38b2a840f06b43a6416f82021e2401380210a82006402683bd2cc249fc0b785d9065622020b7c541065605bc2529697114105beb4b8bbe8203152c0108541003205bc08080a30a2e24343a48b7f127a2df20efc35b202214a2080c02102de009c2a08019014604045d581eb094a168a0d1c80d013505be01380210a8200640268517121a54843a488b30fde05bc9298b7e82df01342a08517077a05bc0808b210f822d72080c517020105be15d85412a4222cc3f7832b26422c8459b85d92c4e58443c681de8203548436f88b2804f00841bb85410032009c253859d014605d464c95851166145c3a187490fde1e8c08081a3126205bc6618cb7070e4e4c4a8832b194630e407584128347040401080270b3a22cc3f787a30a82129caa9868b0032028c64c874902ea068c6b38beb12a20cac6858c5103cf03ac1c592c88347167445987ef0f46150425395530d1605d40d196ef06561ab45da41a38a82129c2ce88b30fde1e8c0d1817501c22f620d1c59d11661fbc3d18541094e05d44ae80e117ed04060208021004e150425387690042009c00c80a302020d6c2ce88b30fde1e8c2a084a719321d246b4817501c22fe2080c0210a82006405185170201039632080e4804f00841bb85410032009c193804d0a2e2434ae087490d162d840d1867316da12944a8832b169e5bbc59441a3aa4222cc3f783771a022cf20b7c54102030ddc2a58458804f00842a08019009a145ca9088b30fde1e8c454926b121a1d1c3a283770fe624ac1ad803b0f32191c32a87f48043150400c80a328ba145c0108b8f094e15ac45488ad107621ec40381011c0205bc0d182c90de2338c058954b0ca611541248617004d068e00c80a328ba00840808e010a82145c5c784a70ad622b43f68807115221ec41d8d7903ce22fc67180b12a96194c1ae81a30c2e115c36885a1105210dc2ed860f11da1a720f3c0591af105be70085410a2e2e3c253856b11562044454926b1c0622bc9bb96930c9e338c1968d790f2a093438d8c1902de36c41918c7d03cb06b4ab6416f85761b848a78c7c820301042a080190146145ca2e8021171e129c2b588ab102222a49358e03115e338c08081e51b6207ac0b7839e83cb04ac1918c7d0c4e0aacaa888c501061c6c0ae8795022a21620b7c36905760e1c37096292c4e31f42ec96110f1a1bea080d45d0a2e129c70188af19c615042b588a924d6229c9328d7906be1e6c320810100b20da472380bb054e0d14116838501ca081c60c882f053104062a0851728ba129c4578ce3073e038402cc31d1b61008600c80a30a2e51742a083bd004201640f282c902021e241b3816f094e167445388a9115a4984444883b10f6201c3f691030e6a3914320824b065e079c6d68cc90da202c4aa5845708aa0924a7d852d10da2a4a197c7351c8a0d9c3c4823f1fd5092e27f8505047f563c31c92d7292905be1b3878900325174051854116822c6c5c584a50ca6551c2b48b53114e49848818b73126653ec119813705f618c2080c1e500b200842a0801901460ef428b945d065e129c2ce8921114e22a4930926b2206014c15d838706ca08fc0b78100847f257439341e580b2008400c80a30a2e51741a88789047e129c2ce88a7115222b4930883b100e440c1b684530162552c23081e503ce36b46af8c630716194c1ae85a104961a2c11294fb06a657f4a3941e58032028c11f84a70b3a22b4403954b016222a443d883b114e222428b85410ace0e147f581e503ae158c07594fb024a28643208457086a14b427c84f70e860f1c11c96d70926094c26487312c05079605884a7056a314c63c835d0ca607942d09449044a4b62230c4a72a9602c42a080ff0c2e020c23084768a0b1be468e4461856215042308d351a5a194c3159555049111862308899044e0d743159555048911de625895d18f1114e1b6859d114e49848818889094e1e242a083bd0a2e337c6648bcb197211dc1c38ca70ac603aca7d8125065230f40e8841383ae08e4b6b841304a6) (ReplayFast.packedGroup 6 0x5bc1de8c2718521b8c6074005803e071c00285431231071e0208019003e00142a18e1d0a2e148428f8ded064e3634ab881a39b8a0416881812b10cd0016020801f003200140828e1f1c5206e41ad88a7115222cc932926b0fde575470c95f718561c6c6e3838703460d9415d8021238e4fcc1728cf505be148c17b8d488347007c0bec3271b1d0416002801f003204140518517121a1d243fc95711b8904161bb86bf003e0064082816f0a2e06e448695c1115222cc3a287470e9249ac3f787a31b1a28ac6b18e190cc216dc31782b90fb60aa44668d110a4619720b7c0190145041605183bd03722fc445980b98fde1e8a002c01f1bde001400f8019014606e44539261220602b6ab88da6800b007c00c80a31ade06e445392612206369c1de80b9181e33646f68b850a2e0d7c01d8649037222a493587990e3629dc41d854b0f0a0ca416682d518e60aa46978381044e58c4b8282450e861d1c0b08163015a580c0028ddb0cf21f9404480cd10c902e60708c0e816b04ac0948bfc804f0c3c160814080430d8c1c382bb238e4fcc17296292c4e0b7c08181a2803f150400c81c700320084013801f017202d43b780a30a92145c08295a703be05bc252832119a616644884105804202d4013801f003202e43b780a30a8206e4454926b114e210c28b854906420c9c0f3822b094a05f41b98105066208bc2918cd2845f1d5cadc868b0b42083cabc88bc8457138c2918d0483cf246c99084e282df341436a8024816b00640108027003e02e42a0816f0a9206e445388a924ca49acaea80b51a061f1c11792bf2b962f6a05ac5411126129448d892f2b4e02d20b7c16f0f221f1c95f822a82df079c56e932102de569c0ef854d180505be3ec816e845f1c1449841e799f623cc61740b9ab9e1f2c2a09619017256a4ae5836f038e15040f381b9049a22a493580b515ba0f0a0f3d2f703cd02d65ea8523016908ae3ec870503ce340c65f85231a25079e67d85231a9d007e2a08019003e071e42b887f0372028a00fc0190042009c7f595cf0ede578c0518549038e038400f81cf864234a200fd5e32b9e028c07086c90ede145c2a485410ada071c19388ad0fda229c421838f06d20cac19080251ad231b425281ad039e1a2c83e95b90ee21db410f81e7003e5a7c10141cf9f361b3c0648605291a5a8410f41c781c2077a0dcc5490ec906561958c4481cb1cec56380e5292902ce39d8aa880a70dcc38240278042150400c8027094e3fac05980a30a92145c2b588a924d61dbcae7819529f6569c3a08053063a56d42c441958d0a0ac40ca92a91bfe194c8db419599c2337c32791b6816700847f5876f0a82009c4348517094e15242b588ab102222b43f688071fd60084ae795e301c21b240e380b31b5e37fc095832318f606b40ca868b0d9e1b343028641043e020c07f815d01560454ab34195ab725a7483e40b38042009c7f5856710d2152428b8541094e15ac45388892b9e038400c81c7115221ec1c7822b0d161ad435781b9004a0c8c63c819501661ce410c4195832a073a0dcc4a7037106561b495e30d920e3c012812b064631e40d6822f1c8659a40fb969f032a087c0b2862b09924172117d68105ea430a115c38f2b7241f43a187710eda007c0e7864f03ce07dc10181252d3e5bcc27c84950a5a1324426845083cf047ca8141cf804a04ac27c84cb2a3d071eaf1854110d2145c25385490ad622b43f681c70e8656e434581cf0b26009418e8d74838f071c0e7cdaf063a35da0e3c5410a2e129c2a4856b115a1fb4454926b038e073c0f385931ae9071e0e38d3483cf150428b84a70a9215ac45687ed115249ac4538889039e28746af8d750256193c34985ad09f21e5436884cd0b621ec411a41cf8a921bf418e8024838f5a4c68641b98c9e16820dbc2bb2d35040609581291631009e013802100323fac026876f020106a63a184f8820315042a485170ada22a49358934804f00842a08019004e04040518b730a92145cb47856d163622a493581a917161dbc5c6864f0f2a1c6c0918aa906462cb20d4c5410a2e2dccb4795cf163504060138b73063a2d8a013d571004d03960d6878b06c6563c1178389057658a40dc81b7039e0abcadc83172919009e0108027049215245b18feb2a2e2e2c37e81a91719009e2a08019009a2d4c1cb80e11635008600c8021004e039425380a30a92079c08086f50642335412385992cca00920bac321036904060f3802101ca006405184a70656145c2a480270ace04041c2817505760d948048187038e0b9c119893300660a0c17241c7838e22320bac10103ce008407280190146129c195854102ea009c1158327198e318415485991b4108ae1938bfa8203079c010801901ca028c253927911661fbc454926b0a8205d4013810103da08ac0e3c78906ca071a115c55b2642148c68441ed828a0c9c68d41e78042039400c80a3094e49e445987ef065622b43f68549004e22fc0f386f51fd61f040ef832118de00946ec8735054a504411588c483cf028c253927911661fbc37a83211a564c843788dd881cb009c01080e5128d06d666a85231a55039601380210a82006407281b506ca079c02685490a2e15b445388a924ca49acaea8b2311d61e24ac7823305ce0cac59c41e781ca150402685490a2e15b445987ef169a))))) (q (q (q (ReplayFast.packedGroup 6 0x18c68484b51a02385c42b887f072d018e25885670d7e1f5c8d9854b23e20c0448b887f096a0e5c942402b805604bc1c381cf05562eac5b68b5b0f120aec1b3873500c61ea45a4864106b2148ca6796ec855702ccb35957116dd073e015812f039e02cc15583511a2e0db4b4c8cc30a46215c43f8397066e36021a8c38705760d9c39a91cb27e60b9433b866502060c4497c8e3d0ef50aae015812f039e55c46cf41cf816659ac05995ad2ae234646d183730a9612e40e788a7116649843f787b3065616ec3458c5f2726189c155882a839f10e41cb8d830bba56ec3ff80ab0c820cec662412f805604bc0e78bab16da1e245be80b31a062eb40e382eba9ea028a0e7c0411285062eac08b98825f00ac09782ea801b0034051412f825e02cc0c5966b1a31062e0598671039d062625c81f7031650a4344866d079104be0598189025e22cc3f783210a4635a4b2d8cb6825f02cc0c48397025e152428b81b90a4259ac6b481052b9e368a097c0a32cd604bc6c141898ce2062445987ef06420cac2918c6d19a606b41558532831319c41cb83212b0236ea015c37d00560624ab88d1683130dcc05984450a861e442b3932114823954428885310ae4984421883b10fe06e40c4808510d21d7ca60855f1986368406482470d164e12015c37d06b6150c3c885672b5a0d440158b5f124a2d3c493875f010a06e428b88a9007644fcae0926b0e8e1d1431788091c3100ae1a8837d2b5a55c468d8a5f06ee152c1ad85430f22159c0428869194656141c9849d095a21440158d0e86a30df41b995ad016611142a187910ace4c845208e5510a2214c42b864124c220ec43f81b9031202143af835086fb0df41c4802486fb573caf7837d06b6150c79280b30f22159c0428e550c8218a435484b903150e261c4837c872f146c37543898ace1e442a18add10ae21fc0dc818daac202120c5c55f087207dca83849307be05c20c4c5b706b6150c2a587b32b7e54842b786990d2e1c1c28d872311ca23a43ed88d1110e06340c58189227612cc9b780f104890df62a187910ace0c846858d67264202cc42b887f03720214ae7812f1ad6358428d87f886a32dc409795071b0a02ac28d8089095a1b5a0dfc0dd037e17c2197c35f0f061eb2196c43908de4dcca4f431788e611bc1df87ce85b30b9c16c42f7868252e2173c2e7111605f2173c3fb080e10247d342df9f7641ec1fa8fae85b357a47dc42cd80aa0f12156c07f02810a0e06482af291908ae115806884e304a4b1c424d8c3601a2125c0c90679013e1b69325009d092631081b10445089611295790ff9091e1c496f6845310dc3478643045218ca0c7c18d031e211a11fc36124d907a60f492a8846b1d5c156422f8b4e125a115c38503ae040cb6b42078976592a0e8c4750a01068e24282f082fb476490c84031f7504ee9c88e6d10b504ce345864a823f0494396411986c6081a059c0050272340c09c81d1000a007c00c8567010a04cc05983211bd902ce0028feb0ace0064042801f03a204e40998543037222a4459926b0fde2b7405995cf034502ce00f800503a204e42b38019010a145c0998feb0a8606e445987ef15ba2e141918c7306ca06b409d87f7016652344f08e432cd200bcb4f807d043e18ac26487e71bb502ce63980b3023e046209dd5170d925842099c5170a9237146d3854314ea0d6c45388a91166499493587ef0cc2386409d85bb0656190438d8d2118ce545c09982a50f7904ee28b813b03be05f492b8add180104e60e8801f045604e46b7422b863a04e46d341e78b7e0b620efc12b0252300209dc13b181d0746ab880051fd61dbc7f58005003e006403595ad03a222a4459926b0fde079c11581df0a861982115d5ad04560ae419396cf041d08ae1938d11264236320f3d5ad03a222a49358ded01c2068a0e8c517037215c42a188d7173d068e6f580b719b105f661495d51bd9001600f816f1bde09fc00f800502de006470f81a3036e05bc00f817d1bdd068e6f785170a9238a41ad8a75114e22a4459926524d61fbcaea87e12bee4c841958c2b19ea371c6a496cf192505be00281a302de007c00c80a30a2e071c6e18da706ee04e48e5873f16ee285c45987ef2bc2340466541c78a2e152c1be8749020a148489f416f800a068c3c4836d02de071c0e88063047d074600281a3003e05bc0e3851706da152c0e8837704560c9c5b38a17096222cc15c888f0fde344468096cf197907460e3851706da152c00f8deb1ade0744290931b170a19043fb88610ae234bc453888929f649ec0f341d1803e071c5c28deb0372229c930896f1a5e1fdc4448d6f070e145c1b687890a96158c07594fb01c2079c09281d083cf0e1c0758413065231ca0e3c01f03ce06dc28b801f04560c9c5f881c716cd08ae1938d8a83cf145c6078deb0fd24994453857109622e120e3c7e9096251320d1c01f0a9600640e385210a86387428b8d430346150cab881df864e36320e3c1c7003e001400c806b0372229c930910303be00946e286e31b4d077e00f81b911661fbc45392610a2e077c4b781e71bda351c486832b0f461d0c648849f1b19079e00f81b90a2e22a493581df016e1b8c0708cd883bf152c6f58e2506ee3ca20e3c01f000a00640e385431dee389470e87e90a2e4994453857109622e7a0e3c01f000a) (q (ReplayFast.packedGroup 6 0x12c43b780b3079610e428b8571115a201c3f680bd063a36ba0d2c3cb27ae15942e082ab08720e3c06280e10d1a11c4364869b040619ec334875300fe069413081ec816f02cc5c6854306be06e4454926b016e1e6c4df8b40817b12c41be868b0d9a190423880c301790a0e09293ce817b02ac05e828301f50e6605a80a2872b05d403543918a2e088a1c5c801014506ce31284c303660ecc31f842900ea05c4993843d298d0e26038814086ff0a9c94e435786ae0c021bec565048d0dbeb498e02828b12e40a241058a9e0412139c56304e50d562b186ca85bb0dd41aa401f803e3452139c7f104e5079e34682dc807f00fc0f340358a9200d20cdc19b222d0d9e60a8e63182d06ae0699393198633142a181aa86b305c42ee435587060dfc69c41bf833606fa1a8c4f321950cce2b184390b8205141998490867733643278ce0861b43c491084f1240100d628a803485fb12c426342bb9bea02dc6f940ed86c203b2155c4d301ed09de701812d1b5d091638d9602844b21ac1c940d381a63faa111c1750145072693388f281a702ccac380b30392034a09dd391027639b45b283ae81a702cc164801f01a6048c15a95810c525954000867481a705d4164801f29f603ac39d838b2ae2034c3dc421787e648120facfc51ef213d47d841edad76180a0f2d0e909ea47e20e4c2c92c66007a0dbd1e909ea436a069c34d01a506d6119948a82df16442c6876a82733cfc7bc40f78f16158424c40e58c56088a00cc17500310216050802e806b150c05b84ab225d007e7f5800d810a00d40068d0d01ca007c69740e581ca15d469a80a30a922d4c3b78d371cc6561c65340e59a72001407280f70145039669a854b16a612c4348904d0ebe329c3808e071a6e472c31486a90c8219dc332912b01ca01a2042d5cf006a00346868d39000a159c3388175010a03de0e395711a39026e21c8398806b03dc04d800d006a2d8c09c80c504d21a44051851706d215941c7878b087214fc34680e10ffe4dfc3658cf7052211c499995cc81ef026c00680350ede2d8c65c93951aee150cae78d750962398c328854924de35c434581c8806b026c0068d7916c605bc01a88690a2e32346ba896f09624c4201acb631af232e401a8d7510c219443208a191aed00d65b18d7902de32e425c8227070228743f593951aee150c0ba8d710a2e06e4ae0913f0076229c45488ad0d161a5c34c87450c82195c421883b100e5b643ed946b0192207c0558277048a03dc01a81f48333137c24c418da00e413cae680f1104a12d48d3409b813602cc1e5873b024613aa0c4c96f220636b204dc00d0135039634581f707ba33a204dc0b301ca02cc0cc86290136062403581c7036a145c05983810a86570434586292b0200042b186cb2db1026e0cc80b30ace06341c0851701362e345c585431205026e28b8629038e026c2a181b5aae236ba04dc38112ba58c4ae080250e861a2c1c392f90136188c0da41998166159c31481b7033202140c4d04d0d52157c0c44199971e380c6468543037222a49358ce3044e0d84aee879b0e3619044568879115220ec3148563087212e481f9507074a02ac05e824503320c340738493078e0f5c5198de4836f55845c78e011c065174731958719c506d621c8563092e5b1425a95888317022425680fe82eb53d400084b50729051635284390b82085c04f83bf08d504be1e584ea81cb18a42b191cb2b6a119c13940638e362aa2015c7512ac5008639d81e4801b00ac059800d00c600845a783670822340c59d89251a02215c43f84390a260cdc0518b55095649e2010c063001a00ac05980212d320dcc2b3894907262144930896f0e1e2dc2010c0b30822340c8e586410042028c0728b4d107e0cea072c549038e0c041ac9571167d018e00680b32d32018c01584b1001a02cc0728ca32dd6028c93c88b30fde1dbc01181ec81cb12c43c483670e6a340c8e586410042028c93c88a7115222b4459926110761fb43f786d10c0a039465a817506b2282a072c7350721018e00680b32d3200ac258800d0166018c07296eb014649e445987ef0ede0512072c4b10a96551c180864106aa4c6a031c4b11a06472c32088610042028c93c88b306421fbc0db81b4804302cc1b3840e801b00ac059800d0a86018c0728b4f025e2cec434832103722d4445486a3004104be2a185672d1202dc43a89090ebe21fc0dc808481cb150c17e837326425a2442b887f0372028c43485751699018e006835b0a8600ac05984b12aea018c07288690a920c8493c931d258222a4456836f0c820cac93587ed1c321c6c09785650316342c3ab82470d16160c367418b8f16008462481ad229e525415f858a825f34ac0108d1a81cb018c015800d0302328c19095711949018e015800d096202cc35f8373263a028c43482b10aea159c3eb92f4801b00ac05980e5001a0c840708d68801b2dbc68c84b1272a018c2dd878b10ae21fc1cb9279001a360a072c02b016604bc5ae8225175e062c0728942831702cc1b9856715fa0e4c42b887f2ac2021493c84ab031508962a583012b0e2bf2097c02b025e0c84ab88d28825f02ccac3812f0aca0dcc25883650556229c45988430fde34041908cd310e61d5c123868b04490aae93c81cfaac2028a097c0b32b0e018e2b386bf0fae0dcc25882b12366) (ReplayFast.packedGroup 6 0x6e60028d991aea118c1908d66822f154c08b41ab870a0da4116874b054a5bbc0eb824f04a502e633780b88353170ca0f402180d604b418e8c17181e2fb40f48bcb00420c8c5dc41a58f1a1e3c034419b8f9a1c920c6c7cd031a065e1c69086831b199c9e5418b8f4a3e020c4c8f90c3906060028cdd1bf637a49e18d3282fb0b64173818102fa0ffc8f14181881654220bfc00519ba0a546b94131800a4a6a03cc36900f20a241324103854a57aa06fc7511b69034e2ab853e81670ddc1bc409b8fa60ec202cc00502fd00ee328864f19b100d60028109171100663ae9640801b4a8c8404005816600140068feb2c6602cc00283910076016401a8feb01660014006809b0c0e0ddc2a5801901a606ac68087f910ae1f246cf409b80b200d47f5801901a602cc002800d10d2178c0e380e11ace1b8c6b4403b8032034c5b6803500b23fac0598005001a1b8c3038b6e806b006406980b316e2368402c800d000a3fac01d86f506563184b678cc70302368c3f88733055e00d202cc0b3000a088c04d81c700b2152c7f5801901a602cc002800d1aea357c45f8cb91cc6181c6bb409b8032034c0598d7880b300640698b628077037c93b4019864e006201ac0b3000a003472280350cca19dc08193ce806b034c05986f48033006409887910166001401a8517072900d605981310f220d7c02c85430a96034c002800d0ada00ec454864124d6063401a8175031500d602c854b02621e440c4800d01660014069835f007619042a1856d031a229c444831d077a065c21c809b000203ac2b194fb24ee12642e08125099613dc1e3849b04a60efcb1b80c3079e36946d680351991065e1b38bca831b0da411680c50d1a09b413582a5087208da0c4c1310f22062428b80b3072a00120c5c2bb19b50626098835f00b200ec2b38b8b0ca22d0444d8186826302cc0028131001a58cc7f5413180b202cc0028131031636bc0e38222826302cc0028223031201642a580b3000a003428b818b1bfe12c44ec8571182e229c4448385087203ac2b194fb24ee049409b81310652025c0b88c7b02d622440eb8341099606a4187418b8166001400686071fd506260c48feb016600145c6804d06da103a0c4c31d16e6145c059800501a600340c58b8d0bc62d041b6804f0fe21cf498d86650206062459682b50335062e02c80b3000a2c6c5c68b8b13b20db4255833717050166059818d00b200140c5861303f1062e059800d031a01645c7800506be150c0dc88a9115606cc93588111bca1e64044818b2c6630620c5c51702520b5c0ae405981660164059818d000a062c0ba81f8831702cc7008b8f0a86159c2a4851705fa062c671418d8166380c02c836d016600140068e4118321fc439e931b0cca0ca4081818918f9062e07081868313119432f93ce817308b41c2874b03220a9c11683850e960dfc0f18923032e099a04fc1f1037d014e0968b72801b003400ccfeb0ac602cc00284b9028a170404f400d81663fac00685670032028c18e851701721f5c02982b12379014e7f58053001a03841938d1c81733fac05980050032028c28b80b9001a0c740c480532d3209cc158849d0ae222cc3f787a31a3a0e1c0c641899fd6014c006832716a502e67f58053001a02cc1938d3880a73fac2b180b3000a014c2e081750146145c2b8849d0172051404f40b99fd602cc0028053017205d405185170ae2127413984b10372150c00683271bfd014e05980051fd6158c05c80530702152c00688a7116649843f787b30f461a2c2e081750146145c0c484b9013f50a4181818b013e0f5400083550333030c1e0949e831740fc04d83c1031506260ba80a30166159c0c4838701c20ac40c687d7237906363c4836d04e61fc498d846706aa3ab40c68882817302cc0028223016600147f580b90fd600340cc8543064e2e320cccfeb0ac602e40598005001a014c3f58517028a50a464684b9087206e445987ef0f462d045c681b306ba00ec000864106aa030c23740b9816600141118feb00a6152c00681990a8602e45c68357175502e67f580b3000a0034029854b0a2e0e041b68273263612743208571227202e20ccc517037223fc05cc8b301722e2a0c5c00106a9014e0c58feb001a014c1af85430f2202cc0028563028a05d4b6c806b037222a493581b30f36000432083550186541a0c5c0531fd600340c580b3000a0d7c2a187910ac610e40ba806b0a9206e419388a91c0249ac731879b19c6190413480c50ffe0b820c5c0b31fd6003405ec327171d014e0598005044606640598005017a3fac006818b1c06014c42b887f072e49e470b849d07660ccc81f41998166001411180bd1fd600340598199064e380a0ccc5170f1202cc0028feb001a0b242b1969904e6013c158849d096a15c445688b3100e1fbc0298e011bca174c0558ead033246e416a9116831702cc00287eb1fd502f60598005175e2e3c05e8feb001a014c42b887f0166001493c849d04e502f60ba804c816f1a5413840b3816e3fac00693d7016502de19380b71fd61e2c45140b781463fac3b795cf016e2e2c6ff854306be02cc0dc8439079622a4456926b100e1e6c320809b08e23784055818a816f3fac05185490ede02cc21c83cb016e12c40d280bd0a860d7c731856f258222b43208807013611c41188cd6817b))) (q (ReplayFast.packedGroup 6 0x7dc1ab803724a636cc42885c9030a2ffa10dc22b0bf6086c6de422b830a0d5a10dcbff06ae0ddc1938d610fc636ec1ad821b208208ca10dc357064e35843f18dbb06b60ddc11595330e86086c09282339192492a115c357064e35843f182711b75086e3968356842f18dc65741f9a0420f120fbc37106ee36f20efc091013201d421441bf8d7e02ca0d0c38f06420e420c1c18305160c9c170419f870e0c4c18781770a6d060e02c816c80130b8400282730d1a0b841c7805905a253ec0bb800504e609d4004418185be0ce410b83a31f6105fe13081df1b7d05e62c0911882c706941214161a37e1b0c8e040d38872034a09bc327055d03c60788530825f179ca2a40f7917205640a9906a81e3441c02a927081d743d40a590a0819b0334872814f1f6103360a9815b1ee90296190832706cd002e00581b881170da4aef404f837e0c9c173400b8abe133c090811b02ca07dc005818308821a849d3400b8242046c0fb8165099e0d240bc93a70016025a022c4a90d2a164a01ac1652c5a0bea002c005071e0164007c2d100130c741aa40058dca08ec35f8035071e0024002878b2b4e060421c800f298232bc022400f8d7e00d41c7823b00120014ad3818101ee1b94269800f291a01160738362801f1afc1c7823b00120014ad3818106fa1abc35a82d301ee134c372878b0562003c47d813702e24e9c04b812e801f10e41c38343014a41d444194c102d617749bf82e7104a46740454009871e0164168835d04761afc027870f03f20024007834d008a0ac411b8695223a3bb4b0480a30596153c2cd4045847600d40758233079e0114066829d056a08e43b88938819b075c194824e801f00241b68789070e0d4c00794fb01d6393429b400f86da0e1c3c48353056e002438781f90f0a0e3c02c82d106ba08ec35f82b1046e089c34a83811dda092c06640098e1e07e43c2836d0f120e1c1c7805905a20d7411d868b001e032407580a5046e0d4c113838100120adc295833c801f0e3c35f823b00b20db43c483870dca03c415a82b105021acc35c819f0456003c398877a81e31c3c0fc94c10146153c345838f0476016402780cd01e208cc14783cf008a086c127817f254103c6345836d046e0e04004960501e1033638781f92982028c2a78387110608ec1c78059009e0db43c486e505a20d7419b8e4d06a6067c14c82b7046e166c1c0800902c2058c7798eb501e203343a287470c8a06821b1c23b0d7e1f1c1ca824706c21a2c89882fd090605c419642e5a5ba09b215fc363057e1cac17243a386720fc47e0433985be085c20383ef1f65085e2058409042d0b7e16f907b081a0fdc8fd427d867e591a118c2310e16209c1d1426183be049c612423d8ba21ea2118c70b04620ffc1f38fb284633e9c1f991d2832b37ac193828b032a35140b682310fc6389411e8e27040a4ada0cac231256e08f471381951c360c9c096828b1b861bb41958c8e847b08c423183211b850656ab08327051505b65c5832705162e2cab8827c8117022c7c98f9681170f4420183f72319009e0b68377070a1bb40eb82d9032a2cf40458cbb019244a407481170e86009c9e741958d7e065411e833904c108f60448b250dda0f0a0cac6bf047a028c1de80c9032a1b7408f894884c31afc11e83e50376098406486dd07870c9c59e42618eba0f1c1e18260878f4f3c3db82388787311415a80990fa63e7a045c6bf077a0f0c1ba808b022e214402c813107250f0e61f86ed064e32ea1dec55301461fa40948327103658e448b868b24921d0c08f8239187108f61bb823d10050a5626087fa832b0dd446495a4823f047c1de82950fc633ec1e1818517aa04b466986ed03290f0e1e1829580b20a521e1c7e319f632ccb3b8185122e2f5440d8838877b0ef43c887ab030a001414a43bd86b6047c1de8bd10a9e0c045e293c90e861d245e4849f06562ec21dec0a324a6214493287e884e30d6c1bb925a823f047c5e9818504e10ce61ba833924a5047e66f8cf906ea4c5c932885104e250546828add064e0094ab8811e822f12ec08b43b1aa460c4a0aac3b120e205547bd43b1829e052c7b641398272056c0ac8f64823b04745e7865118510ebe32d8c26873f04a40958c0681e31a5489580f100b21ddc1ae82d085771adc87c9692849b153caa3409d8ef60274310824c8517047c5fb818505750016002828a872f00142ca4109800a04221cac00525690e460028b7a871f00145c44379800a14721b3c0051ac90d5e0028db686ab00146d54337800a2a1a199c0051bf50bf60028de885cf00146ef42e1800a37e216cc00519810b5e0028d8885ab00145b542d1800a35ca15dc0051b310abe0028d9a855700146ce4295800a2d1a139c00519b909c60028cfe84d7001462d4261800a310a127c00518ed08de0028d32846300147104203800a38420fcc0051bf907a60028e12838f00145ca41bf800a35fa08fc11f1ace0c846ba41b9831249c208fc0051b3207a43ae811f038e35d40dc8da1249606fca098d9e83d307a46c941ed80de1e9a0f4cd75037236841c1931724ca21440e388f3037e330c1688d9e838f00140dc8da1070636640e38d93262e1f4c6cf81bf1ae9071e0028b6d037236846cc8d750fa6367c10283211a2e359c3ae81bf249604949e78c5c837f06e46d092650dd1) (q (ReplayFast.packedGroup 6 0xcc02b9303010200bc3c380a7099e140a0e3d3690d8a1b1c8e2413980661754300806100be04e40b2857e827300cc0c584150baa1804030805f01e6121c2bf4133826604e20e0c06d295d068626793e30a7d03be02580ee8333233c0ad9382821304240ad93648303530c0c0814d02ae3dda0c7d21b02b242720c0d09920da05447b4417d82fa10cc00d414f8942006a09dcc15025237ca099c14b02a6053c7b541099f72054c7bb40efa74208f41e240e980ea11d440083e281c71ca406f40d58862060400d40c38e0e00fa027c42d0462006a01ac13b0035009e02c8021804255c40d04021871e0c9c16a401b804e0b9c00d950b004e006c1738185181a10e425b85571706000406987cd0faa37946f096a71a5a05d4269838b02521fa40969639103607dc34589170a22125c246953325a61e1c09080c30e860bdc0b5401b809e009c00d879d1bc1006e027802700360614606401b804e006c0108d2d006a5a9c3e68de4806b009c5c14021804e2e0c00d80e30212009c0c28c0d026608b400085570af603a401080351ada49fc0fb812701aa1a2c35d96391bc90356013849507be020403582a3025a0e346f24035804e376c6f1854506be5a4c483887d006a009c34586bb0e26379201ac4a90d7e125c06a8495086a4b7403a86b720be03bc7de402181d2006c2bd8109004e376c6f1813306d200846b6803503ce05aa01ac557000202ac14482bb086a32bc9a593d1092d008600d8109004e376c6f18185181a04cc3c98557045a0da4000803524fe05ac04581f701560a24262838d1bca4c8c0108815195e21ec21a86b681d3006c08480271bb6378c0c28c0d02661e4c2ab83690952000406480e9012e05ac0558289031e35b415e88450b5637920c7d6930576240421a9265195e50ec0354133804e376c2548de319ae02c41b092a9121e241c345880710fa155c07d86b7019210d42bd849682131f4c00d40e380361f4c0138ddb0c9e378a00dc0271bb6006c320864f2e3d006ea0a80271706376c0c28c0d1bc6006c69696a7019e37942ab826f02661f0a00dc02700364afc6f2401b804e378c5c18ddb003602ac0588cd706d205ac07181f703d606acb8e40e3804e0614606855700024c8c0968127102a206c051963924d6245c34596932a6615f46b68743006a03a41ef847b285d006e0138185181a2e0c6ed8de3021207dc0719323025a049c0b28815014658e47f4962d10f61a2c9cf92cb00361adc21a93fe8213009c5c18ddb0d7e04240b290230d0a06ac4898c708213009c6f181b900d61fa440a926b2d264aa46b681eb19ad038e0138c0d03ee04b40dc80a2804f013c113822b0332013c07185570382009c084959304e2307c5528c1a8213013c071818f0211038e0cc804f038208140c781c713a6494c07188510b9233920e3c04f06ee3404428926524c2492ca9981250e861fa413041c1838e07020c7c1c7031e070602780270f3a38520c7c18f2b0e013c0c7818506b60c9c0cc80271b022fbc0e585530d62343a0c7c04f06b60c9c0cc818f144a35ec0c28bef0aa61ac4071418fa4a62144930818f043607da0c7d25310a2013c0e080010332061493f824b06b60ddc3c2815f0aa61ac40c780e31a7507060f881c1046659ec0fb423383e2070456e885124c2086e881826a8383086c19381990476013c0c28243040a2fba0ccc02702da1e740274109830a2f32013c32b009e009c597819918fe04243904199804e013c39080270d7e013c2e4885111e6494c61f8d7d190d009e1198377009e0664405824f03825a9c11c8ca90b920c8442881f70e0a009a0e0c271009e202c5e683771a022144930804f0002155c21c81c117be59dc1c5424f809e202c1388b43163a08e61bb824f009d066602781990472061458e423983322e643df804e83330ddc027819904e2308419096a703ee34fc2e495bd10a234046754199809e061411c81f7009e05d40cc4239a4a621449309103044508ce0e382390466382410d925310a24994027837704e2306c0cc8553040a05cc3ae82831a7509c60c2804e8467013c1bb8109030a08ca11cc3770471071ea0a804f838e0164027426b85920e5c1b280010146155409184cf0739098639680a2849f2a6c68042439a1e31540d58cba845708ac6c2957103ee0c846f2422b864e3792101c3290646357a0f4c1e906560ca416841e9849e0c9c13541bf889e1134848410983d204241ba8037037e089c70b41bf86ea00dcb5383211a7e07dc0df83271b0506fe35f81bb03d606fc11541e9a82a04261ba80370d7e042410182430f8e07a2121d6a7064207dc193832b072e1f8c6878c55048656f40134243847606fa11ccb99006e2e42119cc21006e306a113c46304370c840fb41998002086c60e823910a2214c930926b1e5a306c1198bcd0ca2198428f822717be118c61183770f661a2c25b80d303321232113d26b0ca21984292883b06b60dcc1139307065e02acada8bee846708e4428926104862f7cb3b823284970cac5dd42438002090a11cc001264208e45ef8bcd04870c9c93f8bee8473008c119c463184508ae231811f19d9086e051837506b62324aea41f79b4a086c6dd835b16ea0d5c0fb85590f9a08ac6d982330e1236e2119c79d06ad08ae1ab821b1b7654440fbc35703ee1e746dc41f79b7a) (ReplayFast.packedGroup 6 0x84004801f01c2016407382d92b260b5a073c327003d009ea0688e0803f0384139800500820ccc0378021055208dc00493c305f90026002885d036600042b1814506065b6424c92d301ce05dc1d8400583062174051800901c2009c002813103820c9c2a78301003d0026037802710ba028c00496cf03ae0704098819f24b207a2002c00504e5067e2a7837701121ecc3a1868b033d07a61c9837703830c9c15540898a9e0ddc92d924880c30224030406f80de06140f4411d823a0702177c45b26fd090e11e824303290ba617487a1229d0b9e02f824085c3465c8d281c523790b4616a82d085bf00b499d42d585aa081400d91d485ab3edc0e28fac85a33f1c16782cd8396482a165c2cb23ae3e8c10291ce85970b2c00d81cb23f10b2e7d781c51f710b0e2bd91bc857b0654121816c8577031c11c8fc2856f14243b880d4855f3f0c0f79206853f1554a16869f1cf10896b098224851f08e411591e484df486c91281f723f9086e91d81a3244506d60da91eb244608e47e341b5836a47841158fac836b031c00d8fbe80db01b48c891a704723e5a06dc0d50af6036c1378205043648ea053c63f06b1023e26083b30c7e10a40be8075011e05c40179327014e06d2141c43b12d109be7db920f0352482a11dc23b06ba4e52052c7870545003e052800e807b16cc01e94d484d70e1411696b084c31554b0541e5861a079427984ef21c5095e3a783d32d661bdc35992548407059409941d5844e3f1a0e0c20318c60c746294197aac2050a06dcfc71f9607dc7db40d98f9a065a04ac227014501b6036822b018e3e42036cf950036463a001c0031efe056c88b4003812a000c20c9113084a44642ef806d01b6445a037c185004d000e888806d012a445c0378fed01b2444c00180db81b621bc44b826a81b701b412b80948007025406d911100de3fb406c8429222617b487f821126260a3c83c800281b3036c04a80d907a6000a06cc179012a107c88c82af01b105e603a940e81b3445c0f880d880df444403680db01ba025488b803d089609ac44a826e80db036c276800300de037404a91171c4601b4889841f0832123c88c9111223a05e40ac85db13ea41dc7f68047014200bc085930080db025488b84ef09e2448485581c103e2075418582b721fe20cc03685ed04c1075688b84f12156036c27693f90005070688b84f12156036c276800313c61e1a06dc095222e109c20e911302b241dc06d84ef09e2070489090ab27021f1206dd117012a109c88c84232222107488985df03aa4cbc0f8908101b643fa0eac095084e446420e91130bbe0a7c46041c1a22e13b427892f12155025688b8283222607dc88c81c52222171c89187712242077406e804b2a6e43fc2f6806d05ea070498281d503e202544188a8d2069070688b8283222607dc88c81c52222448c3b8912109de077406e804b2a6e43fc2f681c085070aec06e84750506388c88b84b701d244441259119100242da074c04b01d10a0e03a8e2305860f8ca7a82bd22320aec06e828309910af603a82bd222d0b0e03a91170be6446415ec24b28724442074c3c50b1a03a215dd1171c46031c097911129ee446215bc2ef06164c1487f42af8bb6123c88e429fa682095a147c5e50bda44743ee90fe85071bcc89141f5844e07d20efc1df02f9098643882608503012c0fc4275a3da031c91c41b7836e4742138c3e5075109be1f283aa84d70f941bc426187ca0f3212bc3e52685093e1f286108037100c00d424b8802006a121c4a3003508f6257801a84730ffc00d423387fa006a118c3a7003508ae204801a844f146400d421b87f2006a102c3f7003507de1fa801a83df0fcc00d41e787e2006a0eec3ef0035072e1f6801a838f0fac00d41c587d2006a0dfc3e7003506a6206801a8347102c00d412f880e006a04fc23b013d00661c2801880cb0194097418b8da606a20b4c7e3004d051e02a83c509ba277a09cc1a505fd0476195832706423142083d09d037e3f72071c5c7059900a60ac8028818f0fec00d408983ba13c427790d480c343240ee84f323450076044806100fe041c25d843300aa00bc270801d0ef5018606a80610af61dfa00ec01d030a02a6083813f0eba4dea044c10701120614b60408981121d740c29526811306143bd8071020e011c017937b0aaa133c07185a90e6e0f640d28069088614fa030c4e1085d017e044801a80b704741d74011802240ec03081390066015c0c5841500be180404081470baa00842ab805b038e125c29c863700d20b0c220802f015207bc184831b04ae0712054c2c30baa015c6da872f09c20714a50830704ad016e09c80210aae175402b80330316004481d806100b6180404080c70c7a18eca38930909a600bc0549603006605a49f640c780d21344a29401180c204e4019818b082a175400881a30041004601985d500ae062c20a813900c2072c0f381470042155c0088263018d00460308761027200842ab85d500ae00cc02f80610396016c3008081005e134c29f863700d207dc19f8dcf038a046c00841f7a5920a7c97183431b9d079e0408469036a0084017855729fa13641e4952a839704e401080330baa015c0a3805f031604e403081cb082a068e2ab81a2839710540e3c6ff02da05869b481c702c1018601984870066175430080610266)))) (q (q (ReplayFast.packedGroup 6 0x2f40be92a7014b4a0405240bd91ea1384b01409180b2075c0ec81af06d208b429c853b05220d4c14984d30e2d016604880591ede02f4065877324e1032e0028f6f0af6022c134817d01aa0f4c0fc405981220164065800102060472065c005017a15540488059030a032c89684cf021615ec15b410b800a01640c280cb273e02f42aa92cb0bfa133c0a480bb045a39240b287030cfa042ca388021054a0a72065c09102a2032c06bd17d02b63e72065c005012202f42aa850d0ee2032c3ea80bb045a05942bd80d7030e09ca0a8c4cf0179052600280bd012201640c28149108205442678005260239e20a8c00500b2061404880bd0292210429d86aa829300142aa81331ede5b942bd84d715720ada089cc0f0c9e305206bc00501ae542a085c0bd00b20da411687590e9e4dc43a983532b3609f415281c281af00140b2857b000a02f42aa809125b6524c0a3825707a6074a05ec005012201641b48185022609a40858143014602f40a480d7025602d41938bea817b04a405e80d6822700140c280590286028c04883690266042c08980d7029202f605e812d0fd20e0c932885102a22dcc3828b6082a3017c043810318c60c9c62840bd817a017c043810318c20c9caf940bd817a2dc20a4c14902a22c6c18c8b1682a3017c043810317720c645da41499632017c0438103176d044e002818500b2050c051809101760da40bf812b025202d45f58c0910d6151401b820307362214012410b800a03649b8884481af3de408e8103044d02e60a480b90bd23df205cc15702a241ca048c00500b204740d782a50122519c04980750bea0022048c00500b2047414b82a5035e1e4c05d8369011a1c94315802f043a02e420c92ed02d6098cb1584d311ce139c04882d2817300140d8803309760a942ab8369045a061421483d307aa050c05c834701ae0594085928f25b6231a06bc36902d6044c13184d9019b1c6449d40cb854a088205dd4150009029628780cd0146089c0fa81cb036d024635c860280b30014a0a80a506d205ac05d808b00b21f4440e875d113d0166002846306d2029413481ab02d602ac11683850e960614051805901ae55bc153809104b2032c0c8425981c205b412c8b1b16423974591425986562d8c5c68b8f2d26587c4804191810e03fc401880524d60cac0c8961f1c0235e41b78dee8323305c5f68c0f2d263052048c26103e6032c07f809100bd035e033818b0535032e1218091ac561bda02cc00501460da40528269035605ac055808b045a0e143a5818500b2020c04c80912dc209ac15182a704b2064406b800508c60e1407f80cb04c32014935880304c22ef45dc8bc11e5a2efa130d2652baa587c63e419186d202940b581ab01160164048826b04b2064406581f3965a0c9c59440cb800a23542bd80ca832302940d5808b00b20da411683852dc20a8c04c874b01af127413d81de80b300141168369014a07cc13081ab01ae01640c283850e9604cc15682c120120ee40c94059800a0da4116818502d609a405d805904ce0a9c0518227032201fc0a4857b0302053e121814f01c1098600280d50af61c9406d41f3814a07cc01ac42f006907ce116808b03e60e1423e890483e706ac0ef4191870a0da411682890582227205cd4e7053501660d58385045a535c05c825f05360a6402c941f091e120c2e6804e814b048405240a98b860972052c005015206ac116838506d21d2c08d81c303e605940c8826d014a1c94a6641f3815206ac0e1877d0efe1d6c27084df05a6077c0b28005045a0e141b4874b032209b42bb866925b9070e2a390450efd029600283850eb60c4c3bc877d09be17bc2f98261014902a60d5800505521f54116838506d21d2c0c280a9038607cc26e90b304c24dec03b82a30bde09940b2827283e700143b9822d070a0da43a58185220e4dec03b82a30bde09940c581f2846f010c7e740a9800a1f141b4822d030a02a43bd84e1046d02a61c2874b060a02a48048353032601fc45b8000855300143ea822d070a0da43a583130eb61dc413281ab02ca00142bd81df01ae1374139c00506d209b42bc92dc84cb001406287530af60c5a123d349205108de2bd81de846b1c9400241f382ca09b20f4c00508ba294a0e4d2db000907061169153251d036e06d800483670b1c002419186fe06443378e46804300141b48555099e1b641724005800a00820cfc00303e607fc7c3418781ae151c0be4183a502004ca594059a65a175c132400f80be08f407f4005830e0164002800e814f12d4b65808d014d03d6a9280f5200e05447f0414f829e0af20bbc1a9025e3e520a2cf99235208ac8da4137a4524774125921e8263490c90b81f7249d039e11581dd018e3e82070cb8501c22d9c190957116ed03861938b8480df0dd40e4817280830dec23c401f801218ac30f89e3083e06143928771003e028c1c48060803f12ecaa493990cb24f8c88484d5002a094cb5c4009808252d400f800902b2054c0378825218e0714864406fa116071484440418aae010411388ef014501068da82c3234e08cc0f391911096466a00fd4b5232200248cd81bf0586469a004c075216e509c04c818501265034108816b01ee0d0419f939f0a0e0c3a002c00500de15940158757048e08d435787370139001600f800500820024ab881368013) (q (ReplayFast.packedGroup 6 0x4eba032cc7502522ee2009c01300ca01f40f782052435004e009806500fa47f411582ae80fb004c0328fb51f7a077415740658026019404b9213040a48fa03cc07d007f0bbc0714013807e004c032c0971fa1004e0098097007d004e009801b247d00fe00983a50576030c00d8fbc8073033481f40138072004c032803f0dca033421c903f00f2171c2f98147100246740aa403f807200fc032cf3d1e0e171c12e403f8072025409b8fd5007e3e0423f847d25a6060c0de818100c904de04a809723e502560098095051e476a04ac013007202540c1807880cb456483192452302491c8518065116a524204ac0130072025403cc0792449025607181b8802700e47d48fc90b8e025400983c4812b395c21c8801012a3f0a01cc1371f52395c7e1812f1f7a00e47e6803f8dca11d498440399f8604bc7de8e57007e00e40e88094807f3f0c0978fbd0e0e03347e1812f1f7a395c3028f811f063fbc0de803f1eda0606372847526fd04de0d181a92436025c91f41078392005c0d5868481e3143c051401381c6004c0dc928081df03bc0788fb703ba3efa078c22b040a480a077d2231f8e07bc90540c3a3ca0aec90d4091858a1d8c09f40498c9e37ba018c2d523d60b347e34017802e025c08385c30dce024406594650cfd005e00b879f0062012403a83e30216234a024c0170f3e062c048809702fa136c08592dc8063062400bc18b012e005c2c685cd02fa01d488383e2802f042c0c58091012e00c40be90b9274203c4aac801700264f4424b814f0f0e0602018c14f012e00040188315019613ec33f941f119500c60c5809700ea078c33f868306d603bc04c809303e204dc0188049008e030a0f1c0750b2e18dc31a83e32a9e519c04c9427109600c402481f1026e030e06e81e32442030c84c41e38b7a092c8ef80c32121062e04880970b861b9c3b980cb0cfe062c31b81e3220e08ba0f1c5c3274203c40099280820f025c00f884901b500a6014810683c3046c477401f83c6007a0ecc1e103b1081ea33816e81cf0b2c07382cb040e3e940df8fb0840f0b2c0f7823923a1079e9ba86c50d8648d20f1c1e7025e078a0f3c1e703ba031c8e941e783ce47620c8c191038e07e6125920e838f071c0e2923a832347540c881f583ee47ba0f3c1c523f5078e00f81f70496473a09bc13704ea04bc11991e683c307840ee80c7231907868cc81c5231d076e0ed81e1243a07dc8ff41e1825e079c90441dba46e48340ee9226833b17140ce877883b3466c8d381bf2321007e00f91d723a2079c8f1401f803e47e40e39218803f06fc1199204800b007c0024009801200120e9c2d10009023e0478004839750cc002401d803a00120e1c3250009034e069800483830a54002419b833600120dbc7fb0009045e08b80048363081c00241abaa8a00120c8c2cf000903460688004831b543c00241878e5a00120c2c511000905be2fa800482c72a94002415b927e00120abc79d000905463c080048293118c00241398b920012090d52b00090476a85800482371554002410b8faa0012081c18500090396260800481b312fc00240cd896e0012065c7d3000902fe3e68004813715f400240978af60012048c579000901f62bb800480f308ac91a4059800a10e42ab83bf05e1014e0298b8e806b001425b85570d120a34288402180fa1a02003c005030a08b41b48059000e008401a81cd00f205ac1448091070a1d2c0f182c102c60d4c29d94a1226e01f41a2932b050a53142bd92c68123050c101407d8b86172c3bd4079806a1e4c04b4035800e01640f0811c8043001c02c8369004205ac0459047006a01f41014035800a0a243e884d7053d008602c8021010201f426793388043001408d800700b208b41448035054e0a1409080bf282a008201ac00706d204840e04007800e00ce14b8004800f001402c81db03ae02440198007006a1dac0b7859f0aae04e201ac00506d21e2c2ac96f51089001e002818500b2075c01981430122076c04d81d906d200d4062828900f21c640c68165000d01e6002863701a205bc33f4035800a14f429c805903b6026c1528369045a1d3494785cf0416082431b867f08be07a40be4033800a024402c81db01360a941b4822d0e9e01e40198801006a4a3c2e7875328b100d600280590122076c04d8079006620043a78369018a033400285390aaa4b72019c1db03b20a941b48033034a1d341a288e30b9a26a41a788f70a0e00d203cc0050aaa076415281af06d208243a696b500f2031426b92dc814b00141e984208123001402c81db0136076415281d7035e0da40c280910aaa032c052821104121decb5a80790b96135c0d288c6819700142aa826911c64b2c26785350a7d029600280910aaa01640ec82a5035e08b40528793005e135c286850925ce0d2c96a40bd89760012052c2a500b2029431592a701aa004407240a5800a155402c81db0136076415281af06d208b447a800102fa419431096b500f2085c33f4091800a02440c2805903ae050c06c81db03b20a941b4822d0206092406581a5014a07a4acd40a5826602f4085862b0149042e002857b0e19040e002809101b201640ed809b03ae0da410882090ef61c343a696b50b96031433f81a50c6e15e429f40cb800a06140eb814303b607641528369045a09240d280d30266) (ReplayFast.packedGroup 6 0x4a7a86e5009a10e441184cb09a60624082810302ae1b94026854f016e0ddc000811d01960334001816d107a2bf4180811f0046035c044885116222c6458a874324c20e140eb93cf061e1ecc3c3868b0a6d047e0ab80b7023e04e20c4c6e5016e00040668103164620f42a8818882f71b940e18046827302dc1bb8b13167a04e40bd407b82ae0ac42bf80f700e201ec99d41318c8204c20c4c0d7169902de05b811c82ab1c6c17c40b782ae06240658b8d0352040c58d80b716a6067c08d800102ea01345c7816d000604e459689012b7a1bb45a080d304761944265822702521e5cb1c87df0e361a2c3a181550ef502de0ab8175009a067c5c780b702d906a600180a71659069e09e963c833f05240c4c189171e064605f811c8313062400082eb031200045b980d30996089c08241898312040c58d41898f5603ac029804c83070ecc214417f86ca5292027c119000d00fe01f804e80b3033402c4179819a0cb20bbc0bd0bed01ce0fd807282c706b4174409f8592027a0aac0cd02a9056e07294ee82b30394b65414d8852007a0a5c0bd2c7d051605e9078826f03941db4131819a565a097c0cd28d504ae01f8c78824f00fc15a406d807e0aca004c00900d9046e08d838306ea2e3a08dcb1b06ee2c8a074c15920d9023e315808e81671b940db80bf042a034406c81292baa0c9c40b9265102221440ae8393065604541ad8877192228e405940d98e0606546158c290a9e0d6c180803317c10346276814302fe016c065801a80671b9405e81b701a200cc02dc27f00b60d6c1d6405b8a9e13b40bf8215044a0c846004033817a1b940688215006606540db95710056001c34288772c56077437b885110a64994930926b2baa30ac02d8c290a9e02243d987970e861a2c38d960301b20582019c033007d02b60e7812d015902be37281b6808702f4b59403d844e18ac0f88153007a12a40578fe71fc6093c2d988c3255e53540218fdf04263f82057c4a901d202c4057844b218e43749cb824f29ca42b201ec2270c56054c0ac811b016207c487590d9007a08dc95780dd1186082484090c282373f9400e8fdc8203050c02681010035045e4f18388821701d40e6403f821606f404c803e80d71b94aac936d02d500de035839902fe0e7c094812b10d600dc6044111812e06ac1d08046810b36c40938c1880a3014404240d9856a001c159403f81b200fa077c36d28224ab407793fd09c205aa077c11b0136504495685cb06da011c3c480ef0d064b9c27481ed03a503be02381e908ce13f40b5882503a503ae1c1811681d3113422590de81af04a403740c7adf6050205cd0cb02a6469a054c235008d01ce2f082f3048e0bb2023c0b9015201cc06b801b018e011c2978153031102e605c80c78036054c07540b981ae52ac02380a90a5e01cc17040a980e6035c05494ab0172509c03a91b3232e06fc8d240b980e6006c05c80ea8153035c039801f00ea509c38f80730036035c00f8075284e052c05490948173053484a80c7213d02a611990a480e7072c06b94b70096006c04c884b012607c403980cd03c252cc7c083c50146089c09585d1247e482c8bf9157260a04c44168821034e524480e8165214100fe07781b5007e02a405c922d04563f2a05cc1a9025e3efa054c0ef036a00fc10d8fc6807f056c08e8182803702a487980cd015243cc05e90f5003643dc05490f31d62092c0fb81a921c2439c0748f7c803702a4879801b084e52d487086e521ea071401f90e6803702a487980bd1efa3ac487a801b040a438487382a1030502a624e81ca807f43d401f852f008e0564839403f9d6243d47be801b0352438487b803f0171020600f80970312025c0c8407b809604da017c0c5005d013e15a80608073433c36290d2805f01a43a98862800707c437280cd009e000c01c8081005e0f5c0338003023a013c01783e1002201ec09081f1019a016445d40a1a34e0d448d8402f83e21b94027800301020ecc017408182c642ca017c11d000207c40278003019a020406981750782134c9e8802f0242123405082b30dde51aa040c0cd03e2013c001803900cf05dc0a2403980ea51ea001c04f019a07c4a4f8179000603340be400383e2078c066949f0072013c08e80030be61b9ca66841f00ce067a027c0cd03e205bc0c280810072527c02785f90bae10aa040c16f03e23f6c0668185023a07c406a86db0b8e17bc0d9862c809f05bc066949f0bae013a008c1a5076a0002001c1f103de000c0088157216500460f8800303de033401c949f0152034c0f7942d1d7a0e1404080cd0dca026c3b88171021e0444188400383e200440fa81ef01020334001947b281e527a008c1ef0022078a001c00303fe08047cc41f583de3af404080cd0dca095499582851fe507be0b787dd030902ce0ab81491b4635dc145810317f25a9c68c800701663312073c42b01cd068e6d3831d1add05de0bb8f970346469a0f3d1a7012e46f20f1c03929ae07220eec2150725076e03f80d4828f1b947b78147006106260c4920a83a31b9429f41c7810605f20dec10b097a072a0d5c189241607e48ea4189838e06220c5c07f250106260fa91ea830309bc0ed86c103ce47ec27890ea82ab10e4372822f030904dea0681c881c7012c10340c391e23ee204ac6e5092101f615681430582))) (q (ReplayFast.packedGroup 6 0x44c2a280450d4e48bc126954711b62374064833106be028c2939261108608a443d926b02ee09e43d784510f2a17ac011400f8176002c6078bcb016212a460b92a9047e2bdc4838605074a201c00780ff017a071a00dc157000e05a40f58c17022656d4ab081430732006c04b811a8033001c1b482a5035e04640d6816505c6595418f40138022002c00980cd00062ee40ba80a3014e08f402f80bf044e079c7dc8125016a00d418a93ce8027000c00a80a7177100460088013003203b400180210029006600596a70006312c05380158dca10e40668001107a01ec0b2825a8027002c3728013002a5a9c69784a9027203ac4808027005a06dc04d8d37002e151432792a92d2600643ca8ca71a1a059438d8162805b1b940758001012e011c09292e72c720224331868b033a186c0348147087e094424d40278016017c0368c4b01323e5404b9678802b055c005801301da37bc69c84a9019e00b40bb80bd004e005403696e1116231f2016c00b00be03f440192650082217c6d8402780161b9469c8235017a0f4c31580cb0086380c04680d70c95004e00580ed05ba028c2a880131bde34e425480cf05ce09043358f41010631f405580b1017a18ac67180d506d20f5c0b5937b0211004e00581292d4e1fa469788151032205c40d84a924d6201c40889172a661d0c009806d1896079c043954b133a089c27780ff194e032405e919901560da408580f28027002c6978013044e017c0ae8115003202ec69b40198a8a193c95496930f2a329c0318d0c802708d4b0180cb0e3644cc69b401180161b940ab8013093a12a411e818d036e00446f78ded027202b40758901000e35bc051803b0d0a00dc99b81290fd258ac015871b2c72206c37b868b122e0584a9982b50e860272008c00b093a063411e801901d6000c21c85850f7631f409b86b9091218ac00880a48033002c24e818d047a00640018021814e31f200cc00b014608f421c8137025258e434580530241004e02680210f56004c0518019000604a405f80a72be500660108013009201343728157023a10e406680bb005600643a1876d2252032424b817904a605941df84ea803310e400180cd070a00649e78bf5014e01f401682c103fa05ba00cc6e50146049c0328ee5014258e429f802d0d161232009c049009a004c26786e50a1a1d0c89480c9087205144114013824a58e4925868b1036245ca9987430026006426b939909ae29f200cd6e50241004e092924b1036245ca998743027a04d40b880eb0176009c000801902ce004a013c641025d00660b5834100310086024804d017602140a48ce31c061944060875d01de023c09e800100260d040b380198032049c04c857e8027055c37280270026008431b92ea811f03bc09a8149037635e43ae8ce301ca069c0b8809f011e31f2077c75d02924f3c0018c7c8183055c0518129017e039407780c1219503be0a4863f00060e240ac8c7c8183023c15a40bf8016017c11380bf012e3ee416f90e8817f05ec16f8fc6810b02fc04280cd000631f40ba80a70146050c11390e8809b012402680c11bde03b60a480be8183055c07680bf19c6030470180cb046a03bc00d40ed8292338c06080bb1c05030600580b10a8a4aa447e80ed1202241c19a868b24ca201c98b80fb001e028c064814a809b055c024804d01761a1409886ed015a049c06081008263055c05d8685026233646f6823b007658ac09c88db12021b443cb86050e36217c05187e91036245ca998743013a1dd415a8097235504c60ab8685018204c46708cb92d26240409cd2650bfe1fa405141318016154c1c180b1225616ac34580c901c2049c080d1ab012e4722070c1d70a6e2fd2026c6e502ae038401b80cb036e006c05e80ee806f068c0268037199232e499188132d2503860b480ad009a00dc664812d039d00de00587ab01624aa4480890724ca201c9258037001d01360058daf19c202c402640c18ca60cea024c00703d605a40608131017e0124056864f04ee073a024c0491c0503060039587000e07ac07081650182040404b8139029f005c0c74139817e05a401b8197023743b412f90ca806f055c04280eb006d0406372809b0202044605e804682031b9404d8165017a4cec7b740e1ab6a001a05fc0bf0aba006e0a183990035035e345938880a718fc0fe404f818a013a026c00b025a4c8c051881901d6201c007402384621202005c10302ae008c005804d022204043d580d701c205b458d811b00a64c5c09480cb102a31949358b53126a047e0f580068017133c08080d7023e03ac0058b1a823f055c01180e102da035c08880cb171a193c08f8097029e005c009882500e20a04a068028823f055c0118111012e1ed40a781e1021104460ab802301c2035c05d8b8d0a8a05b43278101015204940818b1b2496205440d926b122e1e540aa95328203035c5c781490201035e05d81110206055c0b6802301c23cb448587ef120249942a2835b2bee4c8408f81390292046c382968901ae2cf209cc15702da008c0708f2d12161fbc1ad95f7064e2d8208fd5712ac22c64aea804c82230c845bf9571064e2dba080c55d017e040c0804105a4fe001a06bc007169d02deacc82832575022608880da804706440448001004610e440082270099008e01180898006029cac081f28047) (q (ReplayFast.packedGroup 6 0x1e04b81108007063400181cb015e0014009800f000e0174027801700120034a59800a801b015402580c280174cec1e280db0b1a182c8ce400980ba042404c81e1296a470c425804b014616442c6858f0ba20114137818128ce1dac10c8327003216940204007831a0014009800f0006001c1dd85af001604cca5a800906ca55c4a4b92fd0e76547cb2c848d00d5002600280130006003c003800b0266212ca5a85af01460eec0c681cb001a008c00480452dc24d4c473400b8006003c0098005000e16bc05183bb031a072c057816502ce048c26e80370016003401180b90012049c36c8042801b00cc006400b8c56105c3b88547008600fa003c007003a001c038818d039602bc1dc81b90146050c0a0802b2ae2043408788e70016165c1ea819301aa24a4012802d01060054187833f02d602ac00d8023001b0c9c013400b834a01a421f805e800f18ac30f8619084a0694005857f024e01b40268197000d002e30c861f034a072c3b98771082e014c26e8065028500260f8810910960234022876d0172122c10680dd064200bc87490e321d6430c87788d9260900160098003001e00240028011029a007c00683d3001500360a6817d00ea077ca0b808b024e03da005c0030146003c0098011003e00140a6817d00ea020c0048021091608340f88003001e004c008801f000a002400580dd001a00bc0b280e921d1002e0be8083031a072c05780230016036401481530aa21b1403790dd046e42d2006c17d01ba00bc87490d921d6430c01e85b3001a09c2017c153243245e42da807280530c9c0c681cb015e016c00580d90626054cb1c876d02fe363a010c0a3031a072c05c80230016054c01c848f015e008c02d800b2b66054c01d90cf0d8e434200fc005029a002400e80a509ca0ab200ac803100e499442a95d50e0a0e4c1ad8bf88023000c0078013017a0022002c009033618ac30f8619034a004405e80af0396039c3b88005008a442498987c5148e022c00a8029057100164f18023000a013406896c101e10046004861f0c320694315819b083e007c01181b10022028c068804d0331007e20d841f0212004620d81cb0ee6107c0d88143055a043c03240098002017400f80210012025c00892e7008d002600f802103961dc400481090c2a062a004d4ab00110086010809701ce52ac0ec4021806201dc023401f8102007c04b80630151007e05781cb02fa01d42248327284e024c523808b0082053a009c01f02f6025c065802f006a004c0be814d00ea1124a13847304d2041a009c0350002007c0bd8097009210e406980511096019c09380130042087c02b84d303fa0162028c0e301b500d600f817b012e00d41d9815b0c7e01d40b8846d087a054201ac01f02f6025c0c1402f803e05ec04b87710ee600d4315861f0c32014428780a3007e0184134802f00da001c15f82db25a1014620f84170392007c1014035801e007c0bd8771012e000402e8187008a028c2d380a1009210e409380130c4200d2022c1e501e1007e0228001019a01ec03e8051003e0e8406d405180a201de0f082de80a301f4057800101ce01240c2816f0b7201dc028946a80fb000403e82ad09fa034a03ec00100f7043c06940458c7e03940228071028204fc3ae876680e301c40ed404587660112026c06d020a049a022c62b01ca011408b842b0c7e0ab2022c6190c3e069408e87730ee20134072807b00fa02443a986f7016e10ec022817080fb0f6c03880e680f704743b9877101ca15cc23586f727c601fc04840658c3e18640d280df0dee10fc0e840279a22363c0138bf080430a14143802080c7025c04491150ef9002e059800a807b00f4005405f8dca031a02ec23d0015014e37281a0809f017c005404d8dca0702024c6e5107901163728cae8087055caaf404182ae083a01dc15700b900de0ab86e525b900d637282f0805b055cafd4027ad4e002a012c6e52711008e254800a80431b9424b401b81fe002a00cc1570d7900560ab86848027055c158400f801e000a008c00b00be025c02380a305be0752007c1570642009419395710515000e37281570016003c60a80ed1c02004400980031a6a0ac40679125019a10e400a868b280a4db404a80eb11be0724156813b109603d47b9400382ae03b47008c1500060094096822280070064001812a8033055c0768e01182a075c00c8125284604ea00ccbf50582154c1c181732c72206c345891701c254cc3a193cf10be1e1a009c1570026047c0278025064604aa009c0c50872568c00a401180161b940ab800f182a03b4700855307061e140af81950022127412181b7027203ac6ff8901014604ec2a292a9262e04b4b1c8cdf102a206c012868b06d2245ca998743023e55c4145835f0f361e643468641088e1c6c41b806b2c06132c0b286d92abd00460ab800f002202ec6ff401182ae002c0ca8545182a03b47008553070604e448092a919be004407580a3262e04b440d8025122e54cc3a19571000e0a2c69a835f0cd61e64122812a8023002c0ab800106d230540768e010272203c4018011019e34d40038019020a55840918099028604ca008c00b02ae017c0768e01182a44a407c8743015618540b580a302760454113815c801f002c0ab801112ee03b460c8013181e12a4007801b17ba1a541c080bb182e) (ReplayFast.packedGroup 0 0x8180050006001c0008423074100060038097017a000403180791edd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41215 : (runProg 6 (evenMask 217) (s41215,get4 s41215 0) p41215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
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
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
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
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h64 h72 h76 h78 h80 h96 h103 h106 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s41215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3385,Z6966,(R u1 Z3 1)⟩,⟨(R u28 Z1004 28),(R Z4380 u96 96),Z7774,(R u28 Z1004 28)⟩,⟨Z1832,Z5249,Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R Z5749 u96 96),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3679,Z7209,(R u65 Z130 65)⟩,⟨Z1178,(R Z4530 u96 96),Z1178,Z1178⟩,⟨(R u103 Z2011 103),Z5376,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2782,Z6152,Z2782,Z2782⟩⟩,⟨⟨Z406,Z3873,Z7491,Z406⟩,⟨Z1400,Z4715,Z1400,Z1400⟩,⟨Z2232,Z5501,Z2232,Z2232⟩,⟨Z2890,(R Z6543 u108 108),Z2890,Z2890⟩⟩,⟨⟨(R u80 Z760 80),Z4216,Z7618,(R u80 Z760 80)⟩,⟨(R u29 Z1568 29),(R Z4848 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2491 49),Z5613,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3105,Z6798,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3489,Z7029,(R u65 Z26 65)⟩,⟨(R Z1040 u92 92),(R Z4427 u96 96),(R Z7801 u108 108),(R Z1040 u92 92)⟩,⟨Z1856,Z5275,Z1856,Z1856⟩,⟨(R u124 Z2669 124),Z5807,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R (R Z7277 u64 64) u108 108),(R u65 Z221 65)⟩,⟨Z1199,(R Z4552 u96 96),Z1199,Z1199⟩,⟨Z2042,Z5417,Z2042,Z2042⟩,⟨Z2817,Z6260,Z2817,Z2817⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z3990 u72 72),(R Z7510 u24 24),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z4782 u72 72),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u45 Z2298 45),Z5523,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z2969 u42 42) u60 60),(R Z6604 u108 108),(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨Z900,Z4258,(R Z7657 u24 24),Z900⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4875 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z5649,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3205 u110 110),Z6839,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3534,Z7091,(R u1 Z44 1)⟩,⟨Z1105,Z4464,(R (R Z7829 u64 64) u108 108),Z1105⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5321,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,Z5960,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z290 78),Z3793,Z7323,(R u78 Z290 78)⟩,⟨(R u93 Z1292 93),Z4602,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z5438,Z2067,Z2067⟩,⟨Z2841,Z6380,Z2841,Z2841⟩⟩,⟨⟨(R Z560 u76 76),(R Z4014 u72 72),(R Z7538 u64 64),(R Z560 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4802 u72 72) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z5553,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u106 Z2992 106),Z6664,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z932,Z4314,(R Z7674 u24 24),Z932⟩,⟨(R u106 Z1756 106),Z5206,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2532 49),Z5675,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3260,(R Z6863 u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,Z7150,(R u1 Z92 1)⟩,⟨Z1139,Z4498,Z1139,Z1139⟩,⟨Z1957,Z5351,Z1957,Z1957⟩,⟨Z2763,Z6040,Z2763,Z2763⟩⟩,⟨⟨(R u103 Z341 103),Z3830,(R Z7361 u64 64),(R u103 Z341 103)⟩,⟨Z1353,Z4678,Z1353,Z1353⟩,⟨(R u106 Z2182 106),(R Z5462 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2874,(R Z6456 u24 24),Z2874,Z2874⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4047 u72 72),Z7558,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),(R Z4826 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5588,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3038,(R Z6741 u108 108),Z3038,Z3038⟩⟩,⟨⟨Z979,Z4350,(R Z7747 u64 64),Z979⟩,⟨(R u103 Z1810 103),Z5226,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2579 49),(R Z5713 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3325,(R Z6920 u24 24),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3399,(R Z6978 u24 24),(R u1 Z11 1)⟩,⟨Z1018,Z4402,(R Z7778 u108 108),Z1018⟩,⟨Z1836,Z5256,Z1836,Z1836⟩,⟨(R Z2649 u60 60),Z5759,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u12 Z159 12),Z3716,(R Z7228 u24 24),(R u12 Z159 12)⟩,⟨Z1182,(R Z4534 u96 96),Z1182,Z1182⟩,⟨(R u103 Z2019 103),Z5381,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2786,Z6196,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z440 65),Z3878,Z7495,(R u65 Z440 65)⟩,⟨Z1404,Z4720,Z1404,Z1404⟩,⟨(R Z2236 u108 108),Z5508,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u49 Z2902 49),Z6556,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4231,(R Z7629 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z4854 u72 72) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2502 49),Z5620,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6809,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,Z7058,(R u65 Z30 65)⟩,⟨(R u29 Z1057 29),Z4431,Z7805,(R u29 Z1057 29)⟩,⟨(R Z1865 u108 108),Z5283,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2673,Z5816,Z2673,Z2673⟩⟩,⟨⟨(R Z244 u77 77),Z3759,Z7307,(R Z244 u77 77)⟩,⟨Z1234,Z4568,Z1234,Z1234⟩,⟨Z2046,Z5421,Z2046,Z2046⟩,⟨(R u103 Z2821 103),Z6276,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z519 12),(R Z3994 u72 72),(R Z7524 u108 108),(R u12 Z519 12)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z4786 u72 72),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u45 Z2304 45),Z5530,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 (R u106 Z2975 106) 124),Z6616,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z907,(R Z4272 u96 96),(R Z7661 u24 24),Z907⟩,⟨(R Z1733 u42 42),(R Z4893 u72 72),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2520 113),(R Z5657 u96 96),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3209 u110 110),Z6843,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,Z7099,(R u65 Z64 65)⟩,⟨(R Z1118 u24 24),(R Z4469 u96 96),Z7835,(R Z1118 u24 24)⟩,⟨Z1936,Z5328,Z1936,Z1936⟩,⟨Z2743,Z5980,Z2743,Z2743⟩⟩,⟨⟨Z300,Z3800,(R Z7334 u24 24),Z300⟩,⟨Z1307,Z4607,Z1307,Z1307⟩,⟨(R Z2082 u72 72),(R Z5443 u96 96),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6400 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4026 u72 72),Z7544,(R u12 Z567 12)⟩,⟨(R u93 Z1490 93),(R Z4809 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z5558,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3018,Z6680,Z3018,Z3018⟩⟩,⟨⟨Z941,Z4322,(R (R Z7681 u24 24) u64 64),Z941⟩,⟨(R Z1786 u39 39),Z5210,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2552 113),Z5694,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3292,Z6869,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,Z7174,(R u1 Z102 1)⟩,⟨Z1144,Z4508,Z1144,Z1144⟩,⟨Z1969,Z5358,Z1969,Z1969⟩,⟨Z2770,Z6068,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z345 103),Z3845,(R Z7370 u108 108),(R u103 Z345 103)⟩,⟨(R Z1357 u92 92),Z4690,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5468,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z2878,(R Z6472 u24 24),Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4196,(R Z7563 u64 64),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z4832 u72 72),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R Z2456 u64 64),Z5596,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3044,Z6756,Z3044,Z3044⟩⟩,⟨⟨Z984,Z4356,(R Z7752 u108 108),Z984⟩,⟨Z1820,Z5234,Z1820,Z1820⟩,⟨(R u49 Z2589 49),(R Z5720 u96 96),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3331,(R Z6931 u64 64),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R Z7000 u64 64),(R u1 Z18 1)⟩,⟨Z1025,Z4415,Z7789,Z1025⟩,⟨Z1842,(R Z5262 u96 96),Z1842,Z1842⟩,⟨(R Z2653 u60 60),Z5781,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3722,Z7249,(R (R Z188 u72 72) u76 76)⟩,⟨Z1190,(R Z4539 u96 96),Z1190,Z1190⟩,⟨(R u103 Z2024 103),Z5388,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2792,Z6212,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R Z7502 u24 24),(R u65 Z452 65)⟩,⟨(R Z1409 u92 92),(R Z4768 u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2240 u108 108),Z5512,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2928 113),Z6572,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4239,(R (R Z7645 u24 24) u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u96 96),(R Z4859 u72 72),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 Z2508 113),Z5638,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3158,(R Z6819 u24 24),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3503,(R Z7067 u64 64),Z35⟩,⟨(R u93 Z1077 93),Z4447,(R Z7811 u64 64),(R u93 Z1077 93)⟩,⟨(R Z1869 u108 108),Z5302,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2694 49),Z5859,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z263,Z3763,Z7312,Z263⟩,⟨(R (R Z1251 u72 72) u96 96),Z4583,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2050,Z5427,Z2050,Z2050⟩,⟨Z2828,(R Z6292 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z550,(R Z4000 u72 72),Z7528,Z550⟩,⟨(R u29 Z1470 29),(R Z4790 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),(R Z5536 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2983 124),(R Z6632 u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z922,Z4294,(R Z7665 u24 24),Z922⟩,⟨(R Z1737 u42 42),Z5193,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2524 49),(R Z5662 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3234 u64 64),(R Z6849 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z7112 u24 24),(R u65 Z68 65)⟩,⟨Z1124,Z4475,Z7844,Z1124⟩,⟨Z1945,Z5340,Z1945,Z1945⟩,⟨Z2749,Z6000,Z2749,Z2749⟩⟩,⟨⟨Z314,Z3813,(R Z7338 u24 24),Z314⟩,⟨Z1317,Z4616,Z1317,Z1317⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5450,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6420,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4032 u72 72),(R Z7548 u108 108),(R u12 Z574 12)⟩,⟨(R u93 Z1497 93),(R Z4814 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z5576,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3029 124),(R Z6700 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z959,(R Z4328 u96 96),(R Z7734 u108 108),Z959⟩,⟨(R Z1791 u39 39),Z5216,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2556 113),Z5700,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u124 Z3301 124),(R Z6877 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,Z7183,(R u65 Z116 65)⟩,⟨Z1148,(R Z4514 u96 96),Z1148,Z1148⟩,⟨(R Z1975 u110 110),(R Z5363 u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2774,Z6084,Z2774,Z2774⟩⟩,⟨⟨Z357,Z3852,Z7375,Z357⟩,⟨(R u28 Z1363 28),Z4695,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨Z2198,Z5477,Z2198,Z2198⟩,⟨Z2882,(R Z6484 u24 24),Z2882,Z2882⟩⟩,⟨⟨(R Z746 u16 16),Z4202,(R Z7573 u24 24),(R Z746 u16 16)⟩,⟨(R u29 Z1554 29),(R Z4837 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5602 u96 96),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u124 Z3083 124),Z6766,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z989,Z4366,Z7761,Z989⟩,⟨Z1824,Z5238,Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z5738 u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3351,Z6950,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R Z7015 u64 64),(R u65 Z22 65)⟩,⟨Z1034,Z4422,(R Z7797 u108 108),Z1034⟩,⟨Z1848,(R Z5267 u96 96),Z1848,Z1848⟩,⟨(R u124 Z2662 124),Z5802,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3733,(R Z7265 u108 108),(R (R Z192 u72 72) u76 76)⟩,⟨Z1195,(R Z4547 u96 96),Z1195,Z1195⟩,⟨(R u103 Z2028 103),Z5408,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2805,Z6240,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z491 78),Z3886,(R Z7506 u24 24),(R u78 Z491 78)⟩,⟨(R u28 Z1414 28),(R Z4772 u72 72),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u12 Z2251 12),Z5519,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2942,Z6588,Z2942,Z2942⟩⟩,⟨⟨Z883,Z4250,(R Z7652 u24 24),Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4866 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z5643,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3181 u64 64),(R Z6823 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,Z7086,(R u1 Z40 1)⟩,⟨Z1091,Z4452,(R Z7820 u108 108),Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5314,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2714 113),Z5871,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3769,Z7316,(R Z272 u14 14)⟩,⟨(R u29 Z1255 29),Z4588,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2059 103),(R Z5432 u96 96),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2832 103),Z6364,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z556,(R (R Z4007 u72 72) u96 96),(R Z7532 u108 108),Z556⟩,⟨(R u29 Z1476 29),(R Z4798 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),(R Z5541 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z2987 124),(R Z6648 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z927,Z4307,(R (R Z7670 u24 24) u108 108),Z927⟩,⟨(R u106 Z1752 106),(R Z5197 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2528 49),Z5668,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3246,(R Z6856 u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R Z7136 u64 64),Z88⟩,⟨Z1133,Z4490,Z1133,Z1133⟩,⟨Z1950,Z5346,Z1950,Z1950⟩,⟨Z2753,Z6016,Z2753,Z2753⟩⟩,⟨⟨(R Z324 u39 39),Z3823,Z7354,(R Z324 u39 39)⟩,⟨Z1327,Z4674,Z1327,Z1327⟩,⟨(R u109 Z2128 109),(R Z5455 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2870,Z6436,Z2870,Z2870⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z4042 u72 72),Z7552,(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1502 29),(R Z4820 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z5582,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3033 124),(R Z6719 u24 24),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z968,Z4336,Z7742,Z968⟩,⟨Z1799,Z5222,Z1799,Z1799⟩,⟨Z2575,Z5707,Z2575,Z2575⟩,⟨Z3317,(R Z6889 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,Z7205,(R u65 Z126 65)⟩,⟨(R Z1170 u24 24),(R Z4518 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2007 103),(R Z5369 u96 96),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2778,(R Z6124 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R Z375 u16 16),Z3857,Z7390,(R Z375 u16 16)⟩,⟨Z1374,Z4706,Z1374,Z1374⟩,⟨Z2212,Z5495,Z2212,Z2212⟩,⟨Z2886,(R (R Z6492 u24 24) u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u80 Z756 80),(R Z4210 u96 96),(R Z7605 u108 108),(R u80 Z756 80)⟩,⟨(R u29 Z1564 29),(R Z4843 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2471 80),(R Z5607 u96 96),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z6772 u108 108),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u28 Z997 28),Z4374,(R Z7769 u108 108),(R u28 Z997 28)⟩,⟨Z1828,Z5245,Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R Z5743 u96 96),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3375,Z6955,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,(R Z6972 u24 24),(R u1 Z5 1)⟩,⟨Z1005,Z4386,(R Z7775 u64 64),Z1005⟩,⟨Z1833,Z5252,Z1833,Z1833⟩,⟨Z2626,(R Z5752 u96 96),Z2626,Z2626⟩⟩,⟨⟨Z141,Z3689,Z7210,Z141⟩,⟨Z1179,(R Z4531 u96 96),Z1179,Z1179⟩,⟨(R u103 Z2013 103),Z5377,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2783,(R Z6168 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z408 1),Z3874,Z7492,(R u1 Z408 1)⟩,⟨Z1401,Z4716,Z1401,Z1401⟩,⟨Z2233,Z5502,Z2233,Z2233⟩,⟨Z2891,(R Z6544 u108 108),Z2891,Z2891⟩⟩,⟨⟨(R Z776 u77 77),Z4218,(R Z7622 u64 64),(R Z776 u77 77)⟩,⟨(R u29 Z1569 29),(R (R Z4849 u72 72) u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2492 49),Z5615,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6801,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7030 u64 64),(R u65 Z27 65)⟩,⟨(R Z1041 u92 92),(R Z4428 u96 96),(R (R Z7802 u64 64) u108 108),(R Z1041 u92 92)⟩,⟨Z1857,Z5276,Z1857,Z1857⟩,⟨Z2670,Z5810,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z226 65),Z3741,Z7278,(R u65 Z226 65)⟩,⟨Z1200,Z4555,Z1200,Z1200⟩,⟨Z2043,Z5418,Z2043,Z2043⟩,⟨Z2818,Z6264,Z2818,Z2818⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z3991 u72 72),(R (R Z7511 u24 24) u64 64),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z4783 u72 72),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u45 Z2299 45),Z5526,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z2970 u42 42) u60 60),Z6605,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z901,Z4262,(R Z7658 u24 24),Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4889 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z5652,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3206,Z6840,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,Z7092,(R u1 Z45 1)⟩,⟨Z1114,Z4466,(R (R Z7831 u64 64) u108 108),Z1114⟩,⟨(R u109 Z1917 109),Z5322,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2737,Z5964,Z2737,Z2737⟩⟩,⟨⟨(R u78 Z291 78),Z3794,Z7324,(R u78 Z291 78)⟩,⟨(R u93 Z1293 93),Z4603,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2068,Z5439,Z2068,Z2068⟩,⟨Z2843,Z6388,Z2843,Z2843⟩⟩,⟨⟨(R Z561 u76 76),(R Z4015 u72 72),(R Z7539 u108 108),(R Z561 u76 76)⟩,⟨(R u93 Z1486 93),(R Z4803 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z5554,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2999,Z6668,Z2999,Z2999⟩⟩,⟨⟨Z933,Z4315,(R (R Z7677 u24 24) u64 64),Z933⟩,⟨(R u106 Z1758 106),Z5207,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2549 113),Z5676,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3261,(R Z6864 u108 108),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,Z7158,(R u1 Z99 1)⟩,⟨Z1140,Z4499,Z1140,Z1140⟩,⟨Z1962,(R Z5352 u96 96),Z1962,Z1962⟩,⟨Z2764,Z6048,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z342 103),Z3832,Z7362,(R u103 Z342 103)⟩,⟨(R Z1354 u92 92),Z4679,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z5463 u96 96),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z2875,(R Z6460 u24 24),Z2875,Z2875⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4048 u72 72),Z7559,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z4827 u72 72) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5589,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3041,(R Z6747 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z980,Z4352,(R Z7748 u108 108),Z980⟩,⟨Z1815,Z5229,Z1815,Z1815⟩,⟨(R u49 Z2586 49),(R Z5715 u96 96),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3326,Z6922,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R Z6979 u24 24),(R u1 Z12 1)⟩,⟨Z1019,Z4404,(R (R Z7781 u64 64) u108 108),Z1019⟩,⟨Z1837,Z5257,Z1837,Z1837⟩,⟨(R Z2650 u60 60),Z5775,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z164,Z3718,(R Z7229 u24 24),Z164⟩,⟨Z1183,(R Z4535 u96 96),Z1183,Z1183⟩,⟨(R u103 Z2020 103),Z5384,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2787,Z6200,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),Z3879,Z7496,(R u65 Z441 65)⟩,⟨Z1406,Z4730,Z1406,Z1406⟩,⟨(R Z2237 u108 108),Z5509,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u49 Z2908 49),Z6560,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4234,(R Z7631 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z4855 u72 72) u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z5621,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6811 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,Z7059,(R u65 Z31 65)⟩,⟨Z1065,Z4433,Z7806,Z1065⟩,⟨(R Z1866 u108 108),Z5284,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2674 124),Z5853,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z247,Z3760,(R Z7308 u24 24),Z247⟩,⟨Z1240,Z4574,Z1240,Z1240⟩,⟨Z2047,Z5422,Z2047,Z2047⟩,⟨Z2822,Z6284,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z522 12),(R Z3997 u72 72),Z7525,(R u12 Z522 12)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z4787 u72 72),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u45 Z2305 45),Z5531,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z2976 124),Z6620,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z908,Z4274,(R Z7662 u24 24),Z908⟩,⟨(R Z1734 u42 42),(R Z4899 u72 72),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2521 113),(R Z5658 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3211,Z6846,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,(R Z7106 u64 64),(R u65 Z65 65)⟩,⟨(R Z1119 u24 24),(R Z4470 u96 96),(R Z7836 u64 64),(R Z1119 u24 24)⟩,⟨Z1937,(R Z5329 u96 96),Z1937,Z1937⟩,⟨Z2744,(R Z5984 u24 24),Z2744,Z2744⟩⟩,⟨⟨Z302,Z3801,(R Z7335 u24 24),Z302⟩,⟨(R u28 Z1309 28),Z4608,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2083,Z5445,Z2083,Z2083⟩,⟨(R Z2863 u24 24),(R Z6404 u24 24),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4027 u72 72),(R Z7545 u64 64),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1492 93),(R Z4811 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z5572,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3023 u60 60),(R Z6688 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z953,(R Z4325 u96 96),(R (R Z7684 u24 24) u64 64),Z953⟩,⟨(R Z1787 u39 39),(R Z5211 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2553 113),Z5696,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u124 Z3295 124),(R Z6873 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,(R Z7176 u24 24),(R u1 Z103 1)⟩,⟨Z1145,Z4510,Z1145,Z1145⟩,⟨(R Z1971 u110 110),Z5359,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2771,Z6072,Z2771,Z2771⟩⟩,⟨⟨(R u103 Z346 103),Z3847,Z7371,(R u103 Z346 103)⟩,⟨Z1358,Z4691,Z1358,Z1358⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z5471,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z2879,(R Z6476 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4198,(R Z7568 u24 24),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1535 93),(R Z4833 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2457 u16 16),Z5597,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3051,(R Z6757 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z985,Z4362,(R (R Z7753 u64 64) u108 108),Z985⟩,⟨Z1821,Z5235,Z1821,Z1821⟩,⟨(R u49 Z2590 49),(R Z5721 u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3333,Z6946,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z7002 u108 108),(R u65 Z19 65)⟩,⟨Z1027,Z4416,(R Z7790 u64 64),Z1027⟩,⟨Z1844,(R Z5263 u96 96),Z1844,Z1844⟩,⟨(R Z2654 u60 60),Z5782,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3724,(R Z7250 u108 108),(R (R Z189 u72 72) u76 76)⟩,⟨Z1191,(R Z4540 u96 96),Z1191,Z1191⟩,⟨(R u103 Z2025 103),Z5389,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2794,Z6224,Z2794,Z2794⟩⟩,⟨⟨(R Z455 u77 77),Z3883,(R Z7503 u24 24),(R Z455 u77 77)⟩,⟨(R Z1410 u92 92),(R Z4769 u72 72),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2241,Z5515,Z2241,Z2241⟩,⟨(R u113 Z2933 113),(R Z6576 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4246,(R Z7646 u24 24),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4862 u72 72),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z5639,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3176,(R Z6820 u24 24),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z7082,(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),Z4449,(R Z7816 u64 64),(R u93 Z1082 93)⟩,⟨(R Z1870 u108 108),Z5305,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2705,Z5862,Z2705,Z2705⟩⟩,⟨⟨Z266,Z3764,(R Z7313 u108 108),Z266⟩,⟨(R (R Z1252 u72 72) u96 96),Z4584,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R Z2053 u39 39),Z5429,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2829 103),Z6352,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z551,(R Z4002 u72 72),Z7529,Z551⟩,⟨(R u29 Z1471 29),(R Z4793 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),(R Z5537 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 (R u106 Z2984 106) 124),(R Z6636 u108 108),(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨Z923,Z4296,(R (R Z7666 u24 24) u64 64),Z923⟩,⟨(R u106 Z1749 106),Z5194,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2525 49),Z5663,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3235 u64 64),Z6850,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z7114 u24 24),(R u65 Z69 65)⟩,⟨Z1125,Z4476,(R Z7848 u64 64),Z1125⟩,⟨Z1946,(R Z5341 u96 96),Z1946,Z1946⟩,⟨Z2750,(R Z6004 u108 108),Z2750,Z2750⟩⟩,⟨⟨Z317,Z3818,(R Z7339 u24 24),Z317⟩,⟨(R u28 Z1321 28),Z4618,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5452,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2867,(R Z6424 u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z4034 u72 72),(R Z7549 u108 108),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z4815 u72 72) u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2398 45),Z5577,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3030 124),Z6704,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z960,Z4329,Z7735,Z960⟩,⟨(R u103 Z1796 103),Z5218,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2557 113),Z5701,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u124 Z3302 124),(R Z6880 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R Z7187 u64 64),(R u65 Z117 65)⟩,⟨Z1164,(R Z4515 u96 96),Z1164,Z1164⟩,⟨(R Z1976 u110 110),(R Z5364 u96 96),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2775,Z6092,Z2775,Z2775⟩⟩,⟨⟨Z360,Z3853,(R Z7376 u64 64),Z360⟩,⟨(R u28 Z1368 28),Z4696,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2199,Z5479,Z2199,Z2199⟩,⟨Z2883,(R Z6485 u24 24),Z2883,Z2883⟩⟩,⟨⟨(R Z747 u16 16),Z4203,(R (R Z7577 u24 24) u64 64),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z4838 u72 72) u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5603 u96 96),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u124 Z3089 124),(R Z6767 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u28 Z991 28),Z4367,(R Z7762 u64 64),(R u28 Z991 28)⟩,⟨Z1825,Z5241,Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R Z5739 u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3357,(R Z6952 u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R Z7017 u108 108),(R u65 Z23 65)⟩,⟨(R Z1036 u92 92),Z4423,(R Z7798 u108 108),(R Z1036 u92 92)⟩,⟨Z1850,Z5268,Z1850,Z1850⟩,⟨(R u124 Z2663 124),Z5803,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3735,Z7266,(R (R Z193 u72 72) u76 76)⟩,⟨Z1196,(R Z4548 u96 96),Z1196,Z1196⟩,⟨(R u103 Z2029 103),Z5410,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2810 u39 39),Z6244,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z3982 u72 72),(R Z7507 u24 24),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u28 Z1415 28),(R (R Z4773 u72 72) u96 96),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u12 Z2260 12),Z5520,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2946,Z6592,Z2946,Z2946⟩⟩,⟨⟨Z894,Z4251,(R (R Z7653 u24 24) u108 108),Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4870 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z5645,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3182 u64 64),(R Z6824 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,Z7087,(R u1 Z41 1)⟩,⟨Z1095,Z4455,(R (R Z7822 u64 64) u108 108),Z1095⟩,⟨(R u109 Z1905 109),Z5315,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z5914,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3771,Z7317,(R u78 Z281 78)⟩,⟨(R u93 Z1281 93),Z4597,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2061 103),Z5433,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2833 103),Z6368,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z557,(R (R Z4008 u72 72) u96 96),Z7533,Z557⟩,⟨(R u29 Z1477 29),(R Z4799 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z5542,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R u106 Z2988 106) 124),(R (R Z6652 u64 64) u108 108),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z929,Z4308,(R (R Z7671 u24 24) u108 108),Z929⟩,⟨(R u106 Z1753 106),Z5198,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2529 49),Z5670,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3255,Z6857,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,Z7137,(R u1 Z89 1)⟩,⟨Z1134,Z4494,Z1134,Z1134⟩,⟨Z1951,Z5347,Z1951,Z1951⟩,⟨Z2754,Z6020,Z2754,Z2754⟩⟩,⟨⟨(R Z325 u39 39),Z3826,(R Z7355 u108 108),(R Z325 u39 39)⟩,⟨Z1341,Z4675,Z1341,Z1341⟩,⟨(R u106 Z2170 106),(R Z5458 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2871,Z6440,Z2871,Z2871⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z4043 u72 72),Z7553,(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1504 29),(R Z4822 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5583,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 Z3034 124),(R Z6724 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z969,Z4346,Z7743,Z969⟩,⟨Z1800,Z5223,Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R Z5708 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3318,Z6903,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,Z7206,(R u65 Z127 65)⟩,⟨(R Z1172 u24 24),(R Z4519 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2008 103),(R Z5371 u96 96),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2779,Z6136,Z2779,Z2779⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3861,(R Z7391 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨Z1375,Z4707,Z1375,Z1375⟩,⟨Z2229,Z5497,Z2229,Z2229⟩,⟨Z2887,Z6536,Z2887,Z2887⟩⟩,⟨⟨(R u80 Z757 80),(R Z4211 u96 96),Z7606,(R u80 Z757 80)⟩,⟨(R u29 Z1565 29),(R Z4844 u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2481 80),Z5608,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6774,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u28 Z998 28),Z4375,Z7770,(R u28 Z998 28)⟩,⟨Z1829,Z5246,Z1829,Z1829⟩,⟨(R u113 Z2614 113),(R Z5745 u96 96),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3380,Z6956,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3393,(R Z6974 u24 24),(R u1 Z7 1)⟩,⟨(R u28 Z1009 28),Z4387,(R Z7776 u108 108),(R u28 Z1009 28)⟩,⟨Z1834,Z5253,Z1834,Z1834⟩,⟨Z2628,Z5755,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z152 12),Z3690,Z7211,(R u12 Z152 12)⟩,⟨Z1180,(R Z4532 u96 96),Z1180,Z1180⟩,⟨(R u103 Z2015 103),Z5378,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2784,Z6172,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z420 1),Z3875,Z7493,(R u1 Z420 1)⟩,⟨Z1402,Z4718,Z1402,Z1402⟩,⟨Z2234,Z5504,Z2234,Z2234⟩,⟨Z2892,Z6548,Z2892,Z2892⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4219,Z7625,(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1590 93),(R (R Z4850 u72 72) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z5616,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6805 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,Z7039,(R u65 Z28 65)⟩,⟨Z1042,Z4429,Z7803,Z1042⟩,⟨Z1860,Z5279,Z1860,Z1860⟩,⟨(R u124 Z2671 124),Z5812,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R Z7282 u64 64),(R u65 Z232 65)⟩,⟨Z1228,Z4556,Z1228,Z1228⟩,⟨Z2044,Z5419,Z2044,Z2044⟩,⟨(R u103 Z2819 103),(R Z6268 u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z512,(R Z3992 u72 72),Z7522,Z512⟩,⟨(R u28 Z1424 28),(R Z4784 u72 72),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u45 Z2301 45),Z5527,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z2972 u42 42) u60 60),Z6608,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z905,Z4266,(R (R Z7659 u24 24) u64 64),Z905⟩,⟨Z1712,(R Z4890 u72 72),Z1712,Z1712⟩,⟨(R u113 Z2518 113),(R Z5653 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3207 u110 110),(R Z6841 u108 108),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,Z7093,(R u65 Z62 65)⟩,⟨(R Z1116 u24 24),Z4467,Z7833,(R Z1116 u24 24)⟩,⟨Z1924,Z5325,Z1924,Z1924⟩,⟨Z2738,Z5968,Z2738,Z2738⟩⟩,⟨⟨(R u78 Z293 78),Z3795,(R Z7331 u64 64),(R u78 Z293 78)⟩,⟨(R u93 Z1299 93),Z4604,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2070,Z5441,Z2070,Z2070⟩,⟨Z2846,Z6392,Z2846,Z2846⟩⟩,⟨⟨(R Z562 u76 76),(R Z4016 u72 72),Z7540,(R Z562 u76 76)⟩,⟨(R u93 Z1488 93),(R Z4807 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),Z5555,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3011,(R Z6672 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z934,Z4316,(R Z7678 u24 24),Z934⟩,⟨Z1761,Z5208,Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z5678,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3263,(R Z6867 u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,Z7165,(R u1 Z100 1)⟩,⟨Z1142,Z4506,Z1142,Z1142⟩,⟨Z1963,Z5353,Z1963,Z1963⟩,⟨Z2768,(R Z6056 u24 24),Z2768,Z2768⟩⟩,⟨⟨Z343,Z3842,(R Z7363 u108 108),Z343⟩,⟨(R Z1355 u92 92),Z4686,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5464,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z2876,(R Z6464 u24 24),Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4190,(R Z7560 u64 64),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z4828 u72 72),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2424 109),Z5593,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3042,Z6748,Z3042,Z3042⟩⟩,⟨⟨Z981,Z4354,(R Z7749 u108 108),Z981⟩,⟨Z1818,Z5231,Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R Z5716 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3327,Z6924,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3430,(R (R Z6981 u24 24) u64 64),(R u1 Z14 1)⟩,⟨Z1021,Z4407,Z7783,Z1021⟩,⟨Z1838,(R Z5258 u96 96),Z1838,Z1838⟩,⟨Z2651,Z5777,Z2651,Z2651⟩⟩,⟨⟨Z177,Z3719,(R (R Z7231 u24 24) u108 108),Z177⟩,⟨Z1184,(R Z4536 u96 96),Z1184,Z1184⟩,⟨(R u103 Z2021 103),Z5385,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2789,Z6204,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z446 65),Z3880,Z7498,(R u65 Z446 65)⟩,⟨(R Z1407 u92 92),Z4731,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2238 u108 108),(R Z5510 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2921 113),Z6564,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4236,(R Z7643 u24 24),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z4857 u72 72) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z5623,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6813,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z7060,(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z4435,(R Z7807 u64 64),(R u93 Z1070 93)⟩,⟨Z1867,Z5299,Z1867,Z1867⟩,⟨Z2677,Z5856,Z2677,Z2677⟩⟩,⟨⟨Z259,Z3761,Z7310,Z259⟩,⟨(R (R Z1248 u72 72) u96 96),Z4575,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2048,Z5425,Z2048,Z2048⟩,⟨(R u103 Z2823 103),Z6288,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z531,(R Z3998 u72 72),Z7526,Z531⟩,⟨(R u29 Z1468 29),(R (R Z4788 u72 72) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),(R Z5532 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u106 Z2978 106),Z6624,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z920,Z4278,(R Z7663 u24 24),Z920⟩,⟨Z1735,(R Z4900 u72 72),Z1735,Z1735⟩,⟨Z2522,(R Z5659 u96 96),Z2522,Z2522⟩,⟨(R Z3232 u64 64),(R Z6847 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R Z7110 u24 24),(R u65 Z66 65)⟩,⟨(R Z1121 u24 24),(R Z4471 u96 96),(R Z7839 u64 64),(R Z1121 u24 24)⟩,⟨Z1940,Z5334,Z1940,Z1940⟩,⟨Z2747,Z5992,Z2747,Z2747⟩⟩,⟨⟨Z306,Z3810,(R (R Z7336 u24 24) u108 108),Z306⟩,⟨(R u28 Z1311 28),Z4614,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u45 Z2095 45),Z5448,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6412,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4030 u72 72),(R Z7546 u108 108),(R u12 Z569 12)⟩,⟨(R u93 Z1493 93),(R Z4812 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z5573,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3026 124),Z6692,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z954,(R Z4326 u96 96),(R (R Z7686 u24 24) u64 64),Z954⟩,⟨(R Z1788 u39 39),Z5212,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2554 113),Z5697,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u124 Z3296 124),Z6875,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,Z7180,(R u1 Z104 1)⟩,⟨Z1146,Z4511,Z1146,Z1146⟩,⟨(R Z1972 u110 110),Z5361,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2772,(R Z6076 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R Z347 u72 72),Z3848,Z7372,(R Z347 u72 72)⟩,⟨(R Z1359 u92 92),Z4692,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2189,Z5472,Z2189,Z2189⟩,⟨Z2880,(R Z6477 u24 24),Z2880,Z2880⟩⟩,⟨⟨Z724,Z4199,(R Z7570 u24 24),Z724⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z4834 u72 72),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5598 u96 96),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u124 Z3079 124),Z6759,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z986,Z4363,Z7756,Z986⟩,⟨Z1822,(R Z5236 u96 96),Z1822,Z1822⟩,⟨(R u49 Z2591 49),(R Z5723 u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3335,(R Z6947 u24 24),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R Z7009 u108 108),(R u65 Z20 65)⟩,⟨Z1028,Z4418,(R Z7793 u64 64),Z1028⟩,⟨Z1845,(R Z5264 u96 96),Z1845,Z1845⟩,⟨(R u124 Z2659 124),Z5784,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z190 u72 72),Z3726,(R Z7256 u64 64),(R Z190 u72 72)⟩,⟨Z1192,(R Z4545 u96 96),Z1192,Z1192⟩,⟨(R u103 Z2026 103),Z5406,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2796,Z6228,Z2796,Z2796⟩⟩,⟨⟨Z459,Z3884,(R Z7504 u24 24),Z459⟩,⟨(R Z1411 u92 92),(R Z4770 u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2247,Z5516,Z2247,Z2247⟩,⟨(R u113 Z2934 113),Z6580,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4247,(R Z7647 u24 24),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4863 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z5641,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3179 u64 64),(R Z6821 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R Z7083 u24 24),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),Z4450,(R Z7818 u108 108),(R u93 Z1083 93)⟩,⟨Z1871,Z5308,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z5864,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3765,Z7314,(R Z269 u14 14)⟩,⟨(R (R Z1253 u72 72) u96 96),Z4586,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u103 Z2057 103),Z5430,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2830 103),(R Z6353 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z554,(R Z4003 u72 72),(R Z7530 u64 64),Z554⟩,⟨(R u29 Z1474 29),(R Z4795 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R Z5538 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2985 124),(R Z6640 u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z924,Z4298,(R (R Z7667 u24 24) u108 108),Z924⟩,⟨Z1750,Z5195,Z1750,Z1750⟩,⟨(R u49 Z2526 49),Z5666,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3242,Z6851,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R (R Z7117 u24 24) u64 64),(R u65 Z70 65)⟩,⟨Z1127,Z4478,Z1127,Z1127⟩,⟨Z1947,Z5342,Z1947,Z1947⟩,⟨Z2751,Z6008,Z2751,Z2751⟩⟩,⟨⟨(R Z322 u39 39),Z3820,(R Z7341 u24 24),(R Z322 u39 39)⟩,⟨(R u28 Z1322 28),Z4619,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2121 109),Z5453,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,Z6428,Z2868,Z2868⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z4035 u72 72),(R Z7550 u108 108),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1500,(R Z4816 u72 72),Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z5579,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3031 124),(R Z6708 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z962,Z4332,(R Z7740 u64 64),Z962⟩,⟨(R u103 Z1797 103),Z5220,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2558 113),Z5703,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u124 Z3307 124),(R Z6882 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,Z7202,(R u65 Z118 65)⟩,⟨Z1167,(R Z4516 u96 96),Z1167,Z1167⟩,⟨(R u103 Z2004 103),(R Z5367 u96 96),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2776,(R Z6100 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z366,Z3854,(R (R Z7382 u64 64) u108 108),Z366⟩,⟨(R u28 Z1369 28),Z4702,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2209,Z5480,Z2209,Z2209⟩,⟨Z2884,(R Z6488 u24 24),Z2884,Z2884⟩⟩,⟨⟨(R Z748 u16 16),Z4206,(R Z7596 u64 64),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),(R Z4839 u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2469,(R Z5604 u96 96),Z2469,Z2469⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6770,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z992,Z4368,(R Z7765 u64 64),Z992⟩,⟨Z1826,Z5242,Z1826,Z1826⟩,⟨(R u113 Z2605 113),(R Z5741 u96 96),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3359,Z6953,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R (R Z7021 u64 64) u108 108),(R u65 Z24 65)⟩,⟨(R Z1037 u92 92),(R Z4425 u96 96),(R Z7799 u108 108),(R Z1037 u92 92)⟩,⟨Z1851,Z5271,Z1851,Z1851⟩,⟨(R u124 Z2665 124),Z5805,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z194,Z3737,Z7267,Z194⟩,⟨Z1197,(R Z4550 u96 96),Z1197,Z1197⟩,⟨Z2030,Z5411,Z2030,Z2030⟩,⟨(R Z2813 u39 39),(R Z6248 u24 24),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u106 Z495 106),(R Z3983 u72 72),(R Z7508 u24 24),(R u106 Z495 106)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z4774 u72 72),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z5521 u96 96),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z2953,Z6596,Z2953,Z2953⟩⟩,⟨⟨Z895,Z4252,(R Z7654 u24 24),Z895⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4872 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z5646,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3183,(R Z6826 u24 24),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R Z7088 u108 108),(R u1 Z42 1)⟩,⟨Z1101,Z4462,(R Z7825 u108 108),Z1101⟩,⟨(R u109 Z1906 109),(R Z5316 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),(R Z5926 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3773,Z7318,(R u78 Z282 78)⟩,⟨(R u93 Z1286 93),Z4598,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2062 103),Z5434,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2835,Z6372,Z2835,Z2835⟩⟩,⟨⟨Z558,(R Z4011 u72 72),Z7534,Z558⟩,⟨(R u29 Z1483 29),(R Z4800 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z5545,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u106 Z2989 106),Z6656,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z930,Z4310,(R (R (R Z7672 u24 24) u64 64) u108 108),Z930⟩,⟨Z1754,Z5199,Z1754,Z1754⟩,⟨(R u49 Z2530 49),Z5671,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3258,Z6858,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R Z7145 u108 108),(R u1 Z90 1)⟩,⟨Z1135,Z4495,Z1135,Z1135⟩,⟨Z1953,Z5348,Z1953,Z1953⟩,⟨Z2757,Z6024,Z2757,Z2757⟩⟩,⟨⟨(R Z326 u39 39),Z3827,Z7356,(R Z326 u39 39)⟩,⟨Z1343,Z4676,Z1343,Z1343⟩,⟨(R u106 Z2171 106),(R Z5459 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2872,Z6444,Z2872,Z2872⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4044 u72 72),Z7555,(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1505 29),(R Z4824 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z5586,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3035 124),(R Z6730 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z970,Z4347,Z7745,Z970⟩,⟨(R u103 Z1808 103),(R Z5224 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2577 49),(R Z5711 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3319,Z6909,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,Z7207,(R u65 Z128 65)⟩,⟨(R Z1173 u24 24),(R Z4520 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2009 103),(R Z5372 u96 96),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2780,Z6140,Z2780,Z2780⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3866,(R Z7394 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨Z1376,Z4708,Z1376,Z1376⟩,⟨Z2230,Z5498,Z2230,Z2230⟩,⟨Z2888,Z6540,Z2888,Z2888⟩⟩,⟨⟨(R u80 Z758 80),(R Z4212 u96 96),(R Z7611 u64 64),(R u80 Z758 80)⟩,⟨(R u29 Z1566 29),(R Z4845 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2482 u108 108) u110 110),Z5611,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6778 u64 64),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z999,(R Z4378 u96 96),Z7771,Z999⟩,⟨Z1830,(R Z5247 u96 96),Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R Z5746 u96 96),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3382,Z6957,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3395,(R (R Z6975 u24 24) u108 108),(R u1 Z8 1)⟩,⟨Z1016,Z4399,(R Z7777 u108 108),Z1016⟩,⟨Z1835,Z5254,Z1835,Z1835⟩,⟨Z2647,Z5757,Z2647,Z2647⟩⟩,⟨⟨(R u12 Z158 12),Z3691,(R Z7214 u64 64),(R u12 Z158 12)⟩,⟨Z1181,(R Z4533 u96 96),Z1181,Z1181⟩,⟨(R u103 Z2016 103),Z5380,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2785,Z6180,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R Z7494 u108 108),(R u65 Z434 65)⟩,⟨Z1403,Z4719,Z1403,Z1403⟩,⟨Z2235,Z5505,Z2235,Z2235⟩,⟨(R u49 Z2895 49),Z6552,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z4230,(R Z7626 u64 64),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1591 93),(R (R Z4853 u72 72) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),Z5619,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6806 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,Z7054,(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),Z4430,Z7804,(R u29 Z1044 29)⟩,⟨Z1863,Z5281,Z1863,Z1863⟩,⟨(R u124 Z2672 124),Z5813,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z7285,(R u65 Z233 65)⟩,⟨Z1231,Z4567,Z1231,Z1231⟩,⟨Z2045,(R Z5420 u96 96),Z2045,Z2045⟩,⟨Z2820,Z6272,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z518 12),(R Z3993 u72 72),Z7523,(R u12 Z518 12)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z4785 u72 72),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 Z2303 45),Z5528,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2973 124),Z6612,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z906,(R Z4270 u96 96),(R (R Z7660 u24 24) u108 108),Z906⟩,⟨Z1724,(R Z4892 u72 72),Z1724,Z1724⟩,⟨(R u113 Z2519 113),(R Z5654 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3208 u110 110),Z6842,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R Z7094 u64 64),(R u65 Z63 65)⟩,⟨(R Z1117 u24 24),Z4468,Z7834,(R Z1117 u24 24)⟩,⟨Z1927,Z5326,Z1927,Z1927⟩,⟨Z2742,Z5976,Z2742,Z2742⟩⟩,⟨⟨(R Z296 u72 72),Z3799,(R Z7333 u24 24),(R Z296 u72 72)⟩,⟨Z1304,Z4606,Z1304,Z1304⟩,⟨Z2073,Z5442,Z2073,Z2073⟩,⟨Z2852,Z6396,Z2852,Z2852⟩⟩,⟨⟨(R Z563 u76 76),(R Z4025 u72 72),Z7543,(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),(R Z4808 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,Z5557,Z2382,Z2382⟩,⟨Z3016,Z6676,Z3016,Z3016⟩⟩,⟨⟨Z936,Z4319,(R Z7680 u24 24),Z936⟩,⟨Z1765,Z5209,Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z5679,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u124 Z3291 124),(R (R Z6868 u64 64) u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R Z7166 u64 64),(R u1 Z101 1)⟩,⟨Z1143,Z4507,Z1143,Z1143⟩,⟨Z1966,Z5354,Z1966,Z1966⟩,⟨Z2769,Z6064,Z2769,Z2769⟩⟩,⟨⟨(R u103 Z344 103),Z3843,(R Z7369 u64 64),(R u103 Z344 103)⟩,⟨(R Z1356 u92 92),Z4687,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5467,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z2877,(R (R Z6468 u24 24) u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4194,Z7562,(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1533 93),(R Z4829 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z5594,Z2435,Z2435⟩,⟨Z3043,(R Z6752 u24 24),Z3043,Z3043⟩⟩,⟨⟨Z983,Z4355,(R Z7751 u108 108),Z983⟩,⟨Z1819,Z5233,Z1819,Z1819⟩,⟨(R u49 Z2588 49),(R Z5719 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3328,Z6926,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3432,(R Z6994 u108 108),(R u1 Z16 1)⟩,⟨Z1022,Z4414,(R Z7786 u64 64),Z1022⟩,⟨Z1840,(R Z5259 u96 96),Z1840,Z1840⟩,⟨(R Z2652 u60 60),Z5778,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z183,Z3721,(R (R Z7237 u24 24) u64 64),Z183⟩,⟨Z1187,(R Z4538 u96 96),Z1187,Z1187⟩,⟨(R u103 Z2022 103),Z5386,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2791,(R Z6208 u108 108),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R Z7500 u64 64),(R u65 Z447 65)⟩,⟨(R Z1408 u92 92),Z4732,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2239 u108 108),Z5511,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2927 113),(R Z6568 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4238,(R Z7644 u24 24),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1595 93),(R (R Z4858 u72 72) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z5624,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6817 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R Z7061 u108 108),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z4446,Z7810,(R u93 Z1076 93)⟩,⟨(R Z1868 u108 108),Z5301,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),Z5858,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z260,Z3762,Z7311,Z260⟩,⟨(R Z1250 u72 72),Z4576,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2049,Z5426,Z2049,Z2049⟩,⟨(R u103 Z2827 103),(R Z6289 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z538,(R Z3999 u72 72),Z7527,Z538⟩,⟨(R u29 Z1469 29),(R Z4789 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2310 45),(R Z5533 u96 96),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u106 Z2982 106),(R Z6628 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z921,Z4290,(R Z7664 u24 24),Z921⟩,⟨(R Z1736 u42 42),(R Z4903 u72 72),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2523 49),(R Z5661 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3233 u64 64),Z6848,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R (R Z7111 u24 24) u108 108),(R u65 Z67 65)⟩,⟨Z1122,(R Z4472 u96 96),(R Z7841 u64 64),Z1122⟩,⟨Z1943,Z5335,Z1943,Z1943⟩,⟨Z2748,Z5996,Z2748,Z2748⟩⟩,⟨⟨Z308,Z3811,(R Z7337 u24 24),Z308⟩,⟨Z1316,Z4615,Z1316,Z1316⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5449,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6416,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z4031 u72 72),(R Z7547 u108 108),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1495 93),(R Z4813 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z5575,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3028 124),Z6696,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z958,(R Z4327 u96 96),Z7733,Z958⟩,⟨Z1789,Z5213,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z5698,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3298,Z6876,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R Z7181 u108 108),(R u65 Z115 65)⟩,⟨Z1147,Z4512,Z1147,Z1147⟩,⟨(R Z1974 u110 110),Z5362,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2773,Z6080,Z2773,Z2773⟩⟩,⟨⟨Z354,Z3850,Z7374,Z354⟩,⟨Z1360,Z4694,Z1360,Z1360⟩,⟨Z2197,Z5475,Z2197,Z2197⟩,⟨Z2881,(R Z6480 u24 24),Z2881,Z2881⟩⟩,⟨⟨(R Z745 u16 16),Z4200,(R Z7572 u24 24),(R Z745 u16 16)⟩,⟨Z1553,(R Z4836 u72 72),Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5599 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u124 Z3080 124),(R Z6763 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z988,Z4364,(R Z7758 u64 64),Z988⟩,⟨Z1823,Z5237,Z1823,Z1823⟩,⟨(R u113 Z2602 113),(R Z5724 u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3339,Z6949,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,Z7011,(R u65 Z21 65)⟩,⟨Z1031,Z4420,(R Z7795 u64 64),Z1031⟩,⟨Z1847,(R Z5266 u96 96),Z1847,Z1847⟩,⟨Z2660,Z5788,Z2660,Z2660⟩⟩,⟨⟨(R Z191 u76 76),Z3729,(R Z7258 u108 108),(R Z191 u76 76)⟩,⟨Z1193,(R Z4546 u96 96),Z1193,Z1193⟩,⟨(R u103 Z2027 103),Z5407,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2802,(R Z6232 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z3885,(R (R Z7505 u24 24) u108 108),(R (R Z484 u14 14) u42 42)⟩,⟨Z1412,(R Z4771 u72 72),Z1412,Z1412⟩,⟨(R u12 Z2249 12),Z5517,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2939 113),Z6584,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4248,(R (R Z7651 u24 24) u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4864 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z5642,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3180 u64 64),(R (R Z6822 u24 24) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,Z7085,(R u1 Z39 1)⟩,⟨(R u93 Z1088 93),Z4451,(R Z7819 u108 108),(R u93 Z1088 93)⟩,⟨(R u45 Z1879 45),Z5309,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2713 113),Z5868,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z270,Z3767,Z7315,Z270⟩,⟨Z1254,Z4587,Z1254,Z1254⟩,⟨(R u103 Z2058 103),Z5431,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2831,(R Z6356 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z555,(R (R Z4006 u72 72) u96 96),Z7531,Z555⟩,⟨(R u29 Z1475 29),(R Z4797 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),(R Z5540 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u106 Z2986 106) 124),(R Z6644 u108 108),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z926,Z4306,(R (R Z7668 u24 24) u108 108),Z926⟩,⟨Z1751,Z5196,Z1751,Z1751⟩,⟨(R u49 Z2527 49),Z5667,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3243,(R Z6855 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,Z7129,(R u65 Z71 65)⟩,⟨Z1128,Z4479,Z1128,Z1128⟩,⟨Z1948,Z5343,Z1948,Z1948⟩,⟨Z2752,Z6012,Z2752,Z2752⟩⟩,⟨⟨(R Z323 u39 39),Z3821,(R (R Z7342 u24 24) u64 64),(R Z323 u39 39)⟩,⟨(R u28 Z1323 28),Z4620,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2122 109),(R Z5454 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,Z6432,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z580 12),(R Z4036 u72 72),(R (R Z7551 u64 64) u108 108),(R u12 Z580 12)⟩,⟨(R u29 Z1501 29),(R Z4817 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5580,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u124 Z3032 124),(R Z6712 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z967,Z4334,(R Z7741 u108 108),Z967⟩,⟨(R u103 Z1798 103),Z5221,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2574,Z5704,Z2574,Z2574⟩,⟨(R Z3314 u96 96),Z6887,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R Z7203 u24 24),(R u65 Z125 65)⟩,⟨(R Z1169 u24 24),(R Z4517 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2006 103),(R Z5368 u96 96),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2777,Z6116,Z2777,Z2777⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3855,(R Z7387 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R u28 Z1370 28),Z4704,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2211,Z5494,Z2211,Z2211⟩,⟨Z2885,(R (R Z6489 u24 24) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u80 Z755 80),(R Z4209 u96 96),(R Z7604 u64 64),(R u80 Z755 80)⟩,⟨(R u29 Z1557 29),(R Z4840 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2470 80),(R Z5606 u96 96),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6771,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z993,Z4370,(R Z7767 u64 64),Z993⟩,⟨Z1827,Z5243,Z1827,Z1827⟩,⟨(R u113 Z2612 113),(R Z5742 u96 96),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3373,Z6954,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7022,(R u65 Z25 65)⟩,⟨(R Z1039 u92 92),(R Z4426 u96 96),(R Z7800 u108 108),(R Z1039 u92 92)⟩,⟨Z1854,Z5273,Z1854,Z1854⟩,⟨(R u124 Z2668 124),Z5806,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3738,(R Z7271 u64 64),(R u1 Z195 1)⟩,⟨Z1198,(R Z4551 u96 96),Z1198,Z1198⟩,⟨Z2041,Z5413,Z2041,Z2041⟩,⟨(R u103 Z2816 103),Z6256,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u78 Z502 78),(R Z3986 u72 72),(R Z7509 u24 24),(R u78 Z502 78)⟩,⟨(R u28 Z1418 28),(R Z4778 u72 72),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 Z2297 45),Z5522,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2964,(R Z6600 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z896,Z4254,(R Z7655 u24 24),Z896⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4874 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z5648,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3195,(R (R Z6828 u24 24) u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,Z7089,(R u1 Z43 1)⟩,⟨Z1102,Z4463,(R (R Z7826 u64 64) u108 108),Z1102⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5317,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2731,Z5956,Z2731,Z2731⟩⟩,⟨⟨Z283,Z3774,(R Z7319 u64 64),Z283⟩,⟨(R u93 Z1287 93),Z4599,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2064 103),Z5437,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2840,(R Z6376 u108 108),Z2840,Z2840⟩⟩,⟨⟨(R Z559 u76 76),(R Z4012 u72 72),Z7536,(R Z559 u76 76)⟩,⟨(R u93 Z1484 93),(R Z4801 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5549,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u106 Z2991 106),Z6660,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z931,Z4312,(R Z7673 u24 24),Z931⟩,⟨(R u106 Z1755 106),Z5204,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2531 49),Z5674,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3259,(R Z6862 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7147,(R u1 Z91 1)⟩,⟨Z1137,Z4496,Z1137,Z1137⟩,⟨Z1956,Z5350,Z1956,Z1956⟩,⟨Z2762,(R Z6028 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z340,Z3829,Z7357,Z340⟩,⟨Z1350,Z4677,Z1350,Z1350⟩,⟨(R u106 Z2172 106),(R Z5460 u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2873,(R Z6448 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4046 u72 72),(R Z7556 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R Z4825 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),(R Z5587 u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3037,(R Z6736 u24 24),Z3037,Z3037⟩⟩,⟨⟨Z971,Z4348,Z7746,Z971⟩,⟨(R u103 Z1809 103),Z5225,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),(R Z5712 u96 96),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3320,Z6918,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,(R Z7208 u108 108),(R u65 Z129 65)⟩,⟨Z1175,(R Z4529 u96 96),Z1175,Z1175⟩,⟨(R u103 Z2010 103),Z5373,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2781,(R Z6144 u108 108),Z2781,Z2781⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3868,(R Z7489 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1380,Z4714,Z1380,Z1380⟩,⟨Z2231,Z5499,Z2231,Z2231⟩,⟨Z2889,(R Z6541 u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u80 Z759 80),Z4215,(R (R Z7617 u64 64) u108 108),(R u80 Z759 80)⟩,⟨(R u29 Z1567 29),(R Z4847 u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z5612,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6794 u24 24),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4379 u96 96),Z7772,(R u28 Z1003 28)⟩,⟨Z1831,Z5248,Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R Z5748 u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3384,(R Z6958 u64 64),Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41215 ok41215)
