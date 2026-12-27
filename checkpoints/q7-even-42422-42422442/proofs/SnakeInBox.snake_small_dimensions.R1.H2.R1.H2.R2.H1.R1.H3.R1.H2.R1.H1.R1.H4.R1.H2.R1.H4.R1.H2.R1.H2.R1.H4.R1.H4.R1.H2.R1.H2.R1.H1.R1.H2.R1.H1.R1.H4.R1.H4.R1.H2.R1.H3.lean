import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s33267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 9002758795676143108132) (lf 57349)) (node (lf 1288047087694594062) (lf 9297969744653746339864) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 119311039013063) (lf 140754333827084) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781959) (lf 9003074032256896827400) (lf 16577781959) (lf 16577781959))) (node (node (lf 1122313) (lf 89620667007004) (lf 8781695105466144456742) (lf 1122313)) (node (lf 59926403915789) (lf 7896125283639350624284) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 936838892849070116) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041812513980596) (lf 1071934784021987342) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422740499) (lf 109955995164716) (lf 1153051260133146692) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 1008905279020367912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729161) (lf 1130531064315183192) (lf 729161) (lf 729161)) (node (lf 3482023) (lf 7969732111551181389844) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 1008918477656555596) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 8265042163909842763828) (lf 12819292319) (lf 12819292319)) (node (lf 141302345441489) (lf 828737101985218568) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424567) (lf 1062940778772611104) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3391869) (lf 7674737337554715590692) (lf 1335435)) (node (lf 10625756950164884652056) (lf 711654505984540700) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7969930299079227113608) (lf 828743699054944276) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788191944845590604) (lf 1044912086343483404) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 900803497552822404) (lf 963877533110681628) (lf 8560181064089500958776) (lf 900803497552822404)) (node (lf 12148170899) (lf 819741997224263710) (lf 12148170899) (lf 12148170899)) (node (lf 7852466245) (lf 1130537658029604902) (lf 7852466245) (lf 7852466245)) (node (lf 135805928259766) (lf 7305658328797149446158) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 83417800140907063963435012) (lf 109964249595950) (lf 9003074066341757288518) (lf 83417800140907063963435012)) (node (lf 466997) (lf 112155286683692) (lf 466997) (lf 466997)) (node (lf 761931) (lf 140754334613612) (lf 761931) (lf 761931)) (node (lf 3162391) (lf 9076734914359372414996) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233353) (lf 702645107438092312) (lf 48930482233353) (lf 48930482233353)) (node (lf 1613893) (lf 7896125307828606435400) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 8781388844198808289288) (lf 1925351) (lf 1925351)) (node (lf 3227973) (lf 936856480001851424) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 702645109250031640) (lf 8707836070477622345764) (lf 9463472261)) (node (lf 125356406513826) (lf 1008892084880736284) (lf 125356406513826) (lf 125356406513826)) (node (lf 59928551661581) (lf 1130531059885998102) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248936169) (lf 7231952416195958210572) (lf 17248936169) (lf 17248936169))) (node (node (lf 9887797121270128132100) (lf 900827138461597726) (lf 9076770962947600744504) (lf 9887797121270128132100)) (node (lf 134702322573461) (lf 7379517371482252951582) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 1130512371275055172) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862694456) (lf 8707800029585975410702) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 17044108140551) (lf 963877534721294388) (lf 9076861048134287851600) (lf 17044108140551)) (node (lf 417835) (lf 1135017065582231596) (lf 417835) (lf 417835)) (node (lf 794717) (lf 1152998479547695112) (lf 794717) (lf 794717)) (node (lf 3490079) (lf 6789140491931134230550) (lf 3490079) (lf 3490079))) (node (node (lf 972861642219094152) (lf 7526983234382605828120) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 127007083520135) (lf 1130493675550572552) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693605) (lf 8707691939896383438856) (lf 7315693605) (lf 7315693605)) (node (lf 3244369) (lf 1044949469739221024) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1543626759) (lf 918817891968114712) (lf 8560118003799113007142) (lf 1543626759)) (node (lf 22542605918217) (lf 1134992876326207516) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 138004279394336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 8781623033578455236620) (lf 1990771) (lf 1990771))) (node (node (lf 10671480967) (lf 100066497314856) (lf 1153030369411907652) (lf 10671480967)) (node (lf 31339772698647) (lf 98959536521256) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 1130522267014070342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513899808129212) (lf 7969669061156398088212) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782161559) (lf 1135007172595253302) (lf 8781713156148537688168) (lf 118209782161559)) (node (lf 9224227824150015983770) (lf 1135007169977434158) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 8559955857719852957704) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 9076861016248450646038) (lf 3391789) (lf 3391789))) (node (node (lf 51129505521677) (lf 918817891967926296) (lf 51129505521677) (lf 51129505521677)) (node (lf 57729259986953) (lf 140747891343368) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 7969930263337716285448) (lf 7986815079) (lf 7986815079)) (node (lf 3473755) (lf 140753058463776) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286739) (lf 3309933) (lf 7969822192339821985828) (lf 286739)) (node (lf 999886538786652302) (lf 9297978751853001097240) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 119310502125705) (lf 1130504671069667342) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047028777) (lf 639588115048153100) (lf 7047028777) (lf 7047028777))) (node (node (lf 9740205143286557491204) (lf 85766403637276) (lf 9076861025044543668262) (lf 9740205143286557491204)) (node (lf 11068532865973856059404) (lf 9298122869240100470812) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15101206733) (lf 1130534359360454692) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 6789140487533087719438) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 117658683621420) (lf 7969930297422576746566) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 963870381587218472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 1130538760896692312) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 7674674278363839266836) (lf 3211529) (lf 3211529))) (node (node (lf 31338296188951) (lf 1135019264605519939) (lf 31338296188951) (lf 31338296188951)) (node (lf 175925887434784) (lf 9298122882434240004148) (lf 175925887434784) (lf 175925887434784)) (node (lf 1153045214564942032) (lf 972852292208558088) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506491) (lf 140748628738080) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 8781541981979301953572) (lf 7158066364012550996100)) (node (lf 352291) (lf 7379409283991684235292) (lf 352291) (lf 352291)) (node (lf 8560262142083443753096) (lf 1130522263658627092) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980484331) (lf 140746883858444) (lf 16980484331) (lf 16980484331))) (node (node (lf 9597722763) (lf 1134996726765027356) (lf 1153030368606601272) (lf 9597722763)) (node (lf 31339638579237) (lf 1008893184392396830) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241689621) (lf 1130512370469748792) (lf 6241689621) (lf 6241689621)) (node (lf 1112522164304265398) (lf 8781397854696597929998) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86321931657349) (lf 123151745138723) (lf 1153055658313941062) (lf 86321931657349)) (node (lf 466985) (lf 900818886352863276) (lf 466985) (lf 466985)) (node (lf 1810643) (lf 1130538762775740532) (lf 1810643) (lf 1810643)) (node (lf 3424537) (lf 9076861015148939018260) (lf 3424537) (lf 3424537))) (node (node (lf 84628054252200188107194376) (lf 6715317487938654404632) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 97926681079912863791333380) (lf 9298122893429356281928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 7305658325498614562824) (lf 1990891) (lf 1990891)) (node (lf 3211591) (lf 1098986069003108384) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 89620398538776) (lf 1153040262869221412) (lf 10000375941)) (node (lf 1368103) (lf 819740897712635932) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 137999849668640) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2105583) (lf 9076626823570268815372) (lf 2105583) (lf 2105583))) (node (node (lf 112710479093899) (lf 963859941058854942) (lf 9003056044246666379320) (lf 112710479093899)) (node (lf 134702591025317) (lf 9297978755151535980574) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713788998) (lf 972885277557686299) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072827) (lf 9002983963562884136974) (lf 2072827) (lf 2072827))) (node (node (lf 47832447049751) (lf 1135006073083625524) (lf 1153056758496673872) (lf 47832447049751)) (node (lf 1548459) (lf 1008923970718318636) (lf 1548459) (lf 1548459)) (node (lf 761933) (lf 8559928836122088685576) (lf 761933) (lf 761933)) (node (lf 3277089) (lf 8560027923010472411158) (lf 3277089) (lf 3277089))) (node (node (lf 237595) (lf 83565836828696) (lf 237595) (lf 237595)) (node (lf 8486466154191170060422) (lf 1130511267736879112) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 7305793433487435923464) (lf 15906709733) (lf 15906709733)) (node (lf 3391829) (lf 1107999865461932064) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764917767) (lf 963877532842246168) (lf 7674728331454972461094) (lf 4764917767)) (node (lf 57727112241161) (lf 7896017197248293535772) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449747527) (lf 138005084799008) (lf 7449747527) (lf 7449747527)) (node (lf 16443662515) (lf 1153051256375050252) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171593) (lf 112161125400616) (lf 9002947964452679057476) (lf 1171593)) (node (lf 65424633258007) (lf 123151745122344) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 1130537660177088582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3129462) (lf 828743699054985236) (lf 3129462) (lf 3129462))) (node (node (lf 100615985488007) (lf 918844288233209928) (lf 1153056760107286632) (lf 100615985488007)) (node (lf 499741) (lf 1135017065582231598) (lf 499741) (lf 499741)) (node (lf 1843297) (lf 6124994647185017716744) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 891802890870751264) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736280076) (lf 810731499300438040) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57730333745221) (lf 137998104789004) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 9076734907762302648328) (lf 7449927751) (lf 7449927751)) (node (lf 3375457) (lf 1108016358136594464) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 9002839860469435924516) (lf 1204357)) (node (lf 2214846493) (lf 9298059816646293913624) (lf 2214846493) (lf 2214846493)) (node (lf 114912455598217) (lf 1130531059349127182) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 5534689831825006821388) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205152083657170948) (lf 819740898585133084) (lf 7674728341350577111096) (lf 9740205152083657170948)) (node (lf 1360112928808026126) (lf 810734797835272222) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 15101206729) (lf 1130504672680280102) (lf 15101206729) (lf 15101206729)) (node (lf 974951) (lf 7969732108252646506510) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 123151745310764) (lf 9076734941847163109446) (lf 1220629)) (node (lf 31339772813337) (lf 1008916274136809512) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622395033) (lf 1130534363923857512) (lf 123709622395033) (lf 123709622395033)) (node (lf 3178765) (lf 9076626827968315326484) (lf 3178765) (lf 3178765))) (node (node (lf 48932092846103) (lf 1008923977362178134) (lf 48932092846103) (lf 48932092846103)) (node (lf 565315) (lf 8265042165009354391606) (lf 565315) (lf 565315)) (node (lf 827427) (lf 1107960283042938888) (lf 827427) (lf 827427)) (node (lf 3408193) (lf 972878680487821344) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 7969930278730879074340) (lf 2483101701)) (node (lf 1400995) (lf 9297870667660967264284) (lf 1400995) (lf 1400995)) (node (lf 15772262603) (lf 1098963531162615828) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 8560027917512914272268) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 89620801224734) (lf 8781587028970692018232) (lf 1155085)) (node (lf 64325255864357) (lf 963857187447619614) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262711205908) (lf 1130531062167699512) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 7986815065) (lf 7674728318260832927758) (lf 7986815065) (lf 7986815065))) (node (node (lf 6641530511650192507012) (lf 138549404860462) (lf 8781623070961850581072) (lf 6641530511650192507012)) (node (lf 101717040857240) (lf 1135006070465789996) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827027) (lf 5460866824533992112136) (lf 1827027) (lf 1827027)) (node (lf 3440925) (lf 828744798566613014) (lf 3440925) (lf 3440925))) (node (node (lf 101715094462601) (lf 8264843990133075312664) (lf 101715094462601) (lf 101715094462601)) (node (lf 918844288368394372) (lf 9298167931624653324364) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990819) (lf 8707610875103090622472) (lf 1990819) (lf 1990819)) (node (lf 3375433) (lf 972886377069330464) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13221666949) (lf 107212584615960) (lf 1153049058962374692) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1008892084880769052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301381) (lf 138001863180320) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248919761) (lf 7674737324360576057356) (lf 17248919761) (lf 17248919761))) (node (node (lf 112710479093893) (lf 1008893184392585246) (lf 9076897063737167347768) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 9298059819944828796958) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 1130534361507938372) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436585663037500) (lf 9003074035555431710734) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 87421443301523) (lf 900819985864613942) (lf 9076843038133824847960) (lf 87421443301523)) (node (lf 1564843) (lf 918833285130780718) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 666607513789169672) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 7674674279463350894614) (lf 3309861) (lf 3309861))) (node (node (lf 1286299) (lf 900803493189976088) (lf 1286299) (lf 1286299)) (node (lf 48933166964805) (lf 1130517864806744072) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 9002893888271801679880) (lf 16443613413) (lf 16443613413)) (node (lf 3539285) (lf 1071975465952673824) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208302727) (lf 1134996726496591896) (lf 8781587019075087368230) (lf 11208302727)) (node (lf 57728185999369) (lf 7527091322972686172188) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449698319) (lf 17180131355) (lf 7449698319) (lf 7449698319)) (node (lf 958579) (lf 675618011578810382) (lf 958579) (lf 958579))) (node (node (lf 14026907785) (lf 123151745310760) (lf 8707836088069808390212) (lf 14026907785)) (node (lf 101717107957927) (lf 112155286683688) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401625) (lf 1130522267685158992) (lf 5973401625) (lf 5973401625)) (node (lf 17249042656) (lf 1044916484389994516) (lf 17249042656) (lf 17249042656))) (node (node (lf 6715326495144419672198) (lf 1008916274136809539) (lf 1153056760375722092) (lf 6715326495144419672198)) (node (lf 8389107765) (lf 1008923970718318638) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401323032608) (lf 7969669054559328321544) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522863) (lf 1071946878649925664) (lf 3522863) (lf 3522863))) (node (node (lf 846763051944411276) (lf 963853888912736280) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933703852041) (lf 1130512367516958732) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 8781623031379431981064) (lf 6912794663) (lf 6912794663)) (node (lf 3539297) (lf 140753998102560) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 7674728330355460833316) (lf 1204359)) (node (lf 2214830105) (lf 8265105198911463276568) (lf 2214830105) (lf 2214830105)) (node (lf 128107668971721) (lf 140754333843470) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 7674521151578461880332) (lf 1941613) (lf 1941613))) (node (node (lf 10268778629) (lf 918820090991370268) (lf 9076680890955053170744) (lf 10268778629)) (node (lf 1466419) (lf 963857187447570462) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 1130522264866586662) (lf 679955) (lf 679955)) (node (lf 7986667575) (lf 9002749776382260445198) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946361877) (lf 98966985670702) (lf 1153040265150922822) (lf 1946361877)) (node (lf 466999) (lf 1135019264605519912) (lf 466999) (lf 466999)) (node (lf 119311374549144) (lf 1130534364192292972) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162383) (lf 1153029266679037972) (lf 3162383) (lf 3162383))) (node (node (lf 31337759285257) (lf 1135030262339436640) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 9298077847537477845046) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 7674584199774221926408) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 1098979471933243424) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 9002947946860493013028) (lf 4630618117)) (node (lf 29140078338053) (lf 819740897712603164) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535388921925) (lf 82465519788054) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040935654) (lf 7231871351402665394188) (lf 16040935654) (lf 16040935654))) (node (node (lf 42333143932933) (lf 107212987285534) (lf 8560262128882793775160) (lf 42333143932933)) (node (lf 93091568025198314593337380) (lf 7527082316872943042590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1130538758749208632) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 8560181040999756775438) (lf 7852597305) (lf 7852597305))) (node (node (lf 810733704834072708) (lf 900818886352986164) (lf 9003056057440805912656) (lf 810733704834072708)) (node (lf 12416614552) (lf 1135007169977434156) (lf 12416614552) (lf 12416614552)) (node (lf 2056403) (lf 7305541231908302716936) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 1062931982679539734) (lf 3359007) (lf 3359007))) (node (node (lf 119307280490633) (lf 711652307095502872) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630279) (lf 1130481580922486792) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 7231952413996934955016) (lf 7852597349) (lf 7852597349)) (node (lf 3490125) (lf 1098987168514752544) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1006706695) (lf 819744752580083736) (lf 9076870031144286797860) (lf 1006706695)) (node (lf 126455045701766) (lf 900805692213280796) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898132676) (lf 138002668584992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105577) (lf 8781587004781436207116) (lf 2105577) (lf 2105577))) (node (node (lf 25840603750407) (lf 1135014319085289502) (lf 7969885260326791331908) (lf 25840603750407)) (node (lf 9002857884217955877012) (lf 8265105202209998159902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 140750642962500) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 9076897040647423164430) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615985504407) (lf 1008906378532012067) (lf 9003083083436616695896) (lf 100615985504407)) (node (lf 1466523) (lf 900819985864507438) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 7231790284410349322248) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 8707800033984021921814) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 1134990677302902808) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 1130534357481406472) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 8560181037701221892104) (lf 16443547813) (lf 16443547813)) (node (lf 3490135) (lf 1062977062656868384) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355835527) (lf 711654507528044572) (lf 8707836071577133973542) (lf 13355835527)) (node (lf 1400875) (lf 7527172387765978988572) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1130504672546062372) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 891790796242812942) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 10939121708) (lf 9076843027138708570180) (lf 1204243)) (node (lf 135802102669463) (lf 819754091852234792) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 1098992666072973339) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 140747420729364) (lf 3219847) (lf 3219847))) (node (node (lf 7896026205551489900678) (lf 963882481382768716) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058205) (lf 8264961099116549947444) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490641) (lf 9076473698983914684424) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424565) (lf 828753594659684384) (lf 3424565) (lf 3424565))) (node (node (lf 8117414155484147122316) (lf 7379508360984463310872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912455614661) (lf 1130531059214909452) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 9003056017858387312648) (lf 15638257831) (lf 15638257831)) (node (lf 3309923) (lf 7969741127546529169444) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 1153012775078117412) (lf 155653)) (node (lf 1288046537603203086) (lf 7379517368183718068248) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 128107132035271) (lf 137998239006734) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 9076861008551869251592) (lf 16577781927) (lf 16577781927))) (node (node (lf 40133852209159) (lf 85766403620892) (lf 9003056034351061729318) (lf 40133852209159)) (node (lf 59927477723149) (lf 8265060165114212745244) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513262256791060552) (lf 1130522264732368932) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 138554908754100) (lf 1107963581577822222) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 5570224147) (lf 109964249595948) (lf 9003083072441500418116) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 1135006070465789992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729113) (lf 1130533263338471512) (lf 729113) (lf 729113)) (node (lf 3514795) (lf 8560027921910960783380) (lf 3514795) (lf 3514795))) (node (node (lf 31337759301653) (lf 1008918473160097859) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819284126) (lf 9298059832039456702516) (lf 12819284126) (lf 12819284126)) (node (lf 9445746397716005191888) (lf 882780298318970888) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3359035) (lf 1071947978161569824) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3416479) (lf 7969885242734605287460) (lf 1597579)) (node (lf 1335331) (lf 711654506118758428) (lf 1335331) (lf 1335331)) (node (lf 8560226109437932765320) (lf 1130504671472320532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429720636300764741676) (lf 1062926485121400844) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1138699) (lf 1008895937198424092) (lf 8781541992974418231352) (lf 1138699)) (node (lf 12282388627) (lf 900806791724892190) (lf 12282388627) (lf 12282388627)) (node (lf 5973254165) (lf 1130538757541249062) (lf 5973254165) (lf 5973254165)) (node (lf 135805928128694) (lf 7674593210272011567118) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 86321931657363) (lf 112161125400622) (lf 9076861042636729712710) (lf 86321931657363)) (node (lf 3825639465) (lf 117653515911212) (lf 3825639465) (lf 3825639465)) (node (lf 680011) (lf 1130537662861443182) (lf 680011) (lf 680011)) (node (lf 3211543) (lf 1153035863748902932) (lf 3211543) (lf 3211543))) (node (node (lf 48932092911641) (lf 702645107706527768) (lf 48932092911641) (lf 48932092911641)) (node (lf 5167980613) (lf 8265060189303468556360) (lf 5167980613) (lf 5167980613)) (node (lf 1990887) (lf 9002749773083725561864) (lf 1990887) (lf 1990887)) (node (lf 3260741) (lf 972885277557686304) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000343173) (lf 878287699444989976) (lf 8781623046772594769956) (lf 10000343173)) (node (lf 125355399856260) (lf 1134992876326158364) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947140) (lf 1130534358420930582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927441) (lf 7674674273965792755724) (lf 16040927441) (lf 16040927441))) (node (node (lf 9887797121271134789636) (lf 918823944785068062) (lf 1153040264211398712) (lf 9887797121271134789636)) (node (lf 103916265447589) (lf 7527091324072197799966) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 936856480001851419) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872483031964266987576) (lf 1153035863346249742) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 30238650343447) (lf 1008905283517022260) (lf 1153051260938453072) (lf 30238650343447)) (node (lf 1414163271698956314) (lf 963882476215304236) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 6510321741) (lf 639585916024897544) (lf 6510321741) (lf 6510321741)) (node (lf 3522847) (lf 7231862349700968775702) (lf 3522847) (lf 3522847))) (node (node (lf 972878684850667668) (lf 7895918115857467949080) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1035945575462789314) (lf 1130494775062216712) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 8781478916191355863048) (lf 7852564549) (lf 7852564549)) (node (lf 3293521) (lf 1062963868517138464) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2617368583) (lf 918841536568459288) (lf 8707691956389057855526) (lf 2617368583)) (node (lf 57727112241189) (lf 6715425576528734748700) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 138004547862560) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 9076842996352382992396) (lf 7986913395) (lf 7986913395))) (node (node (lf 86871016292486) (lf 109962102112296) (lf 7969930296323065118788) (lf 86871016292486)) (node (lf 65424767508519) (lf 109955994976296) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 1130531063107223622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9335178535360133824700) (lf 8559964871516177481748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100615985488019) (lf 1135007169977540662) (lf 9076861061328427384936) (lf 100615985488019)) (node (lf 1548349) (lf 918844280247222318) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 8707529810309797806088) (lf 15101321375) (lf 15101321375)) (node (lf 3440941) (lf 9003083047152732979222) (lf 3440941) (lf 3440941))) (node (node (lf 33537050976269) (lf 963853888912719896) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933703852101) (lf 140754333794312) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 8560226073697495678984) (lf 7047274567) (lf 7047274567)) (node (lf 3490139) (lf 1071986461069115424) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 8560118002699601379364) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 7527172385566955733016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128106595147913) (lf 1130511268139532302) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 6051171644292049518604) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9740205152082650513412) (lf 107212853067804) (lf 1153051258119880742) (lf 9740205152082650513412)) (node (lf 11068532865973856010252) (lf 9298167905236374257692) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15101206733) (lf 1130537657895387172) (lf 15101206733) (lf 15101206733)) (node (lf 974963) (lf 7231862345302922264590) (lf 974963) (lf 974963))) (node (node (lf 14161191059) (lf 117653516083244) (lf 8560226107782356140102) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1008906378532012072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 140751985139800) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260681) (lf 7969822183543728963604) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233367) (lf 1135019269370642508) (lf 48930482233367) (lf 48930482233367)) (node (lf 21475328032) (lf 9298167918430513791028) (lf 21475328032) (lf 21475328032)) (node (lf 1153045214564909264) (lf 1044909887320227848) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522875) (lf 882806686598234144) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3539325) (lf 9002902910864219226148) (lf 1089541)) (node (lf 417827) (lf 7526983236581629083676) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 1130531059751780372) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 7231862344203410636812) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 1134992876326379548) (lf 7969930289725995352120) (lf 11476770955)) (node (lf 31339638579221) (lf 1134993975837818910) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852302357) (lf 1130517868027969592) (lf 7852302357) (lf 7852302357)) (node (lf 7986913385) (lf 1153012773601722382) (lf 7986913385) (lf 7986913385))) (node (node (lf 99516339658901) (lf 123156241842222) (lf 1153056757825585222) (lf 99516339658901)) (node (lf 466969) (lf 918833285130780716) (lf 466969) (lf 466969)) (node (lf 1810635) (lf 140753863868443) (lf 1810635) (lf 1810635)) (node (lf 3490073) (lf 1153051256911921172) (lf 3490073) (lf 3490073))) (node (node (lf 84122774184073) (lf 7379400274593406222360) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840344261) (lf 9298167929425630068808) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 7674593206973476683784) (lf 1925315) (lf 1925315)) (node (lf 3260743) (lf 1107993268392067104) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 107212584583192) (lf 8707908128071660404772) (lf 11074117765)) (node (lf 30239724216359) (lf 900805692213264412) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082885) (lf 101158828113947) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958097) (lf 1153022669072302092) (lf 1958097) (lf 1958097))) (node (node (lf 10537246853) (lf 963857187447791646) (lf 9076843020541638803512) (lf 10537246853)) (node (lf 134702591025301) (lf 7527172388865490616350) (lf 134702591025301) (lf 134702591025301)) (node (lf 12617969311018801217558) (lf 1130522266879852612) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2056435) (lf 8707908115977032499214) (lf 2056435) (lf 2056435))) (node (node (lf 84022336846697872777953286) (lf 1135006070465912884) (lf 8707908156658962727000) (lf 84022336846697872777953286)) (node (lf 1548443) (lf 1135024762163740716) (lf 1548443) (lf 1548443)) (node (lf 1024093) (lf 8707502788712033533960) (lf 1024093) (lf 1024093)) (node (lf 3178789) (lf 9002749780780306956310) (lf 3178789) (lf 3178789))) (node (node (lf 253979) (lf 83565971046424) (lf 253979) (lf 253979)) (node (lf 1035945575395639430) (lf 891797947497889800) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 7674728314962298044424) (lf 16443580645) (lf 16443580645)) (node (lf 3424597) (lf 140751447654432) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4765048839) (lf 1008895936929988632) (lf 1153030367398641702) (lf 4765048839)) (node (lf 31338833158153) (lf 8264952078723155656732) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436399631) (lf 135247849324571) (lf 5436399631) (lf 5436399631)) (node (lf 16577880275) (lf 9076870017950147264524) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026924169) (lf 112163272884264) (lf 9076734940747651481668) (lf 14026924169)) (node (lf 65424633159703) (lf 138546786959400) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 1130538759688732742) (lf 1777753) (lf 1777753)) (node (lf 3129454) (lf 882786895388737556) (lf 3129454) (lf 3129454))) (node (node (lf 118208171532423) (lf 963880282359513160) (lf 9076870070726705397868) (lf 118208171532423)) (node (lf 1024061) (lf 963882476215304238) (lf 1024061) (lf 1024061)) (node (lf 53332287299617) (lf 6789077433839769534472) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408175) (lf 936838887815544864) (lf 3408175) (lf 3408175))) (node (node (lf 85837127663780156267462668) (lf 819738698689396760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166948361) (lf 1130494775330652172) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 1153035862943596552) (lf 7449927719) (lf 7449927719)) (node (lf 3408225) (lf 140753461166112) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 9076626836764408348708) (lf 1335429)) (node (lf 2214846489) (lf 7896125281440327368728) (lf 2214846489) (lf 2214846489)) (node (lf 128107668906181) (lf 1130533258372415502) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 666609712812425228) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268778631) (lf 900809546141335580) (lf 8560172056890246201400) (lf 10268778631)) (node (lf 1360147563759878182) (lf 819741997224230942) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1712329) (lf 1130511269750145062) (lf 1712329) (lf 1712329)) (node (lf 974935) (lf 8560027918612425900046) (lf 974935) (lf 974935))) (node (node (lf 15944596496403) (lf 123158389325868) (lf 1153035867104346182) (lf 15944596496403)) (node (lf 3825655861) (lf 1135017065582231592) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687688) (lf 1130537662458789992) (lf 123159866687688) (lf 123159866687688)) (node (lf 3195149) (lf 7305793440084505690132) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 1135024764781297750) (lf 18143619751945) (lf 18143619751945)) (node (lf 581699) (lf 9298059833138968330294) (lf 581699) (lf 581699)) (node (lf 843811) (lf 140746615422984) (lf 843811) (lf 843811)) (node (lf 3440961) (lf 1044936275599491104) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 8560226089090658467876) (lf 4630585349)) (node (lf 1466531) (lf 85764860084252) (lf 1466531) (lf 1466531)) (node (lf 13758980235) (lf 1130537656821645332) (lf 13758980235) (lf 13758980235)) (node (lf 909419) (lf 9002749775282748817420) (lf 909419) (lf 909419))) (node (node (lf 24740957888523) (lf 86865915248670) (lf 9002947957855609290808) (lf 24740957888523)) (node (lf 64325255864341) (lf 1008893184392413214) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308436063285182484) (lf 1130533261190987832) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7986815033) (lf 9002893891570336563214) (lf 7986815033) (lf 7986815033))) (node (node (lf 702645114753925252) (lf 138546787147822) (lf 9076770976141740277840) (lf 702645114753925252)) (node (lf 12416630964) (lf 918834384642424876) (lf 12416630964) (lf 12416630964)) (node (lf 1827019) (lf 5534653800828964536328) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 891795194289324054) (lf 3473693) (lf 3473693))) (node (node (lf 119307280507017) (lf 9297861658262689251352) (lf 119307280507017) (lf 119307280507017)) (node (lf 8412634141899923931268) (lf 9298167937122211463254) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 8781397851398063046664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391821) (lf 1044943972181000224) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221798021) (lf 83565971005464) (lf 8781713118765142343716) (lf 13221798021)) (node (lf 127005875298439) (lf 1134992876326191132) (lf 127005875298439) (lf 127005875298439)) (node (lf 130306155323589) (lf 108862053597216) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105581) (lf 1153030365653811212) (lf 2105581) (lf 2105581))) (node (node (lf 918820095354028164) (lf 1008913529518686238) (lf 1153055657374416952) (lf 918820095354028164)) (node (lf 9002857885867424759972) (lf 7896125284738862252062) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 1130537660042870852) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585662906428) (lf 9076861011850404134926) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 100615582834835) (lf 963870386754863158) (lf 8781713147352444665944) (lf 100615582834835)) (node (lf 1564827) (lf 963869282075574318) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 6051198663690790535176) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 8781478923887937257494) (lf 3162407) (lf 3162407))) (node (node (lf 1302683) (lf 918817891967893528) (lf 1302683) (lf 1302683)) (node (lf 57729259987013) (lf 1130522262853320712) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1153029265873731592) (lf 15906676933) (lf 15906676933)) (node (lf 3359063) (lf 1098997064119549984) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355786375) (lf 1134990677303123992) (lf 9002947947960004640806) (lf 13355786375)) (node (lf 10920724715757726105608) (lf 7896026204447548293148) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7449665551) (lf 17181138976) (lf 7449665551) (lf 7449665551)) (node (lf 1024117) (lf 6051207674188580175886) (lf 1024117) (lf 1024117))) (node (node (lf 1712269) (lf 123158389325864) (lf 8781623064364780814404) (lf 1712269)) (node (lf 105015777091751) (lf 117653515911208) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288983) (lf 1130531063778312272) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 1062930883167911956) (lf 3162371) (lf 3162371))) (node (node (lf 7895918115861830975622) (lf 1008916280780783688) (lf 1153055660998295662) (lf 7895918115861830975622)) (node (lf 4094009373) (lf 1135024762163740718) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401054597152) (lf 8559964864919107715080) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277107) (lf 1098968476816801824) (lf 3277107) (lf 3277107))) (node (node (lf 990878240020267148) (lf 1008889885857529880) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874249) (lf 1130517865075179532) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1153040260990173192) (lf 16040927463) (lf 16040927463)) (node (lf 3162467) (lf 6789149506826970382372) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 7969876235535350530084) (lf 1335431)) (node (lf 53328528777241) (lf 9298122867041077215256) (lf 53328528777241) (lf 53328528777241)) (node (lf 119311039013001) (lf 137998641659924) (lf 119311039013001) (lf 119311039013001)) (node (lf 59930564993069) (lf 882782497342226444) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13490004101) (lf 918841536836894748) (lf 1153029269094957112) (lf 13490004101)) (node (lf 3691421747) (lf 1008893184392364062) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130531060959739942) (lf 14430134419) (lf 14430134419)) (node (lf 135805995245751) (lf 9076536752677232869390) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3556974613) (lf 107214463729710) (lf 8781695123058330501190) (lf 3556974613)) (node (lf 3825655833) (lf 1008923970718318632) (lf 3825655833) (lf 3825655833)) (node (lf 1008925627905540248) (lf 1130537662727225452) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3490067) (lf 7674737328758622568468) (lf 3490067) (lf 3490067))) (node (node (lf 48929945329673) (lf 1135030259721961539) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630403) (lf 8265105215404137693238) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 7969732104954111623176) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 1107986671322202144) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 10939293740) (lf 9076734923155465437220) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 900805692213231644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162629) (lf 85222217744406) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960233) (lf 7674593209172499939340) (lf 16040960233) (lf 16040960233))) (node (node (lf 42334217674757) (lf 810737553727979550) (lf 8707836081472738623544) (lf 42334217674757)) (node (lf 93091568025198314593337364) (lf 7896017198347805163550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 140754334187576) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852466233) (lf 1153030365788028942) (lf 7852466233) (lf 7852466233))) (node (node (lf 810733705035423876) (lf 900827139937992756) (lf 9076843033735778336848) (lf 810733705035423876)) (node (lf 499763) (lf 918844280247222316) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 7674476113383164837896) (lf 2056395) (lf 2056395)) (node (lf 3408159) (lf 1098960780235374614) (lf 3408159) (lf 3408159))) (node (node (lf 119309428007061) (lf 6641539518842936737816) (lf 119309428007061) (lf 119309428007061)) (node (lf 5839069255) (lf 1130484879457419272) (lf 5839069255) (lf 5839069255)) (node (lf 7047258181) (lf 7674674271766769500168) (lf 7047258181) (lf 7047258181)) (node (lf 3408207) (lf 1107994367903711264) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1543577607) (lf 900803493190197272) (lf 1153052357497307172) (lf 1543577607)) (node (lf 1035927981061849222) (lf 918820090991198236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8117504253868195217548) (lf 118753161642011) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908945) (lf 9076734909961325903884) (lf 1908945) (lf 1908945))) (node (node (lf 3154370575) (lf 10939105320) (lf 8560181070686570725444) (lf 3154370575)) (node (lf 9002857885867424645268) (lf 9298122870339612098590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 140754334285892) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131228) (lf 675621310113693716) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118208171548823) (lf 1008906383028650038) (lf 9076870059731589120088) (lf 118208171548823)) (node (lf 2056371) (lf 918834384642424878) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 7305577260705321746440) (lf 16980353229) (lf 16980353229)) (node (lf 3326247) (lf 9002947939163911618582) (lf 3326247) (lf 3326247))) (node (node (lf 18143888187405) (lf 83565971079192) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453641) (lf 1130537656016338952) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 8707754990291166740488) (lf 15369543845) (lf 15369543845)) (node (lf 3359067) (lf 1071984262045827104) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 878288799225069596) (lf 8781623047872106397734) (lf 11208417415)) (node (lf 3154485291) (lf 7896107269240841109532) (lf 3154485291) (lf 3154485291)) (node (lf 5436448841) (lf 891802890870751259) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 936826793187606542) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 98966985670700) (lf 1153049061109858372) (lf 1543675923)) (node (lf 100617327796375) (lf 900818886352863272) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 1130537660848177232) (lf 6510288969) (lf 6510288969)) (node (lf 3260675) (lf 6789140490831622602772) (lf 3260675) (lf 3260675))) (node (node (lf 7896026205551422750854) (lf 963882476215304259) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091061) (lf 9297978767246163886132) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961617) (lf 1153003977105915912) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522869) (lf 936839987327189024) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 7527082313574408159256) (lf 1302559) (lf 1302559)) (node (lf 119310502125765) (lf 1130533258238197772) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 9076842994153359736840) (lf 16577847527) (lf 16577847527)) (node (lf 3342691) (lf 8560036937906308562980) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 548871) (lf 3178861) (lf 7305739405685070168100) (lf 548871)) (node (lf 105014031999119) (lf 7527091320773662916632) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455614601) (lf 738668406630473742) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1153051256106614792) (lf 15503777959) (lf 15503777959))) (node (node (lf 40134926082057) (lf 107212853051420) (lf 1153049059096592422) (lf 40134926082057)) (node (lf 11068316684945203691532) (lf 9298077833243826683932) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 123709085556937) (lf 1130531060825522212) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706416615604) (lf 140747018076174) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 82814444134824463330082835) (lf 112161125400620) (lf 1153055658179723332) (lf 82814444134824463330082835)) (node (lf 9076653869361651925142) (lf 900819985864507432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 1130534362850115672) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 6789149498030877360148) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346069) (lf 1008918479804039244) (lf 48929945346069) (lf 48929945346069)) (node (lf 175925887434784) (lf 9298077846437966217268) (lf 175925887434784) (lf 175925887434784)) (node (lf 1013431976714764496) (lf 891787497707929608) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391803) (lf 1098969576328445984) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3441021) (lf 8560181053094384680996) (lf 1335443)) (node (lf 303139) (lf 6641539521041959993372) (lf 303139) (lf 303139)) (node (lf 8560262138234951729288) (lf 1130512368053829652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429788191944845393964) (lf 1071933684510359564) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1006739467) (lf 1008892084880957468) (lf 9002902921859335503928) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 918821190502809630) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852466197) (lf 140754334040102) (lf 7852466197) (lf 7852466197)) (node (lf 1112522164304265398) (lf 8560036925811680657422) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516071190675) (lf 117653516083246) (lf 9076870049835984470086) (lf 99516071190675)) (node (lf 3825639449) (lf 123151745138732) (lf 3825639449) (lf 3825639449)) (node (lf 1558296054108602394) (lf 1130538762373087342) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3277079) (lf 8560262109091584475156) (lf 3277079) (lf 3277079))) (node (node (lf 48932092846089) (lf 702645107840745496) (lf 48932092846089) (lf 48932092846089)) (node (lf 6778626117) (lf 9298077857433082495048) (lf 6778626117) (lf 6778626117)) (node (lf 1892547) (lf 1153011673687425032) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 1044942872669356064) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 734173610880778264) (lf 9002983975657512042532) (lf 11074084997)) (node (lf 1026919682161262724) (lf 85764994334748) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344237589254090412032012) (lf 140754333909014) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958121) (lf 8560117989505461846028) (lf 1958121) (lf 1958121))) (node (node (lf 10537246859) (lf 918821190502998046) (lf 8707908139066776682552) (lf 10537246859)) (node (lf 103916265447573) (lf 7896026205547059920926) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426781003799) (lf 936856485035114564) (lf 65426781003799) (lf 65426781003799)) (node (lf 1693418338057388088) (lf 8560262105793049591822) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 47830836387863) (lf 1008905279020490804) (lf 1153052360450097232) (lf 47830836387863)) (node (lf 1564861) (lf 1008918473160097836) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 6051171642093026263048) (lf 8389402717) (lf 8389402717)) (node (lf 3178785) (lf 7305649325995941199894) (lf 3178785) (lf 3178785))) (node (node (lf 972878684850667656) (lf 8264852997332330070040) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 963880284776317062) (lf 1130504670667014152) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 9076626821371245559816) (lf 7852564517) (lf 7852564517)) (node (lf 3342673) (lf 1071971067906097184) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4764852231) (lf 963859940656201752) (lf 8781478932684030279718) (lf 4764852231)) (node (lf 31338833174537) (lf 7379508363183486566428) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436432455) (lf 138004682096672) (lf 5436432455) (lf 5436432455)) (node (lf 16577896691) (lf 9003074034455920082956) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722761) (lf 109955995164712) (lf 8560226106682844512324) (lf 9597722761)) (node (lf 65424767508503) (lf 112155286667304) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076770979996205891734) (lf 1130533262130511942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25636552814) (lf 8707538824106122330132) (lf 25636552814) (lf 25636552814))) (node (node (lf 118208171532435) (lf 918844280247222307) (lf 9076897090125446414440) (lf 118208171532435)) (node (lf 499765) (lf 963880277192015918) (lf 499765) (lf 499765)) (node (lf 14967038111) (lf 1153002877594271752) (lf 14967038111) (lf 14967038111)) (node (lf 3457325) (lf 747687700647411744) (lf 3457325) (lf 3457325))) (node (node (lf 51129237020685) (lf 1008889885857513496) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729796874309) (lf 1130481581190922252) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 8707800026287440527368) (lf 7047274535) (lf 7047274535)) (node (lf 3539291) (lf 1099008059235991584) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 8707691955289546227748) (lf 1106053)) (node (lf 999903581552459918) (lf 7896107267041817853976) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 119311039013061) (lf 1130512367651176462) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257865) (lf 7674485122781442850828) (lf 15638257865) (lf 15638257865))) (node (node (lf 79791760605869319544422404) (lf 810737553593761820) (lf 9076870032243798425638) (lf 79791760605869319544422404)) (node (lf 25841409253391) (lf 86864371712030) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712333) (lf 1130538757407031332) (lf 1712333) (lf 1712333)) (node (lf 7986896983) (lf 7305649321597894688782) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161207443) (lf 123151745122339) (lf 8707800060372300988486) (lf 14161207443)) (node (lf 1515577) (lf 918844280247222312) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 140754334449752) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293449) (lf 8560117993903508357140) (lf 3293449) (lf 3293449))) (node (node (lf 31337759301641) (lf 1008923975214694486) (lf 31337759301641) (lf 31337759301641)) (node (lf 21475295264) (lf 7527172402059630149686) (lf 21475295264) (lf 21475295264)) (node (lf 1153045214430691536) (lf 1062924286098145288) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3350935) (lf 891813885987192864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3359103) (lf 9076689887159191650340) (lf 872488965)) (node (lf 1351843) (lf 7895918118056491204636) (lf 1351843) (lf 1351843)) (node (lf 630859) (lf 1130533258775068692) (lf 630859) (lf 630859)) (node (lf 16980484301) (lf 7305649320498383061004) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624254603) (lf 1135014318951071772) (lf 8560226100085774745656) (lf 13624254603)) (node (lf 29140480991253) (lf 810734797835321374) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262711205956) (lf 972878680487821339) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 7986913369) (lf 8560117990604973473806) (lf 7986913369) (lf 7986913369))) (node (node (lf 99516071190661) (lf 123151745310766) (lf 8560262142076933308496) (lf 99516071190661)) (node (lf 3825541145) (lf 963869282075574316) (lf 3825541145) (lf 3825541145)) (node (lf 2056413) (lf 140754334679156) (lf 2056413) (lf 2056413)) (node (lf 3375389) (lf 9076897043945958047764) (lf 3375389) (lf 3375389))) (node (node (lf 101715094462613) (lf 7526974227183351070744) (lf 101715094462613) (lf 101715094462613)) (node (lf 112713432342661) (lf 8265105227498765598796) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 7969741112153366380552) (lf 1925283) (lf 1925283)) (node (lf 3293511) (lf 140750642249760) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 89620398571544) (lf 8781695104366632828964) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 918820090991181852) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 138001057775648) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919785) (lf 7969876222341210996748) (lf 17248919785) (lf 17248919785))) (node (node (lf 13758472325) (lf 963877533244899358) (lf 1153049060304551992) (lf 13758472325)) (node (lf 134702859460773) (lf 7896107270340352737310) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104419557713788950) (lf 1130531062973005892) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056427) (lf 9003056021156922195982) (lf 2056427) (lf 2056427))) (node (node (lf 84023517438318590189256710) (lf 1135014320561684532) (lf 8781695132953935151192) (lf 84023517438318590189256710)) (node (lf 2056381) (lf 1135030259721961516) (lf 2056381) (lf 2056381)) (node (lf 761885) (lf 1152999579059339272) (lf 761885) (lf 761885)) (node (lf 3195173) (lf 7305658333195195957270) (lf 3195173) (lf 3195173))) (node (node (lf 221203) (lf 810731499300388888) (lf 221203) (lf 221203)) (node (lf 1646665) (lf 1130512367248523272) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 7969876220142187741192) (lf 15638241477) (lf 15638241477)) (node (lf 3473749) (lf 1044953867785797664) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9597689991) (lf 1008889885857701912) (lf 8560226090190170095654) (lf 9597689991)) (node (lf 57728185999397) (lf 9297969746852769595420) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449747471) (lf 135250333057056) (lf 7449747471) (lf 7449747471)) (node (lf 2007157) (lf 1153052355886694412) (lf 2007157) (lf 2007157))) (node (node (lf 1712271) (lf 117653515862051) (lf 1153035866970128452) (lf 1712271)) (node (lf 11437512781245968695334) (lf 100059182383144) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6510288983) (lf 140750777180230) (lf 6510288983) (lf 6510288983)) (node (lf 25636552814) (lf 936830091722489876) (lf 25636552814) (lf 25636552814))) (node (node (lf 118209782210711) (lf 963880277192015939) (lf 1153052362329145452) (lf 118209782210711)) (node (lf 4094074925) (lf 1008918473160097838) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098192) (lf 7305586267904576503816) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457327) (lf 1044925280483049504) (lf 3457327) (lf 3457327))) (node (node (lf 103914386137229) (lf 900803493190025240) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 1130504670935449612) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 8560262102494514708488) (lf 7986798663) (lf 7986798663)) (node (lf 3490145) (lf 1108019656671526944) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1153022670682914852) (lf 1597573)) (node (lf 53328528793625) (lf 8265060162915189489688) (lf 53328528793625) (lf 53328528793625)) (node (lf 119310502109321) (lf 1130534357884059662) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 9076464693983683182604) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004103) (lf 900805692213452828) (lf 8707746009480191049784) (lf 13490004103)) (node (lf 1360147563759878158) (lf 900806791724859422) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1843409) (lf 1130512369261789222) (lf 1843409) (lf 1843409)) (node (lf 974903) (lf 8707601871202370748430) (lf 974903) (lf 974903))) (node (node (lf 1946329107) (lf 138549404860460) (lf 8560262136579375169606) (lf 1946329107)) (node (lf 3825655849) (lf 963882476215304232) (lf 3825655849) (lf 3825655849)) (node (lf 1008925627905540248) (lf 1130538761970434152) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244301) (lf 7674728321559367811092) (lf 3244301) (lf 3244301))) (node (node (lf 31338296188949) (lf 1135024762163740739) (lf 31338296188949) (lf 31338296188949)) (node (lf 614467) (lf 7896125297933001785398) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 6125057697579801018376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473729) (lf 1062950674377408544) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 8707800041680603316260) (lf 1409392645)) (node (lf 1351717) (lf 85764994301980) (lf 1351717) (lf 1351717)) (node (lf 1053954476615417994) (lf 140747891441684) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927727) (lf 9076536751577721241612) (lf 7449927727) (lf 7449927727))) (node (node (lf 42333143932939) (lf 107212987269150) (lf 9076734934150581715000) (lf 42333143932939)) (node (lf 64324987297813) (lf 1134993975837835294) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262308438036) (lf 1130534360702631992) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 7986683961) (lf 7674737325460087685134) (lf 7986683961) (lf 7986683961))) (node (node (lf 810733705035423890) (lf 819754099167117364) (lf 1153040265822011472) (lf 810733705035423890)) (node (lf 101717040857240) (lf 963870381587218476) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056415) (lf 630578716770140168) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 972859988789952534) (lf 3490077) (lf 3490077))) (node (node (lf 119309428007063) (lf 711652306692849688) (lf 119309428007063) (lf 119309428007063)) (node (lf 1026930679425286276) (lf 138005084799003) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 9002758780282980319240) (lf 1876069) (lf 1876069)) (node (lf 3440973) (lf 1062958370958917664) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7231862348606289805445) (lf 83567380381720) (lf 9076861023945032040484) (lf 7231862348606289805445)) (node (lf 100066766635142) (lf 810733698323693596) (lf 100066766635142) (lf 100066766635142)) (node (lf 114912724033677) (lf 138001997414432) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941713) (lf 7969930265536739541004) (lf 1941713) (lf 1941713))) (node (node (lf 1171471) (lf 1134996726899245086) (lf 1153056756886061112) (lf 1171471)) (node (lf 9002857885867424759956) (lf 8265060166213724373022) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 1130538759554515012) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585126035516) (lf 1153051256509267982) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118207768879251) (lf 963870381587324982) (lf 9003074076237361938520) (lf 118207768879251)) (node (lf 2056383) (lf 1008905279020367918) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 6124985639985762959368) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 7674728322658879438870) (lf 3211559) (lf 3211559))) (node (node (lf 1269907) (lf 963853888912687128) (lf 1269907) (lf 1269907)) (node (lf 40136939708425) (lf 1130531058946473992) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 7674737322161552801800) (lf 15906676901) (lf 15906676901)) (node (lf 3408215) (lf 1108004263508508704) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10134610055) (lf 1135014318682636312) (lf 1153035864956862502) (lf 10134610055)) (node (lf 10920940896786378440712) (lf 8264961085922410414108) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1504262754050588686) (lf 17181925408) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 8389566517) (lf 738668406630514702) (lf 8389566517) (lf 8389566517))) (node (node (lf 1712265) (lf 138549404860456) (lf 1153040265016705092) (lf 1712265)) (node (lf 101717107859607) (lf 123151745138728) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348761) (lf 1130533262801600592) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 1098959680723746836) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551489900690) (lf 1135017065582231619) (lf 1153056760509939822) (lf 7896026205551489900690)) (node (lf 8389107757) (lf 1135030259721961518) (lf 8389107757) (lf 8389107757)) (node (lf 123710025179345) (lf 8707538817509052563464) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375413) (lf 1107975676205760544) (lf 3375413) (lf 3375413))) (node (node (lf 990895282651873428) (lf 1134990677302951960) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57730333745161) (lf 972862741059141644) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 8707908112678497615880) (lf 16577798375) (lf 16577798375)) (node (lf 3195235) (lf 7305658340891777351716) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 8560172045895129923620) (lf 1597575)) (node (lf 6509830173) (lf 9298167903037351002136) (lf 6509830173) (lf 6509830173)) (node (lf 128107668906121) (lf 1130493676355878932) (lf 128107668906121) (lf 128107668906121)) (node (lf 59930162339885) (lf 891789696731185164) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 110511187370117) (lf 963859940924637212) (lf 7674737348549831868472) (lf 110511187370117)) (node (lf 92487031301390908245950482) (lf 1134993975837786142) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089988771729391762) (lf 1130533259983028262) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 135805189939383) (lf 1153011674090078222) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3557007381) (lf 100060054863918) (lf 9076843028238220197958) (lf 3557007381)) (node (lf 3825639465) (lf 1135030259721961512) (lf 3825639465) (lf 3825639465)) (node (lf 123159866572952) (lf 1108015261108060268) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195157) (lf 8560181044298291658772) (lf 3195157) (lf 3195157))) (node (node (lf 48932092846101) (lf 1135030264486920288) (lf 48932092846101) (lf 48932092846101)) (node (lf 1663171) (lf 9298122883533751631926) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 8560027915313891016712) (lf 1876163) (lf 1876163)) (node (lf 3178821) (lf 140749836845088) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 123158389325859) (lf 1153035864822644772) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 918820090991149084) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 137998775877654) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936173) (lf 9076545758776975998988) (lf 17248936173) (lf 17248936173))) (node (node (lf 42334217805837) (lf 810734798842003486) (lf 8781623057767711047736) (lf 42334217805837)) (node (lf 93091568025198314593222676) (lf 8264952079822667284510) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254343) (lf 891820483057057819) (lf 65426915254343) (lf 65426915254343)) (node (lf 7047159865) (lf 7969930266636251168782) (lf 7047159865) (lf 7047159865))) (node (node (lf 1237015) (lf 963869287243235380) (lf 8781713142954398154832) (lf 1237015)) (node (lf 499755) (lf 963880277192015916) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 8559919828922833928200) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 1107967979624333334) (lf 3440927) (lf 3440927))) (node (node (lf 119309428007049) (lf 6715326495137909162008) (lf 119309428007049) (lf 119309428007049)) (node (lf 98531217821732469624815622) (lf 1130485978969063432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 7969822176946659196936) (lf 7047258149) (lf 7047258149)) (node (lf 3457359) (lf 140750776483872) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617319431) (lf 900827138058944536) (lf 7674674288259443916838) (lf 2617319431)) (node (lf 1035927981061849222) (lf 963856087935991836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707800064226900869260) (lf 118757658394656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2105553) (lf 1153035863212032012) (lf 2105553) (lf 2105553))) (node (node (lf 9961448981879698046982) (lf 10939121704) (lf 9002902928456405270596) (lf 9961448981879698046982)) (node (lf 1499191) (lf 9298167906335885885470) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 936857584546742342) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 6789077440436839301140) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615582834823) (lf 1008906378532118582) (lf 1153052360986968152) (lf 100615582834823)) (node (lf 2056363) (lf 963870381587218478) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 7674512142180183867400) (lf 14832738461) (lf 14832738461)) (node (lf 3457321) (lf 9002983967960930648086) (lf 3457321) (lf 3457321))) (node (node (lf 51129505521685) (lf 810731499300421656) (lf 51129505521685) (lf 51129505521685)) (node (lf 57730333745223) (lf 1107960283042897928) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 9002902895471056437256) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 1099005860212703264) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355901063) (lf 89620666974236) (lf 1153040263003439142) (lf 13355901063)) (node (lf 7181033515) (lf 8265042150715703230492) (lf 7181033515) (lf 7181033515)) (node (lf 6510223437) (lf 891802896575283236) (lf 6510223437) (lf 6510223437)) (node (lf 139104664461493) (lf 1044913185855111182) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422724115) (lf 100066497314860) (lf 9003074065242245660740) (lf 3422724115)) (node (lf 105015642742935) (lf 918833285130780712) (lf 105015642742935) (lf 105015642742935)) (node (lf 794713) (lf 1130538760359821392) (lf 794713) (lf 794713)) (node (lf 3293443) (lf 7305649324896429572116) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 963882483530252364) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 7527172400960118521908) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474265) (lf 738665108095631368) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359031) (lf 972868784883023904) (lf 3359031) (lf 3359031))) (node (node (lf 18144022421519) (lf 7896017195049270280216) (lf 18144022421519) (lf 18144022421519)) (node (lf 128106595147973) (lf 1130534357749841932) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1153049057083326472) (lf 16040911047) (lf 16040911047)) (node (lf 3178857) (lf 8707610890496253411364) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155659) (lf 3244397) (lf 7674674287159932289060) (lf 155659)) (node (lf 855771350710796430) (lf 8264961083723387158552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 128107668906183) (lf 1130494775464869902) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 1153052355618258952) (lf 1908841) (lf 1908841))) (node (node (lf 9740061028098481635332) (lf 89620667023388) (lf 8781713119864653971494) (lf 9740061028098481635332)) (node (lf 11068532865973856059428) (lf 8265105201110486532124) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14027432137) (lf 1130533259848810532) (lf 14027432137) (lf 14027432137)) (node (lf 138554908639412) (lf 6125057700878335901710) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10134659219) (lf 112163272884268) (lf 1153056757691367492) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 918834384642424872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 1130537661385048152) (lf 6510288921) (lf 6510288921)) (node (lf 3178761) (lf 7969741118750436147220) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 1135019267223158860) (lf 18143619768329) (lf 18143619768329)) (node (lf 21475328056) (lf 8265105214304626065460) (lf 21475328056) (lf 21475328056)) (node (lf 1153045214564942040) (lf 936823494652723208) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473723) (lf 1107976775717404704) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3473789) (lf 8707755005684329529380) (lf 1597587)) (node (lf 319523) (lf 6715326497336932417564) (lf 319523) (lf 319523)) (node (lf 8560262142083443769480) (lf 1130517865612050452) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944442740780) (lf 1107962482066194444) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 2885787659) (lf 1008913529384468508) (lf 9076689898154307928120) (lf 2885787659)) (node (lf 1482805) (lf 963857187447603230) (lf 1482805) (lf 1482805)) (node (lf 7852499013) (lf 1130511270958104632) (lf 7852499013) (lf 7852499013)) (node (lf 135805122822326) (lf 8707610878401625505806) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 99516339626131) (lf 117660831105070) (lf 1153052359779008582) (lf 99516339626131)) (node (lf 3825541145) (lf 138546786975788) (lf 3825541145) (lf 3825541145)) (node (lf 1827037) (lf 140754334629998) (lf 1827037) (lf 1827037)) (node (lf 3408153) (lf 8781623037976501747732) (lf 3408153) (lf 3408153))) (node (node (lf 84628054252200188107210772) (lf 6641530511643681980440) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 5167947781) (lf 8265105225299742343240) (lf 5167947781) (lf 5167947781)) (node (lf 1892515) (lf 6789149491433807593480) (lf 1892515) (lf 1892515)) (node (lf 3162439) (lf 1062957271447273504) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 878288798956634136) (lf 9076770951952484466724) (lf 13221568645)) (node (lf 1026919682161262724) (lf 810733698323677212) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939109294114947084) (lf 137999715434528) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248936145) (lf 8707691942095406694412) (lf 17248936145) (lf 17248936145))) (node (node (lf 13758472331) (lf 918841536971112478) (lf 8781695115361749106744) (lf 13758472331)) (node (lf 101716973625493) (lf 8264961087021922041886) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 1130517868833275972) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693417238545760312) (lf 8781623034677966864398) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 47832447000599) (lf 1008913530995081268) (lf 1153055658985029712) (lf 47832447000599)) (node (lf 1548467) (lf 1135019264605519916) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 6124958618387998687240) (lf 6510321693) (lf 6510321693)) (node (lf 3211553) (lf 7674584207470803320854) (lf 3211553) (lf 3211553))) (node (node (lf 972878684850651272) (lf 9297870665461944008728) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1035937878814244998) (lf 882790748243132424) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 1153022668803866632) (lf 6778560549) (lf 6778560549)) (node (lf 3375445) (lf 1098992666072973344) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617434119) (lf 963853888912908312) (lf 1153022670817132582) (lf 2617434119)) (node (lf 57728185999399) (lf 7527082315773431414812) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436432399) (lf 134150821412896) (lf 5436432399) (lf 5436432399)) (node (lf 16443662547) (lf 9076861010750892507148) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171597) (lf 109964249595944) (lf 8707800059272789360708) (lf 1171597)) (node (lf 65424633258023) (lf 117653515894824) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 1130534361642156102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25636552814) (lf 1153003977911222292) (lf 25636552814) (lf 25636552814))) (node (node (lf 118209782145171) (lf 918844280247222339) (lf 1153055660595642472) (lf 118209782145171)) (node (lf 499757) (lf 1008916274136809518) (lf 499757) (lf 499757)) (node (lf 123160269340830) (lf 675614713043927048) (lf 123160269340830) (lf 123160269340830)) (node (lf 3506477) (lf 828752495148040224) (lf 3506477) (lf 3506477))) (node (node (lf 85837127663781805736280084) (lf 1134990677302935576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535120437257) (lf 1130484879725854732) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 9002947931467330224136) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 1108015258624950304) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 8781478931584518651940) (lf 1138821)) (node (lf 8191210140077751713934) (lf 8265042148516679974936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035269) (lf 1130517865209397262) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 1152999579327774732) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9740205152083657170950) (lf 819744752848519196) (lf 1153052357631524902) (lf 9740205152083657170950)) (node (lf 61026049777679) (lf 86864505929758) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 140754334023716) (lf 15101206729) (lf 15101206729)) (node (lf 7986896951) (lf 7674584203072756809742) (lf 7986896951) (lf 7986896951))) (node (node (lf 7748434236364146507923) (lf 123156241842220) (lf 9002947965552190685254) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 963880277192015912) (lf 3825655861) (lf 3825655861)) (node (lf 119311441666201) (lf 1130533264412213352) (lf 119311441666201) (lf 119311441666201)) (node (lf 3326217) (lf 9002839851673342902292) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 1008923970718318659) (lf 48929945346057) (lf 48929945346057)) (node (lf 1597507) (lf 7896107283534492270646) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 1098953083653980168) (lf 876645) (lf 876645)) (node (lf 3375425) (lf 936849882931986464) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1153030367264423972) (lf 1409359877)) (node (lf 1368227) (lf 8264852999531353325596) (lf 1368227) (lf 1368227)) (node (lf 614411) (lf 1130534358286712852) (lf 614411) (lf 614411)) (node (lf 1135037413930598604) (lf 7674584201973245181964) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7453250302387237781643) (lf 89620801191966) (lf 8707800052675719594040) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 918821190502826014) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544200349672228290580) (lf 1130522266074546232) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 7986913337) (lf 9002839848374808018958) (lf 7986913337) (lf 7986913337))) (node (node (lf 99516339626117) (lf 123158389325870) (lf 8707836094666878156880) (lf 99516339626117)) (node (lf 101717107974297) (lf 1008905279020367916) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 140754334695542) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 1153055654958497812) (lf 3391773) (lf 3391773))) (node (node (lf 119307280507029) (lf 7895909108658213191704) (lf 119307280507029) (lf 119307280507029)) (node (lf 1026932878649893058) (lf 9298122895628379537484) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990851) (lf 8560036922513145774088) (lf 1990851) (lf 1990851)) (node (lf 3342663) (lf 936857579513495584) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 83567380365336) (lf 9003056033251550101540) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 963856087935975452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871693) (lf 107762541953056) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941737) (lf 1153029266142167052) (lf 1941737) (lf 1941737))) (node (node (lf 13758603405) (lf 1008895937332641822) (lf 9076861034940148318264) (lf 13758603405)) (node (lf 134702322458773) (lf 8265042151815214858270) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 1130533261996294212) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 1153049057485979662) (lf 2072701) (lf 2072701))) (node (node (lf 84023517546404981246148614) (lf 900819991971561526) (lf 9003056061838852423768) (lf 84023517546404981246148614)) (node (lf 1564851) (lf 819754091852234798) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 5534689829625983565832) (lf 8389369933) (lf 8389369933)) (node (lf 3227941) (lf 8560036930209727168534) (lf 3227941) (lf 3227941))) (node (node (lf 221195) (lf 819738698689347608) (lf 221195) (lf 221195)) (node (lf 44535120453701) (lf 936833943771676680) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 8560172030501967134728) (lf 15638241445) (lf 15638241445)) (node (lf 3490133) (lf 1062968266563715104) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10134560903) (lf 1008913529116033048) (lf 8707800042780114944038) (lf 10134560903)) (node (lf 57727112224777) (lf 7379517370382741323804) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449698375) (lf 138005219033120) (lf 7449698375) (lf 7449698375)) (node (lf 8389566579) (lf 6051198666989325418510) (lf 8389566579) (lf 8389566579))) (node (node (lf 1155209) (lf 123156241842216) (lf 8560262135479863541828) (lf 1155209)) (node (lf 11437512781245968695318) (lf 109955994992680) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 729175) (lf 140754334302278) (lf 729175) (lf 729175)) (node (lf 17249050849) (lf 972858889278324756) (lf 17249050849) (lf 17249050849))) (node (node (lf 118209782145159) (lf 963880284506996808) (lf 9076897092324469669996) (lf 118209782145159)) (node (lf 4094074909) (lf 1135019264605519918) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401323098144) (lf 7674521149379438624776) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3506479) (lf 1062939679260966944) (lf 3506479) (lf 3506479))) (node (node (lf 121506572181645) (lf 918817891967942680) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333810761) (lf 1130511268005314572) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 8707836055084459556872) (lf 7986798631) (lf 7986798631)) (node (lf 3514795) (lf 140753863868448) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 7305793448880598712356) (lf 1138823)) (node (lf 6509830175) (lf 9298077831044803428376) (lf 6509830175) (lf 6509830175)) (node (lf 128106595131529) (lf 1130537656418992142) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 1153002877862707212) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187370119) (lf 900827138327379996) (lf 9002893914660080746552) (lf 110511187370119)) (node (lf 1360147563759845390) (lf 918821190502776862) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 712787) (lf 1130517866820010022) (lf 712787) (lf 712787)) (node (lf 7986667575) (lf 8781388847497343172622) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 138546787147820) (lf 8781623065464292442182) (lf 29139004497941)) (node (lf 3825655833) (lf 1008918473160097832) (lf 3825655833) (lf 3825655833)) (node (lf 123159866687640) (lf 140754334580840) (lf 123159866687640) (lf 123159866687640)) (node (lf 3260685) (lf 8560172037099036901396) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233365) (lf 1135024766928781398) (lf 48930482233365) (lf 48930482233365)) (node (lf 680003) (lf 8265060179407863906358) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 6789140484234552836104) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 1071957873766367264) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 8781587017975575740452) (lf 2483134469)) (node (lf 29140078370853) (lf 810733698323644444) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 140754333892628) (lf 1679437) (lf 1679437)) (node (lf 909359) (lf 1153011673955860492) (lf 909359) (lf 909359))) (node (node (lf 24740957888517) (lf 89620801241118) (lf 1153035866164822072) (lf 24740957888517)) (node (lf 93089501971846011145191444) (lf 7379508364282998194206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262711091220) (lf 1130537659237564472) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 7852597337) (lf 7969885230639977381902) (lf 7852597337) (lf 7852597337))) (node (node (lf 810731505810817156) (lf 900818892459933748) (lf 8707908152260916215888) (lf 810731505810817156)) (node (lf 12416630936) (lf 1008906378532012076) (lf 12416630936) (lf 12416630936)) (node (lf 1728715) (lf 6789032397843495747592) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 1044917583901622294) (lf 3522845) (lf 3522845))) (node (node (lf 101715094446217) (lf 711652306961285144) (lf 101715094446217) (lf 101715094446217)) (node (lf 1026932878448541828) (lf 1130480481410842632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 1153012773199069192) (lf 7315726437) (lf 7315726437)) (node (lf 3457357) (lf 1071965570347876384) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 810737553325326360) (lf 1153051257985663012) (lf 1105927)) (node (lf 126456052375714) (lf 819740897712652316) (lf 126456052375714) (lf 126456052375714)) (node (lf 130305886822541) (lf 114359611818016) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248886993) (lf 8560226075896518934540) (lf 17248886993) (lf 17248886993))) (node (node (lf 2080497675) (lf 1134993975838007326) (lf 7674737355146901635140) (lf 2080497675)) (node (lf 9002839869819446395028) (lf 9298077834343338311710) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 140750642249755) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088509751603462204) (lf 1153052356020912142) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 87421443301511) (lf 963877534855512118) (lf 9076861052532334362712) (lf 87421443301511)) (node (lf 1466539) (lf 1135006070465789998) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 6789068426640514777096) (lf 16980386013) (lf 16980386013)) (node (lf 3260711) (lf 9076680872263355498518) (lf 3260711) (lf 3260711))) (node (node (lf 1269899) (lf 1008889885857480728) (lf 1269899) (lf 1269899)) (node (lf 48933703852103) (lf 1130533257969762312) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 7969885227341442498568) (lf 16443547845) (lf 16443547845)) (node (lf 3424599) (lf 140751984590880) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 734173611149213724) (lf 8560262118987189125158) (lf 11208351879)) (node (lf 10920940896786378424328) (lf 9297978754052024352796) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1504262753647902734) (lf 1130494776941264932) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 958517) (lf 747675606019473422) (lf 958517) (lf 958517))) (node (node (lf 114358739894408) (lf 138551552344104) (lf 9003056050843736145988) (lf 114358739894408)) (node (lf 135802102669479) (lf 138546786975784) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 1130534362313244752) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 1107966880112705556) (lf 3195139) (lf 3195139))) (node (node (lf 7896026202252887867526) (lf 1135017070347386952) (lf 1153056760912593012) (lf 7896026202252887867526)) (node (lf 8389107741) (lf 7896026217641687826484) (lf 8389107741) (lf 8389107741)) (node (lf 141302345490649) (lf 8781325793804024987656) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 140748494503968) (lf 3391797) (lf 3391797))) (node (node (lf 990895282651873420) (lf 6715425574329711493144) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 99135754527523827993837576) (lf 1130522263121756172) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257863) (lf 8781695088973470040072) (lf 15638257863) (lf 15638257863)) (node (lf 3260771) (lf 7674593222366639472676) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 9076680879959936892964) (lf 1204363)) (node (lf 6509830169) (lf 711654505716105244) (lf 6509830169) (lf 6509830169)) (node (lf 8560262142083443769540) (lf 1130494775867523092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792233005) (lf 936825693675978764) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490135177) (lf 963856087936163868) (lf 7969885253729721565240) (lf 13490135177)) (node (lf 12282405043) (lf 810734797835304990) (lf 12282405043) (lf 12282405043)) (node (lf 7852417045) (lf 1130534359494672422) (lf 7852417045) (lf 7852417045)) (node (lf 135805928259798) (lf 6789149494732342476814) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3556941829) (lf 109962102112302) (lf 1153049061244076102) (lf 3556941829)) (node (lf 3825639449) (lf 98959536537644) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 1130538762238869612) (lf 761939) (lf 761939)) (node (lf 3277077) (lf 8560226080294565445652) (lf 3277077) (lf 3277077))) (node (node (lf 31338296188937) (lf 5829873772398985314328) (lf 31338296188937) (lf 31338296188937)) (node (lf 1728707) (lf 9298167919530025418806) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 8707601867903835865096) (lf 1876131) (lf 1876131)) (node (lf 3195205) (lf 891820483057057824) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 734172511369134104) (lf 8560262117887677497380) (lf 4630814725)) (node (lf 98967120789636) (lf 963856087935942684) (lf 98967120789636) (lf 98967120789636)) (node (lf 59928820162573) (lf 1130522263792844822) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958125) (lf 1153012773467504652) (lf 1958125) (lf 1958125))) (node (node (lf 9887797112474035109892) (lf 900806791725080606) (lf 9002983986652628320312) (lf 9887797112474035109892)) (node (lf 134702322573477) (lf 9297969747952281223198) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 891820488761327684) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862825560) (lf 8560226076996030562318) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 17044108140563) (lf 963869282075697204) (lf 9003074071839315427408) (lf 17044108140563)) (node (lf 499739) (lf 1008916274136809516) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 9076428662987640897544) (lf 1810525) (lf 1810525)) (node (lf 3473695) (lf 140747554947094) (lf 3473695) (lf 3473695))) (node (node (lf 828746454143238280) (lf 7379409281792660979736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 118210990497927) (lf 137997836353544) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 8560117987306438590472) (lf 7315693637) (lf 7315693637)) (node (lf 3539279) (lf 972891874627551264) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764803079) (lf 918823944382414872) (lf 7969822193439333613606) (lf 4764803079)) (node (lf 31338833174565) (lf 1008892084880785436) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132620) (lf 138003205521440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153052362330144976) (lf 8707836057283482812428) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10671480971) (lf 98966985670696) (lf 9076689904751377694788) (lf 10671480971)) (node (lf 31339772796967) (lf 3087368232) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 1130517868967493702) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345000124) (lf 7674521155976508391444) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118207768879239) (lf 1008913531129298998) (lf 9076897081329353392216) (lf 118207768879239)) (node (lf 2056347) (lf 1008906378532012078) (lf 2056347) (lf 2056347)) (node (lf 16980353181) (lf 7969660047360073564168) (lf 16980353181) (lf 16980353181)) (node (lf 3375405) (lf 9076770944255903072278) (lf 3375405) (lf 3375405))) (node (node (lf 33537319477261) (lf 900803493190008856) (lf 33537319477261) (lf 33537319477261)) (node (lf 48933166964745) (lf 1130538755527983112) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 1153030365385375752) (lf 7449944167) (lf 7449944167)) (node (lf 3440987) (lf 1108013059601661984) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13356032135) (lf 107212853018652) (lf 8707908129171172032550) (lf 13356032135)) (node (lf 128654337392778) (lf 9298059818845317169180) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510223433) (lf 1130512369127571492) (lf 6510223433) (lf 6510223433)) (node (lf 138554908754148) (lf 1062927584633028622) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570207763) (lf 109962102112300) (lf 9076861041537218084932) (lf 5570207763)) (node (lf 135801968320663) (lf 963869282075574312) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288921) (lf 140754334384208) (lf 6510288921) (lf 6510288921)) (node (lf 3449251) (lf 7674584206371291693076) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768341) (lf 1008918473160097827) (lf 18143619768341) (lf 18143619768341)) (node (lf 138551150149788) (lf 7896107282434980642868) (lf 138551150149788) (lf 138551150149788)) (node (lf 141302345474257) (lf 747672307484590088) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408183) (lf 1044926379994693664) (lf 3408183) (lf 3408183))) (node (node (lf 1288047087694594070) (lf 8264952076524132401176) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 110514274869385) (lf 1130537656284774412) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 8781713103371979554824) (lf 16040911015) (lf 16040911015)) (node (lf 3211625) (lf 8781397866791225835556) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p33267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bb60da8336a4ff089c02e80918bde49fa047c08f0002024212dc2f704b5484e0d69212a5c30e64970526d8cca1b6433f5033a5da40ca3cfd26d0f3d4bb632c903ca5d708bc12c52e988e63a3a973d03925cb199434f52e180a24b82971c2270be2093a911c5f924454b8620983b4a5bf067c7b55281a5020ef296ec00d003a465a96dc2690bca063c04692d98e1e1e34401860aa5af47a43d452d5801a0064969c2cb026d4a8e113818905c2099c0a592a3049d4b463f38758a59f14cc22c52cd8b5218e2273c5a90cfd1396272853109cd4b2e03f91f4a59319942eb85b2a58f175c92e52c58732465a961c05b029e000c04652c1830e3daa95fc2eb254d4af635e86b7200e0b2c81c52bb87260ef40a692a10f554ae62f684c707794ade04692b58fce1c32959c1b300de0282184c60100e60f22183c307069e0c22958c06103fa0532957c5cb0c1d4ab603080a5001549161129244a54f089c95352ab89aa0f220b8c011001a05c2954c22704ca0934938808ca54f1794033824ea54b0e6c1e152a38eae4a86405872485b701e41e342d785b60d1c16b529f8ac216128f3c07f23cd4a760ad856509c54a6e26983c2a5330dac1b2836716613e460bc8ee903363e420bcc199034a3bba0bac179003205d294bd29725323db41358f92a53309bc1388f66a52f362c6c0826d1af91a1e116804b047d1a0e343859b0d054a5600f80c923394a4e2ab848f25231bbc2c4528f904e1d964068764848f176c123434b8bae1a02106c34b068a158c106425d87020972946c10702e508ee1128037050208ea353c107026d1a8e36486f08b1b1a8c2d186a6821b074c086853c8b171634293858a8f1720e41a1879b0f154a2e4198781902e1e02944c3990b360eda943c3990bae0eda942c6a10d3e0bfc27041f783a207da941c5630b094a06934808ea4ff0b8c127527d803616ca93dc02d006e368a8afc3990766003c21a50d1a1a21ae435b90c0a1a3434435e915ea4f30e4c03583bca4ef1abc35690b8a4eb01440995273844e061c1758087049e49c68ca8706a4df022c3a6c74d24db2074384526ba32a1ff23e1c7e70f8549a63d3881b0e0d20b6416882f0f8d499e1f983d91799499665b82af1865498e3398c32a4c312b492fc8250f97205c3e5525d8732105402383b48cd716cc365866b0a79496e1c982270ea61e9c127869707794966005874b10361bca92bc3690711495641288158d821bfe37f881487530e441d4525390361e9a928c2e31609493e112823aa49b28a410989aa9dbb064c0c3819f1db9491e3659246a4970e442dd83e50751492638a874ea48f199c29e5245855e16f401d823ca487041c0995241885a150c22251998702466291cd2390add07fe0e5814303fd48fe0e580db040148f61ba861f0da948ee2b89239871648de3f687ef0f2d082e0e9820aa46b150427d856c8dc313348f0873c8277156c3704135826a004409d4007800e000c21e80bea46708b402285d905920912918c051076148be384922d80161be637c86f6a45715c4914c6eb244f45fc3f44729902e1ca2912c5cd075d488e11782f504b548862de823aa4070e6c901521f89a60f2290ec22f0bf2096290dc6010cca0be43525219853e0c0a90bc051026d48561b5838aa26744cc85590ad0d6242d2899d133225a1ad489d51338d7a1acc8995213820e05da903c39b240d48461fe92048e3b207438e520f8bb6014c1d9520d903a1d32905c6650d4948261538334a40f135420083c48807100c902c5f723f5480e26a84010791480626986a483af00a4057c1d7015d47fe2208b0ca3fb0e6c1e251fb87360f1a8fac39b23f5464600f817a8e7347d439c473f8e021cfa3ded1910f7947ee30283c6a3f3180c12d51f7845e0972242c4850b0947d641787e8a3e718041e5c39b079547c61cd860507951c5640787148e3f202c38f4807901e201a8f7c5570ab22a123bdc55508b51c16382877aa3db155c1bd91eb8d921b828f4c81d0f3d479e302825a8fa720bc3e947018e021ef23b0c8230ec1479641087eaa3c71f4c417881e8fb31fbc3ec51e18dfe1f5a8ecc1d123b1477e2ad8460a3bb1de440b8730a3b7056c0e251d98abe47528ebc79f103a1ffa8eac37d03ed474e33a83710da547468bf86e8a39f1de440b8824a39b165c35051cb846e3d9a8e4c7031051471e2fd86a0a38b1ba48e1d17f103d46e61b791b8a3830e1c19d82eea37f08c41198360a37b0e2439a86eaa3771ab43558fcca373154c33a86d2a36f468c1c451b58f221cbe411872ea367468c1c351b186d60d9c5a0410d821a082a8d7c7910eef208c3bb51ad873a0e7c29e51ab89de125c25851a9892e13328d3c36b06d229fa8d2c1c90aa6079a368c3210cea0e1c36891a390421e428d0ca29137e2adc8cfc379025607d28cec1f703e60de409b519b8aa61b4a8ccc1d302b2082a8cbc5d70769465640d8752a3271e3c1c347f390720e1c3ccc7050f311dc638287708deb1bd43f98594a323203441a518f8dd6463614a918b906a1db6406876c8ed320bc3b45189820e00a28c3c1d3041920864118820a30b1e3c8c1c82f0e71460641b87418fde1d028bfc82f10591cd6416882f0f1d1c0e3818734a2fb16a42cc837d0abe07d4371812b0d0907d60e881f4a2f707242a38369043a079a8bcc1cb03fd) (ReplayFast.packedGroup 6 0x1eac4058725098e08bc3038c8110d22834211805104b209542cb82dd076e053c07c802902660f0e2ae9294829b40841e1814d0dee40ea0a6d0331b32093c1348ff700ee3a3c0c083e1098e053237bd0331b32093c1348ff7045e09c492d9006878736640c080fb206640841f08393049e09a47fb822f04e2401c12d903b2572131c3d5880b0e4a0ed60a782dd04a9096e117825a849f3664819824f079a0fb41f083f5203240848188399076a015c02e805b1fee3d1c30292aa876b3664819824f07da40641cc83f520620f8481083cd0dee01441da85970bae40e41e184d3266d1bde6cc9033049e0fb480c83f520620f8481083cd0dee13541cc93428def366477f802f2066093c1fa903107c240841e68f4701f606043c184b909a640ec37b814f0e4a202c3ab92a725963fda3c1d0331b32093c1fa903107c240841f69019079a200c81d903500fe3fdc3c192bea06b40cc6cc824f07c240841e683ed20320e641e248038732180494d47c9895a1c363f5870b90461f22127cd9910063fdc02e88031fee4a048ea870d049e40c46cc84b920661ac435b903b207240f426e8f470e163bfc99990190b7600cc96d4803a502475412791e720611c2e332903326921c2c38782dd0f1a471c40190370bbe128c80c926d206a16dc305526d8bae49b2940d1d50e1a12e412790311b3240cc81083930bc6017c1de87a710361c1c35b903926923bfc81986b120764ccc80c80330a060232909d1b507091c368ea824f2062366481986b10d6e40ec81c903d0cca4a047fb85e500ba1c347a382f92416471c3009037204211cc747807524263bfc9a4870f0f1a200c30585b70ca640d2386d0330d6240ec35b903925023fdc02e818f0e1a4d240468eff00664ccc80c470da0664a047fb85e50e1e1c343c687e70f5e1d6495382dd2416180481092c387264d1a940c60305ee482a8eac24f232f4d14818475380fe47c237bc2dd05d64c5c7fb424fa066366412784b90dee134c81d84d51e8e4bcc7fb92bf05d61d4c3ab881b10161c1c39292c12585093e37b8d9925024cf412793051e8e4a046cc90331902465c81d86ab207a40e497781b5020e0b2c28b8137026a1a0c2be804923a9465e12786f7260a3d1c03e92811b320be4978934e849f1bdc9828f4700fa4a040da90330e1e1c3497d878d0fce3fdc4018759044e179412782dd02ee0044985903b073640cc3559039266a40641fd9196a66b40cc998c5bb0c154c2e03e92131dfe1804994920b07f640e42559018a60b366498292c1269d4c16819870d0fce1d6497d8ff7257e4cd495352fb8dee4bce117807f0c0a0962940d281200d4b9e113824ea5034a0437b52df844e17949825281a0661acc81d860125cd1bde6cc902100be4b7c81985e307261bdc25c83bd0f4e206c38392fb0f5a1f9c3ac928109ae4d3c81d86ab20724cbc7fb8227049e0b749798334a5033d1c6cc90210dee12e496090330bc60e4c6cc805f25014bee0be81bb25f5496e17b860304ad1bde81092df26163d1c0da86f72076366402f90330bc6181c3559039265e3fdc92d881b0e0e4d3c7b581931dfe0b2c0838519242e108a997c2f5066d4c2e37b903b20424b7c6cc805f07264ae426387a710361c1c960808d13aa00bc0dd8efe8def408496f86f705f21632978d21325e11bde81092df0dee3fdc7a38d9925823d1c9a790330e1a1f9c3ac9331254d4b7e9978ff7200e366402f92df0e1a4c2c3f3903b0eb2024296fd0071b324b7c9a7c08f1b314c2e81985e30e1e1e34401930aa65f401c819932f2066178c1c98d9900be4d3c25c83bd0f4e206c383900709ae4d447a3534fa00e40cc997934f200d4d460c6808ea3f301ec11782ff23f14d3e30192e7a0661ae4973534da69640ca9a2d34520651c2e02d93490e164c3299dc22f2675479e819822f23ce0bdc9a5c6b120754d26017819b01194d1e25f83bca68b1af4803534380fa0f129a0c1bb0a314cf602e933d045e3fda99fc5250faf1f5c40b87dea67b017402d8ff71e8e4cee17a91e6a67301e41e553378d5640ea99ad33120754cce33285d725e94cc616e858c84b7180c12d532f8d6640ea985d0330c161ae42da85b720724c2c81e532d8c061a7a977ceff005e4bbc046530d81f606140a744db836e4c3226cc4db09b14cae1e691faa5ff01f497f5329873601f426e83c8a64f17dc1e3c39b00e60f1a992c0e91d1d1c6640d8718a647007c071532183724c3602180a0a5c3173497047838ea6206c38380868e4320bc3c183428e171c94405870a829b00bc07d814d01111bde17b858c8b2712fc986414d8e0e206c390870f0f1a1ebc384881d0dee0e4c1de814d0b26035c005530d87264c3298fc37b05a14c3613285f1261a4c7617092e2a6330e6c98c531b873617dc98cc40b078d4c5e11791e6a62b06ac05053139dfe05fc7b553119dfe38bc6408f6b03b626ac0f985590a394c3e1cc83b4a61b4b441de52e981d24ba2985d26d20694c260fe8a94a5ef105c97b530790361c82982c2e1049d4bf61cc804d25f902461138090a6071844311530181f6053a97fc5f70736101c95552d1a5a21eb297ec4570765136626c853ca5f702340178efea43f0e6c2fa8407243d1fd640e87f50b294be62fb83fd25ef173430752f585961a12979c2cb25e33bfc977c1931ed5)) (q (ReplayFast.packedGroup 6 0x3fc07e800701ba07940f1828d20794b46379879ca593026490d52bd80de4af2960c06f23f94afe8eb9330a57b47f494dd29b204a0f9480b52bb87de0f8c80e521b80de47f490d8003014206c4744846b20094ae680583d920094ac674983d91d194ab681586ab20594aae74983e51d154aa674883ef1d254a8e968903aa437000c90d806f23fa4a8a953c43d24954a8e73a846b1ed14a6e1ec83cf2039409e21b843d087e405c81392898ba60eca942cf6d07b23da290dc06f23fa4acc05081ab24da000c0779203243549de32c858aa3cf0c3416b8efd1c5a479c81552218c8a3a5a90dd1fd000648848f78e972435488600192211fea40948118efd1c5a099c2b581db24e72c449078a3aa4db000c41792038c8a480a922c0c5005149061c092318ac6461a912c55906f207da911d30f0bae3a62910c46b1d221af4749521ba0461af4812520f8ab207ca901d2031d2f11ac2348e96a40f000c28c882ea4073a34814c46d205120be417902307b240fa8f7c5ff25d5479e0ed82b314c946768ce9023079e406a8cec3e307ae405a8bec9c5042226c2417c3ef07ae4092411c605079120762fb83c89037180c942481780b649ca407c5e52545203602e92a89017085c91c47fb83a246722c9c06b0b251fe600892888fef1b348be43c587320f123f7c1bb25a51fb61cc92c88fcf0e4c95c47e580d64c723f1c6ab24ed1f86112922082f3067c0bc479b88fa49020f3c1c903cd08060e58200847b089411e41e9839207a20f5c1c903d5080e0e5820284a3089c12843bd87260ef2126c22704991d0e3cd87428e6f1e6c39b47858fde1e12082c7ef02091f3e3f787ec8f731fbc3e7478d8fde1ee2395c7ef0e551c3e3c6870e8dfb1f9c37e47ad8fce1eb23dbc80d0f6d1d76406875c8ef3205c3bc477390461dca37dc8230df51ece41187b28f0f20bc3c3477d905e1df214ec80b05391d2640587488f83203c3e04713903a1c4a379c81b0de516563fd85948fbf1fe42ca47dd8fee1652292c7e50a491f6e3ef85248f131f8429247878fb614923c2c7e30a491dce3ee852486871e241a1471b8f0e0d0a37dc78506850a763b9829c820b1c6c082400b8df6002a379c6f300151bf637e800aa33717f495251978ab24a0a81dc06b25c50c261cd830885b70e6c16d425d845e0972123c22d048d08ee2e0823a82771b2409d503984da491281bc399246140ce03e9206a0630e64912427f80fa480a0eac55523dd043e0ea810e846308c413f4257845e095a21ac39d0869408610b917883e307440f841f383a207ca0fcc1d103f109161168244848308b41204243845a090a12ac22f04a90ec61cc83b0876f0e641db46df8d921b7a36ec6c90db91b6e36486da87930e6c1e442a584660a9224ec39f093908fe116823e8413074c104420f83a6083a103c1d3040d1b8e36486e2a0330ddc8cd43b387320eca1d7c399075d401e30093289fef01ec9114f4780ee487277fc399241d1be6032806b1d0d0f1622a83b284b300a42d282588007000c810415182a200a2001c0030df201bc1cd8eff2062102426a83c49dff1be481986bd0d621adc803903b2072137490d4e2f820e4b4a37cce2f00061be40389021232e18149954e2f800638bc81886f900e24084302840923f538be00186f9206e4d323c1c3ff23f51be67a38ff70f0638bc77f926d0df2479c8184e2fa042000c71783ff20321be42519030a4db000c04f8e2ea07b14941a1903d0fc53dae30091fa9c5f408437c9031000601cc8fd90330c024d2a37cc003204201cc20486f90006136c98946f980064c940018067204249ac81d82eb044e000c0de9021081201cc26d80a101de3bfc01580471ed638bc07d901903fa0e440a592ad0df21c8a3c1d033200e49b43c15197a32e3d1c001902100e6102493681bd264203bc77f8f6b02fe4c4294ac073250317f48fd526da066000c810926b20761acc803526b88120e6c2698308a4b70be419b51e7a0661af495e8339200d47562e992fca07b1fbc3c4503780e2096a810d021207a000c9748649206d1d6e3c6875aa38f099c96f5035820e490c01480cf0aba10cc22f42f185e20d82747c1db017d36662fd869e990349ac30547d7808e105495947a7845e0bd412a47838d7a40c2392c5250fae133237bc60325d5093e98387fc800740cc6cc824f04e2401c001805f267a40821dac60525d5053616281bb0671000e6cc9033049e09a47fb92f32066366412782691fee08bc138900700061bdc7a340039b324b0481990210bc60e4c6cc83e1029a12e41de87ab10161c943d3881b0e0e093c1348ff7076a01dc747808900061e0a1dad0332042178c1c98d9907c2053425c83bd0f56202c392824f04d23fdc1178c8100060ed2640cd99206640842f1839307c2053425c83bd10071e9c40d870701111e0e9588f6a829b40cc6cc824f04d23fdc1178271200e053437bc2f500f609520a6d0331b3240841f085e30726093c1348ff71e8e1bdc03b8e8f029a40c40c784bf077a1e9c7b5881b03fa1c1c95d8003011105368198f47029a3bfc6cc824f04e2401c37b81bb25aa40e41348ff7266e1d5e117925a8def3d1c8198d99049e09a47fb8271200e096c81d86f70d6240c237bcd9925823664819824f04e2401c0a68eff037640841c983e104d23fdc12d903b2572) (ReplayFast.packedGroup 6 0x10403891f080830374020800301fa3a4420484c281fb037473a8e870082000c2b580fd1d1a1be407f8e8902ea077c73984bf0316286495e89c3067208444d780ef2449077e38880ff1d121ac492d8e9a82eb17c41e681b1036e39cc73784bf077a1eac950930d05ba0bac2528e9b1d32482c2fd8e9681ff1af474986591d3903f6020840b00e63a4c35891f31d35037602080dd0816488206ec00308d6037207cc43b2495037607c81df0082000c0f180fd01fe10248128c7b1ed23d1423380dd01de38b206ec1fd00c6037207fd02300e6382a07cc1df0082000c077846b01f203f67fa84091ff103e60f183910742078403781e5081240947169027014a00e403280ff02ea03e413380fd02ee401402182f90fde4ab20f2ce0b2045078e0f184091b31078e81183ff203507861e681b3036240fc7fc902920121ae42f280630d66411482381e3208611cc1479023049a0ffc8ca8c052035077e020800309d61e8c0ef83a1083e01cc23681e507961ac430085fd20b1077e275804103be107c80e80730d6247cc80f41df8082000c1ff90250d621adc816902b03c631f2081c03d014a10f474740dd814a0c24032879d0f42040c08087190e2a0374003828d03be078481e40658722018c1138064a33b155c36d417580c6089c0fd80db02e605d407c82dd0dfa1d6412850178e5e45ea7a1c34903ed3a2e03391c69c1711b41e585fd2085366620a9016980b1ff4998471f8aaa116207fc22708d603fc1c8901681ff0294031902708d6405c01c80fe83cb11b41e585fd209903fe184879d232a1bcc97380f905ba05da032c0a500724672020c041000603fc038882303c9010607f8071243a03fc038882300ca000c050802b008e0104021846b204a405c7168309087a02943d08715257202fa184c039254d078e3328d9881ff1c7c960871f1d2603fc73981e300ca000c18484c39d1a3a5c3248e9c861301cc1848e9b0d663a2407784db0142382c73780471cea3a2c0bf81db087a26ac2618a0a8e3f019478181e301fe000c2358f451fea3da40fe871f180a062c28c9022980b26fc4f6820704960e04501471f980a1c7c4e88b0f028a2a52602c9d1161e051c58241e39e86301400192ab1c623a340f192f70be63a5a955d2b11d264aac18492c71d361aac74c5285868a0c2a936c0470b9a0eca7a1cf431e06488696a8002a40f14cc2c450278bca17c48124f439e0601949034efd8bea183a602cf0324d9019607780648f4711ac001471f8702081a2c8c2a1021d0a8e2fa92e4814f0a8c087406582fa03fc0018065204e06e40de8f431e0616446028e0b1d1639cc7378e751d123a340538711a4423a4a261c55d03e5029e03481db01f610f401c92d7254e130c3d087a30e2a1c7c05f80c302421194053836d09520aac81e459180063c0c2c8846b1c59164600180ff00ca409c0dc817d1e863c0c9428391257601840528039087a11ac77e92b901f602fc38887150de61e842c883a8a50b11ac80b519da5a24a9a7a1cf43255638c40f14f439e063d0c23590171c5a3da495c8039087a02940fe80bf0e2e1d2423f82209e873d141e78f42a04f019407f8003233a409c7058e8b1ce63a449428e8d00d212fc96492d78072178c95392d707794a16039881d250a3a4a813c003204e38c496ac64518f94b4e2998584a43701c48f750279e06000c032919d25a6010c2359017204a38b490d902700724a9c3d087c109054b4e00180651e064b4c2359022a5a711ac80b84a31df94aee2358f44a4471f043d051e785c2099c582519da33a01cc40e92bb20360f9481f4065808e01948f38e0b244606e40de92c71cde39d47448e9905ae076c1598a6503e615741d85223a3ce3a4491192c99d264b067188e8d2442000a911c04724454aa63a18524a4471adc911528586121ac474d51e780ca011c00192851c62479c9428e3100064b040db92a90b16190463e52c1a50a000c0238e31258a11ac81190050d7640aa942c065008e000c781928523cf06e40de92c708d6479a0ebc2090a62075a8f3c2d71c5a3da48028efd2056409c8f382b303e615745be52859e06019407f8003250a06dc954920f257a11ac7a28f69257207f451452bd8ac6082295cce2d1ed2076c77e52a980060194023846b1c5a486c954902703e615745d152a99c5a3da490d8efd03b629f2942c0031e0611ac81290230d7a401290dd0230ad63da2814d009207e099c7fc4f0380e647f2718c0731039075e1038209069e0d44299810f03ad31f6235902880cb019402385cd261d019607f800318fa01cc03892b100ca4a1263ec00318fa3a4c95481bd258e3a2435c8e9898fb03fc00191fd250a01948f78c7d07b240a263ec46b204920be63e8c7f0a79019641781bd257206e40be921b07260f640328f491c623fec78182e101f607f40528035044e052c950800aa43720bc81292b9258e1ae48154f419e8207f47b35203887a0ea207fc0ff000601bc40e920283c73a341e78e8a81ff486c023801100de000c95e92c1259205cc0bb838101fe47e417a81e303cb3a348f78e9683c711ac812902d0d66401207fc1fb00860104023802b000603f47058e8b1cde10f48c38e750a4e14cc0ed81f308b629e207ec46b08ce409463d8e2d202e3bf47fa80a507224a9c11380630f3a1e8437987190e2a))) (q (q (ReplayFast.packedGroup 6 0x1a081c5a90b321a12003c7ef22c645ac1da8d1d08ce41542de85df0c16100c7b08d1d0206399c8b587ef22c6177c1da80071c06200495a8f291da601d47f380071c060ed40818e671a3a482a844c02d01153ca60168e8f80b2022a233cf2922ae3a3c95a88011a3a45ac3f791630bbe0ed4998860b22be43fc2da914100a611a423391229d1f100c7b08d1d0206399c8b587ef22c6177c1da80071c063a3c02b8fe780ba017c844808f2246433c8a0814b21fe3f9c26a83fb1045433e30280071c0609fc7f34e8f9a3a001c70181031cce00b41da808a880734740038e030206399c01683b500b63a3c9109055000e380c02d8d1d0206399c8b587ef22c6177c1da8709256a47a44008403228211a48f98309224616d487f805322de433c35e915708cf119c987516fa44241543f791630e1247a40818e670806450418490ff00a6001c701916b076a347402d91f30b7245bc2da91e68807488482a840322ae3ca679491f521fd3ca625184a11e5245bc167c04f059e31ea8fac7ef22c6176c02986bd0d6e433c8b791e7859209128afcd1d22d61fbc8b185df076a182c99885b521fe10348af44038e0e46540038e0300b634740818e67076a45ac0768ed308e6100c891908923ce10048fa5221800e380c02d8d1d0206399c8b587ef22c60ed42de91f29d1f3a3c046520b805a2004901d2b5011547ce01685df1a3f4b640454d1d8fde458c68f8f6123e641542de8d1ca3e7001c70183cd0fde458c1f690ff23e3176c8afc053261d347e3f79163000e380c1f9914107c2448c1fa903322ad34760818e67000e380c01683b500b6347474780868897112c22884d09a3b001c70187ef22c60fb487f83f522ae0f8489183f322820f340818e67005a0ed468f8d1d0e121c1c9069195047a479c8f891f309a2112c8fd85970b42457a8f9c451075e40dc2eb8f29056a45ba8f3c7ef22c645ac0038e0300fe01e48f351f1800e380c3f7916307c2448c1e691fca3cf42248e38ed289a31344267853ca38f0a3c23151718b9a103c1e2505980a24b121e2c04d07891e263db8788a08f173c816c2c7048940ae03f9210a0470ac4811502980fa4812813c5c70751409631b824c880717ac0168402a047171411e501f8b8e480a80ec29f0609040e07981029fcf455c0d08fe6a0374ad404341038206450274dc5cd0826183a081d16b01ce040a74cc2e116093a5e2f5805d08070a3c045927104990ed68b58e9b076a458c00680071c06100c844826120aa014c02790ff1e523a648918e9708d2450274bce991d2e448a802c5f7080e183a74cd205080e128c8ab44039e8e3b4c239840322450ed600683b51d32448a74dce9b22d53fd603d921c9e8b4bac2cb82429d37001c7018e9922463a6c7698f4522c609a497990889e8b001c70186f920aa0984844807f080711b42014e9b800e380c74d91631e8e4224130826520aa433c2e78245059245bc2fb860f25f2101c87f84a122ad3a6e03c83b5800e380c13483b521113a6623491411d2f11cc0768ed29d1f061c7f34e8d858608fa739c071014139be1d491d70c1538b601e82af0479382e03382e125cd36662588c7d8f961f6a63dc5d904891dfe29384e28e93165c8fd471982aa043a38bc06f0362028237cc5cf04851b9e29885848807100c8a046158f161b9a081c46d1da5001e07a80e91da6450437c86151e5203a4769877f22ae03d407791411fce399c0cb81db0ad611ac8918719000e3d8408181fd0e2e1d24110471981d23b4c38c80f522823f9c0778e670efe455c30a8f29032e076c2b5846b2246001c9398c7b03620ca48674c7b9356483c50741038c2a3ca40778e67006a03a476980a51fce076c07a9141020602fc87f8437180b011c1d847a38c9245c23bfc0e91da61e8c204841b0efe448a3d1c7190c2a3ca407a80ef22823f9c73387a3219e06f43f79163180a05fc7b092b30fae011487f81e320aa10f41318b0c980b3ca47f38e6703b627444d5826303e241541bc88e7808a08fa3d1cfe70c2a3ca40ca80ef0e3203a476987ef22c6099c47389d111c6024c04c81b303ae4c247b047198e320f343d1915707de0f5c8b1932722451e8e3d191630fdf19648b847a3879a0f641f2912321fe01cc02392c7014245bc0de86b9219d1856021861522ae06e43d1912300e6102405047a381d21e8c769471ba41a0c4c11e461581d23b4c02186151ec206ac38d91230f4703d43bfc46b22811c6e03784eb01ea0284003d14101d23b4c1ff840b22c6001c37c46158c2a1c6607a91408c2b18548b180e91da611ac891871180e64c6a30ac0e91da613ac1f7861508d6448a30ac47901d23b4c30a86f9a112486c236916a8c2b01cc30a83ff000d1856124813d09b6433c18391e6898704ac1bc80658aba07d2003d15709863b4c04f90ff228203bc7f38e6703c6019421e830913a61e8438a8219000d130e131826720aa433c91986b722dd119e1e683fb266243fa231c5e504d2093222ec7090e0e48348ca823d249e0934973836d055a09ec37d877f05dd079602e82692691078e22e852b08c5052e95f830881fb03ec0c1814a81bb01a4961404181fa037474680410006486c74b41e18e6e07a2055c6150155077e3b2871a82eb15bc3b987ea81ff041c90b40ab815608c207ec04100e2000c8f78c7d01bb) (ReplayFast.packedGroup 6 0x4e9249bc93b126e125c27786930dd220c4419882123c24b0c2668b83027a47649d981c5018a032c091809300512df69de850d16fe125c34986e9106220849618b8323b2033c9e28b7ca667072c9998557265213ac2868a7b092e1bbc34986e9106220cc37f930914ca0dec8f5862d14f24f1621685490ee54c261909308a7871e6429253a18d264e12999d3332786207c8bf86e90d121a4c53d85610a1a05849d093baa78729fc52593c186ce4b0a9ddc4950b094cce5258a6f24e629bc18c83670fe54c8e1459323277a4eec153821126654efe41092bea6670c34999927323621fca9dec559233d4eee99182a7061a0a2c2ab93830422292c99993b586ce4d229c1c12b27654c8e14581cb2646084424a93b5092a155c377862d0b124e0c36d53b9819e47629dbc54926c14ed62ab93a50dde162c0dd93b314f629e4956c693092e10b42a492ad0dd14ece1be81f4a76318dc14a5323861a4a649918559275612549d2937917514ebe1c393ad8e6a1ba29d5c3870f22208496153238516084499153a98162044490753a7819e07ca9d2c5610a1a16128c6c637231a1bb29d1c60304ad4e8629484e2a73f01dc12a539d84f6092c149539b86da08dc19182bca73304ac0f853978baa090a3b8c2950ee211d23c5c69505361e2c37453958d824ae4374538fa71e0a529c9c07b04a94e462ea8240a71f1d043b7538d850e0d0415c537d8a8213f42b653538bb2175437152d184f60a228d0c61f0a9e1b5a560c37d23d520b62a7923c85172a8c1b392d102fa20b4567821d145213f41458ad10abe0df48ec91a103ea02c406783210cee04445658ac126a61d843bb937c958315041b383870f221e5c38587cf096e10ec2b6428b905a2b3c10e8a2925a205f455183672586209c41587650f324e3455b91a102560de42ae81f1159602c430f8367051608d41c3830d06320b4414f8ac0a71b2a8c1b39387a58620ac3cc8321070d4dae08884ae905b2a8c4168555159614fc2ab8ad1247a4e1c9c6482d905a4b449b58aa2a71b20ac3cc8aa327170d9c1c3536b86ce1bbc568936b0a1a2b34339854b27131a4c8e2d1c50da54dae1b3936b10721e641c3938786522a529c2c49709de13329c1c53308be11649bdc04d258920b69bd8a29039212542c4882d0ac22b34349854d092e1ba441888210ee64afc2168ad1159618b48f5482d8b121584566931b0a9a125c4188821257e2b441bd8ab7023a19dc416537ba5a22a8c9bd837d15a205f40ec91a1054e0c8433a93831596033c245920f0b1606ec34190d2a7072b449c0c3670c3e1b429bdc17d03b2468455183671b5207d40678111159615249bd8ad10cf2187c36b832126e14dee36f866d1596152424a85890ac24d8456652d1a49a26fc10f8acf25a22b442ac86ef26f54dfe2b08588a6f712549bd537d85120d0415d537b8b12162c2b08518a5a349344df821f159e2a8c2a592d0a6f30e1c9bbc78f26eb45fc98d52d186ce4dd41bc8ab7063e0e1c9688790a6eb0d9c6d480cf159648f4415879926e70cac1c3537186ce46ca9b7c4950b114db63e584b0a6d712542c285610dd21a4c5665369863a0e1a408c8110d894d9e41592be8fb31f6426653658d2a1b029b1c0e9015d4d8624b882d89de1a4c258882d0dd14d7e24585550b094d76299845ea6b710e4256535988b64d5e2e9930ea6ab1ddc9a9c791070d4d46344813d060d4d3e1b591b30da54d3614d8679262148862a586c124421b4a9a5c3872347468c36a53498fe649ca945c69905de4a2c3745347885a110a9a2c111027a0702988c37126214d0e09c81c0a67b4abc2e593378b4619fa99ac5ff04ad4cce9268a6f065e2992995c79910314ca63779325892a162a991ca7f14ca0d94186931da3664ba298dc6930dd14c4e108821714f94c4615d8779104a1b4a985c12b05a94c2633b86c085db092c17653058d261a545c752fd8ac214342c352fba5a6117a97bc82925e31f3c2b652ef8d2a4aec93952e98a96474a39fc73f08e949369268219042226fa972c56323314b8e37492dfa302080296dc60125494b2621692c8a5af18dc37552d5822e079a968c82123a54b2637587bd08e94b0e2a592c18ce61b4a223c42d088d4afe3399018a5771b0495cc6ff10654ac68e19272a55b1e1441b52ab8f9612b2953d17f0c6e1bb2946c6990dd14a268bf92738d2a1ba2938c11d03d5496e34a91c523a51efe2fc82568ee31dc43df52218dfe20923ecc7d9106d482e30083c6a407176412051f58dfe1b1a8c4c4350a791c9e3978726a2df0144944516b809e08fa7a6c5cf048136a62ac81f69adb01f48fe4d699e9a35b403580691ad135b67a68da900ce35b27a6c05b00ba017c7a6516380ba0f7c2f8808d24d20ef28afc1ab2519455e2e78e31808a090a205c40b1c6145060cc8e2d22471d3404750ff80ea4622867c5f1049912d63e384b48d872044361476b80ea4c8c0bd44638b7a00c43848707241a46543f0823d08c60db413d876aa0ab480c3ac476b8bca017423192e705361bec3b58294a08f01e49404fe782fa0ce27b0d1d90d053b4e02582429ccf176c02982428cd3013c82342a58cd20a92701c04d076134761fd930e8fdf176c02983b68f471e441c446178bc60f8401885a98b7a347a233c23106c1100e30b8230876b00cc04640078f46)) (q (ReplayFast.packedGroup 6 0x802a32c3290656275aa31c1250051518616982d528bf013c121545d921e244c2d9472b8e561e5aa2dc2a100514e3e9c7923ea8b310c421982309ef73f0400182631ef5515e73b8e7504c639f2a2ac04b0df1514e3c89451904250b2a27c3990736107aa26d3fb03fd512e02683b6a893007c0bb544780e20952a22c32b1f39510e3cc838aa8571d948e7542386560e223c6c14922f11d9e3c68766a8071da43c753ed86f207d2926c55d249947ce1f991f2a7cb0f4ca1145218bca500a21cc52108714f8e02e93e4901f0f7c9f1414b87ca052a033c067101d0f0e00783c2a47b175c91e45c58b8a4fb2223c47d088d4c2e1bc930aa5ab0dbc96a41e587ea079230bc26f0c2d471e02e91c6a03f00dc80f4105839a041214ec22b05394f561b993d4a8430ddca155027807e409a867c06b219d4f5e2ec93d6a2bf01bc8af51a186ea468268ec0511a391b461b586d0a1a3434435586b30d6242fa152c2c1054949b62eb94209c67157c7194417882e49b2411c07f1045091e0298246a883460c8bf86e922f21a2409e84e2a7ab15449ea543f8aa20e248da93d4a87b1a4c9d68bf6a47b0ebc2ae923ca877151c2b74bf786560e325facbf717ea14f2370c6e122f150e60a29178a86f15bca1ad2270dd146a627691a8a86710b42a48524a86305641c08300a85f461c0d6542d86d64b0aa15c55303d150a62ae81f6a84f09ec1c2834305be0a42a12c045272d508e01985e30a060234383925309de4faa12ec25d04150a9608482a4a84301441db5327882e4c9aa0fc06f020e06ac0bb541d89a616329f6c2b504794fa62e993eca56f0a9c3414c819902093262ecc4f18ba0f44629524f807e171c927527d89d2162428d4e2d803a49f2207c40f27d133767168199256e1d42662c21d042e267a65fccbf07aa0f9c66e4cbf997e0f6c66251418b8e4502716c5c71c5948260be9208a83716ec1d4541987f24fa2a0bc04b272d505607180f6a82718240d6541182c2070aa07c211042e229aa06c87b043a234a8f3c7a50e1e023a81cc5d923cd205e2f788168e9b1d3481c53ef8bae4fba937d26f249d502e130808aa81317ac1f282630295501e288850d2549501600680e2a447488c1d454038b6e09a4305540180ee038a9ffca4104222a6a9fec55306ee1b529fdd18507114fe61f985bd04de47ca9fbc7650f294f4e2a993d2a7eb49cc8c081fe8b270f7c2c953f3831e12fc8b153e78ba6011c20893e6a7e3066415789f8a7df10341d75249a49203029f6c40d08a60eba30bc05f0c2d4fae02f83bca7d3174c9f3480385ee1a823f3c8030fcd4f9e22983b2a7c7017c13593e2a7cb09949f1c1a501194f8610888cea7bf168431753dd85c62be29edc74d010d448e891823aa50310049404bcb879e2f2a0b8c2f502e14c0625c82dd00b6060498053d989a60c12173c6ed05ce0a4a9ebc2c904814f5605e81e8a7a746dc36a53d1a3b2012493d53cf82ca05ac014467d87320e7422c44478a86111a33dc67b0cfa16ca9e6d273244e15ba9e5c3810aca05b410553c98b46165c342462ba3b2157c1be81f500920edc943862b0dc54ece21484210bee0f2a9c6c38102b2081a9c1c56502b608229c0c56502b6082a9b7c637231d4d561c08169040d49360fc905903c548f62eb9059261e03440fc50fb8a6e14cc2714f618402282e39c856e93db43946f183d52215277e10b8846926f0f9c1f28dfc851743b46e983f321f506b60d6828b0426277c1b3924d042e24dc2ac89ed241e49ec0fa80cf14220de4505861f0da227e24f6cf61051606b410b89370426277c1b386ef14224b0c40f917f0dd618dc4f64f6182220a2c10981ad249a085c49b855926aa282c91e8f61141948f61458213035a493410b8937085a277c0e58497092a15242ac858b09d61e143c388290f8e12c43368e33247a28429aac5590916033c2c485332627117c22d805126ad3d862b0936e9c670df436f4ba3892e13c425849378426283a0d6c28b126e4c4c10b8ba303592b062af8ac097472cfc7198f61167e38cc5c083210cda0d9c0678ba327022eac93d811116224d549cd527b8abe4eca719c66d06ce0de4095939903ea02c4067855f24f62e8a0d6d313042e2cfc1b381ad0162033c5d18e331e9649ee5d5861f2342209c3b28b67239f0d9c9684f4b8abe0df436f86530dc538ce10b86731756157c9c1867717011f166cf904b04d23ff20d6cb3f035a2e8c58891d91756187c1b387c503e20de45c08679063a08dc8d08825104e1de43b2938c8f8b0d9c088812b170219e418e82372342473c15e41ada3b22eac59f817d086e157424681f3025204ac11f8b1117020c7411b8679202238cc00181ad036e120c7a58da324f61f1402d870f01114f1e2af93828873148c21c84aea7330de49cc53338a864bdc91e49378516084449b53238c5a1162923c4970f0d3d06923849c926f0a2c999828b2646072c49b8f41278b13bc984c69316f93d067a0828b03964c8c49b836506424c241c3879110424b0c9948ba8a613156449d4f418516072c991893709d614345be86890d261a545c78b3d051614341b28321277a15649918f4127562ea27a0c96b12de47649d98129024606bc0628307005201dc11f8b0f046e3d047444b7d8dd24ae49844937a77a2ca41b3855916fa24dc5bf893b892a) (q (ReplayFast.packedGroup 6 0xa8609282a0aacb503c10e887aaac719cc45651c9a39220b2ab0c07d0791557e30285b29fe7115c7f9555d84de0984836555b89f6238aaa1cdcd2a8637b2aacc37b0dc5555ea8b8836aaab0d3c1a282d2aaa715cc91b838caaa3110470f554f8abe1b8aaa6c3ed21c5552e1cf85af0b4a1a8426f5549a8e207d2aa3c39f0b5e169435084e8aa8b0da40f45541aa8243bc1ea9114aa870f4c6eb554187c20fb486c553f8baa18ba150c49b054114162828896aa7b0584a55553b9dfe0ebc81b85d705ad139e2e884e70c5d4cde99b9460aa73172c2e782d2aa5f54bc1d854b786f652daa9bd1850e5154d627f84ed14353d7e34b8f5e8f731ee43cb55338d2a29caa1fc373287d54c61bd867b0dc554be1bc812f009a07c2a96c55b08b1097630191f904b954ae1d980130b651c66066802885430a8438c53df8b2e4f7aa94c217043a13cc516552786ae0d24a6b55258a8a151c2a18a849ef33de47b3547b9f023f641318f6ea8c7085c10e8a1ea897085c10e8876a0ef51ec85750618092518a81fd109225a0f846f04ffb842e08745154cc5843e33127fcc5d3075d3fce2e9944a9b3b0d3c1a282d895270ca418c8a929b2f0da41b3836b14a5282e5059178939f0c644e74d959b3a36b46cb826304de36526d6cd9d04e2099c6ca4d979b2e09a47f94d9d9b3a36b412f826b1b2936b683082611b7d36768058ffb04ca36726cdd03f1b36098c1378dac9b37366c1348ff8a07f40fc6f6826120ed548e2eb867eaa431934211551f85420494087551d82b6143c270551b8a8a150c56b551986ce0dac48a55178f9e15c2a8ac5a30b2e19faa53c22d0466529a177c36b05de189aa14c0cf2851529e2d8859f294d544ea16836b236d5446410882c8e7315c439c8200916b231c45a882d11b1543e27989e2a8e71b5ca395449802e5122a86d3d5236a1ca2a85c5af0b3a1a12a26c21328994e4673393910d0e078aa6fc67729bd3c3614d94fa9e0b4bac1834efb8bb21a025c5c6730cee2e2a66ec03319b93ab67828f0d04c63bea74fce9f1d12098c7565509a3320ce2938c36f0a9a49c2a83c69516155416a4d83868cd71574094866aaa071fcc946528ba5721b12154c1492515077e0e482a903be07aaa80c2631bc553fe05891d8a9fb0d9415d473d8f1e1ca2335c0d103e507fe300866a828707fc39e8781028553ee13d836d0df5050e34a829b0622050a966c5a325995316a62931aa9f349ec9e88136a9ef175c34254df86de537ca7146c18d2e13bc36046d986421b62a7ad3810b194c4633c854b02364c42a79c365068153c61b4838aa9df1cbca7154eda9c6472497452d5863e484c96a54df823a537aa75c5e525cd53a631686da901b0f7c2f8880ca9cf12fc8bc548b8bee16ca36cc31916f10aae36c829483bf0abc15581df05090aa61b682a88ecb19949e486a0855b0ab41424733861e522a1a0c32107110aa639687330e421d941a082a90509369e9c681591b4e50c2a72c61903c5538e1b7854d023a079aa70c26f21990ae68d782b8a9bf477415d54dd809631ea7bccf791f25536e299845aa95f1a54a5754d98b7a08f2a6bd4cf008a0b42a6ac2671b6d534e239909ca9a3173c2e582d6a5bf4b7c37554cf85a21b5c1214d7fa7ea2cda0b4c16902c600a2174c6e905d245e26becd8b1afe098c6be54b9a97238caa66c66f0de9473633291cd0cfd532e39a872986ce0e2a0d3c73d0e52069a144c54b0ce602c414447d99302261401441478d324a342788497028e1f62a64c1d1235a15744c2528f8dae3b4c16846d785a2176416a428986ea0a2494786d6a8b351641b054c78ab618b437154c5906e1d04a1c54c3a9321cb2a60c1190c294d9e9b38284a97f180435054a38d2e125c2778149099948be30186a09b5f48bc0464da7a9460c126cacda71b2a09b46d754bda9561bdc18254bb865621baa5cc2cb24f5205634a88150f2552c634b94b08e4f1c9c0d454b38a9a52caa5bc55f24f60b2c37154b58a9a0da4a59c11903cd3de61318f78a6cf08d49b351a586ee4692a58c4970dc152be3498b9aa95b0f4c6ea54ab853e0c02a29c3770aa6514aa54c20b00ea461aa53c67f05a50a3616f828ca92f525c6db54a59976345c1368c8ea947180c03b92eaa6cf044416847378bea1a8230ac377234a1cdc9b3428d85c60a3430a54a1a0ce36dc1359002a93f09b47b24e7180ee01ec738544380de05da177d4431055050e0a182eea93b0e2ca4dc78f293345fc96b53a3a7464c5c12a807b09c9525e6d282631bf9525618b8388a92750f45435491a79628620b5c16b0411523e150810705a1189e1b586d28c4b0da41b38a508b1f189c2c78624a91b0c64a45d4810719522618c9482a90f4eb41c454038c320a229fbd3f7239d1b66a01838a850f186436c8287046a0b4aa42c24901aa0a4209dc62d0275520e1c49481a5121e3aa3fc3890f1e45fc94492d716bd0bb634a82eca8fb06d4105545b8466516a4adc31512b551ee2209090a8a71b548e49420a6bb149c9ae415182ae05423bec36b28a60e2a176c77d0ed2092c18a82eca8f3154c1bb947903cd48863398503244151e68e4901885db0bb41a08290a8ef0c6453a547580f64baaa39c67f05a951c6093812f005151be33f82d6a8db0cac18c8a06a8d70ca418c8b0aa8d346d41c55467a30a) (ReplayFast.packedGroup 6 0x11045fa446198ca11cc6014247879a091cae584611dfe17bcaeb86572b91575eaeb83db07aa331aaebcbd1079e2f222f7c247079a118477f85ef2b962f3466083e719be574632b8cee88c3399cae595cd0a7614b432a945508c1573629d852d08b6505c22c55cbab9a091c2f795caab9b091c2f783cd23e2499eae68bcd07a62f221aed26717a20f8466f4247848e01b42f780f52ba2399c1ae86452bae0f3cb08cc0f08e633daaebcc0b08e633421aed5bb06b9574607a85ef1c62173c2ed95bb19c5091e02285ef079a028412383990b3a169412280f5079a0d341ad95d12b765844957936399c60d7666683cf19e5091e1e6804501420d7429d834d06b6575cb0e93632c32586c12353638a760d741e680452bae587405085ef069a0d6cae89321037a4d8c947823ea6c714ec1ae93632bad587607880eb015d575e02283cd06b614e411680292c3a575ab0cc5ef1cce5742aebc5ef079a14ec296942501ea03bc22f8eff2ba35744aeb8ce1079e33c2aebc3e307a2337aae8ccc1198e0f5c66545ef879a0d7429d852d06b614e4116839b0bde575cae8804500e65864a1280f501de03a422f80af1dfe00a4ad2961da5664c84087561ba58e5842b0cd48b2c31575e2f7948b2bae58667338cccabaf17bc1f983f52b5b57ccad696190d661aacaeb8efb19f6197469656198a6a0e6c116852d0d9a14ec1af85db03fe33f4b0bc65d1a5d57ce3658ccb2c2a57cc66a56158d661aac6538efb19a557462f795d11791583e3598bc48bdf17bc1f6960f07ca38c45e8865d17c5584699081bd05a9583e2f783e507d20fb41d083cd0bb209445e895a519f6011403980a1037a165635c8caa84a317642ea85970b760e4416d874900ae01f403f8073177a2f0c5e98bd717b62ee42f2864b17b2184414782512bfa2f7a128c2270cc60bac2ca875b04a117bea4583cd0bde2f540398749291617bc7188bd4a91708b42e7948a8bdf0fac1f38391079a33cc680960f1df657f46898d150b86198c8198c4100b6584498b8c9b05d617bc32580ed1822326c1138d11051e09443aa96138c661fd2b08d5fd06aa0d6c965830aac1f0f348198cb10d960d54364835b27b20c049008d150d5e5836adb8d12a4031b2c3009200a7b34c5c9ec8822ac17191c677560980b606341da560798d21ae46265605ab2e3182b01c42923f5580601980f8aabf1b34365839b2abd57fe35a8d00a65b135c365932cabf757ec64c8efb194257f43558ca2abfb1b2caf955fb87361b3429d835f0a6a14b411686b1194607fc2ec86b7194157e626a91fca97f1b2ca5f55f79df62f6aafacbd107de2f4aaf9c60109a61a7aaf8ccd30d6e332aaf7c6b719c157b63558006abd70fb466355e98d563492ad9c6cd2b653bee36586c91df5579e36586c919d61aac6748efb85923bea951c6cb0d3e1a8425c82dd2545572e1e695caabcb1a4c6974a0386560c6450155e38d264a8e9519278a9171b34365839b2915578608381af02ed577e366853b06be14d42968cd519820e6c0ff55dda85e3142aedc4691a45576636586c90cfd575e36486ab2a2a32daaeac4410751574e32e8d16aba30f348f843b587da0ed2ae3c39b0d9a1b2c11695ad0b661764ae895c70d52134c36585350a721a8427155d18d9634546668d130d52134cae7c4a11a0157361f083ed1981572e8f895a096bb1a4c5ae55c999b60f545f155c58d26255a39bc6cb0e6d5696ae28ccb07ca33c265cd5a51972571e35c8d28ab4b1accad255c587d20fbc6634c5f98be0fbc62c55c399fa57063598caaab7f1acc653517d998a45f41098219145d56f665d86b31a5d569e26a8d6cab47569cad155bbab760f641f28cc0ab77337c1e98cc6ab47568c65755b98d7a3382adbc5d90cfd56d62c286a2ab6717f431c55b18b2e1a7aad7c5fb0c7156b636686cb045a0e642ed85b2ab571acc69255a98d72346aad3c6bd0d6232e2ad2c6ab196d568e3598d08ab43338c66683d517a9488e21d85bf2446120aacfc6110502188aacec2c70d0d32062f28c809ecb35f413782691ec9560e2a29582ab3713f4accc5410add565e10581acab270c641c254dd8592537298ac06f00864c52ac8d5912b26377aacac281051e23e2a50d4a104ca097c6d2558bab16444c87083e32231564e87083eb22315646ac88df307aa43d2ac8c3d107be374aac5d58b21ea0f3c89a558b87720f5cac5558f819e078a4adc95b11dd5636470830f11bd502e018940aa4f317c493c558ba1da0f448895589a2f60874a345557aaae1ba26cfd5891b3e370412f8db0ab13562413582651ff95626806826120c5561e2838572ab0b154c2b691e5203153963f5872f104250849fe80b129c9519ea33838cab070dac2b794370fd61fc441087990c4e1abc1c45255a4aa189aac0c3bb099155fe1c492370ae555f61878386aaf708dc00155798bee4a921a0c573246e0d02abbc69306ca4eb41a0557589e615ba9f2c05f27c9203e018880e878707441e15439842650e22e2c03b0b89509e018800288bb00ec22e476f8ede509a231c26908c5559e1b49566a45348a42b7556189aa5582ab9cdcd07ca37b2a87c5072a1d55c610f8844aadf0dcc0f455658ad25592ab6d28d144d55ae27d84ed12dd55a600b800d01a509661178258a5731a7c18346c1a5721b02ab3d21303d1))))) (q (q (q (ReplayFast.packedGroup 6 0x2f962ef85b7048e08b43ff860b0a4209c4648955f0bb232dc35b92cb080232ba338cbc50d7258645ed425197e603d432085b7048e09443ff87fd23d2465477d8be50ce22f245ed8bb509562edcace8bba8ce33bec8f486410b6e091c33891c7192632845da84ab17d6567460f46718c8247a42ef86110b6e091c613822704d2017497382dd0ce1309e6498c07176a039c5f546718c8216dc6138efb297e335469483910ce21fd2128cefb0736190412386cd0a760d7c29a852d045a309c66386b72c2e07fcafe88031932148412895f2998f2f6c694852110063282613cefb0c0e197477f4bf381ea19042db8001048e33045e68bf3184e47a43ff8521192a200caf34c27848e2ed45f894dd0d0e33a416384ab18492fce2ef85b7048e32a413893310ffe20048f492b5176a2fc40738c0d00b231540cf83b497cb14d429c8605262e01fc99d82f723f60f2c20084e284a32f4c20082508daf557c60f468d9a361aacafe80068c83195432e8d208b2b333c2ea96152bbd0b560008cdf291633cc004800119be522c679839b0d9a14ec1af85350a5a08b42ec81ff1df6570a004ccfb0d561adc67e95fd19e10006004800105aa2f943208cf30d1a33ec36b916b058e165236bccfb0956309a346c5d904864f5c0228cab04e22f42320c00917ca1b5c2e78be505aa002412386cd0d9608b467a864119ee17a43088cc70b6617d42fc8cfd192e1a34a2a8bf28d1b089c2df8393176a1e7492986f50d1a49e2663c0150df119065f280090c8233fa5f2ccc70c8a331c3249263198e000436685ff1a2e11ac5f280e717d609a40748bb697cb301c5f2826901de2ee2931ccc70c92345c3668cc70bfe0b54235830923d21ffc93145ff8bfe18e2931c2d50b76178c1238c1901d2586a8ebd5cd185d331e00495cd08d2331c6178d18998f11a416a8001048e16fc21d8cc717b200cc1d4879d24a6475c32c8d26a3af2f6468885e304e209a49f58cb5193e1a4c4018d24998f11a423580e9182930be36686c92a7d2f9e31c8cd08003000416ac009198e336c324846919a1000600495cd048e1b34365822d05aa2f9c2e7800108762c344758c2e80032f9c2e78001001257648eb4be785aa000401e8009048e2f9c2ec92631746475e2558cfa974703e48eb8ba2a4c712ac6894be785aa16fc000803d0012091c36586c924c6178c30587ff095647a407c8be6a4c70b5400495cd0772091c679843b161a38c421142d58002002436586c905aa33d42ea84ab17cf19fc67d42d58002586416a8be6985f18342d94be78956346caed863b1a250b562f1814b0002586425582d49747178c99842d59a36505c5ff400185aa0b3c00495cd0772091c364800119f62e8c6178bf317ce108c6344be7859e33ec36486d717ce33d2617c009282e30bc67a4c698ce62c4a617c0092b9a0ee412386c91da6173c2118b13161a2b8e30f8ae2974700040048ba301de2fca5d1c0010012573416a8ba319ea0b3c67d86c917cf11043398b18976b00e4aea4ba3859e33ec2ea902d19561b5c35c8cf28daf193467f400185aa000421d843d0dae013c2e78ed3272e2fea36bc43d08760b3cb1186d7059e505c65995a91a1d1b5e5f68bff0d722fe2000c2d52c460024ae686c9163219cc16a86d7001257343648b190a96091c58682cf07722ed45f384231a2606e42f189d30002346ca0b814b17fd00062dd85e30c161ffc3fe91e924a603e40008465077a125c63e8ba297cf32dc47586cd0d960d541ad822d0b9e16cc2fc85f50606328469482e3160d1b5e00495cd0d922c642a588eb048e2c341dc86cd0d9614d429c822d083e173c2d985f509be19cc9b08b1485ab0024ae68c270dae0b543648b191df6498a36bc43b087a30b4a0b8be685ab0024ae68c270dae1b2c364867f0012309c1dc82470d9a1b2c1a686c906b608b461982d52c42091400a80450b66108c23485f3185d1b5e1a686c906b617542ec86d7185a30cc21d8b190cf22bf2004d6192b6e002427595f1001256dc63493e5094258922e1c6b70b8556de004865b2b6e3332634c65b18d2333400495b7ac3212846894c6981ea002427583b90d9614d429c86b70d6258645ed8d2904d2206c650472581e207da2e1c6bd196d002600487252b96073e32e86b9197500260e7865b1a2a340466687252b96091c365853506aa31a42cb85d50d3e1a8468784b909ae0b74620800917aa106cb0240098012192c68840099962063403485c30726091c2f48611077a1eac3d692a1029e002433887de98d3196c392945f199a12ac61547258cb61b2c364960d0e4a16ec2db8ccf0ca2336a392d5cb039e091c29a83552b6e1ffc3fe880123d2494c95a961f2c3232dc5da8cd32c4e1c945ed841b2c3a565c63447258bc600ccb0493eb0752125c21685490e4958a602f802f033202322f7c53b0a6a14b429c86550bdd56de2f195cb0d961b24adb9628ac57565c63a5629848e32dc305962784e2589607a8bda90071b2c3018802ab97197477d95cb2c470b1c8b5561bac36182ab10cb130cf22bea2f7cd031da617bab0fcd072c331764aec41cf839e196cae941cf8cb61974b0c41cd839a073c379561d808a106c959561b97c609a465256198d123bfc77d95bcab9734b493fccdb095630da816c04f20593bfe68b86ab1a59300e132927e8bdf) (ReplayFast.packedGroup 6 0xfc41ef90d685e70fcc2dd803307521e7c5da42f185e60bc25f3ca37023227325f2c07109b52ed602c83f30115259602d8964971b017c018926e95c716f4305496580620634135808c8fcf016c3f347a5a5ca53d23cec04725891c3e108821913691be62df8bb48c8319047e68fbf07b23ec236bc6d71e6613047dd46d7897e12f479e468d8ce23bac2508ef48ce312942518fa88cc703ec92c46418c823f041ee8fae8c830fbc1eb8fb28bff518c9ff45ef919e036c49545eba81e50322e1c4530ba20eba2caccbb0d7a345a1afc6b90b86341a17bcd030d7a32ca164c37727a5091e2358469182907fe29a852d2b69000673380008073349c2348cee800300049798038839f11b4608403983fe0004a4580390102073c12382c9199a326c01985bf0876089c02e83a90f3a1e94387808b04ca32c477d8d130b2a34441af85eb05ed16563248d1686bf30442368d1085ef33342df839108f201e4ad98d110c221bd43318d150c0257f4b0142c983fe00e40e782470d9a0b2464982690a421ff48ca82f7087e2fbc76980e70b2e302c8e38be685ef0004a4580390102073c23c95cd048e2c3421484eb2be50b260e781ff000200e4123960123d21ffc29082c904e257ec64842c9848e00e40ff81cf2c0247a43ff85212662177c6528649193d07fe000948b0736073c36686cb045a07fc1af8ccf1a1e10f45fd804b059234642fe85b30bb2346c11f84ab0d7230b41638cb285ab01fc8f742c986be0004a458d0f045a0b2464e955f0bb2346c35b8d0300fe18141e584d32bd90b261af81cf03fe333c21e8bfb0002522c68780390066091c1348e9701ce304a0ffc1cf08f257340ff8c2f199d07fe000948b039e11e4ae682d5007200cc04080012916073c23c81ff0852492c3ce919506be0b24000803905ee32742f2805d25ce0b7434a9201000d0bde000822d2abe176434642c9800200e40e784792b9a09c46178cb31df61a320ffc001291600e40e784792b9a091c5868c2f1a1e09a49658c9c8003073c23c95cd000207fc6178ce483ff000466081ff19c616ec0e784790072020421183912b9a091c36686c9087658045d28965161a1e7413882691952325477d85ff19d2339c30885df299907fe0008cc1039e07fc672843b007200cc12385bf07521e748ca85cf07221b34365822d1e9a1be400a85b30bea17e42f78ceb192a33a460182c9195107fe000948b0c9a33ba01cc0390002522c8ab8bcc8073073c23c95cd0002091c0ff8cc1179a0d7c67280ef17e200e421d834d0a6a0d542968c5503ee488c07491871ff509462368c0c83ff073c23c95cd04a20bdc0ff8c2f17ad0d7e0e7847923ad07fe000822d0b2a19040e784792b9a58640ff86b7185e346a0ffc39b0d9a14ec1af85350a5a08b46818d070baa1aac0ff8d088c8301140e784792b9a091c29a835506b6102493586410ce24accacb9317087a30f45c68c4905d631ba338c045048e14d41aa84092566565c631941717d10bde12881cf08f2573416acc2f1a1d09461cd82470d9a1b2c116825105aa0bdc6668d110bfa16cc2ec8d132b9e14d41aa8409208e0c26a178c6085ef091c29a835505ee33441848409208e5772184c22d0d961b341cd85fd0b661764af842f780e601141aa835b045a0c2498b955f0bb219048f782f71a451906039840924d6028495981bd06090c260e7843b008a11e4ae682470612327c3208d0501de2ff463280390ad6488a320c07308122c340508267037a32d2184c1cf08760c243248ca4861308b436586cd073617f42d985d9039e11e4ae682470a6a14b4364830904ce2c3458c84090c92160c58b867309fa341a184c22d0d961b341cd85fd0b6617640398045048e14d41aa83090812411c050942f037a3132184c3090c923432184c6b70c9234b216ac25107361b34365822d17aa2f642fe85b30bb209fe5ed86ab0d6e2f7cafe8bd284a3073c308825117aa2f242db85df087609fc5db814b06121e743d088070c420b549798bc285ab2f241c8822704ce1bd45e2866f2bed09fe0e780e708da2ee2128ce310b2e0f1c0e784790c62186429a852d0d92102432f85850de1073e0e782d50002094413f8ce28bdf17742f985f50bf2339c6758c950c22198c11386f484ff0004ae84251839e522cae982d4839f073c16a8251000217bc3208bcd195209fcadc45ef8bde19063208bd90c8e2f8a320c2470a6a0d54202929501d650bc63245ef9df600045e68ce92bde09fe123853506aa587420d959718a909460e782d504a20004b058ce684a3073c16a824704a23bec325827f1a450bde35b8d0484ff1b2413f8c9f04d21adc682840118d109fe98b82f72bd109460e782d50bde192c2008607048e0d541ad8cb504e2094413f93d90602310c58282e52b8d17be0e782d50c96341435e8cb484a31804ad541cf85aa09445f980f50bbe190412386c90ce22f948f481cf0bde13ac2008c1f04e22c4cad6803315c6506a2f7c6410b6e0004123822d184e09c430587fd1002465495a85ef19a61764aaf95df1806324a2f7c5b7048e00cc5da941b0dae341c2ec85ee8daf091c0198271034a128c9f183b500b21b5c5ff80e7182d1b5e11685d9059e1b5a613cca7195e32dc25182cf1845073e16a8251039d307e32085b7048e14d41aa8ca7176a2fb4073942f1899)) (q (ReplayFast.packedGroup 6 0x30d610d8c350ab619cc4ce4c3592260054011898517c3034c05e8e1693170e6478c85ab0b3a15ec2ab85551e4618bc795843b0ce6262a442c4ab110a076c00a83990046393c06985550ab623dc10d8be0910b16ac2ce839910862214255821f114e155c2aa88ad0c5e226c30f910097c319cc43a48f7823221ba392c3991f5a009c00a813309563be2253c4a7235a2f8447b839919b20744013801502661c925f0c39919b2128468548f78732129c8d68cd9073633b40e881d311ee06e45f08c7307aa17ac28881ac91ef0e6466c8725895630d2253c35b069a000464984a70e4a23dc1cc927e91ef0004647839b19de0d541cc81b9035e06ecae48cbb18ea0ac4acb850f19411c9616c81bb05a5129e36485a50b5e129c34f8d2f0ce61a4c4cb44a799261c942858027002a0e6466d84ab186e04dc25384eb0d9219cc4ce887511ee1a2410f943691ef1b241a6800106b60b4c647839b073e13a46978eff1fee10746528be304c223da392c027002a0e6466d84ab186e04cc36487250ce625da653c69f2bc932862d285af0d3e57944a04725873633bc1cc8cdb069a0f3cae4872519fd324e1cc8cdb09423432634c16109c1319e6c982611f113196349899098bb489c2b64bfd87360e642498bfc983f0e741cc932286ef0ddc2479277183d315e10982111085304e194937886ef195c1bb84950b164a0c3778c1286ef195c2ab89770ce6156444b83770a7e1b4c40f917f25ae248260bc5570d920e741cf8c1698a7084ca1e4c4f989e11cc2348ea2989f41c42358ea8982f074c60b4c1f8cae4c943778c1f12ee2484617d2d7184f470ca164c1f87360e64247841e982725dc0d6864097d3158427046579826195c6138be90cb2307a32bcbe907c60fa41e88c270cae0e6c32c80f52215309e6098c26985b158c2ac8586984f0e6c1cc958a983f0e6c1cc8c1f21b60fbc86b4c1f87ba0f5c87245838aae15842c14c178ac614f260ac86904262332609c0f50cad2fa632b839b07322fa460990d9222a03d41f29108982703d460990e307a644b2609c3d9079e43ba5f4c3cd0b4a1674307470d8e1a12ba32bc3990736304c5f48c150cae564260ad54107be0fd41f590da98272fa460a8657183e0e6c1cc8c1707a20f746e74be997d2304a4a6c6771299307e1cd83992a85305e6e483e91bb130561cd83992b21304e1cd8399182637346eb83cf1bc1304e1cd839918260f6c1f390d898270e6c1cc90e307aa4422608c4691fd1300e2348fea8c831904367859d0b5e19fc3398fee97df2304235846925bd1c0e7e484691f75190633886cf0c8212545f7881307360e646088c03102615e41cd839d073e225c2ac91970a7a23042b086eb12de1c0c41b86930e823f54a738fba9823204c2bc839b18223ebc2368fb10cb2513c7d988970d62465c97188c0982315e41ce839f08d215d47df8c0d112e15648cb84730a7a23042b092e3097a25ba606c39b0732300e32c841e97df12541cd8c7518aa3164324846918c919060e8859d0b5e558c33f8c668af30e6c1cc8bef0c8215e462e8c53079e15d2320c39b18aa0f4c1e78c1318c115e66018bef073a0e7c2bc86410aee15f429e46418736304460986408af30e741cf85790afe14f2601cbef07363ef460183d10aea3f5a5f7cbef07360e646288fad1f3e313c1eb88131f4519c660a839907363e7c3388c0d18263e941f08d8301ea3e8260ac671181a304c60a83d307aa362c07a8fc0982b19c46068c1307363ebc7d983ed01ea3612609c6590cb63f2a608c3e3079e3ec2606c671181a19646014c0d87360e646068f9f07b23e92606c3cf07ca3eca601c39b07323eb41e78fbc97d32fa41cd83991805302e1f694ac9807300c6e483d71b95300e1f183d11ba92fa61f58be897e347249ea467d845208ac37d467197e219f436786710c2a16742d784ab0cfe3f1a2bac57518ae31644098fca97fb027c2104bf18cfa0e647d08671892619c25f7cbf117de0e642bc857f18a2313c8d64bf187323e82381c5a50b5e1a7a2c0d0e90b02441233ec67d0e05204e2be857723591c0e367859d0b5e19fc38147318e621f2c2574703873219cc7d4467d97e219c438187eb102619f45fe84eb0aa65304601850f0ade21ba601c67317fa13ac23c855307360e642b78c031322108c30386930d7d19f65fe84790a2219f46064bfd88f20e6c1cc842117fa19f404f8c0b17e23036a60886298172ff423c858b08f20e6c1cc8421083e2ff404f85af0d9e167433f867d0c9a154c1cc8673298243f4431884b087e0ca4ab34bfd88f20e641cd8bfd0842300ea60809f10dd19f62aa867c97ff10fc7d34bfd97fa4efc3f54bfd8aa62fee27e856e97e711f44314bf1887a10eca2947038e5e20848d284ab203119c63398bf10d9e16742d78399203220a438191a50cfe19c47e94bf197e212e436785a50b3a16bc33f869f0ce61a4c7f64bf189d62fc44b4855312de2fcc4b9856f0fd61cbc9ea890297e71434a60885c8aeb1604639857497e32fcc23c8bf117fa15d45fd89728aeb16042ba857b18ea46b25fec47917f625cc2c08c7297f7154c2b795850fd61cbc25591a497e32fc45f9c553073219f42aa897329ca15ba5f8cbf112e616045f74bf188f219ccac2467d873a0e6433e845b0c3202c4a294bef87323eb25f4c39b0732) (ReplayFast.packedGroup 6 0xf4c84e499d8a4e13a222dc43d0876388a1cec39d0732116a45ac8f30a8a15b43f58821042e22d24c8c991133a45a435790cc933b1aac35c90d49323434c8bb86b322cd2536339894c90f70c3480e484798ae211c43d49379f4255447e148a78d2a5712145c8a7126e0a2a4c5d2672b41116e2ae845a90eb4feca1c4843828a265a338c8750ce2210a4b9c21f13bd251e1b5923a91ef085c46348f3842e2362453c39b0732229c4f683d311a70f846e548a787360e6486b8c0b22151c9ea5981190e4d20f61e6883c913748dc1c4486f88fa15c2434c21f043a210a3ecc7d910f521463168ac08fb319c446c441f8a8e150c44d425b8a0e13cc43441dd8702056480e408983ba251c42880890bd6234c109886f0256096c4c54089883e07744a380890b3a16bc3ec899d0de20dac47988a70cfe50b4797882b02561e64a5d838691e7107c4288219203221bc40f864d22fe23da3ecc851004e007400a8023183e1f644b988a7043223cc4374973883e02244428565276e2642479c41f03ba251c04493c70c9a229c4c8854d26c1107e339899d03ba251c20f93c7114e00540138023003a307c3ec855106d225cc04485ab0b4a16742d7864d13224c6c418872f03d602f4a2e464d873615940ad93cb2a8d107e339899d12e607744a3866d10a20e6c1cc886f0432229c442855f1c661594aac864d0ca2145c20f88f292e707744a388510bd6234c9e3821310dd07760ee899d125f0c841b8491381ce07da479c9730cae2144437851b0426159446941dd854e00542ce81dd048a244c19091d911e608dc625865712e6124c077892e989749ec153802729f20a9c0dd950b0cee40420eec851114e086443785eb06ca0c840ee856526f2264261ac677235507761538089004e00548cc81dd2a1604e433b8c651e59261690981e6925f0e6c1cc8657084225ca428c92f10a252ec1c6492f8f1e5264497485190a226142af898b233e49ec4a381bb2a1619dc1908f98930b21444c28c1f891a156c60f4985914e00540138023003a1f642a8808906d2079c397879111e6257e194838891ef4c6c4c84851933a23cc1949512907b147432b47e786421b0e1b591b723a51a9613d80db271d13361ce83990aba123422dc0cf08b512a62b38884885f1a2480e44198d1a3bba1c7d499103d047e2b2954a8113022420c808910de0e3c088811f27da14b429394c924f62674339855d0b5e167433f808910de064c2d588510c5e10bc700411f8b3a16bc08f85270a5a157c2ae94c9133a19fc33985ab0b3a21443178fe4885f0444044886f0236251c1bc8065130a16ac2ce927b03e203c4072862f10a226742ce839b0b5e19fc3398ed1227e11ac890411f82220224437811b023d07e61be81f8883323dc453438f8236251a08fd3ed128d0226088839b0732262c275811f04b617ac3f3894701120c340de832f18ca23cc0ee838f12e6143c4c88497085e106486f84c909561f4c361442f87360e6430384a88833047c088898b04b617ac04481bd0fce251c63288f3065e07741c789730b4a00748fb895f114e076c21784190c8a133473584691cb5133632280e7186a313a217c39b0732108c0798e62871f16942ce839b07320f34304860f1bf643e41ea911c83bb16942d786a08113022419488f28113047c088898b04b6229c0ed85a50b3a0e6c1cc8089037e027c4b988f30c1e182485090931c8a0f3c07890ac8113047c088898b04b6229c0ee81c90bd613ac0be883d0b4a0e6c1c785af073204f40d9815902b6257c35289910d2e429c6e2909907aa017c01980890e12045424b922d099a10bc99f47e78222262c12d811d114d096e93d81e104b6257c18c899d130a1b862a78ca084b749ec4ce81e1130a153c2d7825b065e0a7c1bc947284b72674275859d073616bc1cc89470d020c8433a91d3104a1bfc363860704b606f4479860912e612a6249842284b7181c1cd8399214a425c1e989730926027c21141e18aba4e9a08fc98b09d6044408f825b037e04f43f389730a1e264424b81e10632257c0ac88d30d261b820f0c98b023e044412d81bf0fce25cc2878991092e05f441e859d07360e3c2d7839918963e2c7c68d81007a12ac254805f01123e64384867f23d249ec4538369022a48b46398f93283650cc05a81e098e725cc20c8f8f07363e341cc8f8b244611a47ca863b1f2d1f9e12d839b07320f34639831912be0584289425b8b4a167404f897311e6183c30483291f25047e4c581bd0b4a16741cd839911e6047c6598972823f169408f8947003a0cbc8fb895f11e6262c0de80150b5e0e6428789910d4a1a5c7c38d911f5609842558f7520723fb208fc98b037a06d40be859d0736007400a85af054e324c1e686850cee047c6c78fb91e7623cc12287e71ee63fb4130825b1f09324e0de8c9312e532ce30786091f4a3ecc1ea8d8a99270a9c2ce85af0d0a19dc1cd83991b1e324c7dc4c65996615946324cb3a3321a544af4ca18ce64d3a649c3d51f5131ce6c08f8b07aa3e3261ac24b125d0dc61b8931c97c31594a8e498b8cae2ff44b948858d9207442af91ac90c70daca4a4851933a187c489472588fa4cca253c4a710a21c92423cc570432211a428c885004e005409988511086262c10f88a690a3009c00a81330046262c61a88510ce621d42ad8be110c5))) (q (q (ReplayFast.packedGroup 6 0xddc27980888af31a4c289c377073a25bc254c5130cad0e761bb8089023e124c2548c4b0a8250dc2bc8f6101aa0e722bcc3990d2623322bac3770a8202221bbc5a50b5e0ddc00a850d0d3e16ac1cc811f18ca0e6c2bc8575118225bc34992e317de11b4892434188fe0d02282c56f099b4dd43f4441f86d2564a1ccc399083e02242a0811f002a193427e856f0fd245fc266931b114113360448541023e11e627e846f8ade1fc43cc94f08733005420f864d08f20e6420f8089023e0e6c23784fd1f6111be00a841f011219341cc93c708de250427e8365023e31947e88469068111be20f80890732047c632854109da125c7e88c5b08de05d21ccc41f002a19342898015099a49ec0dc837d0abe4f1c1cd83992a1638cc37186512a41133600a841f0c9a11e608f80150b4a16742d7869f0de219fc7f88fef114e253414f832f2615107e08f85ab0c82305c2bc8976823f00542d285af083e074408f83770a1a15649de950b0d3e11e49728563182e229c8d6894d1a5111e608f85ab035a107c00a93bd2a160ddc286839908f2250426684950cee25f423d83a321d111e608f85ab035a0ddc27584970d264c6c41991e12b01047e044811f042e11e4466841f099a23dc463937d0fd61ecc41084a9035a0e8c3cd80b1285a476447944a98fb2005223cc089083e047c26684ed08f222d420f84cd023e085c46344798112047c25c84a9083d047e00a864d083e13342a0811f12fa11f427e856d0fd245fc96b8926823f4c6c00a841f099a15041cd8399106620dc37f87cf023e027c27e856d08f2108c303847d11d61a4c19486c4823f0054326841f0a82047cab5856c883f107c044837709d6005428685051142084446692e5182e255c64989968a0b107c0448377002a14342d285af0d3e1254349931b106220841bb8c65073632fc37788ad03a6204c67e8d2508d233aa20fc5eb002a16941cd85af043a559444b85050c9a1a7c45083bb08fe1a4c98d9111106e12343e7841f0ad917ae00a839b07320e7c04f85ab011217ac10e8be11142124c625842310fe1a4c98d860706524a2a3ecc50f17f916ae2d580148ce34dac93d45ab8a220dda253c4ed0d2610762a094350ad90e766328c0e86b319cc2a5936086a7141c195828b8a8e15bc12dd23724ad096680b87ea823f11e41ce8c56804f0d9418f8388804711cc8a2401d8c6e48a200ac023002a022400e885d043e141c195958312ee307c4b485430ade1fc43cc838906ce240a00ec83d002b008c1bb8495003a1bbc08f8259002a009c5e3881284b325dc42e88970432190208fc6ef06ee319424a81d1099a204c1a68da9023e009c0728bca823f16ac2ce862f18ca0e6c6688cce804f0e6c1cc8cb6803b125401185a50b3a007401385590b12158c69181ad0c1e0a2a013c01d092a008c2d2859d0c1e0a2c42e88970432096a00ec023002b007400a80a080470d4c08f8377083a142c2488c65004e007400a839900460d6432f87d901de03a49cb84a704b238a402085751fc23fac7d694091f110d662488c6506ee142c3778671102603a45e5425b86ee300c2ba411f823e02241a984930de2307c12d835909d6211c2b987f10f320e6432980ef126e1ca4483484786a6096c24980e919b10d662498c0c84b7047c04486f106a621a407791d8823f02241a9839b09260d644b98869099a212c3ec841d226a096c9e5811e8fb3133463285ab0b3a197c07791d90c5d0d662498d2286a7363c1a980890fb20d644348493099a212c85b8329108d212e10f8bf2908f0cac42547d987360d647de8c651fd6124c68d435987360e64249865908450d4e6c785a5004e00742d783770922142c3ec86c9182e05cc34f8cb30aee204c442835906a6211c18288a7187532ce24887d907360e642118d8f1966193c5604cb38b4a16bc1bb850b0d3e009c00e8c1702e60e6c1cc8423094e30ec453921d060d30ee632839b182b3eec7f4884388d23f223ecc39b0732124421183770a1616742d7867f0cb21f642c485591966129e1bb84a7108d1f662d285af0ac61a7c6918cbf0d263052338c027003a074c0e88173108e19c432087d9108630ea6c7c39b0732124c211865907320e6c2498421066e363c6d2850b011225cc6914da5866e124c1cc839b0842363c69185a50b5e305434f8693197d363e9e58517094f31942ce839b0b5e158c60b867f0b1215642539173225211a48a34d2398ca0e6c7f58fbd1a3711a47e54d199f0e3fa41478e829a1f13f49e64d0b98ba49ca682d49704c209bc8424c6798ce3dda67dc27104da369267ad22726f933b67128f7105023f8a674ce1d1ed20a047da49918cfe2642672d1d309e64bda445d2d71115303e66c8c0f1f8a11cc73d4cd998ca303c234846b1d01300e632839b18063ef2669cdeb04c241d2230c46118a933464b489030c3e25da667cce51a3211a467a4cc787b20fcc6e44cbf98ca0e6c8a4917508d244aa607cc6507363ebc73c846d1f6d2f2e5e582472c212f3e2398c0e979731941cd8ce704a2337a5e3c39b073232fc5e78bcb178d32deaeb8cdf179a0f9c660428b87320a2a46cc5630702082a456c8d9285a22b246cc36904224b0c46c4cb3894e3fba649c67318e70c649774c658b56169431c4c5788fa11fc4b448c788fa231a625c4eb17fa096a4efd0ad2122) (ReplayFast.packedGroup 6 0x4abc696834b0956336a1a5cc371a5a3a6c2528d0c85ff005436686cb082e0bfc68b85f70b9a16cc009930e85ff105c2058d0d05fe34bc30385e1069633fc1f98be3258e3bfa1a5c40b1a1a105c0008c8f0b7a0f1c61b834b0e9e201c17f8d2f0c96349c32684550ba63002326c60727de3bfa2e9c001191e16f421b84532b3e34821e3c001191e16f420b840b1a1a14ec2968d1d0ba640dc6908437078e300422f828104761d3c40393030c96349a1e3c4170816343481b8d1d0b2e178422a8cff07e60f1a2f0c53506aa1784b15434b8002323c01d86cb0d9208f42e282a7069634b22f0c40b1a1a178426a85188bc3083c29a8355036a58aa20bc40b1a1a105c2f0864d20663112326c53506aa04f4b1545e199fe105c66d82ff1a5e1b3436485e1161a10ec690862f0c9e19322f0c4170002323c66d85c7007e0bfc697853b0a5a10dc22c864f1a2e1784737464d8ba23bfa20bccdb082e345c1f683e517c6130607a8cfe882f336c20b8be307ce128632d8cfe882f17dc66d840b1a1a01cc99092af186e12ac696440b85fe34bc29a835506b614e4275841719b6128462284e30982208c652830b05d62e3c1f483eb1a2e102c5f144a185fe34bc35890291a2d105e17f84170bee12822cac6b11a5d12862508d2e882f0bfc697841709431ac468b44178d9a1b2c2e68e2d23f50bfe29a8355200e58ac17f8d172bfa34343008f6b0d9a1b2c0398e2d17c617341f58cda85ff180417f83c7878e2f8a17fd007188a083cafe8d0d0002323c018826f00b6063c1fa808d0e0e465440194bf194a0b74a7542a3a5963292107c20f19760a8c39b8d2f0d5e204c69642a399761b2468b86b92b7a4734696420f85460bfc6778823041e345c2ca95bd09a63432107c2a3045e0bfc677955f0c0a083c1aa835b0b9617346968cdb0942343490f956106090bfe00a82a3045e1b3436582ff1a2e17e442585b285ff32ec0008c8f082e2f8c135803107c216f417f8c4512ca1c24906864d04790bfe15182ff2b790a8e16e8cbb0002323c20b8be304d600c41aa835b194a0c0c180900719de40ec3aa8759241a4ad4811880f1a5a343432684d7047a0a8c2de8d16841f32ec0008c8f082e2f8c135803106aa0d6c41e82dd108e083c652830102de01f4677903b0eaa48348118d2d05461934a6c8d16841f20f465d8001191e105c5f1826b0d9a1b2c29a835500ee01fc03d8253041e33bc716884b1a2e0f84a17885d95de0e7454a484b99760004647841717c609ac1a6835b0b961734a9c8d2d2b920ac457d484786aa0d6c181807b060920f665d8001191e105c5f1826b0a6a14e441e807f00f633bc62288471a5e13a417284c71611211e365922e907b20f46978847297e33ba423c83d1a5e329465d8001191e105c5f1826b0d9a17c44238759219e382c622807518320a3cad78d26908f32942f8883d1a5e32ec0008c8f082e2f8c13580310d964ad44078d0d108e34b4811874b232a433c7058c4500ea135c60c86a9051e17ec69348478d92473241ecca500ae32ec0008c8f082e2f8c135803101221d5490690231a5a211c03e8cef107a195a423ccbb0002323c20b8be304d600c4652805701221d6495a8c45031a021a41ed2dd2b91204e36586c90b9619fa3ecc31915f119360008c8f0d920a9c15886831a59180e00a822f0d9a1b2c1ee83d11a2e336c2fc85cd0b6516ae0008c8f07ae0f741e88cff1a2e336c8b893e7180208ec690441781ea32ec00084170c9a529468b95bd002a33fc36686cb0fb2329411780ef2436180c2d98c010b56349c2e985df0296336a3ecc7d90d7a34323ecd26b19de11a469387198bf64a8a326c4170c99195e1aa835b0d120c0c928464d81de193c2d5441799fe32ec0008c8f0a760d54296835b0c9a329412f8657082e336c1f183cf1a1a33bc97f926b0c9e31141828d2f1a421164172843b160d105e67f86570a7614b420b864f01de117a32bcd1707b20fbc6778d0d24d656f2326ccff06aa0d6c90d864d1a2e0f641f783e519de343466d87d727b119366938cff1e8e11b460c45eb8002323c2f58cbb294a09ac12f8be3194a01c490e45eb802a000464786cd0d9617ac5f1826f04c2345c652822f1fee17e42d985cd0c83196c66d853506aa33fc1f3962a8bd7136c03980f500da33bc2d7ccff08d630622d5cd2119fe0004647853b0a5a117c600843f05022cea086c6770ce62e0a085c10b021a0d140fa45a5823e29441088aa88b3b4a6c0014579802a031c38c4575802a032c92245738ae63cc46c081811dd115ce76e8d5702fe35aa289c32b06422732254c11b17cd0e7e4da821113410e6e7f994f70dc50e661cc84ff09e22c6a1ccc9d709da27521bbc3770732395421d8e4c873310fc22090e286ef44bc72f843d21e10d067fd8ad504222a0a08fc217043a2882044c31d071900561bb808909fa0e641bb8089023e005409e8541141500562b980150a260d041cf839b0d1212a44ce919e8ae7047c1bb80890a8215bc3f4917f08de222a289c3770112047c2ba943686830e6408f8341073b4b5c8c0923e86830e74490891b06ee022408f836506810e661bb80890732047cacd87e922fe4b5c45c44a9873a0ddc1cc851309522302289c3770112047c2bc86e925c620cc41b91e10f9e144c2ce94370ae6147c23584c88b3b)) (q (ReplayFast.packedGroup 6 0xd540b8960517aa05c416c81ff199a0f9c123c65d19e507fe117955f196231040c6805b00023214018826b0bae344c9ed902282e332c40b8900710461354aff8d1482e301ec1178001190a2f540188cb104d61b24671805f05b207fc0be808d0e1248348118d13048e33342e38170848f0004365834d0d920d6c82c85d705a21a020ffccb105b22f5412381fe85b3197417f424780020d341ad82d9048e41641699216848f00046428cb1069a0d6c168824685b300046428cb1069a523c0838247a7e230aa0ffc01517aa338c02f8001190a09ac29a8355199a262c66e8c2b020e07fc5fc804900523184054942e83ff0004642826b03fe091c0768cf2848f407c3cf908883ff14d41aa8308839f00e407a864901d234440e78cf2800b00e432e800480130174a054005807200040ff80050b7a16dc260400585b200e41238649001207fc20583c7000a017416e8001082e12843ff87fd1002483492992b50a36131c646451b80ba0004a5f858d097249e463f84c7806208f4904808c894317943054417848e07fc16c840b0d2a0f1a002c2dd0816000463b8c9f044a16f420b85df15c6001402f87ff192a52fc651868f2c25102e000826904de31da1e3c2d903fe002401c82470c9200042058c89193e179402e83c688170b640ff8009007200042ef84a100ba4b9c20591950ffa1484260c653190d12860ff85df05b200241238039000231dc64b803115c61ffc400920d256a2ed42508beb0476194c64e44a1848e039c6034417800231dc01885df0b51102e2ef83c7a5ce46543fe8ae285b30b640ff80090072091c324800117862f645e085e50b7a098c57187ff241a09fc5dc80e700022f045db823b0ca62f5a16cc1ff0012091c000853506aa03a4a178c49188e461c131885c84ff0a3c0318c8083ff01ac67980390c92344400481ff0a6a0d54630942f2b2e01d423495f919c5002601c806b048e00041a6835b001232146798c9b04fe102c63082ff17aa57f41f38261006234546668817077a31040da84d526820b6419c427f99e614ec2968d0107c60fc46668bd5008e0f1a004c24700d600e40ff840b00120ef413f83f307ca2f2213fd5eb17a100261ae827f07e60022205c1bd0a7614b407783370ca6117c2058c0505f1102e1aa835b2bfa3c0c26a830a878f194c151c0ef05450ef636586c92a450baeafa83f307ea33c2123c0390c9201ac965824704a333cc688846919c5091e01c806b25960bac00082470006337c67b825104de2f440748bce848f00e403592cb05d6091c1de800108d2322430b8bd8877b000429d85350a5a14e45e6882f19ce09bc128c63715dd091e074824704a2339a1a5d5110f210bae17592cb05f356ec9b142eb8ca64b2c17582ff01de011c17c42ff86ba33cc5ea83db19c50be629d852d08be03dc1d980710b2e4baa175c53b0a6a0d5429680e700ee117c97582550b2e0bd41d9820b001e038a151c45f0761083e2f18ae282e34adc11e406b8cb200e6035803902e2345c1078001191e0bfc5f18261194a3fdc320406b807205c468b82a3041e000464785350a5a14e42e68efd00d63a6c2fc8ca504c22f8c3eb81bd0cb649f2035c015054633bc0b88d170072083c2e68efd1a5e17b42f58c370002323c36686cb0a6a14e468684df097a0be41de896b0f5616cc95085f9194a09840358be3008e1c5c62282eb26190be668681711a2e0a8c67783d7094100e601c81711a2e0a8c677820f0002323c29a8539078e17d440187370696329416e82f9207613843aa920d1dfa3a6c2e48cdb2b9234841e7823b19fe03c460043c7807205c468b82a319de14d429c83c709be13a42058cdb079e1282205c7d717c60f6c25043c7841e0a8c67781711a2e00e41e38d2f0816105c686835506b61a54584830b0bf23a6c66d95c9079e06f467f84950a35105e6228d2f06aa0d6c3018ca506160bac584440b807205c468b82a319de083c7fb8ca50d2a40ec3aa920d081634341ef85ab17c5102e10781b50a310f1e0b88d17097257941a5c6cb0bea1a7a01cc1711a2e0d2c01c8d270be612e43658ca6807305c468b82a30c6200e4250434b82e2345c1518cef041e2c3c1a58d270bd20ef43d7875b078e32940359024878f14d429c83c6877b49e41de8ca500d23fdc622434b802a2c3c0b88d17054633bc1078001191e1b3436585350d9214e42f988e316264abc2d98d2d0b6a173466d834b0f5249e465283c79fee200c274434b807e483433c823c82e30a8c67781711a4e11cc60c846901da33fa0b8c2a319de05c468686cb0a6a14e41a58ca5103605c42ca8d0c869716540008c8f04c60f7438c4171854633bc1e38be302e20f642604171878e2f8c107834b100632940b882a319de4a8c2fd8d2708e603a460c43c7841e0d2c0b882a319de178c29a835507c20f1c9f584b90b1a0be4b1543c780020f1c647434b82e20a8c67785350a7234bc17f8be307c20d2c62284e9098e2c3a1a5c2ff17c634bc0b8834b194a0a8c67783e12bc60f840008c8f0bc61a5c9f583c78f5a2004571434b854633bc10782f507c21a5458242ff854633bc07480f50b5d05c61518cef041e0004647853506aa098c1378ca517c603a403881bd01ea028467f8c75230e05c41ec95968547000464782ff0696345c13182a286970bfc2f58c370bee) (q (ReplayFast.packedGroup 6 0xace03c91fc856315542458588855f054c0ae8578855701347f983b7052f175c37140ad8c2602b421a4015802a43fa141c0152a5509f600a954884bb0054a984251802a516a123c01520c108fe00a947082d300540b44151802a05420ebc015279d073e00a867a82e300540eb40c3802a40d2014c015005101ae2f2805d04d600c403592e701860c6c04640c38b7a1c6c384406b80ba16f413580310eaa1d6490692b5047a0c940464037806e03d432d848d01da125432a80f3092637c48a68ec722a63f447308059005a01ac06190f31cce410c140823b15d21d4410f901a81870fb48ff406ba29a09bc134827100d6410a01bc03722a6194c8ae406ba0f642f43ab93d722b61aac8ac406380ba118c0044037847e01ac03186192262181c12e80371cc203bc6f883f302e2410c733824721e500de21f80a504a243cc7339043006e0a04924823a80d718648988ec701d2039c6f88e61005a01ac8a683f30186410c73390f304fa097491140c3a26210fc0e780c30476120c3e0874e80c7018c11fc06b2299018e89881cf2086399c87980631be20114121823f08d6176488b915925e612ac83d8f2704ce0b1c85e406384d241ec979806284fb454c89890f3087645341f28ec701d2039c6f884291cc2078c134827116762d8c14b82830eda1e541c3425da2a6453489880c32086399c87983e50876094476380e901ce10a40f18b0c84a30bcc6f880ef1cc2052c23585e5222e4bcc83d41cfa262098c137907b1be24bcc0748038818716f40618e6101ce03bc7638df102e3185c1f98031176a445c95a92f31002148483d40c3806e10fc140823b15be1d3c40387150b1e188c06180c106d609f410e80a5055501ae32c915c807300e4763806388d6445a01cc46908da3ada002c0730f05000601c800500d6018c0b880010cba073a07fc1af01fd073e0e795a7039e0d541ad8301240209441de825d19fa0f9466a425d84ba0f94ae0425d877a56fa128c1cf06aa0d6c18092011971073e1ad835d0c0e0be4963804706aa4acc1808cb90d961a842cb925c8003073c000800500d605c4184853506aa0d6c6248c4d230e097454a88370e8245e409e825084bb00140358171061200046248c4d0cae1ba20e7c001000a01ac0b8830900c613ac3648b13039e2c442a28c49189a195ca1b41cf800a01ac0b8830901aa0004031853506aa3124626865725c631bc54a87a50416135c28c4001800a01ac0b8830900c60004296834d06aa14d4acb81cf162100061aa85352b2e06b4000834d0d920d6c12e81af0f4a0b443418cb884bb14d41aa942f069a14b44e88219122628ea0e7c21f043a274451d81af03e905c615892cb02e2486c07482ae82e300140b882b1007201ac031825d039e0acc9968cb8856700041ad834d05a214d41aa81bf2b2e30f44fc8bbf0302306a12ec00106b60d3416892cb0c0e1b2c29a83550d92197434083bd0b2e174412e929728ea565a12ec0010a6a0d5416c81ad295209741598c790d663232159c2b3195233045e6914118490ace30b960f17bd05c61588039000a01ac03192cb0c0e0004365834d0a6a0d54364835b02e20acc16990590cba545433f85d125d601dca17929705b10b869e5851885b3000462a8c47177e314462c8c6300622e8a159c00500d60ac436486830a6a0d54b0381ad2952097465c42b18072001403580632596181c158865d06b90ac61aa835b00e20a8c3eb80f505f10abe29a8355285e1182151c6f7060a0952048c03100b60232031c06300d6001404886cb0a6a14e440d95a281234b2c031c06b000a00041a6835b06120a8c03182eb05620acc04882d917822f4c5ed83e91792175c82c85c3078a0b445dd8bd7055e2eda16cc0010a760d3429a852d06b614e41fa83ed1906341c66585d720b2170c1e282d11852340c5fa82af855e0a0457042b3995e0fd45e242b197860fd464c409180020d6c1a6866d05a60c241aa809117822f4c15883dd05b22f348038301177a0b8457c409180020d6c1a6866d05a60c241fa83e11906338401882ff204602443a59007232a3a2c61f406380d6001400082a3061200e417186530cba192417b85b7056631e45e28c91195632d4031805d23e630240738bec85670bdc29d852d06be1af482c8cf11996116415942e380d600140008309078d018e2f28ae30ffa46542de806304fe4b9c65a8cf705c60b842358d251886401c67342a380721974329806b0546317c01c800500d6194c32e82a3061214d41aa80e9230e2172151c53506aa0a8c074942e8613000420b830918f1105e000826d04ce31da151d5a5008e14ec29682a2878f0d341ad82d115f60f1c0e7440ba41613821e3c6c90d050c26136826319210bfe65782b11a0d02461ad8355060632bc64c80911a110b665ef800117822f141aa835b17860c0c048c25f27b901ae0358090856b069440642b388762c32123c033244507fe18b944c839f00040e78c7919160acc60e41cfa4ca0ac415a8c2282e301c49904091800232140028cb10072073c5ea826b006205c464d805d03fe0b6417f8d1501221d5490690231a26091c1f383bd19990bfe365835506b6401c30083010d4107fe01c8005039e05c464d8001196232145ea826b06aa0d6c32b8d1503fe401c620825186023a620ffc0390cba192412841718a6a) (ReplayFast.packedGroup 6 0x11b47f4489d90ca3f7c1f7889b81ea3f2244bc8651fbe3f5441f923311171adc7f643f987f20b6a107c3e1041d22169658fba90eb3a0c99388848c8721d432184731fd1221632d887f9f7621d62358fc890d30204a2a865b01ed219632c8ff08c7703b47e4441381d2364413083db01ce00242348e270e123fa4906863b0476001a03ac0e91b22098401885cd001a01d403c8f3d1f764fcc7ea8413261d21763228fe890b317147f6406380c6039c713406381aa31ac0748d9100ba0fcc9fc806290974b1c166c6b91fd90afe42586731fda4f5c90182cd057e3e6ca6b885784e23642425c2cf22d63fb416386b91f35211e7cd826d1eea011435c8fed059e31ec16682bf29ad211635e8fd4880b3f5435e86b71f363fb49198f7504c63e1c90d8fe901d23a0c422840508da3f22422c0e91d06486c7f484731f7520fe35e8f9a907b00348fe482f86fa553a16cc209040e149c16c4177802200340bb470f81f60b940c1814e873f0e7c109870f143d206e19087c0902f0da410b878f0f22460c3979021030a079a409c62d091a563a2dbc5b72605203e1f28c0a8bc31784ac6480d843252d2056c44f0159077e1b981de851b0a3c146476f8f2e1dba231c05d08c509f61bc827c9007085c39c47fd861a36b23e0c89b0add1eb6443821d026224aa3d4c87d043a23ba3d2c36706d222023d1c5512acd1cae3d1872a8f3f21f410c88488eab21f410888ae8d670da410e86b3070d1cae43b8213107d1ace359878e8c470c3c14d94fc8be70da4ac445e98c9e196456045e1863a0c5449a45c3846608b498f458f893a4622250c54d023a12821bfcf7b28ae11b4117822d1f063dc41318fda86b70da42a881e686070da43d18211274a22bc60988c885df13f4ac1413185de0c0c098859f002600942d8822d026651ba098c35b06060bbc2fb859f002600942d8868102620dfc2f485c30b1e17846188c3328f246fc1c087a28bd3167c00980250b621a04098858f0f3d0d6e1778871065617cc31143038bee0c0c177835b0bd20c34395951310e11cae2fb830305de0d6c2f4830d0c4719ec2fb45e984321e8c9e5872a86b70c3417785f706b6086443884e38aa632821adc30d0bee4eb492b42ef86060bbc2fb84e3061a14342b0835b26be1d521adc4e305de0c34a8942ef86b6138c2fb836905de2524190838529de1e42177c5530b1e0bba1adc4e3060617dc1b4822f294e0d14a9e85e909c617dc116855306d20e2c1ad82ee8bd30e2c3c7862323a1138e181850d0ac2169c2d887a525ca056c35084e509c614a42f492828f4b17dc10883030a1a167c2d888d5092a4e942c585550cfe19cc32988c30026008445880d30c3e02f473247a384320844422479f8bc23c3a1adc66d0f220d6c16b4783891617b23aac915287e261a39bc56304150c0e2fb87370b62169c34f822f04661d541868321060e0c0c09e83450702529c45d893d04224c6c8c091788eab1d544c983bd263621c441c92e50f3223543acc21124ad1d563aa95130432084443292e511911d561b493788e6f1cdc18c832911c11cde39b931b24e6254a39bc5f706d21fca395c69510b1185e24792828bef22a41b58617107e0cac2fb9379113917de4548617107e0cac1b585f72442084c34a88772796223a38dc54b0ce613bc92a4715a56250b230bc8a90a96185c4478319194222a230bc8a90e2a22740b0871b111a0c8430b854b269d1c6e117832f29560d14a5347198a8a085c3f3471591520dac38a832f111a185c9c4854b11511c564548715125e223238ac8a90b3e16c4116867f0a96125ca16867309de0b5c412811126d91bde426821911011b36285858a8bf717ec41f821d10d51b2e14d93108d675264495468f8a8a189a29cc1490a7119ee1b492132969195e39693d48c9b15142b745f7aa2622a22f0c5e10bed07e62af81f88c834cac36245c38b8624d418f88588c630db43c546238d2a25822c7c6730b1d185e33a88a88c27512c9f088a28c07087444e45f78bee215a2fdc21f0432228a2fbc11d107d05e60bc81970342068c6ab417982f236f40ca8d5e82f305e40c98f0a8317062c2fb818703263b822fbc18b1abe05fc6b8418b832e06840c58d4e8be7086445445ed8aaa4bea2f5cf651afa3dfc1308f6c8bd3169c00d848f23f5178608c811b111917662ec85e11e360f9c78945e187aa0f6c78a45d99ab635641e78d5c8ba71bec3d1436f86de086496a45c3861e0c5c42b45bf8b4e08bc2d892b8878b0f141c645b391f619d448a45af91be19d447a45ab9cea0a0473f4595802600942ae87fa8b1f19dc4a4430b82b21a7c18541998b1e35bc7a881991dbd163e2c78d5d031a3c222c7c183030236ea29cc4ef296114d69fd917888c3005c00684608a47152c3b94521888a148c257451b8ac60ac226bc61f06bd131e8c2923e898312bc08893ec894319dc9b044618ac60544070820888b34d6c3c34417871e4ba21e3c47d0ad90f1691b856e877b0864195931b0e6a495a1d4c46508d21dcc41886e486bf0dac8d1838a86bb0da44c2435b82221cbc8d241a983521cac1c4434d8c6e48aa184d18320410bfe10c83650aa64b5217cc5632462005410541a7834e45e217bc21310e90bce248858a85d716fc1f391e7075102a6054804900290b8e8c382d9868a07da169c1810121)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x694116811118d60e4c1ef806d1d0602a400a8e27014600b40478daf056a458c384870709761c4c8ca903b05be04143f78437017e03041b9827b068501b600486431fbd01ae01780091fbe4b847ea803b1eea19a47cd806b1f76164c7c3921d00ee21a2035c02f00123f7c970803b1eea19a47ea8f9b07fa416435d8fec807700247ef803b1f760ff48158f8700d601d4902406b9d0600247ef806b0cb63f22035c02f00123f7c01d8fbb20563e1c130803125c23f541f88e9710b900ee0048fdf00760984035403b80123f7c01d806b9f0e3d1c3218e82807700bc0048fdf25c23f541ef805100763f248b8840f1c4e001c2e08281171900ee0048fdf08d6104c7414009805e014c004926d1fda00ec20681e4807701b47e4400980123e1c9798fbb007601ac7e4406d80123e1c9798fbb00d711ac741807700d900ee02983cd005e103422a84531faa389c003803b1eea09bc891817d031e029479e403b88a21154029840d075600247c38081005e0144036902d003201ec0e287fb02650026029803b075601ac0178009205a3dd2004c009256a200413485e500a60f34571403b80a600bc9368fed0d6e3f541fd840d0fde3eec7e4824d1ee9002602983cd007600247ba40a5820e014422a84510ff6490a01dc06b007600ba035c053079a00bc7cd806b1eea1ae4046c2cf1fd901b6017805100da09bc7a28f7480db01b48f78fe880db4bcc7dd85e300a60f34017805100da3f5435e8f9b1e8a3dd43d38f3d031e0374934809080db014c206884280a700bc82c8fed0d7202947cd80531b2201b47c3808d07c22212046c06d1f0e08bc046802f20b23fb4028823b049240dc98793570b2e166428e85550ce619dc589825d15f50926017905903ca3fb2036c02f20b23fb4036823b83760792036c02f20b23fb403681e58d6e3f52036c06d00a63644017805118da31bc81b930f0b2e07941f083f31f763f2422583c883cb014c6c8805d0bca00c4046802f20b23fb42dc8d1e80db00bc0288019242e40dc09982c52851014e01784db00da014a046c02f011a3e6c01d8f7504de098c6c88be51f0d00ee2ed902c805f21947ef803b1f360794017808d84da0292017c03b1f3621947ef82cd03ca02347dd803b1f3600bc4328fdf1dee4b1c6c891f107c258a43a68f7483cb02347dd802f081a3f242348ff10c923fa2046c02f07f60234052d1f11ee90236017803b1f3621947ef808d10963642046c08d00763e6c4328fdf014a3e1c0f2806a814b00bc1fd92ca811b21940468fde807721947ef803b011b178c16a8fba807700ec7338f74807700bc1248f87014a36444328fdf04de0234713823b23de3fa4169803b07f6103438142d390ca3f7c01780a51b2209bc77b83f907e61c8c7e4920d08aa17149f78fec807709247c3802f014a364411d91ef1fd221947ef826f011a389c8ea80070c2216f477b803b044a239457187ff241a1fd42e2823d0cc23fb415394f6847721947ef826f1dee00bc03b807f00f63a0c7dd8f3d07c211ac1698fc90e12103490692dd10b102960238415037a39ca046c2491f0e00bc77b808d1fda4b1c6c880a508c60b4c7948f3d1ce21e9a052c8651fbe3bdc1fc83f30e463f24906823a811b09247c3802f10ca3f7c77b85c50e964c1c052808d07f30f341f08fbb26764c5c41193011e79029677b85c50ea24ad411282491f0e02946c882d3011e3cf40be932e84930fe40268e27044e399c7ba88651fbe098c12480a51b220174844846390ca3f7c2de92d887f3089c7338f7510ca3f7c1318249014a364402e802f18d60fe471384bf1fda175c98783fb081a3eec7e4846908d6118c84444bf90ca3f7c13184bf1ded0fe61138e671eea21947ef8263049202946c88ef707f23fb425fc5c50ea24ad400443f990ca3f7c01785d7076e4c3c22a83fb1f923eec126c063114d029677b803b005e011c20a92c701d206f43eb80a101de23947f68e831e7a015c71385c5014a198a124ce671eea00bc4328fdf03ca02366c88047011907961e688651fbe098c124802f00ba0f841f98fbb1f920794006804d2502389c11d874b232a09340768d18847700bc11d93e9000d0796a0c800703ca0a041d9c0f31c4d0796a0c800710ca3f7c1318ef7007609243f0874b0e9e4654403824d0c963fa468c85b707f210dc2cb83b2811b0f340de80a101ea01cc7e483d91f75014e07a8e8300e621fa017c8651fbe3f5436b8f9b00a621947ef808d1f761b5c7cd82d51faa12fc6c88ef7005e31ac2de826f0eb63e1c02e81e508ba1c24383813d241a46540e0823d25ce0a9c16e83348eb721947ef84bf1b2209bc2de808d1f761b5c7cd82d51dee3f541fa802f26763cf402d8d1e85ab17942ef8f8705aa3fa236bc865108a3f7a046cfd510ca3f7c41f88651fbe3bdc7ea84bf1b220234029cf7500a640e4445408d861a017c2f183b903360fd40178c6b0b7a09bc04687090e0e4834929823d27d6037415386d708ba3e1c17a8332897f3f544328fdf1dee225c7ba889d0bfa3eec35e8f9b11521eac3d792a10eb61e7425f8f3d03624cbc19b8f8705ba098c81d44bf80d212fc98682dd013e0cda3cecfd510ca3f7c35b879d1fd922a64328fdf0bc6011c06e8f3d0e2e10440748fc9114f11ac74148a1a5963e1a2fec0f51f92001407485fd1d06) (ReplayFast.packedGroup 6 0x16b42d380a50c72001207ccecf04c63aaa072d11f04c641aa002c619045a416c07c80f501d203bc8a28ed71cda0a0421f890508d6078c0029126814b08bc05280f501d203bc07281331d863974aca9074826703d407480ef0c3208b42368e0f05a610fc482846903c6001475d40e5845a000c2368e9c814b18642d3859f045e006c11680c10cb60b7c052846d1d3a039c05f80e508d240bc8fd900507fa04cc2c581e30ad62602052c22d045e030432d82df044602941a1890508da10fc17d80e705f90d0e116822f0182196c16f828105fa039c23682fb9a9a098475542238b4e167c30740a5886e1704116822f0182196c16f8243061a0f3405286110446245441d88f9260654641c38635100a20243c886f50f862084337868f09050296117822d18ce030432d82df0c320a04236846905f60bf40738eab04c202943d642fd9a82098471f42fb819e563c1fe8e5285e30de4a1442df845e08b4669800285ab450c8b6846d1da90b4e76a82811d390b36117822d00060b341408e0d1cb20a3c71d42cda27a41bc1478ec0858b131c90a42c390fa223411b8880857f116c70d42b5915e085c477427f802600942888136849b085cab840058b4e0012124c93708b62ffa121d4a120ce40541308dc6848308bc1168f771fc2098c7c4410584c2041211dc22f045a422c82b82611c0904161178104844f08bc11690cd20ce098c80a40a98ca6167c00985b10042034c05481e5905e52dc34240a9aa32052c0d281e511aa46cc05441e5842e0e1c4c0834b133106964588217121d052ea8c83870f1e1e448bf8821034a02a4109814b0a9e20b49a7884d233e16ca0a5c14b1276217a0d2d51911aa084c9bc88711276264a0a5d31b12f104ce117822d20fa41241308df2820b422c83a8e3f050210fc48240f9845e08b4847905b04c2381a072c0031c6e10fc82b40dd845e08b4329864f01833414a4b900304d2414205fc0e9007708bc116803a8153230c41688b0814b08bc11694971b6e3534322828f1c0d028e30f88e8811b14b429791be80a745fc8c1805322f1022e34a800880f70ca465040778ab24a0c32e8c2c80eb12242f686530b1501c6a169375103d01b636888ba80d70c849a74063845e08b47b78f811cfe098c1478fd90c8a3f8a02fc54506bd016e1b3805986325412029d3510dd100ee2f5865918cd00b6285929e802b0bf417d8360801321947ef80091f5600541f68d9107ca226a00ac0091f5621947ef80151b22014c7e4802d0e1247a4b0080070ca63fc2016c8650012005401680530852108c7e48fab1b2200cc01d8fdf176a3a0c03c805900ba3e1c302805a80b3002400a8fab1b2200cc01d808a80a700247d580151b2200cc01d80531f76017c04588651fbe014c7dd85e300123eac01d806280a721947ef82d500a600b42008fd510ca3f7c01d80091f561adc7f6805900c74ad4400933080b300546c8803b10ca3f7c0048fab00b2128c77b8f29076a389c0be81a5031e01247cd8e2f1e79016e02d83cb09aa3cf200ac03b00123eac4328fdf01ea3f2400a814b00e900564328fdf0bca177c00a8f868077018c003803b00d6364201dc06d1f0e21947ef8c6d18de09c41378f9b00763dd2035c063000e00b40358fe910ca3f7c202840908361c0a036c86500da3f7a035c8651fbe01ac7c3806d84d2098c6c894251ee901ae4328fdf18da31bc036803b24363dd41378d9080c700b44328fdf00c63e1c1348d91080a102420d806a80c700b44328fdf00c63dd41378d91080a486c204841b1829018e0048fab10ca3f7c2dd806323de3fa43088f450096389c37c84410f42201c15f862080db21947ef8f9b108e215a031c8651fbe31b46378017001a01c46c882711f363a3412185970b32095c11882f0807717549cb8241001e003416192eb0b4208c41788254805b00ec0048fab00da47a4016803b0ca23fc201dcff100c636440048fab10ca3f7c019806d23d2506c7e4843d1c4e03e400380770b7601ec7f485df0c16200495a8bb5007501de43280771fbd01ee0048fab00c63644019806d23d221947ef8fc901f218f4003407784de505c7ba406d80c636444328fdf18da31bc036827104d209bc7cd8f871eea4b2c7dd80771fd247bc00b800d266a3a3420182f080ef11cc234863b1d0501b63ff870900123eac4328fdf0b76182c2f185df1f763fa40048fab00c6364401990471d1e3a0a031c06d00c63eea036c8a110ca3f7c0368f75008a01dc1338f9b24663fb40318fbb00e602840de81e480ef01b47ba8077284a001a03bc0091f5621947ef85e50b76182c3ff91e90df201d2036c8651fbe17940048fab04c601b43ff933080eb03bc713406d90ca3f7c0048fab007e47a403688651fbe098c0048fab0b7618fc32a8fe91f92502413f8e2701ca3a0a036c00701f2226a031c063113501ae7e48fbb00c711ac0748e8280a703b4741403b81ce3a0a017c497085a40f2016c0070df20eca00ad21b1fd1002600a8fdf001236440748874802b00547dd80091b22014c2088fc9114e00b47ba80151f7600246c8805308223f240318f8724363042016c02f011a014c0048d91082a079200ac0090bfa3642004c0091fbe01ac79e80151f7601f49084015805e00247ef803b1eea19a47cd805100d63cf47fa8f8704ca017411392e11faa)) (q (ReplayFast.packedGroup 6 0x28407a824b11fa194c327863f06860694099858b256606f42df40a99d4e3a8432a863f189d017e02f822d058609a4130864f1d25017e002822f045a352c6a28d470caa193c31f8074804b008c47f88f9000a16b42d3822f0026006c11686390c6e0094050884d010a37fc6d98da10caa193c03a4025804623e431b85ad0b4e18e411785b1271a4e0c47e89090d5209fa011c5ad0b4e167c1178013003608b4012805f0ca61954327863f00da02a4074814b0c5e09040a691fb01424e0c02080f901ca11ac011414d81de0bf20a5c0a901de03a4012805f00da193c32a86530b5a169c2cf801b0b62476431682410bf64e349c1809f07960a0c0a5958b037206f411385c30bc1052e117805f0caa02a4074822d004a03bc8ec806d0c9e194c12085fb270601042d3801b0796039404f938d0c7e247c4a7824b189d02a606e805e80db195432985ad0b3e146c2b185890aae18ba02fc0a900be00142d685a7045e18e403690868153001407a865b047501b602f8005045e41bc2368ea701d208ec32c908a80bf00142d685a7003608b403680d5058603d431c805f000644f41318473226e4c64886405f800a01b406a82c301ea16b42d38639049a11b4131805f22c101b6002806d011b02a411d406d800a16b42d3822d01ea03a474a82630c723b2c02fc65905a90096002801b045a00840718025011a03d4169805f1d2a098c76586590c8a0b5202fc2d3011a03bc07a802500da017c002822d029607947e1864508da33b20a5c0ef01ea006c01080e3000a16b42d3822d042e08442f785f705f6156431c82d5029a052c2b0825f00810b4e04680ef004a01b402f801b0042038c002822f045a3ff47c08ea7046e036c3d6820512310236012801b0042038c002822f0476196c0468f810587001411d86450cb6029412682611a9611b46ff424d845a3a542369052847708bc1168288811b0094036805f003600840718005045a023411d8e95042e17ba11dc005004a08bc12680a98cb208ea052c22f045a41bc00182611bc9023600d802101c603dc09880cf0ab208b4002822f1b3e0c34054823a804b009406e407584c60b7a012c64f0ca60904077859f0b5a01b43178013004a02342ae81e128520de4052807503721fea052c05f042e006c01080e3045a0b4c2f78943036e0c7411b8e88811b03bc2cf85ad0c5e193c32a86530b4e16c4309872b00ea04cc0de869f132101b602f801b0042038c2d685a70b3e004c116806d011a184c395849526521bbc28894070c72183c98781ad0cbe167431680d301ee06e40de85c304220b0a046c01b0042038c04681e50caa029216fc2611bee378c2368d48859b08b41348d4508da36820f2c00503c90a263e2824d849a41fc1308df4849b09bc1318db083cb08bc116947a811b006c01080e3000a193c32d86451cfe3f0c2368fe280db3d2c2cf822f0b6208b48ec927b01de17a497a8d9480bf023402f85e903c9017e046805f116e09ec00288d500da0a24102d39906f236a4126406d91aa001403641e5811a0d9c45b8005045e08b47a591d924f619b405880ef02224b443fe8d950ec60b2c3bc88bb046e0af202fc8b700360084071800503ca233c02f88d5000a08bc116806323b2193c07785ea83cb001424a810580c6193c052c63f0685023605283290119029643b8613092a04c42ab8302811b22dc1b3803ba9360e12002c2cd014a18642cf822f0b6208b400286590dde00ec3fe8d9503ca17ec309808d020a0814301938301aa1e943598387111e221c176878e84ff1a4c125908c840b1e949bc41058d66228a046c5a7045e16c41198381061500162d685a70c720b34117822d01821864052834b0cb62b0416685a70b3e08bc009801b045a0084307827f06f604ec8f586dd01a6023407b80e3040a001401d82df048617ec16581c1080e11a481781051bbd09fe2cf85b10d0a09fa185d381061509fe30c80a50cb62b04166822f0026006c11680210db6149c2ad80d301ee038c13f82428697167c2d8834a859b029430c859f0b620b34377834b8aae47ac36d837b0d090b3605280ef23b218641bf834b0c9219643d280ef01d203d41a185fb0c26027c9c1938d059a2634a359378859b0874440889308fe0b321bfc0a501de476407480f50c3208b447c892b110e08741bf864519da088c23680030502387a1bfc22f045a3deca2b847d08fe11ac491891f19d20ffc0f1434b8b5a169c31c863700090bf604f85950bf50bee0f1859f24ba17b205fc0d526dd029605286590cba08bc11680bf05fa03bc07387fd1b2a00ec17d8131019e15640a58585230e08241c092ec85f7039ca8c834b019e0dfc1c3878f22fe0bea1bfd51906fe187ca82892286ff5464a828930849b093416988ce869717dc2fd8613043a4e344ad86b2868708bc116837e85fb029405f814d0de10bee96b88f884ff5424199414d8cb21974117801b045a04c46d4920f0ab20de42c2827f264205346ca40bf814a197430c801b0042149c17d935d017e0bf409885630ac236a490780e302960de407b830d0bc2457c2df40bf814a196432e8649045e08b405f837e85fb1bc405242fb8a4e029432c822f045a03bc3fe8d9500760bec06780a90ac61bc217dc5f702621aca169c217042621aa111c5ab1c1104ce009801b0b16143428580a0814b) (ReplayFast.packedGroup 6 0xe541cb81cb0f0e1f1c2ac84eb072213021d5c4eb0695070e1b4821103960e5c1ca87850f0e088c3cb872d027a0e240f3880d061a04440e1887286170c2c455437f843219ea185c34b10e506361bf818d07260e54185893325ae18dc419883510721e04380879908ee035491892bd070204f44b1869506324702185c30b2796514441892d724e62472185c491072e0e541d5931b04fe20c4275854b061607243b943ab985e24920c6c37f031a235c1d584eb0a160ece13f88ca875712440c683ab10f21564016830a87570e5c1ca81c90aa61e14414942c86ff00842ab8491031a00b499488cb09d609fa1a5c391072e153408c873110190d0e088811b27da252a185c18d0686465c18588ca8687227c185c4ef051d0c0e18c951285f31dcc17c42fda78609da17dc82d0c3e209c3db844885db19cc93042d58ac615642c442af8c3220ba0c6c18d0dde0aba15ac867113e09de195925684931e24222422383960e5c1ca82b4831b09dc0c68223028a2652111c277031a0cac2478223042619ea111c2ed115505161c984f9044605120c6c27703960e5c1ca85230426092439d879122f20b7c0c8818d07220e4c16a42f990624c6a176c55900590b567d882d51f450b7e1b5838885ab0ffc6c4414583960e5c1ca84f90ee61f540a242d38ab21612166c32b2a250a0e2aa848484ef09dc14182c38a96072c1cb83950f0e1dcc40f88310c4e1ab437442bf86d6072c1cb83950f0e1e3c40f83890d76189a13bc28310e609dc2b08995057e036c49942bfa63620d43808393072a11dc31b893284ef09dc2778994856b4aa48bc42778922092413b85850a52156445583690422027ca20872d0f1e079c92b8111061a071a157c24905e50a0e123827f132a1584157824904ee072c1c8839707260e541418fb11f4614943ed83ff0e861f2c8bc9345095d0abe1238872851f0e441cb86730a964984a1642478396091a141c249042222ac2ac84910b0909de29f8549090a2622111c27704450926275850b0a22092413f8866848f152c123427f872e0e4c126c69304ee1322124c50b049a1c2c12484eb04fb051413bd1e110664c6a124c4eb07220e5c124899504cb19cc2a584ac849309242a4854d04bb25ec9dc889e849b1e441098bf6849313ac1c88397095e044408c927b113d091e1c88397072a19cc120d2ab0fb505161cb8393028a132a11fc4b30a3e12da11dc5072aa508ce13d83670ba508be8668dfd04ca4212116c3290a25089e1ca83970ee5088e28f8693099108160998f43015d079612482be8123048c099402f8be2171c01980910e121c1c8f4920d232a494c813924f047a40ec86793eb0a920db413d829b005d075e2a2925a839f0a0413b41a5819e0df42af862d298e204c9ae845f249a14dc87d83fb09d105c61b595830a8a0e2435a86bb2389042e0e8810b0a7905a60bb871682a3054408d811d13550546532811913f100160028460829b0014157414b800a0be2099c0050ae904c60028578820b001413e40f9800a0972072c005048d0376002823e818700140b440a9800a0542052c00503ad028e00281ce811b00140b84075800a030a036c0050fd900a6002802880c707c40f983450a4e082a018c6370d4900962ad94e8804715649d240218ac6006e2ab84952521004e13d936e800b16b42d3800511ba008407480ef0026006c47787a9056a087c16c88490c72027c0d986372ab600da00dc013004203bc07480050036083495e8da902621e7c0d993288037004c01080ef01d2001446e859f0b6222bc3aa820501b6084c8ec920f11be1a0442481b70b5e0c847574013804203bc07480f5000a237446d85a7003608b40098023115e036c35282231cf6194c2348133079639e2011c013004203bc00288dd11b616b42d3822d00da18e431b8cec8027004c002802101de03a446e88db045a22bc06d82230ca63a12010c00511ba08bc00d822d0042008c32a864f00c623bc03a80e3115e0ad401280db1cea350c73d8e7d1cee18d4018805d08fe16a203ac01300c7008c32a8619000a237446d827b0036008403680e3115e03dc06d80b1239e1d7c3b493b080bf141c91c4025800a237446d88af056a1a92011c00511ba236c1b3822f003608b4010802501c622bc0e580db004623bc15a82230d4a39d473b8d43040203cc31a803100ba1d0473d876f08fe41549734023800a237401288af01b6006c01080e311b6125401180f7069623d409880cf01463b52012c013092a158c0118589069615640984023892a001446e88db04f61bbc47a81310c6e4b5c418883510421db4416829511d2035406780f68027001446e949b000a23bc46d8367045e004c119838b070e1ea410f830d109250c42f083790256533a002c005004603a4046802301d20372011c02311f20014012849300be03bc04f8105109a1bdc10f8213121e22c41068da880bf00942498005045e017c161823b014a3a9c322846d210d017e0128493004623e4117864f0c7e017c03186371b6609bc8404063845e08b40018e8708da3ffa02fc63f0c9e0094249802311f208b402f8075051e000c166904c804b008c47f801b0b4e47ec47c8005045e009445880db0152017c07a80ef01ca018c76081a508f60bec48240e58036004c01188f9004a22c406d822f000a169c8fd80a900be))) (q (q (ReplayFast.packedGroup 6 0xe5c1ca878f0f0e101406781f683df072c1cb839505be148c3c841ed872e0e542a58c7d0115012602491d907ee04440a281ec80930fdc0888145009207b64cd836b07121e44385808b87220e5c2a584ae809305141fb93cb12ba0e441c9808b1f623e8c36481452796257402481ef0aca074434a80090c02136426e86a1089a08243fc83aa811707b40f7808b27720aaa045c39107263e7c269808a87ef051493d899b06d6152c1fb8385128a1e449f688210aba1b544c1861f122106361b28677031a0e22209c0c50149100e0a284c3080510468d9882c881f126c0b281270b210c2e2a18391072a0c2ca7f844486170e441cb87b50f9619c2172c145114a15040a288a5061621e413f889f072e0e54207943702ea0afc172832b10810b962b2815b233230e41728890881f05144528393072a087c420888927060354206c63725ae1ef423b4409828a15142a78982880f054c0ae8132880b05142a085491305100e1ab894485b30eac16c43fd87fa05141c883972732251433c8911095a497c8d043fd828a0e441ca80b11222187c49684490ece473a1dac35711790bee1c8839505f509061c8839511660bec4624205839609020abc1f7068a0eac10382e302ae081405443ab81c20eaa1d9d38d067e0eae06f802886af152c1fb434b87220e5c1ca854107690cfe070935486170e5c1ca81cb042e05d215fc397072a15bc3e087e9067e1e1a15ac30d085d09f61b2831f0f8109961ab80ae840b14cc1024223ab321fac38582228493122c9414241872e0e543c3422387220e5c13241c38ac2006a0a5c6eb08da08020a2c1c30aaa05142b093bb04920516111814b028a090444f82111196008413e89948447070c2aa814b028a0e5c1ca82230482227c24481c906160afc0fd85630766162415a86ef0f1e26542a98786857f088c0a28241057d0c2e11181450482070c244855525060afe465839d124909262b081c30aaa052c1248144844715840e1855502960514111824989d61434124848904fa162437788aa8493070c2aa84890b121bbc1a5830a84474d7c0e1c14b028a070c120897b0ac20924111827d131106363dc823e8297051413e82bf0756078432983ab0dde15642448145048226549d28873078606341c994292b1e0d141bc905900a2052c4a59217261e235c33b80190b2e084c8fd8fb8875712242ac81450b121584428824113290afe2ac81d1028a070c0c683910726262412086ef0d92476493d8ac112f602b48b785610a7a4384267822284fb1404147424989d6070c28683fc828b06340e18967028a06b42b1935f09d609fc4b6850d04924ee415f4145831a070c4b383ab112a05149af84eb12020d9c0e880010aaa0e441c9827f12da143442d82490656476493d838902221e44385823f0cda20bc227845709a23e7a0a2c18d0ac6158445f896d028a55dc13e43ab831a100c27583ab10b6143413f896c880706340e1896726be15844b684ef04fd0ff6430834b11310fe61a28da8848313dc13f422789c2180416d42238aae10120e1c24107f21bbc0e1822704460bf624a928284470bf412081c30ac6089c0c68529051e09fc002822313290fe61138437031a0e441c990f522320ec41d7800d0e910fde1c8839725d219e493042fd8386090417e81c3044e01da185c28f10e50bf601083fc857f22541a5885a8483070c2b1818d0a0200844ba82bf233250b4958895084474a740ad8f6b09c1070e111824103850afe280850310b509061ca83970482072c2a487870f1e063428081ad0a0653cc13ec85b277a24e2120c18d0481070e0c681c30a0206b20e1c227031a4ca412081c30a022252120c501117d070e2a48227057e070a111c549031a0e5c1ca828f044625d417e81ad117e072c12087870cae2252111c28f044e100c11193290615088e1478227031a0e4411188d70dde0df4719923d21e9088e201828f0a920e441cb8393072a072c12087870ee609f443987b10f8e20c41fc84ad095e1ba41fb822288070a3c13f8549044e100a202c6ef0b0d100e24a9329132a235c9d28559038622aa120c1cb07220e5c1ca86ef1c6619b412043ff842214e213ec873132a09f446b4249851e25d2113c4eb044e092428683f98ac2152400d83f9051e235c439891727960cac1b3934912c50ff6147830a849313ac21b818d07220e5c1ca827f12da15241478995121611ec1fe889f039202f412443fd8dde063428c8391277a49ec315893f03760c8484d43f9872e0e540e582130f0e21cc427881f1059089e11383f9076713ac28683b30ac646642c6800904fe1a544aa43f987f20e441fe86ef1f590ff62ab8437031a0ebc7fc85d70dde1b6a1fcc22709d610dc0c68391072614641fc88d710e60c2c19593cb12c61a54004941d1f3e3e34a97833487f313ac14743b598fa12ba17ec18d1201089e0e584eb07220e5c1ca82270ab215243c3878f0f8e12bc08881f506c60e2a113c54905fa072c1cb83950f0e089c3c787c710621ba42758391072e09fc1fc850d076a227a1fcc391072e21041dac4ad0d5e495a17ec1cb072e0e541da83f90aa20bf21fcc1cb072e0e542a4832b0f0e1e3c1c4836711050ed60c681cb09d60e441cb8393072a0ed42a48787044e088c3c787b10f8e20c401386e9127212b425783f78d5606041fb43b58a92) (ReplayFast.packedGroup 6 0xb6405283ab01b90c2e31b8c5d0dd504be1bc812f03e1042e2b286c91582157c8ec93d1015a042c185445b8aca074437886a30abe476493d93d10616049c085845b015a120a122c6952aad03768c3835108c20b8a027c0dd03f1012e122804f009607e2292d0d1229d147e09a8ef889cb4bcc3ab82f509c913fe67d8dfc89c3149c96744dba3f2138226cd2cb24160c1a138cf7904e2099ca4f42719eda097c7bf422f845e09c46e3826920cd134e00184d304da097c83644d3a15a098c82e44ab9f2235446c0819d1b11106620c8fd309563e8a268c5450a86285a267c5450a862dba265c3f507d2372a260c0db0e710ad61b484c124ae1ba41c0816d05691306ac98b5a81f3156c07c44bfa9c61cbc3f5959a897713f43e044b585b613a2259c11d06b9089e0ad8565044e4a72251d3cb09370cd42398f9c891f011c02881c08913014409c44858b2e0eda241c103105d11ce18c832b064227da234c5290efd119e344918c84e309c4117446393da203c46990d688c314ac057445b803e126c8c444578fe21e64a79415582be0552127c24f2661115618f84ff0f81114e18786c288a3120491a415582aa00a2227c3bf0841113623e937c889711f467a92d6889313f45be431186221b2a221d2272b0d04de00c800d026d042600f810908cd110627e8503143110bea798aba884b19dc363418d863e140c08d818c883f13f491c42ad8ec20d9413d82ad29f5053e0a7800ba542002a20dc5470a862a02189c29b0626537a20ac6951611104e2888282881b0e8c2224409875a078a1fbc7cf26f90e6e1cd83f6880b1a5459a427184e25352201c69516b907360878028809301240e6400b8092002a200c0490de50fde02487de876b01243ee439b80921bf20f2c1e5126d0e5e0c78f3e872b380c81b920e87270e842564391864e0c7c57f4357873a27c21a5c69515890d0e34a8319275d01ae33a806a85f70a7c6d342e9861e4d22172c38f25850b0e06d8012817f02fc9c642bf8c6e11f496442bba5624b0a155c47d085a48fc06d86370e7d0a3e195837e84ff1e4420f423b865608ea13ec367293907b62a281ec84bb4b0c8f2959a848f11f41a642058f1e1fa440f83890c9a1aec34741ed905a47944374175aa6e025a068c1cb230645fc174872080930344024854703da0e5c1ca81c909fa05d20f6c049043a03420a2c21904ed03460a2804906d223c41949193009207241cb83950a9a1e1a064c2110739025e108923e81171ab43694049812e051404588a501a238cc56085d10192234402484eb0a0613bc436898f278e4f2c34287650cce4a72068c145011603244688049133619cc277854b131e4f2c4ae8319269d0326045814500920324161899a819305140458097114a38cc33691d924f6033c08880c8812f0514045824711a209744cd88a50092140c277886d131e49ec9e380970222048c4a280d10cee03262028204812f022c0a280490a0225c4277898f0a0621b412388d104ba266c45284eb23b249ec9e381110246251433b8205080a032404b8911077e07141b684e5061a1a2437488310eee07b415d869b053625720f6c1450116251433b80490a0225c4452837d0abe13ac1c883930736109486e81ed0d0908161c88397040a12d2123c08b028a012428184ef10da263c0ad8565048d09760a286cf0de1091e104814507260e5406a82aa8187030c1034241a35e188a111ce671b2903460af80d0812f025c068d1d901930324068802883db172c2e4882e82af0784067855d0cd6048c0ab408b89fa0122031c12b05424e64099815f01260702024c27f05ca012412e827d0446022c031884f01160784031872510c1018e031824703c215140f681f1016209020f6c3790769018e0ad93812706018c1a78345051d022e08882fb00a20d5c04581ed0f8e072c8bf86eb068604ac09182bf11790d0e31b885485f7044417d430b8aca0eac104841305c50bee3678145072207b43788cd6857f0eac9c14223843e088a13ec2bf04fa25ec1118545043e219c9cc80b105f6242a13ec5450616219ca148379043e09f449f430b89860afe1ab893e84bb097402482e5069621cc10f830b1312150c15f430b8aba087c1a1830a8697097402482e506964ee41fb43fd891a06921fbc111028a0e441cb8393072a0ff41fb85430ada1fa43f587870f66110c30c882f24da332465e8cc3080214721fec11108fa0fde430821f06150afe19582be869749ec172425d80920b940a28397072a09741a5927b0a8205d43788c7086970444185c391072e1504386959884bb0124172827f042e0d2c4ca825d08fa0c2a1a5c39103de235c93d93b9022218ac462834b19920c2c24082df8a1e06b20f7c15b27024e0c1a7834503de018c147c1f5019614a408783aa83df04a409183aa80930b9413f8145131e01240f7828f10d90aae206892c851f0514147899b0806260c20483fc851f05141c88397072a49ec8ec93c72772044405889451222260c20284af0f9a1f443db870508921864417866d273623c20f7c145051e266c0f7892d06d65412147c14523b24f4410988d1018a159405280e7041107be0a28317042625749e588d0809305144c7804903de0a3c195886c851f157c02481450642467c4a241ef828a0a3c4cd4049871a051402488d103de266c1be855f0396)) (q (ReplayFast.packedGroup 6 0x1ba493984d70b5d0a560108495232e4b5c418883910421e6414a85192796037494c84730b250a562ac8495005a0a522c9c5bf2716279a14ac0210c6e4b5c4188833106a20848f0876d052a0dac2df42958b5a279c50d938504f604f42c98294847f08fc2d585bb06ce09ec96b86371072463c3cc80db0b8a26d22d5c5b3136d08fe24a85590b56170c1b585bf103e209441387cb0f6e17242b0802d035a156424a858509d619cc1d1840d275208fa2e4d17f263627c22e2c329070d170e2d589f5003615844dc89f103964ab22d5c5ab071f0dac1c785bf8a9e4b022d5c5ab13ce0b0c4e345ab8dde476456080b10c324b5c4188761239e26dc0e585aa8b7b50ac41345bb937208444d245b98cda47d2206c549085a11ec20645b78a920be22d9c211134513962d98a1d142a279427289f28b6728544f289f304f60d9c96b8637106220e48c7872f0ec21e6406d8387138a0c34190946d020a27fc4d8837b053e154405e85b1a6ce07aa2d7c69313e116b63498a1a81b34c6c06c45ab8dde38cc00d932924f619b42b084eb0222152421689e3092e36620fbc37927da049c09981f685f3125c17c43c18efa0f0226bd3cb13d50f0626b83c1004216a64f3827d13e90f0626b83c113c227bc01889c0878316b41e085ab073a276ca8689a487831bbc2ab8495158216a400d927b23b2162c31586290146158409385190266183404a83c1084516b64f389f50062271a2d5c9b72a1a267a2d4c6ef092a0df4719801b1b5249ec2c5862b2792158409b8519079603bc2f484228b4f0c3c14d823289af285426b89e48b3f55dca4844d789ae16742cf948d140d167e082950d136116764f9839d138902e62a883212aee53cc3d1835d0f1e02e405a918322fe036226bca1d0a9e135a2cac5512a8903668bc82010dd203ec06c8695029d164e06a92bc8b2300248dd8fd30d623f722c3d0e5225a0fac6f14579a136392c21e90b6825f04bc1d541198232046c53344838a82087c24184f50016017c1b38b428aeb19b47a54571a30a15ae1b383848a0b039c8ec4447a46e127a157c66d055e111a260c47d098113d610f85430906002c27a8543043e0dbc59144f5843e091a251c3671659120e27a8504883b500c41741058d920412102c47d0d321072084c83708fa4bc2082d1d9018a49ec1be855f03a20e0419f8133020a0424314848282e34b5c5b9408b86d6560c0b882050f2245fc410808b0dd106461b383651655060e1b48547032215bc3e0818314150c261ba82ba833b04cc027419186d2067425183890e5a0644184419da2f60da4251819d071115163948a468a730d9c510452f8c6e1dc2272c38f1059137e23e830a89b7317437244cf88fa342a255c0d5057d12a626d84de84b30d9c1b58b468307060c12c4175842205d20b4c1b102d1128e2a38816893f150c437449989ca4e8a0bcc1790955116e2769598841f09bc107441d89da107210dc21b06a5114e10e828a881f05f425441d781aa463a005c1d70016103c10f821713810e9e2a283a6881f002c20784530a820e741b78b2088a7002c221c39d13dd103e00581d7155e09f455243c58a0e0cac1e2436f86ce017a0ebc00b06de103c10e821f279626b450280dd13f6075c50b440f86de002c2b486f10946110ca92805f081d110e1b583691509103e4f78a1706d6526410243a786d6017a1b7c00b06de087410f845b13590dbe005845b06de0d4c52d83a58c6e15040b6436f88b627bc4d682b58a8e18dc27e92288523194c7ca425b852611b4148416d8a0e48a2051c37b01461b7a005c47d081e0ad400584cf02da15c43f8879902e2096c593416d928e27d2005c36f001605b40e582b5081e27bc42985430ae2200c91595570fd21fac2f3868b23061ecc385917909fa018421683a509321dca11dc5470a86296a005c4b9081e0ad40b6823b13de214c4d285432aae15c440187e90fd61fc48c1872f0f3245e48bd95450eb203ec030870f006a02d4005416d856a05b4207823b13710e962a180d70c660d349a3879b0c3202c441781f90cda044425b42b586de0ad21a6c3a7074a0e6a15ac16d081e0e7412389c082db0ad4207816d069a2dbc29c89ee869b15041a6425b86ce14ba0b6c40f056a05b42a180dd2796091c12d84432a2e1e5a221c027169e218c5ab425b93ea27a422989ea82db091c24f854310de1fc43cc825b14c2110c1b59557004e0e241c0816d0d1221ec52a425b8a86096c437449f8a8626944fa81c9085a21bc3f487eb0f0e1cbc410917b093e189a29cc36b0a5f141c195957e888729844318a56856b116c15a436f881e08ea15ac40f0a5e110c4f78a5b0a8e15c41b787e90fe22d448bf87990569110e29c844325ad14e64d68547069914be2078543048e21bc3f587f10e5e1e642978277148a0d9ca11452f93b64f544d2425b8656096a123c543048d128e06e84a28a3b0c3c1b29504881f085c10f840f1372112c4e0440f843e103c2b493cb08b6037423983350de21474296c6830ce6434a28ec6830ad2280433b84fd217e42cc249851c88b715a422d810a881f087c10e856922fa26b44d285652796103c4d4441186d61042230d42d23ca1132207c3190d2a0afc96b80d5106620e410487810f3204f48e040dd8aca103c06e80cb018a0eac16cc0a5041103762b2840f025e) (q (ReplayFast.packedGroup 6 0x9fe1bd828684f30d9c9b94053a3164e72024c049165e014c0be82572772294413c86770a9a04749b08b492796119a13cc04900a605f412b93b914a22cbc2d2829484af01645a242318d2a08c211cca2f0586297a118d3ad0eb1053e13d938b029e1e3a024c0490766012436c82ac8157171454d405784220a52024c04900a6015c055938d16aa08ae06a8012815729ac55e80c916a9015e024805701564f2c52f84a116e102ae02b804914be2acc108838e80af014c0be8057271a46649e580ab0c5a123405cc0e726b902ae02c93c51759015e02482c3145e047433b832127161e443bb939b1535012602981d90156012425e8b54809302ac1d9805302fa4ee405581890db202e414d836d23b249ec0488057022207640be827b0b7e08843a28695254e1ba43ba8831056e3c341128239009102e6029804b01561b649dc817d0666472c05c40ab820a02aa0c4c059172d02ae02980ab022f2af41618b54815705f49dc91d924f602e4058811106da02ac13d823706460a143b187790aea0af205cc059162d02ae05c8b6c80a7014c055811713ca294410c8b370e662cba08bc0ab00a6045c4ff8a6b04322de4a408276822f02ac0298117031251b49da4189940e086453a41178156014c19a8117063e04d408d8c210312169c1898a5e831329d4a6f85710b85045e4d881c90b61042e53a943f172d02ae0558b2f00a649ec08884668157012c0298117021602aa0a1d50516bd042e8ec80ef06fa50a411f833528da050c085858d0a2e52bc6e281a12181050e8ec80ef06fa50a411f927b27a20cd43248659026e1a9c12a81891b2a18dc57a40aba3b2031493d8053066a012c1be81d10d923d2c07782a507060d8413c82310156168456082570cb236542e4411780a6045c8ec93d10b7a1414062856505b1045e08b8b0116aa2af41b384c712bd045e02981170e66281a08bc36d00a651b408b9483158d045e029839b0285014e0299465022e45f49e5822a822f5194029837d2852172c11f4053a8ca0ce4148805303f6167c9e585d104fe524c08b827d16a9014e148833928ca167c31283850f1e16bc0298aa88b5f18941c2878f0b5e014ea22865d00a63e3a2d7ca9b145e045c55e4053a8ce014c23585ae85230df419c94651e9649ec8ec94290ba603cc077823f1f163e3c6c0803307ce488c14894448ba701442eb86a70d0a4f2409b86651e0908ae31285d3043208aa2e9d3791431174659795771691167e4f289f30b3e00c44e245cb820a084c55982ad1551167e2cf89fe8b932a6c5808b0b039618c22e1cb0105362c2a0c4c5c3033e06246bb45c39b86061c7a944258a0610922dfc1cb0f15030e1c080c28b7b1634a5780088ae319dc08e94e323ba4e6a173c39d1649050e5af814316a9053e31b917f0ed20b9c3904117822e08dc2b88ee8822b04540a745b1940e27cc2d389fe8ae345ac7b3451d86fe29421cdc21306ca0c7c1cd404b86fa157c9a9804a844f089c9c1439b898e0e2214cc69325764c6a115d379150d02ee05d839a80b30164592822b05310ece592829996be0d9c34a8af50dd21cd42e2422b964a08fc05c8b55278e297c115832915e908ae0e48549287e084455993cb04562dc205ccb25064202e452f943f04222acc9e593c516e102e659283670abe0df40fa81110cee2bd42e291af2735016611f80b9076612f414c8b3706d2016214cc23f01720ecc25e805b16f20dec05e827b06d215440e482ad061a4b5c418872f0ec20a6437d44bd8b8611dc25e84d7a8ee0ab225ed3c70db24ed223bca75278e2de223ac1c90f1e1e44390872f0ec20a6614c85b0876702e41d9851d166d119e59b92890eea135a1d9c321055b526c9c541df8eee0ab205cc23f076607242a880b903be032455493cb169208ae21682f883bf077c05e827b06d215440f5837b053e0cbc11585c50f221cbc3b085b083d702fc55e41df8422543205cc1df01722aa49e5938d1692035431b842d0aa2072408e8497248e1dcc39687c710621eec93886ed08ea11dc21e84bd095d02e648682110171077e2a8827b017a077c0f582ad8f224e2a0f5c36903921cbc15681ea876708fc2de85bf04f615c41d98a6b145e0a7c1978159271a0e0418280d508cd0ece2af93c706fa4f440fa83b3157916fe5288aa90abe0df49e881f50767048c1d945718b7e28bc9e585708b7f09ec1b2855f06fa4f440fa91d9024602c41d98a9b046e16fc14245bd847e16f416185c394a24f1c59745bf8ec21e442e245bd86ca0b0c57485bb863a54122b8d3c5150d0cee2b8923e83af075c9c642a985520ceca81422b953608ac58042fb86d2304a13fca9b14824f2c1b49379163508ae1c082fa84530da4114822b12b21bec13f45b3863a0dc22d7d2f31f1916ae049802889cb1a5ca5184ef0fa620421e0c11d07810496092812d0051135e59b83c18cee188a1c7cb55052b0c84a7191b524ad0a4e114822b0e410a36349938523c64b0a11fc4e5047e0a3450985610036285ca16881f22fe4b5c4f7428d93c20d9c98d88390f3217144e9423f89ca0f0411f8021052a0a344d289db13ea187c26b93fc851b08fc14a8021071e365c4d989e70c6e4b5c0e4827b231e20d441c80d50eda1e64918829327160e041468a088b27187c2de882c852b008414a89db13ea20b426bc81f22fe) (ReplayFast.packedGroup 6 0x19a0acc381053e0cbc6d3406780b212340fd829106f6156c31694c702b219b419e83610b1a4c6c2798693053220cc41a883700120c648f086ff0eda1f3c52493a10d7e4df413d854126c203ec033825a867b016405582a127060d7406680d506460cf41b3845f149610ac23f852e852301646cb835d06c24c6c609883510721db43cc838f04f6016c9c58a39061a0a421c7c05914650d86527827b00b618dc0eb8a7286bb02ac0ad8099025a06fc186950483bb0b9c10e834d03ba0dec0ac858d00121a4c13e840483bb13f42a3821d0116114ca1b93cd061a1a2434981dd17390d36055938102b60b64096834f068a059c275830d08a50b9e1a6848306ba0b9c96b88370f9e0d84082838f00b6112c4f0438f889a28121b0c00b135e26b42798543078d0d7613b821d001613cca87950d14250d36173837b0ad24ee409d82b502da268c27e827d0c6e0e3c28b8649006d05b62a0821f0c6e05b215ac21d05690b9e1ae8483069a30bc173434d89a20874045834c86bb0bc46cb836106ba527410f89af182626821b0cd9706c252741c7c21f2796268c02d89a886c3365c1aec21d293909de10e8276869b285ca8689e68647121c07083ab02621022189c4eb05b10be696b88370f9e15b423e847f14f10a4614f829127190b9e4d980dd06f250a42a0953509be285a02cd19f2732032c062805885b302ac09680ab02b602640e042b785de2d5a152c4cd28750a8e34b871a852b0bbc5004291a90a50c2143c4cd2ae90a162a083c484f34a3452442778a8e11ba134c48d2721073604c81b7039907ae1348e86817f09ec05f4117809209dc5808b2f25322d5413d8279022e07ec0f589ff064e541208bc277022e2cba13cc27716aa012494c86d92a0909de024929904ee2c742dd8b7484ef16cc20b8af48173466405c938c847308e46d1904f04d240020c4c2290311099e1a3928484af0044006817a847308e4131826f1b6908e684182611bf108c6118823904da097c83f4239a096099c7fe4231a18a40341319062845308a4265858684530f8c1f783f11b9d063e7778edb031e35420cecde3207e0f746ea4189aae637820a7c00f2809025604d80950051050e083927482174e7ca2380f681cb0a8c18040d98126124c287844e81a3002488e90f9227602de1e781ac81574e0c15083aa80b302a42948527041608241a780e107560394087404980b202ac024832b06fe4ee4528404980920164055817d016e51b41bd94c70cda4ee41bf8a750a064d9440c8799271502de055804906f60164a63866d016e4ee49e5828f150e1a4c27c931b06564aea05bc0d1051e02ae02480ab13ca4f1c31280b7166e0c64a828b24816f02ac02c804906f6531c316848d0cda27949e38a51039215341188b4927962aa42d282e6815702ac024837b00b2531c3368367016e056406c815b05424e0c06f80e10756049404c81c128d613ac0a18815070d0366024837b015602dc0ac80d900920dec02c94c70cda18b4246810b039209dc5b8410b8392012402c862d06f6531c336848d0a9a08c402d8b9a81b301241bd80ab016e056402c9429298e19b4153810b28ee2a1c360931a816f0d9c055804906f60164a1494c70cda18b424689b10a9a07241188a192796281ca36814f13e502ae05b80d104222acc1b392d710721e6405540d180b201241bd9429047102de02c80b7277201241bd836701a203640ac946b28fd03660e4804906f60164a63866d0c5a12342a6823114324f2ca448a0681a326c40ac819c816f06242ce8257016e09f455940b7897203640e48229016e04fc5af40b786e609ec394878f01a202da06cc049065e0b7425c837b0a9a03641b98929071602de2a683730f1e1e448c1872f040245e4aa281e700c202dc059811484af16740c4804906f60164a63866d0c5a123413c8257295e532c374425780920cbc12b427983922b6413bc54d0461095e2a681c900920dec02c94c70cda123431680d916e208c6277849726360be4418842b0e160e4ca9640d986e6072413d872928d21e3c3c8847503ce460c8bf867d016e02cc06c419d89ae297a0c4c0490b3a4f1c517839d14bd042e23b8a0680b30164085804903122cdc1188aa9033a086452880dd028e2d220cec059021606241188aa9166e1a540ce8a51275a09da118c2131afd062602c810b06560624082851c8313016455480590216084c173410b80b2095a05dc27b2319016602c817d0176042c10c818928da08c41568a5e846305f4a368367009203742c694af0a2e4de422083372181062610c8367020a4f2c543816f86564de202cc0bb00920dec11f8059278e2a0c0e4815903120c645b68367029d056614f938d02b20cfc19780df024a059a085c0bb02de05f4118946d06ce0e243c7917f033a49cc0854231817605bc0ce832b287a4f2ca49943f17590676024810501ba16f20b7c05904fa2db20b3d4d7037d035e0b78167033902ee02480bb02fa4f1c02c834101ae2b5209fc3190461035e02493c702fa0164541854d01ae0ca458b40d792fe0d9c1c4956706ba1e3c05b80b3230645fc06c8b6c817709e411f94650176084c55940bb95660d9c1c487910f661e3c8bf9183039614d410086eb0dd219f40a0813f0bce2db406b868b0a9210b42368633069a4d1c222861d017509e611f949b04f1))))) (q (q (q (ReplayFast.packedGroup 6 0xd6425784b105460e84336837b03e2108a029c4b92a5100f6153804f02be0a6415588370f9e15b441991e110621c2c15a8699013e12e402f85690b4a05f42c68497099211f401e821d023d00f67fd837b0c5a531c003866d095a12c431b83a9007a014c1758bdc856b087451342ab843a55b2152c2572ad2464406942a3843a28c204ec12d013a071a14ec3670b890a6610b815e84a3024c12894d68147157c5608629014502ce19780b285231504032409589fa0252145d31723ee17e4213426b84d613fc6e3426b84d6538480a426b84d633ec828427faa72183a13bc3191471094e2a0845b092e1f220afc2a702bd08ee27689c28437151c2a189ac842b0f6c88a41f1aa72518202dc04f034a019c0af821f00b505260a48f5e80b7016c10b81f080b7331493d8111042e15044db931b26c209ec1b3805b106219b49bc89bd0ec238cc417830d053e09fa0f8c071138d057e08a804e82570aec550411f944228c41848a2680a7014c3754101813216aa031c47f0615013e031804f034a019c095815f020207c410e8a2d278e4e64553811f15b507c60f88adb03da2a9a0f8c543278e11e4516415f8a8613d44e18217098104ae031804f00ce2b4c10b812b15020da420d815589fa202a095c12b278e096412e8bae8257120c509411f8162164a080c2170555018e080806282134c5c254410182020692045c481246a1fac3d9840c80c7013c0d280670116018c084951b023e11847fd411f80160de409581f1054204cc049815f037e0c34650408b809e019c0d280630212546c04540638212002c1508ad7023e08745188379025607c403181330a1e2aac049815f15a20d9c0df8481061a0e1c1fb8796823f04241238ad68213042400e844b1ff504269e3800a8203085c1ce40f9876a040414e404f834a013c03380f905e20b0c08f40f983ce013e0d28067009d035e10e8a2c809f013c00e821d05e228b200ec4fd0a820072027c04f01ae08741788c2f1461035e02784fd0a8215bc3f587f110421e64a1687291555013e2b4837b0c5a531c336804f043a0bc4122854109fa31cc513830b25ae0cbc23f8831035a1c2c04f850f02a9013e0278541278e13f4032d23904ee14e2027c4fd009e15042b787f10f321ca44db83531441013e0e8837b298e156c316848d1026033c032905926ba117c1608537086610c4084804f01f20e0c1df869d01ae13a20aac2a1038e0714088812d02be055425b813108660e848ef41e7873a069602f8067155a085c02f8b1f03070d9c093c541083d02ce14f837902564e64203816680bf02cc02f8067024e085c10e8a2309861184557412785de02ce02f80670166085c55a821d024d02ce27e805f0166060c5b982870a7e151c8cf8a608307150402f93c7030504562a082868167017c05981a5054204ac9cc8541018a032c0998b2702aa024c1b381bf061a1f02059c05f04ee4f1c2a0856f0fe21e643948a44806b0dccab780b303ce00d408a41a584ee29820c1c56f0fd245fc98d827714b9049e9e38a2280bf017c4f48067155a08540c18a5509060e9c5ab837d0c5a531ca628b53091a033c0328813249a0eb42eb86850d4e19940d2405f80ce017c005828a80bf15a4122805f050a0a4202fc569048a13f402f823b137102561b3880a80bf0254093818300bd049e10d8a22812b0deca63862d0ab612340e880cf00ca493422f812705820b2c167843308620424027809501f20e0c30682531b2a2b7c2a0836e85230bbc4fa428b890627c44dc89ef042e096e2a18286848b0bc48be423b93b608be1b38541101508161bd813a83af197432c84d282db151c143415b84863d3411741098a765162033c05900ce05b45a8854302b6075c10e8a5503de2d4c27981092635075e02c806702da2d442a181d700b2019c0b68b510a864f2c5a7847d048905b6033805902b6055c52a821d0a8e05b40ebc28716a505b6033805902b6055c52a8547043a4f2c6878b4e82b7019c02c89e9043e120c0ad8a5527720ada0adc06700b2086c4f440ab86320a8a033c05900ce0ad4055820525ae20e43cc863702b60d9c13d805b0b8a075c57c415b965a2cac27986930a860cf2055c2b502ae291c31b827b00b6075c531406780b20ad40ad800b090627ec4d389fd00ce4c6c0558839020a1e64239938b13b9056e0ad93b902da269a0adc5690de208ec0f0811104b6056c10f8a0106b227f20adc295074e056a12dd3cb08e60cd424d821f0a5a280211dc9a714da087c1d3420583de4e0c2558a6682b709f459840ab970a13d45004067a5ae20c4410882d13b90166033815b0156081402c823b14b601640ac8a5724e620dc3e7825b05f2297212dc05905b2143c2288a58840b056c005848313e20a444f740ab82b608140ac821d0155081610e800b0906081415289f082b70bc412d815902b6295c38a8a6106f613f4639866d298d056e10e825b02b202ae14c815b05b202ac2758099025a06fc186828a85331634201800884b70bc40ee89a5043e017e2a0805f06ce2912102c50709e627c20eec4fd04ed019e173815900ce077402c825b0532081219ec47d09b508165268a4f040a292217cc4f3099d0a6602d8a7314e20a4698d84f30a86042212dc05905b213ac287854105f1077610e834d0b1a002434a8693048e2e52033c2e703ba) (ReplayFast.packedGroup 6 0x278439487970f9e116a045c0370112012c005808b048e27c2045c543006e02240c8804b06ca060a025c03701120644045800b0122012c4e0823b09be26e2025c03701120244005804b0186077c10d84ed0255086e50d85b313a9077e50b85b313a504ae01b80890122137a061c9cb13ea0c7433c934e809700dc0448091007a002c2b485e923b249ec9e8804b0a0a02c406280ef022204dc06182550662365409583990616272a045c037011207b4005821b09e6022404581df061504ae044847d13de281409589e0843708744d741ed843a26920efc21d08fa26b20c8c05b00ce26ea0c7c6930829055e1ce8b6882ab0d949b4412789da094a082c18b031d036619284248173152c9a640ad86ca55f204ac4eb045102462a0823e8117086c044c17d090500be1ea802e80cb45ac47381c680a7095c0df404f87da09bc68f4037809e014c05c803d006e01940448543042e13f401e92991035022601e9299042e0974598406596561c645a34037809e014c05c80890a8600dc1b28236806f02e4029804f006e02242a1927b23b202c40888217007a566c03287eb01221ecc3858b2d055e46aa044c03d0322079c5954065807a08bc594404f80a602e40278aa50a8600f454f8065154e022409380370172013c552927b23b2024408880b1045e2a8a044c053009e019455380b9154a02242308aaa811300dc05c804f01162a92032c053009e02e45528543007a2a7c01b8065020a2aaa032c543009e00f454f927b022230d438587eb0899014e0aa809500a5018e18c8b7a80a7018c0aa80b9009e00f4029806503da0222029c15508c2036403180ad03be013c01e8a9d02ae0c84027803d09fa19dc34180530d8e18240d6850f013e07048b5904480a7014c40c41df809e018c06c80ad007a0584564829b0cee0c841b38a9d02ae0ae414e40d980c60554027803d08c22afa044ca9d088e0222032cabf105a20a43e7806480c7055403180958a860252031c03724f6476405680b10222055405c804f007a02440ef854306ce08bc0318ab6812349ec8ec80910c560362117c54309020e8c27d822f0fd615b2117c7b30e1614820efc04f006e02e40568155011718ac93d91d9012202c404580d90359055601e804f017205540ef821706ce15041178237842e018a117c25d1709077e56b8ab90b662a5a0aac1df06ce05520f3c4fd0a82079a0efc0b9009e00f455c803724f60444190867703be4e6c54b41f1848255f20f3c217103507769bb8728830713cc40d40ad815a013c1b3803d030605562a081548307150427e856f0fe21e64143842e815b085c02780b9007a15a42a080ad0de21a0c27e81dd0ada079c0f88183103e209441587cb0f3219cc6958459092e0a7454c41f195b64c2455f41e795724c2456941dd8fd21fac8bf882103064c6c56d4183905a1a3c33c8ab882af2afc11b8a9c815b02e402780370ad24764062927b02460df42af86c903a2159c05686e30fee10d47a0853c815b49ec8ec81230abe1b240e880ad0a7a12743338f4a824f1f9c55540b9806e02e4a148363024d02e601b942906c6078408893b9009e00f410b80b9153e2aac54692e9063a46ca05cc04f0a8202e49c38217007a2a4496080d780a620aa05cc217009e00f455f8a9d046e0c749c587910eee19dc15e403783ba035c05c803701aa08048c1878f007a53cc2a240b981ae013c01e80b91449035e10b804f0ad2169401b80d50026288a032c49f157100de01b806501ae079c08e85f281af060c2a08bfb007a115c5234065806e13f4117403789fa00dc2a080d6806f13f401e804f02ae15a42d2806503e209a4a31823720923a44324846d006d035e0278ffb043a085c26f8a2280cb13ac06b827b00c9052e8c1917f029509ee2a083651035035e275804f007a15a42d2815706da518c18e83870f261bfc33b93090d8e035c30482de845f013c148406589d6013c117854706d2202c032422f807a291c1178a2483e312340ab85690b4a4e44abd946281af085c06b4157842e0874512410588fa3392027c04f03de041427e827b00ce055c984844b1685041613d8541009e019c0f78157020a07c4225806b175d041613d804f00ce07bc0ab927b23b204440588105025607c42258b9484f7013c03381ef02ae09ec0f88b6b08c22dca13dc04f00ce07bc0828403089107c62769308825709ec1b2830f03be4e2c31187910cda1d8420e40bf897e019a027c067009e02e61b2854100c70c8425d404f843a013c2a08063271a4f2c06a80b915020afc52e40b989da02e425380bf08fa296a031c04f0a82019c27e806314e2137c52b40638172520403140b9949a137c52240639a1611f41b6957d14e1013e10e80b900ce018c9e5812b017e105c027412b94c201c452e40b9843a018c246862d0171047e9398a5680c7019c1b2806314ae16ec51c406380ce0d94174405fa5ae0d9c18787f280b70a9c02d403d8a820a9c01e805a80b320e4029c799053900f602c803c809f0874529403d89fa013c01e80b309864f1c14c805306ea1c9415d8ac280a72b242678ad6809f00f405993c705322aac1b5812a807b057c153804f00a6017c01e8063035900f60af82a7009e014c01e829f065e0a9c027931b10664784418870b0d26124c04f815f0532014c24b91a9099204f41dc81bf0222)) (q (ReplayFast.packedGroup 6 0xfc410a419d833a40fc1fa83df22150c7e863826320c9081e1098219145507c629486e6832f4d5c3c1419584e2081c0cb819503e24022103c20703463ab20c5c5eb0316366a0fcc13503f10be617c8463101e331a060c0c1073d0c7679c8d8d03023bca187cf3703023bc2185c28f14790c266ac8d5d07ca358217dc58d031e0022168c1e5034206b44ef843f0876390212fc43f087638e4715825f1c81068684a90af087a391a0cdc33705a1062e0cb81a11aaa35841318d52820b062c0824185843208ba082c105030a06040cd8f34830b36240c28d6680f7152c03d42f988c60be41f383cf1bb10be66e783db21b50bce1d592bc850b0a1410e82c5042d0af607a82eb2505093e54b8a2b05f62b4a126c52b240d06a62aa82b126ba14cc9ac41a78a564b4a0c6c469274905062aa94db26bd005600a939281fb165c99b40d989de125c1264069a63620cc8f093a109de125c34984c900d21bfc418870b26c24e5425686bf06320ca407e85e307a6093a027d3bd05e208fa019c503023619dc18f821306ca53cc5be81a70f221e4c0c681a90d2205043bb86ff00660af406c85c7009d0bbe14d821904f50bae0498099036606e407780e901190ba618b821914dd0b9e9618b4a85bf143416c42798016097211dc6730a9649520c1c18314a630bc522418383062884010823a830708ec0c186ef14a6125416f89a30e2a50b40388a49103e293c0b0917f0a1a4e94374868908d1060e16f89a303f609e41738183149d09e613c82e784760b7c4d1850d264909e616f89a3149e0b9c52494a323c220cc13c42e7847600dc52584950b160cbc14f8a330652182485b90cd05ce371c0d981b902ce53441a28efd06090b9e1ed83e721524be484d42df84260b7c6298a4e85bf08ec2b0801b059a294a160c2c702550ad63788683056a3fba15fc21f04220a6a15dc21d050e02ac14a41cd8362073205bcfcd225a445405b90ee85730dac9a542b787ce00cc15b40498dde09a2005c00b009108fe005823e856f002c91142b580162e2a157c00b28c90ab6005946a8557002c5ba42a380162ec214dc00b15150a660058a74852b002c5c8429180162e7a143c00b174d08860058220850b002c567428380162b1a13dc00b143909a60058a0e84bb002c5a6425b80162d12129c00b13ad09260058b1a848f002c574424580162c2a120c00b163908ee0058a50846f002c53e422f80162902114c00b162d087e0058adc843b002c5d5421b80162e0210bc00b16cd08260058b3e840f3c9478382631e0107e619c8513081e0e7c77441f380fa01bc21141f1a172098c82f41ed8fde108a0f3c19b1df1077e6c983971fad077610982191461069628585610505011e1d88e03008e34ea0c8d0e31c0639520c4c55927d905560058b5f06762cda08bd2d70e6a055204ac2110392154c39e918322fe45e410086e90dd61314238878680af1554124403d8016025401e805700922e1c5438bb306424dc48dc4057807a015c9728095022e0084972818906424e2c3c7928906e22e720c4d2e516ee2e2418c84e2822f29a4539805f14b9015e01e8095022e062402b8321055a2ac20c4ca2d0586297208bcabb05862d4a01ec00b022e4f140c1809525ca0d9c01080710079060e9e2809506ce060c0c4937906522a420c4c21103b9060e1b3937902db0ca451b415f835a544a04ac0950207002c08b4095812a040c59680711661040e04a93c5149e2d2c2a994ed04222a9c972925b166902fe2a680be812b002c02486ef0036008424a8037012a0096316802509c24dec9ae4095812a2ca45958a9f148e11ec1088fca812b025405681030a920c8405f4103a78a293a05fc211096502b69e28b42812b4f1455340919eba07f4764408b8cee19cc55f40898112149486890c90d6a4592044c66d0fc643448a886bb219501d60c4809500ea161c1f390ee80eb0fccaa6406da7ee15aa033c00b06422e02031c6730cee2c0a02dc00b2a0d01461b281f08097144430b403d80c64de201bc51105e500be130802e8017002c10e821f006e012c4d2949b00160874025821f006e085c4cf808b135e00f44d393cb015a26a2025c0370016087c10b81910096014401b800b043e4ba433c881f104a45fc3bc92d702bd01460058037043e085c4dc92d710721e640aa89b48097012c2ae800b019e02440458037043e022450d89e70aca27d411582e2803b0b0c4d2400b850a00dc00e800b134a02fc028400b803a022c01b89f10016014403393b9279607844fa89eb02220c3c05c405180ea014401b806d137101461d28075006e016c01b89bb00a2105c4e34051806e26ec028899f2986538a028c0370096022c02889c280db150403681a480eb0e740b681a480db0d9422a4051891a033c316881306fa07e4a63813700a24f24081807500da0ff20b6c36503cd057e045804b03da27c40f093cb0222188c4f541538d2654ca095c68722d607ca093d3c9255d04568fe8d6d00f2081a054c0a90411030e0a980a681234ee4025408b822a087c01b808b02be4f1404882950096022c3168813105e0e843368126812300dc045815f278a05b44d3408ba78a012c01b856900ce091410b89ba8113085c4e3404b809600dc045800b01120d5c01b808b00960224221825b0117085c025c0370112012c005808b1426) (q (ReplayFast.packedGroup 6 0xa64141821102a908d612583870f2a1d7413a82730c0e504c11a8f7b04363df20a3c00b00f60aaa02dc1b10666024c02d919f273204cc294951e80b706f4199830d013e024c02d800b048217fca89405b80160b64378805b049216348fe81472255023e1e6808e804b0fac012431187da0092184c3e900490c0e23d802485fb140401242f987ce009217bc3e50049020e041802485c30fc401242cd89ee009215dc3e100490ad61ee8024852b0f6c012428787b20092142c3d7004909a61ea802484a30f4c012422b87a20092113c3cf004908761f9802484370fbc01242178c120092104c35306990636286818c8283122c0a0401b8036002a102d3290015045608a800a8043008400540358a9a00d2021c559241e010c3fd41c7837206f412841ad87c600920bcc5cf28bd05ce7ab802507ce35e203fc60500fe15841e540a1863e403a037c06f288649040b94019838e05e411f401180220064050419d8c0a17e403340e3803e0064071407580ea10a40124157804a146403a4151887e41da0a5c025061220742ec4147877600920a2c683081e018c787413b8ac651f4941411d86520cac4e7411586f61bbc09d4085810a0092086c427033a009206ece6728aa019a05cc1a11c8210ec721406788460be4012405787460092024c509004b009402b80dd0172019c3778049047e2834102957713f102e606e80b90092531417b8b0e81bb015c0e180668173015c03386ef0042155c0128495009226fc551836706ca4dfc566405780ae019c1ad8561004a125405c8ad114224f2c14a828f02a20b4c06e810d063502e61b580b900920b3205cc05706b6009402489bf27960a54501948280af015c024877c80af01240ab402580ce1254012805701720d6c03380490ac24e9428680230a5251040a8872d0f1e051205cc067092a012405c93a50a1a008c2948151044e2b44a898615061a0c640889411052902e603380490229015e03384950092015c05c811586c60d749728a9481734e9428685290aaa089c565405780ce1254024835b0ac24e9428680230a521554a208151174a207c95f402580ce125402485570036008437793a51f96009402b8acb17420364349846b25c5015e03380490dde31c424a8557274a008402b92ad1599015e033849500921bbc7e5814b00ce1254377801b265200940248557274a0d742758c711f961cb43c787c729e6015c0a8803d0aa25514197953b087a3eb202bd3bd24f62dfc08884390b6d012603381ad00924b9414a85630036015a024c0b902a2086403381ad0ac608fc9af851b0092015c1708294817306b403380210239019e0058067052a015c03382950632002c10e836b0649019e08a806700160a12033c0b902b2019a08ac209017206b49c6822b042d019e005821d00ce544a05cc2690016087415a80b9022a0a540a3815101ba0c4410d414784320c0a08ac0b927960ad205cc2af050e0ad405c800b043a09a40a382950702045428a821725ae18dc2788497195a430c84f8831217a148c323846521550ad6005821d035a0abca8940b9801608741b5830d01720a5402b83248173002c13480b902a20ef49e582868173047405c80dd056904760d68057052a4f2c05c856325ca156428c93ba81730874038828680af02e402b811d0a96496a08ecb6900be2d0205cc695063206b410e836b0172488413440b9843a0c6416e82fd04360aec05c81ef02390bf634a831905ba087415d83130475015e0d6869506320bf402b89f917061254038823b16fe13ac0f8822680af06b402b82df06b70d8c1b04057835a1a5418c823f1422015c275823a85fb06b40be821902a215641ad80dd0a320bf21add1b124422e0a18dc31b09d64bba0a2c43703f606b409f814506b61d6414a823f02220c34a0842f7864e07ec0d6836f06ce0e2417b878f22fe0db21b7c1fb035a531459e436da5ae2d921b1c36317520dac194950516c90d8e8d88c1286c32c4c0388b0e86130c241b08f1507e63c5a1b0c3ed07ce3c7a174ce131a62061c7084237a3fa005c00c858e823b086c08e815082bf2bc45728a3d02ea2a5a0a8c23702be29fc37782e9145206b411b815f14fe155c0a88361052a0d749fa92fd1355054617481ad046e057c53f855714ca55dc53d92fd02a2147a1b0c2e9035a0d847ce8a29046e057c53f855706f60cbc8f589ab298a29ec32a937e85d3057c53f8021046d057e11b82e9052a057c0d683812462296406a80131495057e0af836286cb1a4c195948682bf0ba414a93cb14760ca40af43638d9e469c53d8693290e0d861948a3a85d30c0c0d682e913561a5418c80710a9608ec53d925b09d60b6453242e986060b7417486cf234e1a54910429596b24b5c14a8c2717250a5614a8361004206b21b0c2950dde155c1b0829526fe0d721b0c49505290d762c69305001108be2ff822e866b1bbc2c14325a9060a52148c00b04ba0a441208315276905ae2b280e102d508561978102839b024c0e6419d833a0c9410a83351bad0d660c38d6286af166cad8422f8482091c1178bf104510d4e0c981871dcd0d366b2817f1af50a5e1d78ff9052d0cf686290ad087e39120f5c1eb1a923a941308e9283d707ac6a382631a8907ae13781ea866b0c941ec8dec8663000caae95011b550c960ce821507de0f5c6ec421587e6) (ReplayFast.packedGroup 6 0x12542c585630b120b5400a80e901de301417592bd041a461c9599315069e0e04022819b066e04742bc853f03aa01ac53340158016158c0e984912526050c07480ef0136027c95e820d230e36a41a7835106aa0e049218015066e0474a6b88e72532054411f814502321b3401841198cb2194c0eb81951d5a08c43eb825f0231054600580e9257a03bc2b182b126be194c3eb81e28287002c2b19293092207ec0a182b10826069432c865302c60cdc08e858d02a201a40a990b5000e371486582b704de4264733901282a3002c2b1935f0922051c1fd958e8287002c2b192930922050c2ac804b005a08fc1b3832b02a206161c3878f22fe05c69bc817082ff2c646098bae82a3002c2ac804b047e0d9c19593aa8287002c2b1929303f6050c288850b047e01a41b38327006300c49bc8a8880634de40184069948628fc339854b00d1050e0058563252612442c586590ca6043403a92f302a208fc0a18a430616187c0c241439cce002c111818b066e050c46c41518016158c8cc84910b16196408692f300ea4a4c1b38151061a0ccc1c382d90f1e054c8e84151838a088c09f813d14860a3451f40b98342054405c414782ce002ca1481e105e2051c106416780164af439b80e707f1058e2b183812462082c0b1832282ab370c85882952145051e07480ff00cd04c6174819302fe34ca082c31d020a064c0bf8d74820b0d6477240f186d20d9c0c140c1832e361a05bd12f221a55847ac407382aa37d2024c3452431009600593cb0aaa02dc11f816700e600940249031075e176c81b8c052a76041417a818b073d012611f93cb040e015c024839f010a373407a80ef01e2162a012c02500e6002c2aa80b7047e059c098857f0cb203041d78e03180a165c07b82db021904c62c580f503be3eb47eb8d930286079a012c07300160e84060857f01ea3f5c0128d92818301cc005858b0cb204ba039c00b0afa15ec060814702623f2c10482f700e648147f042099f960be46c941478182002c2be857b0aaa051a0e6c7ef075e40dc2eb8d9c828f3eb47e59031180a3f8410e8d928183002c2be857b2796155405b823f02ce081c02b8147047e1fbc8189037180a54ec10482f50181051e11f8207060643b2098cfcb044e3ef205bc00b0a1a058419780b7038904be098857f028e04ba0dbc1b7039a3e941138fb2839b0bdc1438f9e82cf156400540e5865e0a7c0b3834501c902ce02480b2836f3ebc7d082511f8106c61349112828b04d40a241ad80ae360a0d1c1a3035a3afc1428eb8835b086c15a8eb483473af475b82871d89067e875911104d237a20cbcfc106223e820c8cddd044e379a0a0c2171b1504fe28691da825f3e940a08fcc81e751cc2d1827e817f3f2c7d682f7044e04bc7f040ad80e21c545ca4021964202b45528021168e096417240ad815a08fc109839c815b03cc59580bf16664a243ba80ad0782060a056c0f31656096c24a80ac817f03cc595832104b61254056825b25ca02fc55240f384b62c840be804f027e03cc599413f84b605f40278183063204fc34a8aa500422d1c038823b06262d0a079c25b25ca2a94064c0c9030502b601180ac817f2cac05f818281db002c2ac856301e603b417141858b0a14fc1af82b9033e068c6f74159aad203da0aacde3087e34f20a4ce670e3e505c3bd41038092021439340d78cb2362a059c2170d8900c603d8a3e8017055400580d705460644081803101d60522018c00b01ae0aac0c281910206087c018800b043e0afc10980b304f5035e0c2815501ae187c03d822881af0644081819702b202cc2a5818502aa002c1af834101ae08ba0cbc54b055e32820c8c2ad0522152c650418d8c3e0ae20c2c18d04f105560058155020606140cb821f03220aaa0cbc15905210646005815504ba040c0c284c302ea0a6a0c2c15502060bc4005827b05360dfc193824082ab06440aa877d030a01ec129418580f606120c8c103098606440cb81590efa01ec2ff419780f609120c8c2dd0a960ab4650418d80f6091a0aac2f102050526005829104ba0a6ca86815905dd035e00580d705360afca8640d781ae20b2097d5791f7903ae1c0833f03ee149c105918702c6039c09740c585da50b2046c50d0079016e075809f011a016c0d881bd036e081424a810f1e06031499e868d083103ae04f80eb180903160628fb31f9a08ac7d24147828e0bdc1848fbe828f3e8c10d8fa0828306b47e041319fae3eb41848fe0818b031415a83091f3d03167d882511f4502de294846924162fa2046c0c5011a04c401e408d81ea027c09881bd0362016c78180b7065e03ac04680c50b16301432c858d028208440a9821701a105062c68211147e28e41668148826306f40d8809f0262016a05bc09f00b606c40de80b7026303d4087c56103e2102c0c640b7813e03ac04680c500b606f49928f03092a196417e8c05016e043c058813121b20bdc884413184a20a1c0c8410f85fa301412780f18ca60dda075c05b037a024c04c809f036206dc9af853101d604c4053d51f014e0cca075c1970281031602d81b70ab207d41a3920f037a03c406281f10399023602d81b1037a06dc2b1820b069e4af404c80eb075607c4087405b842a06dc0de81b100b6027c0498333288e002c04c830d0102051c07a80ef01d24e640468d97046a)))) (q (q (ReplayFast.packedGroup 6 0x14a017c00b092a47f4159919b254a005c00680f70cbe034c9ef804f27923d2a003c00b047e00dc28880152af208fc3df8659008a06fc0bc8243001608fc02281bf02f2196401b85112062193c3df8495002a0014017803f009e16340c7815f000e10ec883403f824e00ec8ce8062805f000c01f805f00ba0a9c0178557024e1b6a02fc5c10b8e439a01fc003284e00fc6e5405d9ad208f43a58751232a4ad40438d6f1b5637543f28dba805f1a0c0318f5b1bce443c67c9073005e43a2022c659001608fc01b851120621efc24a8015000a1dac07b82a5009e17a4341858d02b6018c0c7819f007700ec86e82951ba100ee17c8190806f0054005823f000a071400c810702f601f424a9325005b19640864015847e002c2868495264a196400a802d038a0064086807509ba49b4044402d8542002c28681a701d203bc04f8101021e02bc98a9526802b002c49d850d264a194c32c864927461254011800500ca005407480ef013e3014097802d0172057c05084d308da3a7a016ca9304220c840b64015838a006403a810709110016005802d000a4f2c022823f05be4e0c19980e9027d0016016800b000a4b94022823e800b00ec2c680150016158c00d8369092200b40ec81c900be05f4002809f007a144401b828b0cb2194c08680750796399c2ee85972a2a0edc247804d025a027409e830d001201bc0038077011a01740ed843f1e41017670a8e351c7a34fc2e0805d08ba023a046c331087e38d471e82611a7d01de056817e80df01d4733818f1b361ab411c40098b1a00242f5818e80bf08fc08e837e8077002c24a800b0ac600ec8c38381069e083495e801503b2017c0778169262a01bca6b803c80bf00540ec802d001600ec07b956900be158c8c38381069e083495e8e0300ea055c97695e1251e00f202fc00b0ac600ec8c38381069e083495e801b002a076432c858b25da578428c80f3007900ee005802d002a076407480e701c2037c159803b007a049402f86592062193c0a580bf03b6350472e8e69056e393a02fc56300ce0434a9d81cd28f900ee15980e701d200b400a823f0076086402f403b805a08fc15980e9002a0da410c803b00d602146c28d931b0e0a1c06b403b817a086401d83bd164500ee195803a80df4af407b801100dd01ae572827d15e101a610c83270205017e70e8e1f052a34d2016c00b0ac60ac4329805f0016122c0a8856300360054016837300d20d0c5b0807b15d901a61b9801304fa4b5c06a8219107203dc3cc80cd018e0a741c380a9139d017e9e5816300bd00b600585630562005400d83690916054432c8555005a4d7c0349199000a144449d91fd04aa019c733806b15d601c4573406b8a2213ac19482171b2a0e1c09d81bb0f2616e46ce40698016158c00d80450097272403d89e6808b0a3c00a402d8016158c9af801503b2006c1b4808d045a541459389db05fe2c7a00ac00b002a060c07682d5232e059c329802d03c20bc407f958e805b0054010800b002a060c07682d50ca619640b39197005a569c034806b25da05ac0f78165072a047409980b8805b002c00a818301da15642b1801b009600b411f832b008a002c00a81830ab203b401682d50cb2059c8cb856301d607dc0c492ed283e01f4a5481f324da07b4aaa4045a5321b840c240158016158c00a804509160ac49af807702ce569c32c814680ef00540058563008a4d7c275807700be054c04d405f8ac6017c9af409b814a026c51a40a5842e0a74194864081370d9c96b80bb107203543cc9187053a0e1c1c0827680ef002c2b1804526be4f2c286811d00ab0d9c1c3878f22fe4b5c08f4045802a002c24a80450cb2015403b81672b4e01ac0b581ef02ca0e54099804300cd01ae00585590a320e5415e806680d34f2c02fd2e50a31015602286590016125400a805527960e0419f92e523fa48c407485190219015600585630036015452b8a6114b628d418a854f00d501560058563003601545218a3d04ee104202ac32927161e44410942d00160ca49c587930dfe0d9c2b1801b002a29dca81869500be2a2453680b305be08fa022c00b0ac601540739187069e083495e84950b160b54022823f036a06bc947808c808b002c2b1805501ce461c1c092bd092a0054701804505aa05f4034809b014a51240bb80d2814b002c24a858b002a135497680670c8a055423694d28137002c24a82d50ac601540739187070201a42c4801b0a7e026a02ac045001612542b185890a7e0b5400d80f701aa0154972823f01360c9c0098a348137004c035ca61031a296a034c327062e28e202ac00b008a125407b80e10ac61624294858b05aa006c00a81fb00aa143403481530b1a0acc04d832900d5026e0fd817d0016002411087470e3a143424a856325da0ccca3e81bb014e0a9c0e6814b05e6067c015812101f605ca035d0b51b8a0a5485340558016125408580450ac60b5400d823f066e047402a815b0289015602a8e67023a0cdc11f800b008a125407b85630b12162c00d801500d61cdc2b9834f068a05e407e82db00cd015608e8337001612542b185890b16005428c810b008a03dc06f852905aa006c02a806b0e6e0d3c1a2955501fa473425a406b866e54ec08e853f2b4e019c32780b91942075202ac23f026a05142b98d95014a40c402a40458016) (ReplayFast.packedGroup 6 0xb0c4f440238032003c00f821129d900660078005040a008c4e34017801e001400c8029002e271a014c01900470014007807b136900660058001091615542c2800f0016000424580190c324d74058856101e2007c108838b0f1e1e448bf872f0dd2508408a800f0b59007e00e8182803300640c1800f00390066000811506d2003c108838b0f2220849fe85a8802f0454000400f80160004007804f0016122c2c581a726be15549d28005040a194c32c814926ba1384077810d0ea603c400982230bd61ff419783870f222084020805504224b0c02240138076004c5798af715be025451a401584220b12009c0db00260322007c00b0002122c2c5935f0aaa4e94329935d019e00f2000c00b047e000400b800f092a006400a802301de01d402680d3003e00a40b093428053008c00a801901de01d4026810d005e01d2011c019002a001401180e900ea043401480e9000a053c017402982c2070424780e30271008e07b809f00b6008c26c81611e05008e00581f1004615846344023807a005600a80198016125493b4015802a002c2ac812b000a0064248802305a6162c03a810d0c5601fc01480e70196101c1db928706ae19242c8802d00c600ec04880371db21ac4766403783fa00da01dca9900e22a7201bcf5b08da3d8a016cd9b03d608e404581fd0d6e3d246b982611e9d00a601180f7241e4ce409484848033002c1ca849500e9005600580e901de03d404c80931b5200540d38029069202ba007c00b092a08fc00080170032002c286800f0079006611f8001002e0064005850d0a2200b401b865900ce0e5401e4037847e000400b802d0032002c2888005006e019c093864f233a00ec0458063007e012411382951ba501266ef82f921c100fe0338f4d000637ac13081b11eaa3e8483481fd1e8e3ac201dc03b221e379c13490e8806f002c28880050762380c0a780f6805b002c01685590a2214344118037037607d496d8266806f002c288850d104600da01cc0391bf244e417c90f6807300e4881858108da3aca01cc2f70622379a01bd2db060d00b600585110a1a00e400cc00b0a1a03bc0dc920f0079005e000823f002e024c00c81b30372039200cc09301ea03bc074800b03e2069c00c8101024a030a00cc32f053e02bc1a8834929ae06aca5e4017847e0004005804f002e002c24a800b0b1600b419781c502ba0064096816100724ecc017c037076d005e11f8001065e0a7c005804f0a221434a9d849500a600fc033802f002e1bbc1e48601009100fe288832f053e00fc02f85f50093012407e405f865e0a7c13f860f068a53440d7830080a7208c0ce806725d63d1c0ac401780f20562007c1af080e483a000c23f0002003c00b800b0aae06f42868511066600fc1bd8297092a1bbc0178066807f196432791ec802f005c11f8001001e002c286851109d60c3401f805300be187c032854f00ae125c062406580f62b9a02fc00500ba2a2456d821100bd0176078937880a708fc005800f0a1a005c0028053150a2b5c5d783ff1731014e0008017004203c418683870f2220849e0403f80161434288803f061a03c40298211070a1e3c8c182c9042201743c6805f975e50fc5a5405d967250fc5cc405380a62a245218a77042e1392029c54b057100fe005850d0a2213ac1868005007e28b451880ab144d00fe002803f15b62a745558ac90d2e029201fc54d0571005e00080170015003e0058001001e005e0278332801f000411f800f002e002c24893a50aae14fc36681f10ac2027c18681090cb201d4733803f0bd60014078804100aa0844650804586862b22020c0050306084403d8aaa807f00140af80f1070e1e3c8c1803f151a2b7c04b8182807f0e1c3c888210e5e015441680bd03d2084454e40178016003c2b0801b001e000411f80170016162c186805b0cb24e8c03a8e67206e380c1d781c101ee175c09e80d5007e0cc46cd823904360b842528d60807f001407883870f1e1e448c1882104062a349e08a9c802f1254005400f8002002c11f8017092a003a01cd1fd05660562007c0050016016c2c5800f076200e200bc001001608fc248809f007e165c02080170841010601f85970016124404f85cd002e043201fc0050016124404f858b001e0edc01cc65900e9003e007800d04ae07040928332806f165c00bc3cb2672056200ac123241d000611f8015000203a40778017003647641028533007a06e404c837b299e09940e340178126027c07a80e90016005c2c586490cb247f40d1858d226611ac23680390436446a00bc09f01de002c0dc920f002e455c01e8031a9a20b5ca8a860e802f002c00280f5013e024ca2380ef0372483c6028017007e00dca1280f100820844018832904ed010654982d1049d00de005800501ea027c049944701de06e49078c05002e00fc0748041008a00dc01e82d709ce197c0298153031e08440eb823104be093a029c0f10b1a03440298f110062076c7244053952609b41088276806f18e496685990cfe00da022d515006d00fe00580ef0372483c049809f0792165ca8a8e31006f0b5c01e4017836e0f242cb82fb1c6209c2003d3c515f21f641548a908003001411f800b002a00dc288803f092a001c033802f0aee15f4000883d23fa0acc952801701ee168c2d080d303a208da01fc3b1206e)) (q (ReplayFast.packedGroup 6 0x46f4a4382330c3a186c0ff85350bce1a2c07c40118002084c0018007072200448c1878f070a009c25140118002084c0018007002248fc59140118006001c00083910426004419d8b52802300cc000400d800a000c0038001001a0a3c516400d800a000c00380010026003c006833b0021004e1098219145900361bf8a5c8007002c2b0800326be0034001800b0ac212541698335000205f40028013073e003c07883850f221cbc40681831486187c51e40138006002c2b0849505a60cd4000801506fe0062008c37f03050036005800d000612542c586531f9e140c000400d8006002c2b0849505a60cd4000817d000a07741cf858b065a194c32c85030ce6452c85d915509324f5c83c82632081000e00584950016000c2aa850b0ac200040be800f00260ce400880170b12006c32c8217001a3e4a00bc00102fa004400281f8802300040be80050022005a009c003001e0bc408a80130016003c285800101e201a400cc00d000a060c3be8a3106762982009c005000205f41cf80f1070a1e3c8bf817d073e4b5ca898af6801b000400280188007003c001801d0016142c000817d0ca6004a001c003003a002c2858561000205f4002800d003e00842ac85890046196419c922527da02c4163830300ce4bcc060833104262a3454785931539008e0e1800a80430074010800102fa002c19c86ef23d900860068003003e00840f280b10016142c000838d0f221cbc4108595030620b4521808503590086000817d000a077403d839e803f0034001800b0a161584000817d000a03bc00881e5073e006c00cc07b03b9003600e800b0a161584000817d066e0ce4012800d010203bc01680110b12196401080f1070a0c2c3ca82170eba38840e78fd8801b002c000817d003a0cdc2858339004a003432c937e801b002c000817d003a0cdc2858339004a000c2b0800500ce4bcc006922527da52dc2c480e705820b2c32480390032084c3398ad6803317ac035400d8a16081c18580850281000e005850b000200148188c0523e20ec41d7800d0b2e0e54001820725d617ac18540038016142c1d78ff9003a007c8f89037054e0e542cb85b5076200ac0068e03180a40c400080230032000c01480850106060411e874b241a1ffc018820f1cae00bc89b403189d602dc0178e1909aa3942017c2250502060c05a8113080100a68f880031ff230140238de50502060c0ed8d868033002c285800100320874143802909aa00bc21f8104805f13540988d34805334e421f8dda8033002c2858001003201ca011c00b0a16008c000817d000a0e7c975808505120cc421f8d3080473bb4778821d1aa1007e7f38000803b002c2858001003a40c4602953b206e0ec41d78ff91c0600342cb85d700460cf40148dbb03320aec00f4029843a34dc21f8dc080470004975822315fa046c33b8f0e803b002c2858023003a3e3c7c582f7044e3e4c3888f8c803b008c005850b1b0200747c740238016142c2b08001005242440118057005b0004002802c805300040028029060600b6008820680530c0c00080050016081c2ac85890cb200a40428dbf05ee36e2014c213152d008e6dd9091030e09a47a8801f89aa427200ec2f91f15006600c8fc1061e0a5426a8fb28033064c0c38f1f1dc60a5426a8f1c802f033c0f083c3026e505200ac32d00010046000817d001603bc008804280270cdc19c802526fd003e1958000800f0004003836b02dd001e0058495000a004c003800f0dde21442f491d90c5603bc03383b901b1004e6298000801f2aac54e836718250026005922501de12543778f4b0bd218aca5c80a3059e06746ca400780020cac02e4001802a002c000855509164e94003803d000a002408a80f11826004a004c00b002a00042aa848b274a001400380f1007a003c28884eb022a00242c4824d0292004c10b832900320e1c19787910f26208437f82e7002e1b1200cd0cd022a193c01892e109c1002600a800b0002155424593a5000e00f408a800501e2003c28884eb0cb2194c009821706520e1c3c8879310421bfc17386c70d8a0024336868901de005c197829f029a0c1418395551046037200bc055069605d42014009800a002c00a80010aaa122c9d28007007a045400981e31cce005c02d832f0216002402a82110695005e00580010916078c73380150aaa4e94003803d022a3e4c722900b218a0a0402040078016003c00a85110002155424593a5000a013c9dc942903c2033c00b8347068a04440dc81bb035e03dc9898659056610cc033940104460c0403180071612014457f4017891619ac06781a8802b005400b89f500f6272a00bc0190586005a00cc04b002b00049dc80f1002a005c37488390f3200741c54015802a005c000801913ce4ee4078818304220e2c3c79183247e276a00cc01500320d9c00b81cb06861a4c011838b0f1e1e448c182930e5e08048bc8061006a007c00b4023802e0076108801e8033002c0278001277228044ec811713e9005600b800100160dac00a8019003a013c0f0822d02220e1c3c887770586272c4f4867527350066108877c802b005c00c89db002a060a00cc00b009e24bc4ee4017800a26e44da89b700b24b5a007c00b001e0004245858b019e194c2f6400f8032005c007820513ce0b0c4fa40178032005c007802313ba) (q (ReplayFast.packedGroup 2 0x4c7456d4001800a001c0018011001e2b4c2a48ca115b62a64006800b23b203bc9e8927b000205f42f48f4b0dde002463d833904d5004600082130016001c001800d00220bc4912800f0ab24fb415380b10026002400a877d169500561c6878f22fe0d9ca8981708027084c0e588ed15ce2bcc58a836700da) (ReplayFast.packedGroup 0 0xc003800500222a9c1b3800d001e000417893b91576)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33267 : (runProg 6 (evenMask 217) (s33267,get4 s33267 0) p33267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h32 h39 h42 h60 h63 h64 h72 h80 h88 h103 h106 h120 h124 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,Z7498,(R u1 Z3 1)⟩,⟨(R (R Z748 u31 31) u47 47),Z4989,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨Z1849,(R Z6100 u64 64),Z1849,Z1849⟩,⟨(R u113 Z2615 113),Z6875,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z141,(R Z4130 u86 86),Z7619,Z141⟩,⟨Z1114,Z5159,Z1114,Z1114⟩,⟨Z2041,Z6370,Z2041,Z2041⟩,⟨(R Z2994 u124 124),(R Z7078 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4331 u86 86),(R Z7762 u64 64),(R u1 Z420 1)⟩,⟨Z1407,(R Z5347 u84 84),Z1407,Z1407⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6632,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3335,Z7208,Z3335,Z3335⟩⟩,⟨⟨Z567,Z4602,Z567,Z567⟩,⟨(R u93 Z1591 93),Z5612,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2478,(R Z6782 u80 80),Z2478,Z2478⟩,⟨Z3575,(R Z7418 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,Z7531,(R u65 Z29 65)⟩,⟨(R Z799 u8 8),(R Z5058 u86 86),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1866,Z6189,Z1866,Z1866⟩,⟨(R Z2755 u56 56),(R Z6940 u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z191 u84 84),Z4168,Z7699,(R Z191 u84 84)⟩,⟨(R u93 Z1286 93),(R Z5210 u86 86),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u42 Z2150 42),Z6440,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7098,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z480,(R Z4384 u87 87),Z7788,Z480⟩,⟨(R u60 (R u32 Z1426 32) 60),(R (R Z5422 u86 86) u87 87),(R u60 (R u32 Z1426 32) 60),(R u60 (R u32 Z1426 32) 60)⟩,⟨(R u45 Z2299 45),(R Z6688 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3422,Z7270,Z3422,Z3422⟩⟩,⟨⟨Z583,(R Z4905 u84 84),Z583,Z583⟩,⟨Z1712,Z5755,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z6802,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3635,(R Z7445 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4051,Z7547,(R u65 Z62 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z5083 u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1943,Z6272,Z1943,Z1943⟩,⟨(R u120 Z2871 120),Z6982,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4216,Z7716,(R Z270 u8 8)⟩,⟨Z1343,Z5248,Z1343,Z1343⟩,⟨Z2199,Z6536,Z2199,Z2199⟩,⟨(R (R u60 Z3075 60) u64 64),Z7147,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z517,Z4448,Z7810,Z517⟩,⟨(R u29 Z1477 29),(R Z5471 u86 86),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z6730 u64 64),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3465,Z7309,Z3465,Z3465⟩⟩,⟨⟨(R Z613 u80 80),Z4928,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1801,Z5976,Z1801,Z1801⟩,⟨(R u49 Z2529 49),Z6834,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3691,(R Z7462 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4087,Z7582,(R u1 Z99 1)⟩,⟨Z992,(R Z5113 u87 87),Z992,Z992⟩,⟨Z1975,(R Z6328 u80 80),Z1975,Z1975⟩,⟨Z2893,Z7018,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z331 72),(R Z4266 u84 84),(R Z7740 u64 64),(R u72 Z331 72)⟩,⟨Z1368,(R (R Z5314 u84 84) u86 86),Z1368,Z1368⟩,⟨Z2237,Z6576,Z2237,Z2237⟩,⟨Z3208,Z7181,Z3208,Z3208⟩⟩,⟨⟨Z548,Z4506,Z7833,Z548⟩,⟨(R u93 Z1499 93),(R Z5530 u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z6758,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3528,Z7390,Z3528,Z3528⟩⟩,⟨⟨Z686,(R Z4957 u86 86),Z686,Z686⟩,⟨Z1828,(R Z6026 u64 64),Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6856,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3738,(R (R Z7478 u64 64) u80 80),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3816,Z7515,(R u1 Z15 1)⟩,⟨(R Z772 u80 80),Z5000,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1853,Z6128,Z1853,Z1853⟩,⟨(R u60 Z2648 60),(R Z6886 u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z163 u8 8),(R Z4135 u87 87),Z7625,(R Z163 u8 8)⟩,⟨(R Z1119 u24 24),Z5181,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u120 Z2070 120),Z6388,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2999,Z7084,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),(R Z4346 u86 86),Z7769,(R u65 Z440 65)⟩,⟨Z1411,(R Z5357 u84 84),Z1411,Z1411⟩,⟨(R u60 Z2262 60),Z6648,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3352,Z7240,Z3352,Z3352⟩⟩,⟨⟨Z571,Z4615,Z571,Z571⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5641,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R Z2485 u80 80),(R Z6786 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3595,(R (R Z7422 u64 64) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7535,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5063,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1870,Z6208,Z1870,Z1870⟩,⟨(R u120 Z2762 120),(R (R Z6945 u64 64) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4182,(R Z7704 u64 64),(R u65 Z221 65)⟩,⟨Z1309,(R Z5217 u86 86),Z1309,Z1309⟩,⟨(R u42 Z2154 42),Z6500,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3051 u127 127),Z7103,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z496,(R Z4401 u87 87),(R Z7795 u64 64),Z496⟩,⟨(R u60 (R u32 Z1431 32) 60),(R Z5433 u86 86),(R u60 (R u32 Z1431 32) 60),(R u60 (R u32 Z1431 32) 60)⟩,⟨(R u109 Z2314 109),Z6704,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3434,Z7285,Z3434,Z3434⟩⟩,⟨⟨Z591,Z4909,Z591,Z591⟩,⟨Z1735,Z5777,Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6809,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3644,(R Z7450 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4058 u84 84),(R Z7551 u64 64),(R u65 Z66 65)⟩,⟨Z936,(R Z5090 u86 86),Z936,Z936⟩,⟨Z1949,(R Z6300 u80 80),Z1949,Z1949⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6990,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z282,Z4230,Z7720,Z282⟩,⟨Z1348,Z5256,Z1348,Z1348⟩,⟨(R Z2210 u47 47),Z6541,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7155,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z531,Z4462,(R Z7817 u64 64),Z531⟩,⟨(R u93 Z1486 93),(R Z5494 u86 86),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6742,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3472,Z7314,Z3472,Z3472⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4937 u84 84) u86 86),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1815,Z5992,Z1815,Z1815⟩,⟨(R u113 Z2549 113),Z6839,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3708,(R Z7466 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4100,Z7589,(R u1 Z103 1)⟩,⟨Z999,Z5121,Z999,Z999⟩,⟨(R u39 Z1983 39),(R Z6340 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2928 113),(R Z7030 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4278 u84 84),Z7745,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1376,(R (R Z5322 u84 84) u86 86),Z1376,Z1376⟩,⟨Z2241,Z6592,Z2241,Z2241⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R Z7191 u80 80),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z555,Z4556,(R Z7842 u64 64),Z555⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z5549 u87 87),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨Z2435,Z6766,Z2435,Z2435⟩,⟨Z3536,(R Z7402 u80 80),Z3536,Z3536⟩⟩,⟨⟨Z695,(R Z4966 u87 87),Z695,Z695⟩,⟨Z1832,(R Z6044 u80 80),Z1832,Z1832⟩,⟨(R u49 Z2587 49),Z6861,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3758,(R Z7484 u80 80),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,Z7519,(R u65 Z21 65)⟩,⟨(R u32 Z780 32),Z5019,(R u32 Z780 32),(R u32 Z780 32)⟩,⟨Z1857,Z6148,Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z6901,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z167 u8 8),Z4143,Z7689,(R Z167 u8 8)⟩,⟨(R (R Z1169 u24 24) u31 31),(R Z5195 u84 84),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u72 Z2074 72),Z6408,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7088,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z459,(R Z4351 u86 86),Z7774,Z459⟩,⟨Z1416,(R Z5377 u84 84),Z1416,Z1416⟩,⟨Z2286,Z6660,Z2286,Z2286⟩,⟨Z3372,Z7246,Z3372,Z3372⟩⟩,⟨⟨Z575,Z4676,Z575,Z575⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5667,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),(R Z6791 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3615,(R Z7437 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,Z7539,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5071,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1905 109),Z6222,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z6953,Z2787,Z2787⟩⟩,⟨⟨Z247,(R Z4194 u86 86),Z7708,Z247⟩,⟨Z1322,(R Z5229 u87 87),Z1322,Z1322⟩,⟨(R u42 Z2159 42),Z6512,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u60 Z3060 60),Z7129,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z506,(R Z4414 u87 87),Z7799,Z506⟩,⟨(R (R Z1460 u84 84) u96 96),(R Z5441 u86 86),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u109 Z2318 109),Z6714,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3454,(R Z7296 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z599,Z4916,Z599,Z599⟩,⟨(R Z1760 u106 106),Z5809,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2519 113),Z6813,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3652,(R Z7454 u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4064 u86 86),(R Z7556 u64 64),(R u65 Z70 65)⟩,⟨Z962,(R Z5097 u86 86),Z962,Z962⟩,⟨Z1961,(R Z6312 u80 80),Z1961,Z1961⟩,⟨(R u120 Z2880 120),Z7001,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z291,Z4235,Z7730,Z291⟩,⟨Z1354,Z5275,Z1354,Z1354⟩,⟨Z2220,Z6556,Z2220,Z2220⟩,⟨(R (R Z3180 u61 61) u64 64),Z7164,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z539,Z4475,Z7821,Z539⟩,⟨(R u93 Z1490 93),(R Z5512 u87 87),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R Z6749 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3495,Z7345,Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4942 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1820,Z6000,Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6845,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3715,(R Z7470 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4114,Z7608,(R u65 Z117 65)⟩,⟨Z1009,Z5129,Z1009,Z1009⟩,⟨(R u39 Z1993 39),(R (R Z6345 u64 64) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u60 (R u42 Z2949 42) 60),(R Z7053 u80 80),(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4295 u84 84),Z7749,(R u72 Z392 72)⟩,⟨Z1388,(R (R Z5331 u84 84) u87 87),Z1388,Z1388⟩,⟨(R u42 Z2246 42),Z6604,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z7196 u80 80),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z559,Z4571,(R Z7848 u64 64),Z559⟩,⟨(R u29 Z1507 29),(R Z5572 u87 87),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u47 47) u64 64),Z6772,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3543,(R Z7407 u80 80),Z3543,Z3543⟩⟩,⟨⟨(R Z718 u80 80),(R Z4973 u87 87),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1836,Z6068,Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z6865,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3764,(R (R Z7488 u64 64) u80 80),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,Z7523,(R u65 Z25 65)⟩,⟨(R u32 Z789 32),Z5042,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨Z1861,(R Z6168 u64 64),Z1861,Z1861⟩,⟨Z2734,Z6924,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z178 72),Z4155,Z7695,(R u72 Z178 72)⟩,⟨Z1254,(R Z5202 u84 84),Z1254,Z1254⟩,⟨(R u45 (R u42 Z2090 42) 45),Z6424,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R u63 Z3018 63),Z7092,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4370 u87 87),(R Z7781 u64 64),(R u42 Z472 42)⟩,⟨(R u60 (R u32 Z1420 32) 60),(R Z5388 u84 84),(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6676,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3382,(R Z7256 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z579,Z4702,Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5678,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z6798,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3619,(R Z7441 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,Z7543,(R u1 Z42 1)⟩,⟨Z900,(R Z5076 u84 84),Z900,Z900⟩,⟨Z1925,(R Z6233 u80 80),Z1925,Z1925⟩,⟨(R (R (R Z2839 u87 87) u103 103) u127 127),Z6961,(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z2839 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z265,(R Z4200 u87 87),Z7712,Z265⟩,⟨Z1329,Z5238,Z1329,Z1329⟩,⟨Z2189,Z6528,Z2189,Z2189⟩,⟨(R u60 Z3067 60),Z7139,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z510 u106 106),Z4431,Z7805,(R Z510 u106 106)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5452 u86 86),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2323 109),Z6722,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,(R Z7302 u80 80),Z3460,Z3460⟩⟩,⟨⟨Z606,(R Z4923 u87 87),Z606,Z606⟩,⟨Z1765,Z5960,Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6829,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3677,(R Z7458 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4074,Z7562,(R u1 Z89 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5105 u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1971,(R Z6320 u80 80),Z1971,Z1971⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7012,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z317,Z4248,Z7734,Z317⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨Z2229,(R Z6566 u64 64),Z2229,Z2229⟩,⟨Z3195,Z7170,Z3195,Z3195⟩⟩,⟨⟨Z544,Z4493,Z7827,Z544⟩,⟨(R u93 Z1494 93),(R Z5522 u87 87),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6754,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3505,Z7372,Z3505,Z3505⟩⟩,⟨⟨Z671,(R Z4950 u84 84),Z671,Z671⟩,⟨Z1824,Z6016,Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6850,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3722,(R Z7474 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4123,Z7613,(R u65 Z127 65)⟩,⟨Z1042,Z5148,Z1042,Z1042⟩,⟨Z2030,Z6360,Z2030,Z2030⟩,⟨(R u42 Z2965 42),(R Z7073 u80 80),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z406,(R (R Z4314 u86 86) u87 87),Z7757,Z406⟩,⟨Z1396,(R Z5340 u84 84),Z1396,Z1396⟩,⟨(R u60 Z2252 60),Z6617,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3320,(R (R Z7201 u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z563,Z4598,Z563,Z563⟩,⟨(R u93 Z1532 93),Z5593,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2469,Z6777,Z2469,Z2469⟩,⟨Z3566,(R Z7412 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z722,Z4981,Z722,Z722⟩,⟨Z1845,Z6080,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6871,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3773,Z7494,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R Z7500 u64 64),(R u1 Z5 1)⟩,⟨(R (R Z750 u31 31) u47 47),Z4992,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨Z1850,(R Z6112 u80 80),Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6876,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z150,(R Z4131 u86 86),Z7620,Z150⟩,⟨Z1115,Z5160,Z1115,Z1115⟩,⟨(R (R Z2056 u8 8) u56 56),Z6376,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7080 u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4332 u86 86),Z7763,(R u1 Z421 1)⟩,⟨Z1408,(R Z5350 u84 84),Z1408,Z1408⟩,⟨(R u60 (R u42 Z2258 42) 60),Z6636,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨Z3337,Z7209,Z3337,Z3337⟩⟩,⟨⟨Z568,Z4603,Z568,Z568⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5615,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2482,(R Z6783 u80 80),Z2482,Z2482⟩,⟨Z3589,(R Z7419 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7532,(R u65 Z30 65)⟩,⟨Z830,(R Z5059 u87 87),Z830,Z830⟩,⟨Z1867,Z6192,Z1867,Z1867⟩,⟨(R Z2757 u56 56),(R Z6941 u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z194,Z4170,Z7701,Z194⟩,⟨(R u93 Z1292 93),(R Z5212 u86 86),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u42 Z2151 42),Z6444,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7099,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z486,(R Z4386 u87 87),Z7789,Z486⟩,⟨(R u60 Z1428 60),(R (R Z5425 u86 86) u87 87),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2306 45),Z6692,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3424,(R Z7271 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z584,(R Z4906 u86 86),Z584,Z584⟩,⟨(R u42 Z1723 42),Z5756,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2512 113),Z6803,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3637,(R Z7446 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4052,Z7548,(R u65 Z63 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z5086 u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1945,Z6280,Z1945,Z1945⟩,⟨(R u120 Z2872 120),Z6984,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z273 u8 8),Z4218,(R Z7717 u64 64),(R Z273 u8 8)⟩,⟨Z1344,Z5249,Z1344,Z1344⟩,⟨Z2204,Z6537,Z2204,Z2204⟩,⟨(R u60 Z3076 60),(R Z7151 u64 64),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z518,Z4450,(R Z7811 u64 64),Z518⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5475 u86 86),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u45 Z2331 45),(R Z6733 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3467,Z7310,Z3467,Z3467⟩⟩,⟨⟨(R Z614 u80 80),Z4931,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1812 u103 103),Z5980,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),Z6835,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3694,(R Z7463 u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4088,Z7583,(R u1 Z100 1)⟩,⟨Z993,Z5115,Z993,Z993⟩,⟨Z1976,(R Z6332 u80 80),Z1976,Z1976⟩,⟨(R u49 Z2895 49),Z7025,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4274 u84 84),Z7741,(R (R Z352 u87 87) u103 103)⟩,⟨Z1369,(R (R Z5317 u84 84) u86 86),Z1369,Z1369⟩,⟨Z2238,Z6580,Z2238,Z2238⟩,⟨Z3209,Z7182,Z3209,Z3209⟩⟩,⟨⟨Z550,Z4507,Z7835,Z550⟩,⟨Z1500,(R Z5542 u87 87),Z1500,Z1500⟩,⟨(R u109 Z2412 109),Z6759,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3530,Z7392,Z3530,Z3530⟩⟩,⟨⟨Z688,(R Z4960 u86 86),Z688,Z688⟩,⟨Z1829,(R Z6028 u64 64),Z1829,Z1829⟩,⟨(R u49 Z2578 49),Z6857,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3739,(R Z7479 u80 80),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7516,(R u1 Z18 1)⟩,⟨(R Z773 u80 80),Z5012,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1854,Z6132,Z1854,Z1854⟩,⟨(R Z2651 u56 56),Z6887,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z164 u8 8),(R Z4136 u87 87),(R Z7626 u64 64),(R Z164 u8 8)⟩,⟨(R Z1121 u24 24),Z5185,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u72 Z2071 72),Z6392,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7085,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4347 u86 86),Z7770,(R u65 Z441 65)⟩,⟨Z1412,(R Z5358 u84 84),Z1412,Z1412⟩,⟨Z2273,(R Z6650 u64 64),Z2273,Z2273⟩,⟨Z3355,Z7241,Z3355,Z3355⟩⟩,⟨⟨Z572,Z4616,Z572,Z572⟩,⟨(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),Z5645,(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64)⟩,⟨(R Z2486 u80 80),(R Z6787 u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3596,(R Z7434 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z7536,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z5064,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1871,Z6212,Z1871,Z1871⟩,⟨(R u120 Z2771 120),Z6949,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4183,Z7705,(R u65 Z226 65)⟩,⟨Z1310,(R Z5220 u86 86),Z1310,Z1310⟩,⟨(R u42 Z2156 42),Z6504,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u60 Z3054 60),(R Z7106 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z497,(R Z4402 u87 87),(R Z7796 u64 64),Z497⟩,⟨(R u60 (R u32 Z1432 32) 60),(R Z5434 u86 86),(R u60 (R u32 Z1432 32) 60),(R u60 (R u32 Z1432 32) 60)⟩,⟨(R u109 Z2315 109),(R Z6705 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3437,(R Z7286 u64 64),Z3437,Z3437⟩⟩,⟨⟨Z593,Z4911,Z593,Z593⟩,⟨Z1750,Z5781,Z1750,Z1750⟩,⟨(R u113 Z2516 113),Z6810,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3647,(R Z7451 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4060 u84 84),Z7552,(R u65 Z67 65)⟩,⟨Z941,(R Z5092 u86 86),Z941,Z941⟩,⟨Z1951,(R Z6305 u80 80),Z1951,Z1951⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z6991 u64 64),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u72 Z284 72),Z4231,Z7721,(R u72 Z284 72)⟩,⟨Z1349,Z5268,Z1349,Z1349⟩,⟨(R Z2211 u47 47),Z6544,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7158,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z533,Z4463,Z7818,Z533⟩,⟨(R u93 Z1487 93),(R Z5497 u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6743,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3488,Z7317,Z3488,Z3488⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4938 u84 84) u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1817 u103 103),Z5994,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),Z6840,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3710,(R (R Z7467 u64 64) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R Z7604 u64 64),(R u1 Z104 1)⟩,⟨Z1003,Z5122,Z1003,Z1003⟩,⟨(R u39 Z1984 39),(R Z6341 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2933 113),Z7032,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4280 u84 84),Z7746,(R u72 Z386 72)⟩,⟨Z1380,(R (R Z5325 u84 84) u86 86),Z1380,Z1380⟩,⟨Z2242,Z6596,Z2242,Z2242⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R Z7192 u80 80),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z556,Z4566,Z7844,Z556⟩,⟨(R u32 (R u29 Z1504 29) 32),(R Z5553 u87 87),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨Z2453,Z6768,Z2453,Z2453⟩,⟨Z3538,(R Z7403 u80 80),Z3538,Z3538⟩⟩,⟨⟨Z696,(R Z4967 u87 87),Z696,Z696⟩,⟨Z1833,Z6052,Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R Z6862 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3759,(R (R Z7485 u64 64) u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,Z7520,(R u65 Z22 65)⟩,⟨(R u32 Z783 32),Z5023,(R u32 Z783 32),(R u32 Z783 32)⟩,⟨Z1858,Z6152,Z1858,Z1858⟩,⟨(R u113 Z2713 113),(R Z6902 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z172 72),Z4150,Z7691,(R u72 Z172 72)⟩,⟨(R (R Z1170 u24 24) u31 31),(R Z5196 u84 84),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u120 (R u72 Z2075 72) 120),Z6412,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7089,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z460,(R Z4352 u86 86),(R Z7775 u64 64),Z460⟩,⟨(R u60 Z1417 60),(R Z5380 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6664,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3373,Z7248,Z3373,Z3373⟩⟩,⟨⟨Z576,Z4686,Z576,Z576⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5670,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2498 49),(R (R Z6792 u64 64) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3616,(R Z7438 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,Z7540,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5073 u84 84) u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1906 109),Z6224,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6956,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z255,(R Z4195 u86 86),Z7709,Z255⟩,⟨Z1323,(R Z5230 u87 87),Z1323,Z1323⟩,⟨(R u42 Z2160 42),Z6516,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u60 Z3061 60),Z7134,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4415 u87 87),Z7801,(R Z507 u106 106)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5445 u86 86),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2319 109),Z6715,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,(R Z7298 u80 80),Z3455,Z3455⟩⟩,⟨⟨Z600,Z4919,Z600,Z600⟩,⟨Z1761,Z5855,Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z6814,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3672,(R Z7455 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4065 u87 87),Z7557,(R u65 Z71 65)⟩,⟨Z982,(R Z5100 u86 86),Z982,Z982⟩,⟨Z1962,(R Z6314 u80 80),Z1962,Z1962⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z7008 u64 64),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z298 u86 86),Z4236,(R Z7731 u64 64),(R Z298 u86 86)⟩,⟨Z1355,Z5279,Z1355,Z1355⟩,⟨Z2223,Z6560,Z2223,Z2223⟩,⟨(R (R Z3181 u61 61) u64 64),Z7165,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z541,Z4490,Z7823,Z541⟩,⟨(R u93 Z1491 93),(R Z5515 u87 87),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),Z6750,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3498,Z7349,Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4943 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1821,Z6004,Z1821,Z1821⟩,⟨(R u113 Z2554 113),(R Z6847 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3716,(R Z7471 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4115,Z7609,(R u65 Z118 65)⟩,⟨(R Z1010 u24 24),Z5132,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u39 Z1996 39),(R (R Z6346 u64 64) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u60 (R u42 Z2958 42) 60),Z7054,(R u60 (R u42 Z2958 42) 60),(R u60 (R u42 Z2958 42) 60)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4296 u84 84),Z7750,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1391,(R (R Z5334 u84 84) u87 87),Z1391,Z1391⟩,⟨(R u60 Z2248 60),Z6608,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3317,(R Z7197 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z560,Z4572,(R Z7850 u64 64),Z560⟩,⟨(R u29 Z1508 29),(R Z5575 u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2460 u47 47) u64 64),Z6773,(R (R Z2460 u47 47) u64 64),(R (R Z2460 u47 47) u64 64)⟩,⟨Z3559,(R Z7408 u80 80),Z3559,Z3559⟩⟩,⟨⟨(R Z719 u80 80),(R Z4974 u87 87),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1837,Z6072,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z6868 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3765,Z7490,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,Z7524,(R u65 Z26 65)⟩,⟨Z790,Z5045,Z790,Z790⟩,⟨Z1862,(R Z6176 u80 80),Z1862,Z1862⟩,⟨Z2744,(R Z6936 u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u72 Z180 72),Z4156,(R Z7696 u64 64),(R u72 Z180 72)⟩,⟨(R u29 Z1255 29),(R Z5203 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6428,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3041,Z7093,Z3041,Z3041⟩⟩,⟨⟨(R u42 Z475 42),(R Z4372 u87 87),Z7783,(R u42 Z475 42)⟩,⟨(R u60 Z1423 60),(R Z5403 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2293 u124 124),Z6680,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3408,Z7257,Z3408,Z3408⟩⟩,⟨⟨Z580,Z4703,Z580,Z580⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5693,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z6799,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3620,(R Z7442 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3915 u86 86),Z7544,(R u1 Z43 1)⟩,⟨Z906,(R Z5078 u84 84),Z906,Z906⟩,⟨Z1936,(R Z6234 u80 80),Z1936,Z1936⟩,⟨(R u120 Z2867 120),Z6963,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z266,Z4202,Z7713,Z266⟩,⟨Z1330,Z5241,Z1330,Z1330⟩,⟨Z2191,(R Z6532 u64 64),Z2191,Z2191⟩,⟨(R u60 Z3068 60),(R Z7144 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z511 u106 106),Z4432,Z7806,(R Z511 u106 106)⟩,⟨(R u29 Z1469 29),(R Z5464 u86 86),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),Z6723,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3462,(R Z7304 u80 80),Z3462,Z3462⟩⟩,⟨⟨Z607,Z4924,Z607,Z607⟩,⟨(R u39 Z1770 39),Z5964,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2525 49),Z6831,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3682,(R Z7459 u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4083,(R Z7563 u64 64),(R u1 Z90 1)⟩,⟨(R Z986 u84 84),(R Z5106 u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1972,(R Z6321 u80 80),Z1972,Z1972⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7014,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4254 u84 84) u86 86),Z7735,(R u39 Z320 39)⟩,⟨Z1359,Z5301,Z1359,Z1359⟩,⟨Z2232,(R Z6568 u64 64),Z2232,Z2232⟩,⟨Z3205,(R Z7173 u80 80),Z3205,Z3205⟩⟩,⟨⟨Z545,Z4494,Z7828,Z545⟩,⟨(R u93 Z1495 93),(R Z5523 u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z6755,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3506,Z7374,Z3506,Z3506⟩⟩,⟨⟨Z682,(R (R Z4952 u86 86) u87 87),Z682,Z682⟩,⟨Z1825,Z6020,Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6851,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3733,(R Z7475 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,Z7614,(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),Z5151,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2031 39),Z6365,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2979,(R Z7074 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z408 1),(R Z4318 u86 86),(R Z7758 u64 64),(R u1 Z408 1)⟩,⟨Z1400,(R Z5342 u84 84),Z1400,Z1400⟩,⟨(R u42 Z2253 42),Z6620,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3323,Z7204,Z3323,Z3323⟩⟩,⟨⟨Z564,Z4599,Z564,Z564⟩,⟨(R u93 Z1533 93),Z5596,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2472,(R Z6778 u64 64),Z2472,Z2472⟩,⟨Z3570,(R Z7415 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z724,Z4982,Z724,Z724⟩,⟨Z1846,Z6084,Z1846,Z1846⟩,⟨(R u113 Z2612 113),Z6872,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3774,Z7495,Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3810,Z7513,(R u1 Z11 1)⟩,⟨Z767,Z4993,Z767,Z767⟩,⟨Z1851,Z6113,Z1851,Z1851⟩,⟨(R u113 Z2617 113),(R Z6877 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z161,(R Z4132 u86 86),(R Z7622 u64 64),Z161⟩,⟨(R Z1116 u24 24),Z5163,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2067,Z6380,Z2067,Z2067⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7081 u64 64) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z429,(R Z4334 u86 86),(R Z7767 u64 64),Z429⟩,⟨Z1409,(R Z5353 u84 84),Z1409,Z1409⟩,⟨(R u60 Z2259 60),Z6640,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3339,Z7216,Z3339,Z3339⟩⟩,⟨⟨Z569,Z4604,Z569,Z569⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z5623,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R Z2483 u80 80),(R Z6784 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3591,(R Z7420 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,Z7533,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5060,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1868,Z6200,Z1868,Z1868⟩,⟨(R Z2758 u56 56),(R Z6942 u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4171,Z7702,(R u1 Z195 1)⟩,⟨Z1304,(R Z5213 u86 86),Z1304,Z1304⟩,⟨(R u42 Z2152 42),(R Z6448 u64 64),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R Z3049 u124 124),Z7101,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z488,(R Z4399 u87 87),Z7792,Z488⟩,⟨(R u60 Z1429 60),(R (R Z5426 u86 86) u87 87),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6696,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3427,Z7272,Z3427,Z3427⟩⟩,⟨⟨Z585,(R Z4907 u87 87),Z585,Z585⟩,⟨(R u42 Z1729 42),Z5759,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2513 113),(R Z6805 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3641,(R Z7447 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4054,Z7549,(R u65 Z64 65)⟩,⟨(R Z933 u84 84),(R (R Z5088 u86 86) u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1946,(R Z6292 u64 64),Z1946,Z1946⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6986,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u72 Z275 72),Z4219,Z7718,(R u72 Z275 72)⟩,⟨Z1345,Z5252,Z1345,Z1345⟩,⟨Z2205,Z6538,Z2205,Z2205⟩,⟨(R (R u60 Z3077 60) u64 64),Z7152,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z519,Z4451,(R Z7814 u64 64),Z519⟩,⟨(R u93 Z1484 93),(R Z5476 u86 86),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z6734,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3469,Z7311,Z3469,Z3469⟩⟩,⟨⟨(R Z616 u80 80),Z4932,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1813 u103 103),Z5988,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),Z6837,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3696,(R Z7464 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4098,Z7584,(R u1 Z101 1)⟩,⟨Z997,Z5117,Z997,Z997⟩,⟨(R u39 Z1978 39),(R Z6336 u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2921 113),Z7028,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4275 u84 84),Z7742,(R u72 Z380 72)⟩,⟨Z1370,(R (R Z5318 u84 84) u86 86),Z1370,Z1370⟩,⟨Z2239,Z6584,Z2239,Z2239⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7183,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,Z4553,Z7840,Z551⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z5545 u87 87),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u109 Z2421 109),(R Z6763 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3531,(R Z7398 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z689,(R Z4961 u86 86),Z689,Z689⟩,⟨Z1830,Z6032,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6858,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3741,(R Z7480 u80 80),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,Z7517,(R u65 Z19 65)⟩,⟨(R Z774 u80 80),Z5015,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1855,Z6136,Z1855,Z1855⟩,⟨(R u120 Z2660 120),Z6893,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z165,Z4138,Z7628,Z165⟩,⟨Z1160,(R (R Z5193 u84 84) u86 86),Z1160,Z1160⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6396,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u60 Z3002 60),Z7086,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4349 u86 86),Z7771,(R u65 Z447 65)⟩,⟨Z1413,(R Z5373 u84 84),Z1413,Z1413⟩,⟨Z2275,(R Z6652 u64 64),Z2275,Z2275⟩,⟨Z3357,Z7242,Z3357,Z3357⟩⟩,⟨⟨Z573,Z4674,Z573,Z573⟩,⟨(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),Z5663,(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64)⟩,⟨(R Z2487 u80 80),(R Z6788 u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3613,(R Z7435 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7537,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5067,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6216,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2774 120),Z6950,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4184,Z7706,(R u65 Z227 65)⟩,⟨Z1315,(R Z5222 u87 87),Z1315,Z1315⟩,⟨(R u42 Z2157 42),Z6505,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u60 Z3055 60),Z7122,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z499,(R Z4403 u87 87),Z7797,Z499⟩,⟨(R u60 Z1433 60),(R Z5437 u86 86),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2316 109),(R Z6708 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3451,Z7290,Z3451,Z3451⟩⟩,⟨⟨Z594,Z4912,Z594,Z594⟩,⟨Z1751,Z5802,Z1751,Z1751⟩,⟨(R u113 Z2517 113),Z6811,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3649,(R (R Z7452 u64 64) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4062 u86 86),Z7553,(R u65 Z68 65)⟩,⟨Z959,(R Z5093 u86 86),Z959,Z959⟩,⟨Z1957,(R Z6308 u80 80),Z1957,Z1957⟩,⟨(R u120 Z2877 120),Z6994,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u72 Z286 72),Z4232,(R Z7722 u64 64),(R u72 Z286 72)⟩,⟨Z1351,Z5271,Z1351,Z1351⟩,⟨(R Z2212 u47 47),Z6548,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7160,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z534,Z4464,Z7819,Z534⟩,⟨(R u93 Z1488 93),(R Z5501 u86 86),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u42 Z2336 42) 45),(R Z6747 u64 64),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨Z3489,Z7323,Z3489,Z3489⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4939 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1818,Z5996,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6841,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3712,(R Z7468 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4103,Z7606,(R u65 Z115 65)⟩,⟨Z1004,Z5125,Z1004,Z1004⟩,⟨(R u39 Z1987 39),(R Z6342 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2946,(R Z7033 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4289 u84 84),(R Z7747 u64 64),(R u88 (R u72 Z389 72) 88)⟩,⟨(R Z1382 u31 31),(R (R Z5328 u84 84) u87 87),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u42 Z2243 42),(R Z6598 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R Z7194 u80 80),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z557,Z4567,(R Z7845 u64 64),Z557⟩,⟨(R u29 Z1505 29),(R Z5554 u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6770,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3540,(R Z7405 u80 80),Z3540,Z3540⟩⟩,⟨⟨Z714,(R Z4969 u87 87),Z714,Z714⟩,⟨Z1834,Z6060,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z6863,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3762,(R Z7486 u80 80),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R Z7521 u64 64),(R u65 Z23 65)⟩,⟨Z784,Z5024,Z784,Z784⟩,⟨Z1859,Z6156,Z1859,Z1859⟩,⟨(R u113 Z2714 113),Z6915,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z174 72),Z4151,Z7692,(R u72 Z174 72)⟩,⟨(R (R Z1172 u24 24) u31 31),(R Z5198 u84 84),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6416,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7090,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4362 u86 86),Z7776,(R u42 Z466 42)⟩,⟨(R u32 Z1418 32),(R Z5384 u84 84),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2290 u106 106),Z6668,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3375,Z7249,Z3375,Z3375⟩⟩,⟨⟨Z577,Z4687,Z577,Z577⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5674,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z6793,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3617,(R Z7439 u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,Z7541,(R u1 Z40 1)⟩,⟨Z883,(R (R Z5074 u84 84) u87 87),Z883,Z883⟩,⟨(R Z1920 u103 103),(R Z6230 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u39 Z2806 39),Z6957,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z256,(R Z4196 u86 86),Z7710,Z256⟩,⟨Z1327,(R Z5233 u87 87),Z1327,Z1327⟩,⟨(R u42 Z2161 42),Z6520,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u60 Z3062 60),Z7137,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z508 u106 106),Z4422,(R Z7802 u64 64),(R Z508 u106 106)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5448 u86 86),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2320 109),(R Z6716 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3456,(R Z7300 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z601,(R Z4921 u84 84),Z601,Z601⟩,⟨(R Z1762 u106 106),Z5942,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2522,Z6815,Z2522,Z2522⟩,⟨Z3674,(R Z7456 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z87,(R Z4067 u87 87),Z7559,Z87⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5102 u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1963,(R Z6316 u80 80),Z1963,Z1963⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7009,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z300,Z4246,(R Z7732 u64 64),Z300⟩,⟨Z1356,Z5280,Z1356,Z1356⟩,⟨Z2224,Z6564,Z2224,Z2224⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7166 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z542,Z4491,Z7824,Z542⟩,⟨(R u93 Z1492 93),(R Z5516 u87 87),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z6751,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3500,Z7354,Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4946 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1822,Z6008,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6848,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3718,(R Z7472 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4116,(R Z7611 u64 64),(R u65 Z125 65)⟩,⟨(R Z1014 u24 24),Z5133,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z6348 u64 64) u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u60 Z2959 60),(R Z7068 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z4306 u84 84),(R Z7753 u64 64),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1394,(R (R Z5335 u84 84) u87 87),Z1394,Z1394⟩,⟨Z2249,Z6612,Z2249,Z2249⟩,⟨Z3318,(R Z7199 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z561,Z4583,(R Z7851 u64 64),Z561⟩,⟨(R u29 Z1509 29),(R Z5579 u87 87),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2466,Z6774,Z2466,Z2466⟩,⟨Z3563,(R Z7409 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R Z720 u80 80),(R Z4977 u87 87),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1838,Z6074,Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z6869,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3767,Z7492,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,Z7525,(R u65 Z27 65)⟩,⟨(R u32 Z793 32),Z5049,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨Z1864,Z6180,Z1864,Z1864⟩,⟨Z2753,(R Z6937 u80 80),Z2753,Z2753⟩⟩,⟨⟨Z182,Z4166,Z7697,Z182⟩,⟨Z1278,(R Z5206 u84 84),Z1278,Z1278⟩,⟨(R Z2133 u106 106),Z6432,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3045,(R Z7094 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u42 Z478 42),(R Z4375 u87 87),Z7785,(R u42 Z478 42)⟩,⟨(R u32 Z1424 32),(R Z5410 u84 84),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6682,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3413,Z7259,Z3413,Z3413⟩⟩,⟨⟨Z581,Z4704,Z581,Z581⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5696,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z6800,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3632,(R (R Z7443 u64 64) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3954,(R Z7545 u64 64),(R u1 Z44 1)⟩,⟨Z907,(R Z5079 u84 84),Z907,Z907⟩,⟨Z1937,(R Z6236 u80 80),Z1937,Z1937⟩,⟨(R u120 Z2868 120),Z6969,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z267,Z4203,Z7714,Z267⟩,⟨Z1333,Z5242,Z1333,Z1333⟩,⟨Z2197,Z6533,Z2197,Z2197⟩,⟨(R u60 Z3072 60),Z7145,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z512,Z4446,Z7808,Z512⟩,⟨(R u29 Z1470 29),(R Z5467 u86 86),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),Z6725,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,(R Z7305 u80 80),Z3463,Z3463⟩⟩,⟨⟨Z611,Z4925,Z611,Z611⟩,⟨Z1789,Z5968,Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z6832,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3684,(R (R Z7460 u64 64) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,Z7580,(R u1 Z91 1)⟩,⟨(R Z988 u87 87),(R Z5109 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1973,(R Z6322 u80 80),Z1973,Z1973⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z7015 u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4258 u84 84) u87 87),Z7738,(R Z321 u8 8)⟩,⟨Z1360,Z5305,Z1360,Z1360⟩,⟨Z2235,Z6570,Z2235,Z2235⟩,⟨Z3206,Z7177,Z3206,Z3206⟩⟩,⟨⟨Z546,Z4495,(R Z7829 u64 64),Z546⟩,⟨(R u93 Z1497 93),(R Z5526 u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),Z6756,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3512,Z7380,Z3512,Z3512⟩⟩,⟨⟨Z684,(R Z4953 u86 86),Z684,Z684⟩,⟨Z1826,Z6021,Z1826,Z1826⟩,⟨Z2575,Z6853,Z2575,Z2575⟩,⟨Z3735,(R Z7476 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4126 u84 84),(R Z7617 u64 64),(R u65 Z129 65)⟩,⟨(R u29 Z1057 29),Z5152,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z2032 39),Z6366,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2990,(R Z7076 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z414 1),(R Z4322 u86 86),Z7760,(R u1 Z414 1)⟩,⟨Z1403,(R Z5343 u84 84),Z1403,Z1403⟩,⟨(R u60 (R u42 Z2254 42) 60),Z6624,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3325,Z7206,Z3325,Z3325⟩⟩,⟨⟨Z565,Z4600,Z565,Z565⟩,⟨(R u93 Z1536 93),Z5608,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2473,(R Z6779 u80 80),Z2473,Z2473⟩,⟨Z3572,(R Z7416 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z729,Z4985,Z729,Z729⟩,⟨Z1847,Z6088,Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R Z6873 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3793,Z7496,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3813,Z7514,(R u1 Z12 1)⟩,⟨(R Z771 u80 80),Z4997,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1852,Z6120,Z1852,Z1852⟩,⟨Z2628,(R Z6880 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z162 u8 8),(R Z4134 u87 87),Z7623,(R Z162 u8 8)⟩,⟨(R Z1117 u24 24),Z5178,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u72 Z2069 72),Z6384,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7082,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4336 u86 86),(R Z7768 u64 64),(R u65 Z434 65)⟩,⟨Z1410,(R Z5354 u84 84),Z1410,Z1410⟩,⟨(R u60 Z2261 60),Z6644,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩,⟨⟨Z570,Z4614,Z570,Z570⟩,⟨(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),Z5638,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64)⟩,⟨(R Z2484 u80 80),(R Z6785 u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3594,(R Z7421 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,Z7534,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5061,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1869,Z6204,Z1869,Z1869⟩,⟨(R Z2760 u56 56),(R Z6944 u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u1 Z200 1),Z4172,Z7703,(R u1 Z200 1)⟩,⟨Z1307,(R Z5216 u86 86),Z1307,Z1307⟩,⟨(R u42 Z2153 42),Z6496,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7102,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z491,(R Z4400 u87 87),(R Z7793 u64 64),Z491⟩,⟨(R u32 Z1430 32),(R (R Z5429 u86 86) u87 87),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u109 Z2313 109),(R Z6700 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3433,Z7274,Z3433,Z3433⟩⟩,⟨⟨Z588,Z4908,Z588,Z588⟩,⟨(R u42 Z1730 42),Z5774,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2514 113),Z6807,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3642,(R Z7448 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,Z7550,(R u65 Z65 65)⟩,⟨(R Z934 u86 86),(R Z5089 u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1948,(R Z6296 u80 80),Z1948,Z1948⟩,⟨(R u120 Z2874 120),Z6987,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u72 Z277 72),Z4220,Z7719,(R u72 Z277 72)⟩,⟨Z1347,Z5253,Z1347,Z1347⟩,⟨Z2209,Z6540,Z2209,Z2209⟩,⟨(R (R u60 Z3078 60) u64 64),Z7154,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z522,Z4452,(R Z7816 u64 64),Z522⟩,⟨(R u93 Z1485 93),(R Z5479 u86 86),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z6735,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3470,Z7312,Z3470,Z3470⟩⟩,⟨⟨(R Z617 u80 80),Z4935,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1814 u103 103),Z5990,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),(R Z6838 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3707,(R Z7465 u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4099,(R Z7587 u64 64),(R u1 Z102 1)⟩,⟨Z998,Z5118,Z998,Z998⟩,⟨(R u39 Z1981 39),(R Z6338 u80 80),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2927 113),Z7029,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4276 u84 84),Z7743,(R u88 (R u72 Z382 72) 88)⟩,⟨Z1375,(R (R Z5321 u84 84) u86 86),Z1375,Z1375⟩,⟨Z2240,Z6588,Z2240,Z2240⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7187 u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z554,Z4555,(R Z7841 u64 64),Z554⟩,⟨(R u32 (R u29 Z1502 29) 32),(R Z5546 u87 87),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6764 u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3533,(R Z7400 u80 80),Z3533,Z3533⟩⟩,⟨⟨Z694,(R Z4964 u86 86),Z694,Z694⟩,⟨Z1831,Z6036,Z1831,Z1831⟩,⟨(R u49 Z2586 49),Z6860,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3756,(R Z7481 u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,Z7518,(R u65 Z20 65)⟩,⟨Z776,Z5016,Z776,Z776⟩,⟨Z1856,Z6140,Z1856,Z1856⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6900 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z166 u8 8),Z4142,(R Z7629 u64 64),(R Z166 u8 8)⟩,⟨Z1167,(R (R Z5194 u84 84) u87 87),Z1167,Z1167⟩,⟨(R u120 Z2073 120),(R Z6400 u64 64),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z3003 60),Z7087,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z455,(R Z4350 u86 86),Z7773,Z455⟩,⟨(R u32 Z1414 32),(R Z5376 u84 84),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2277,Z6656,Z2277,Z2277⟩,⟨Z3359,Z7245,Z3359,Z3359⟩⟩,⟨⟨Z574,Z4675,Z574,Z574⟩,⟨Z1659,Z5666,Z1659,Z1659⟩,⟨(R u49 Z2491 49),(R Z6790 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3614,(R Z7436 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R Z7538 u64 64),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5068,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6220,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2785 u86 86),Z6951,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z244,(R Z4190 u84 84),Z7707,Z244⟩,⟨Z1321,(R Z5226 u87 87),Z1321,Z1321⟩,⟨(R u42 Z2158 42),Z6508,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u60 Z3056 60),Z7125,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z502,(R Z4404 u87 87),Z7798,Z502⟩,⟨Z1442,(R Z5438 u86 86),Z1442,Z1442⟩,⟨(R u109 Z2317 109),(R Z6712 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,(R Z7291 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z595,Z4915,Z595,Z595⟩,⟨(R Z1759 u106 106),Z5805,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2518 113),Z6812,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3651,(R Z7453 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4063 u86 86),Z7554,(R u65 Z69 65)⟩,⟨Z960,(R Z5096 u86 86),Z960,Z960⟩,⟨Z1960,(R Z6310 u80 80),Z1960,Z1960⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7000 u64 64),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u72 Z288 72),Z4234,Z7725,(R u72 Z288 72)⟩,⟨Z1353,Z5272,Z1353,Z1353⟩,⟨Z2217,Z6552,Z2217,Z2217⟩,⟨Z3158,(R Z7162 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z536,Z4474,Z7820,Z536⟩,⟨(R u93 Z1489 93),(R Z5509 u87 87),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),Z6748,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3491,Z7326,Z3491,Z3491⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4940 u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1819,Z5998,Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6842,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3713,(R Z7469 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,Z7607,(R u65 Z116 65)⟩,⟨Z1005,Z5128,Z1005,Z1005⟩,⟨(R u39 Z1989 39),(R Z6344 u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u60 Z2947 60),Z7039,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4294 u84 84),Z7748,(R u88 (R u72 Z391 72) 88)⟩,⟨(R Z1383 u31 31),(R (R Z5330 u84 84) u87 87),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z6600 u64 64),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R u120 Z3304 120),(R Z7195 u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z558,Z4568,Z7846,Z558⟩,⟨(R u29 Z1506 29),(R Z5557 u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2458 u47 47) u64 64),Z6771,(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩,⟨Z3542,(R Z7406 u80 80),Z3542,Z3542⟩⟩,⟨⟨Z715,(R Z4970 u87 87),Z715,Z715⟩,⟨Z1835,Z6064,Z1835,Z1835⟩,⟨(R u49 Z2590 49),Z6864,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3763,(R (R Z7487 u64 64) u80 80),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,Z7522,(R u65 Z24 65)⟩,⟨(R u32 Z787 32),Z5027,(R u32 Z787 32),(R u32 Z787 32)⟩,⟨Z1860,Z6160,Z1860,Z1860⟩,⟨(R u113 Z2720 113),(R Z6916 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z176,Z4152,Z7694,Z176⟩,⟨(R (R Z1173 u24 24) u31 31),(R Z5199 u84 84),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6420,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u60 Z3009 60),Z7091,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z471,(R Z4363 u86 86),Z7778,Z471⟩,⟨(R u32 Z1419 32),(R Z5385 u84 84),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6672 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3376,Z7251,Z3376,Z3376⟩⟩,⟨⟨Z578,Z4688,Z578,Z578⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5675,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6795,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,(R Z7440 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,Z7542,(R u1 Z41 1)⟩,⟨Z894,(R Z5075 u84 84),Z894,Z894⟩,⟨Z1924,(R Z6232 u64 64),Z1924,Z1924⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z6958 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z264,(R Z4198 u87 87),(R Z7711 u64 64),Z264⟩,⟨Z1328,Z5237,Z1328,Z1328⟩,⟨(R u42 Z2162 42),Z6524,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u60 Z3066 60),Z7138,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4430,Z7803,(R Z509 u106 106)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5449 u86 86),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2322 109),Z6720,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,(R Z7301 u80 80),Z3458,Z3458⟩⟩,⟨⟨Z605,(R Z4922 u86 86),Z605,Z605⟩,⟨(R Z1763 u106 106),Z5956,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2523 49),(R Z6817 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3675,(R Z7457 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,Z4070,(R Z7560 u64 64),Z88⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5103 u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1969,(R Z6318 u80 80),Z1969,Z1969⟩,⟨(R u120 Z2883 120),Z7010,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u39 Z315 39),Z4247,Z7733,(R u39 Z315 39)⟩,⟨Z1357,Z5283,Z1357,Z1357⟩,⟨Z2225,(R Z6565 u64 64),Z2225,Z2225⟩,⟨(R Z3183 u61 61),(R Z7169 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z543,Z4492,Z7825,Z543⟩,⟨(R u93 Z1493 93),(R Z5519 u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z6753,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3503,Z7360,Z3503,Z3503⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4947 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1823,Z6012,Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z6849,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3719,(R (R Z7473 u64 64) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4122,Z7612,(R u65 Z126 65)⟩,⟨(R Z1015 u24 24),Z5136,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6352,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u60 (R u42 Z2962 42) 60),(R Z7069 u80 80),(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4308 u84 84),Z7756,(R (R u72 Z401 72) u80 80)⟩,⟨Z1395,(R (R Z5338 u84 84) u87 87),Z1395,Z1395⟩,⟨(R u60 Z2250 60),Z6616,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3319,(R Z7200 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z562,Z4584,(R Z7852 u64 64),Z562⟩,⟨(R u29 Z1510 29),Z5592,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2467,Z6775,Z2467,Z2467⟩,⟨Z3564,(R (R Z7410 u64 64) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z721 u80 80),Z4979,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1842,Z6076,Z1842,Z1842⟩,⟨(R u113 Z2604 113),Z6870,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3771,Z7493,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,Z7529,(R u65 Z28 65)⟩,⟨(R u32 Z796 32),(R Z5057 u84 84),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨Z1865,Z6184,Z1865,Z1865⟩,⟨Z2754,(R Z6938 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z185 72),Z4167,Z7698,(R u72 Z185 72)⟩,⟨(R u93 Z1281 93),(R Z5209 u86 86),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u42 Z2146 42),Z6436,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7096,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u42 Z479 42),(R Z4382 u87 87),(R Z7786 u64 64),(R u42 Z479 42)⟩,⟨(R u32 Z1425 32),(R (R Z5418 u86 86) u87 87),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u45 Z2298 45),Z6684,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3417,Z7266,Z3417,Z3417⟩⟩,⟨⟨Z582,Z4904,Z582,Z582⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5700,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z6801,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3633,(R Z7444 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4050,Z7546,(R u1 Z45 1)⟩,⟨(R (R Z930 u84 84) u86 86),(R Z5082 u84 84),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1940,Z6268,Z1940,Z1940⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6970 u64 64),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z269 u8 8),Z4215,Z7715,(R Z269 u8 8)⟩,⟨Z1342,Z5245,Z1342,Z1342⟩,⟨Z2198,Z6534,Z2198,Z2198⟩,⟨(R (R u60 Z3073 60) u64 64),Z7146,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z513,Z4447,Z7809,Z513⟩,⟨(R u29 Z1471 29),(R Z5468 u86 86),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,Z6729,Z2329,Z2329⟩,⟨Z3464,(R (R Z7306 u64 64) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z612 u80 80),Z4927,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1800,(R Z5972 u80 80),Z1800,Z1800⟩,⟨(R u49 Z2528 49),Z6833,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3688,(R Z7461 u80 80),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4086,Z7581,(R u1 Z92 1)⟩,⟨Z991,(R Z5110 u87 87),Z991,Z991⟩,⟨Z1974,(R Z6324 u80 80),Z1974,Z1974⟩,⟨(R u120 Z2887 120),Z7017,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4262 u84 84),Z7739,(R u72 Z328 72)⟩,⟨Z1362,(R (R (R Z5313 u84 84) u86 86) u87 87),Z1362,Z1362⟩,⟨Z2236,Z6572,Z2236,Z2236⟩,⟨Z3207,Z7180,Z3207,Z3207⟩⟩,⟨⟨Z547,Z4496,Z7830,Z547⟩,⟨(R u93 Z1498 93),(R Z5527 u87 87),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2365 109),Z6757,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3527,Z7381,Z3527,Z3527⟩⟩,⟨⟨Z685,(R Z4956 u86 86),Z685,Z685⟩,⟨Z1827,Z6024,Z1827,Z1827⟩,⟨(R u49 Z2576 49),(R Z6855 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3737,(R Z7477 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4128 u84 84),Z7618,(R u65 Z130 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5155,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u39 Z2035 39),Z6368,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7077 u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4330 u86 86),Z7761,(R u1 Z415 1)⟩,⟨Z1406,(R Z5346 u84 84),Z1406,Z1406⟩,⟨(R u42 Z2255 42),(R Z6628 u64 64),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3333,Z7207,Z3333,Z3333⟩⟩,⟨⟨Z566,Z4601,Z566,Z566⟩,⟨(R (R Z1552 u86 86) u96 96),Z5611,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2475,(R Z6780 u80 80),Z2475,Z2475⟩,⟨Z3574,(R Z7417 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4986,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨Z1848,Z6092,Z1848,Z1848⟩,⟨(R u113 Z2614 113),Z6874,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3794,Z7497,Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33267 ok33267)
