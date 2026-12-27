import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s27622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918841537910636588) (lf 57349) (lf 57349)) (node (lf 7969822186296669536392) (lf 8265060189303468556360) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292319) (lf 129756331606096) (lf 12819292319) (lf 12819292319)) (lf 7315726437)) (node (node (lf 1122313) (lf 7527172381168909221904) (lf 1122313) (lf 1122313)) (node (lf 96218610196615) (lf 11812274184) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906183) (lf 1098979475289178150) (lf 128107668906183) (lf 128107668906183)) (lf 1648378493627318318)) (node (node (lf 6346382602072256233604) (lf 8264898035527627112476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 17181016076) (lf 130303739125901) (lf 130303739125901)) (lf 14027399313) (lf 3162371)) (node (node (lf 83418980732527781374738436) (lf 810740297540993064) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 792723704437309462) (lf 134702322458773) (lf 134702322458773)) (lf 123159866572952) (lf 3211631))) (node (node (node (lf 1335435) (lf 109964249694280) (lf 1335435) (lf 1335435)) (node (lf 990895282651873428) (lf 10403020812) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681079912863791333380) (lf 135255768875116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676901)) (node (node (lf 92918464454789) (lf 7526983234382605828120) (lf 92918464454789) (lf 92918464454789)) (node (lf 57177356402696) (lf 792724803009429512) (lf 57177356402696) (lf 57177356402696)) (node (lf 1679563) (lf 1044953872617767000) (lf 1679563) (lf 1679563)) (lf 140753327751344)) (node (node (lf 9731956871) (lf 819740899725983772) (lf 9731956871) (lf 9731956871)) (node (lf 279249018239107086) (lf 6051207674188580175886) (lf 279249018239107086) (lf 279249018239107086)) (lf 64327403610181) (lf 3244303)) (node (node (lf 1237015) (lf 810742496564248620) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 135250937036836) (lf 135802102669491) (lf 135802102669491)) (lf 6510321693) (lf 79170474893328))) (node (node (node (lf 9463472261) (lf 7526956208386795044880) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 13154607172) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 1153012775078117412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15638257863)) (node (node (lf 1006739467) (lf 7527055291976643887128) (lf 1006739467) (lf 1006739467)) (node (lf 128105521225897) (lf 8560172030501967134728) (lf 128105521225897) (lf 128105521225897)) (node (lf 130306960629957) (lf 8560181070686570725444) (lf 130306960629957) (lf 130306960629957)) (lf 958517)) (node (node (lf 44531361882121) (lf 6641602572536254922782) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879702673) (lf 9002749776382260445198) (lf 11879702673) (lf 11879702673)) (lf 135804116164807) (lf 3326247)) (node (node (lf 118207768879239) (lf 8264952088618760306734) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 13960085584) (lf 101717107974297) (lf 101717107974297)) (lf 53332622934104) (lf 783715955829489692))) (node (node (node (lf 1543626759) (lf 6420223621556246741008) (lf 1543626759) (lf 1543626759)) (node (lf 99517145063557) (lf 1062940781927301158) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166964745) (lf 7969876235535350530084) (lf 48933166964745) (lf 48933166964745)) (lf 7449976939)) (node (node (lf 81000834017453136398098436) (lf 1008889885857841176) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15772000427) (lf 828740406157099020) (lf 15772000427) (lf 15772000427)) (node (lf 13960265870) (lf 8560262136579375169606) (lf 13960265870) (lf 13960265870)) (lf 7986913369)) (node (node (lf 936845489248256136) (lf 7379517371482252951582) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987412501) (lf 101166882127892) (lf 64324987412501) (lf 64324987412501)) (lf 53332287332425) (lf 3211601)) (node (node (lf 48929945346069) (lf 7896107282434980642868) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564827) (lf 16510287990) (lf 1564827) (lf 1564827)) (lf 1892581) (lf 900809546275553310)))) (node (node (node (node (lf 548883) (lf 1008900885470511148) (lf 548883) (lf 548883)) (node (lf 253979) (lf 1008918473160163404) (lf 253979) (lf 253979)) (node (lf 1564831) (lf 127557845188696) (lf 1564831) (lf 1564831)) (lf 7852630117)) (node (node (lf 40134926016521) (lf 918813494458548240) (lf 40134926016521) (lf 40134926016521)) (node (lf 6715398561535624495238) (lf 114358336749576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035269) (lf 108864000622662) (lf 128107132035269) (lf 128107132035269)) (lf 15906709713)) (node (node (lf 7527046286980775231620) (lf 7895981168451274506268) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 7305649320498383061004) (lf 103915728511117) (lf 103915728511117)) (lf 14027432137) (lf 3227907)) (node (node (lf 86321931657363) (lf 900812290088566824) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 140749837615126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 423388948011237402) (lf 3309935))) (node (node (node (lf 7158066364012550996100) (lf 112155823800387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 279240221072211982) (lf 936833944040112140) (lf 279240221072211982) (lf 279240221072211982)) (node (lf 112713432342661) (lf 2097262) (lf 112713432342661) (lf 112713432342661)) (lf 9003074085041038983332)) (node (node (lf 110512261111941) (lf 6641584554839210524696) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716705222823) (lf 101166882029576) (lf 101716705222823) (lf 101716705222823)) (node (lf 1663115) (lf 972891881070067792) (lf 1663115) (lf 1663115)) (lf 7852679219)) (node (node (lf 96217938911371) (lf 900805693018800156) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155303) (lf 12349194254) (lf 105015240155303) (lf 105015240155303)) (lf 4280059004650550607940) (lf 3162391)) (node (node (lf 30238650343447) (lf 7896026213243641315372) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 108862791794726) (lf 101717107859607) (lf 101717107859607)) (lf 6241755165) (lf 878294296514854936))) (node (node (node (lf 10000375941) (lf 5829873768000938803216) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 15838961772) (lf 1466531) (lf 1466531)) (node (lf 15503909063) (lf 1044931881579905060) (lf 15503909063) (lf 15503909063)) (lf 15503777959)) (node (node (lf 11476787339) (lf 810731501447970840) (lf 11476787339) (lf 11476787339)) (node (lf 8560118009301034123428) (lf 7969885227341442498568) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898132676) (lf 8560226106682844512324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 134706416615604)) (node (node (lf 79724190736521) (lf 774706002963824670) (lf 79724190736521) (lf 79724190736521)) (node (lf 797232803100295312) (lf 1044936278150021134) (lf 797232803100295312) (lf 797232803100295312)) (lf 1108004270019068102) (lf 3178821)) (node (node (lf 118209782145171) (lf 900815588623450158) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717040857240) (lf 1441902) (lf 101717040857240) (lf 101717040857240)) (lf 123709890961617) (lf 85767544659996))) (node (node (node (lf 4764917767) (lf 6641602564839673528336) (lf 4764917767) (lf 4764917767)) (node (lf 125906229436549) (lf 972885282054144068) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 7969885242734605287460) (lf 44535120437257) (lf 44535120437257)) (lf 1941613)) (node (node (lf 95118293049483) (lf 6641539521041959993372) (lf 95118293049483) (lf 95118293049483)) (node (lf 8633859947400709554314) (lf 91268860657676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388905489) (lf 8707836094666878156880) (lf 44535388905489) (lf 44535388905489)) (lf 7919796312)) (node (node (lf 3422740499) (lf 7896107270340352737310) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740197) (lf 8560262109091584475156) (lf 101716973740197) (lf 101716973740197)) (lf 5973385241) (lf 3195235)) (node (node (lf 101715094462613) (lf 8265060178308352278580) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 118760409858116) (lf 12685058221) (lf 12685058221)) (lf 1876131) (lf 1008895937332641822)))) (node (node (node (node (lf 1204357) (lf 900818892459933748) (lf 1204357) (lf 1204357)) (node (lf 1269899) (lf 10402988040) (lf 1269899) (lf 1269899)) (node (lf 680003) (lf 135254426697816) (lf 680003) (lf 680003)) (lf 7852564517)) (node (node (lf 79791760605869320014209030) (lf 6641530511643681980440) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 134149546344456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 129754721550444) (lf 128106595131529) (lf 128106595131529)) (lf 15906513073)) (node (node (lf 25840603750411) (lf 7895990175650529263644) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709976289488486564) (lf 972874285931233292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027432081) (lf 3350935)) (node (node (lf 99516339658901) (lf 8265060171711282511912) (lf 99516339658901) (lf 99516339658901)) (node (lf 30239992635415) (lf 107763145932836) (lf 30239992635415) (lf 30239992635415)) (lf 1728715) (lf 3219847))) (node (node (node (lf 2483101701) (lf 117653516222531) (lf 2483101701) (lf 2483101701)) (node (lf 105014031999119) (lf 10403037198) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412634141899923931268) (lf 792724804888477732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047274535)) (node (node (lf 110512261243017) (lf 756688305919426584) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 1098975075229401096) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162573) (lf 1062977067757174888) (lf 59928820162573) (lf 59928820162573)) (lf 16577880275)) (node (node (lf 10671480967) (lf 963856087936303132) (lf 10671480967) (lf 10671480967)) (node (lf 792729753094504590) (lf 127552879132686) (lf 792729753094504590) (lf 792729753094504590)) (lf 65426915254295) (lf 3195173)) (node (node (lf 84023517546404981246148614) (lf 918828887621337132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 129753513033766) (lf 135801968418967) (lf 135801968418967)) (lf 14832738461) (lf 918823944382414872))) (node (node (node (lf 13221666949) (lf 6346391609265000529936) (lf 13221666949) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 16510050422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453701) (lf 140749300858916) (lf 44535120453701) (lf 44535120453701)) (lf 13282128667113555558440)) (node (node (lf 15944059559947) (lf 8264961083723387158552) (lf 15944059559947) (lf 15944059559947)) (node (lf 8560118009301034107016) (lf 7969930263337716285448) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8707854109071898083468) (lf 8707836088069808390212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023543)) (node (node (lf 97316510998665) (lf 783713202218582046) (lf 97316510998665) (lf 97316510998665)) (node (lf 12282405043) (lf 107762072190996) (lf 12282405043) (lf 12282405043)) (lf 1108003719927611542) (lf 3342661)) (node (node (lf 6715326495144419672198) (lf 8265060175009817395246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 417835) (lf 13154844740) (lf 417835) (lf 417835)) (lf 123709823844560) (lf 1008895937198424092))) (node (node (node (lf 11208302727) (lf 7379481334988652527632) (lf 11208302727) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 1044953871208480856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333810761) (lf 1153049058962374692) (lf 57730333810761) (lf 57730333810761)) (lf 15906726061)) (node (node (lf 112709673787525) (lf 711654508668895260) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403915789) (lf 108861046964236) (lf 59926403915789) (lf 59926403915789)) (lf 1513254010118275088) (lf 950364)) (node (node (lf 14161207443) (lf 8265060166213724373022) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 12349259798) (lf 103916265447589) (lf 103916265447589)) (lf 123709622509769) (lf 3228009)) (node (node (lf 119309428007063) (lf 900819986669961270) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564735) (lf 17181474884) (lf 1564735) (lf 1564735)) (lf 1892515) (lf 900812295390167080)))) (node (node (node (node (lf 1204359) (lf 1008905283517022260) (lf 1204359) (lf 1204359)) (node (lf 103914386137229) (lf 1044920334828765192) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 134155988795496) (lf 1728707) (lf 1728707)) (lf 15638241477)) (node (node (lf 110510650499207) (lf 8264843990133075312664) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112241161) (lf 828752500516749320) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 17181376688) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17248690353)) (node (node (lf 87420906365067) (lf 810733700471226396) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488437388) (lf 7969930265536739541004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16309215443) (lf 3326217)) (node (node (lf 810733705035423890) (lf 7895990184446622285868) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 531454995955236886) (lf 127554355527716) (lf 531454995955236886) (lf 531454995955236886)) (lf 1810525) (lf 783715955024183312))) (node (node (node (lf 4630618117) (lf 1008923975214694486) (lf 4630618117) (lf 4630618117)) (node (lf 104464276209806) (lf 1441819) (lf 104464276209806) (lf 104464276209806)) (node (lf 12027736550504451858498) (lf 7969741127546529169444) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7986798663)) (node (node (lf 7379454317793297612932) (lf 7527046284777389129752) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168319113) (lf 1062950676256882696) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871693) (lf 140753864425588) (lf 130305886871693) (lf 130305886871693)) (lf 958579)) (node (node (lf 1187857) (lf 7379454321087469649950) (lf 1187857) (lf 1187857)) (node (lf 97318524526761) (lf 17181032462) (lf 97318524526761) (lf 97318524526761)) (lf 119311441748119) (lf 3162407)) (node (node (lf 87421443301511) (lf 1008900880974118956) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925158) (lf 17181229094) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376054815) (lf 1008895936929988632))) (node (node (node (lf 1006706695) (lf 7526983229984559317008) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 1044925283906158628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852103) (lf 1062950678135930916) (lf 48933703852103) (lf 48933703852103)) (lf 15638241449)) (node (node (lf 24740957921293) (lf 8265042148516679974936) (lf 24740957921293) (lf 24740957921293)) (node (lf 7181033515) (lf 8560262102494514708488) (lf 7181033515) (lf 7181033515)) (node (lf 13624729743) (lf 7969930297422576746566) (lf 13624729743) (lf 13624729743)) (lf 16577781943)) (node (node (lf 792713258540826760) (lf 7527082316872943042590) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308953267) (lf 792723704303091732) (lf 16308953267) (lf 16308953267)) (lf 53332287348809) (lf 3260743)) (node (node (lf 7896026205551489900678) (lf 819754093865517108) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548459) (lf 15570763880) (lf 1548459) (lf 1548459)) (lf 843877) (lf 783715955963707422))) (node (node (node (lf 13355835527) (lf 7527082309176361648144) (lf 13355835527) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 78074452492296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 1044931881714122790) (lf 114912455614661) (lf 114912455614661)) (lf 15906480301)) (node (node (lf 95118293049477) (lf 7379454319987958022172) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 129751768203276) (lf 97318390292621) (lf 97318390292621)) (lf 1712333) (lf 17181884606)) (node (node (lf 46731190542357) (lf 7527046293573482151976) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 134150485868566) (lf 134702591025317) (lf 134702591025317)) (lf 123159866687688) (lf 3195245)) (node (node (lf 119309428007049) (lf 8265060179407863906358) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309039) (lf 135253218738246) (lf 4228309039) (lf 4228309039)) (lf 1990851) (lf 1008898686447255592))))) (node (node (node (node (node (lf 155653) (lf 94568939421740) (lf 155653) (lf 155653)) (node (lf 972878684850667656) (lf 1008916274136907848) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564855) (lf 134154378182736) (lf 1564855) (lf 1564855)) (lf 7852597349)) (node (node (lf 13745036271621) (lf 900799095949033488) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005338443943) (lf 12349145096) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125705) (lf 8560262118987189125158) (lf 119310502125705) (lf 119310502125705)) (lf 201218077835310)) (node (node (lf 7526974222789667537028) (lf 6641602571436743295004) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511141) (lf 6125057699778824273932) (lf 103915728511141) (lf 103915728511141)) (lf 1843409) (lf 3187075)) (node (node (lf 83418980840616371656237074) (lf 8264952085320225423400) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 6936804533563976614036) (lf 7231862349700968775702) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778333) (lf 3244399))) (node (node (node (lf 1597579) (lf 963880277192015939) (lf 1597579) (lf 1597579)) (node (lf 990895282651873420) (lf 738675560435449868) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115941660810297348) (lf 17181802604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547845)) (node (node (lf 110510650499205) (lf 711652309645639704) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318121824421) (lf 828753600028393480) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772262603) (lf 1098997068146311256) (lf 15772262603) (lf 15772262603)) (lf 140753059315888)) (node (node (lf 96217938927759) (lf 7896026204447548293148) (lf 96217938927759) (lf 96217938927759)) (node (lf 495430047025676302) (lf 90169483231246) (lf 495430047025676302) (lf 495430047025676302)) (lf 48933972254741) (lf 3195157)) (node (node (lf 17044108140563) (lf 7896017206044386557996) (lf 17044108140563) (lf 17044108140563)) (node (lf 105015777091751) (lf 17181212708) (lf 105015777091751) (lf 105015777091751)) (lf 761941) (lf 734172511369134104))) (node (node (node (lf 10000343173) (lf 684626313834856464) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 13959913552) (lf 1351843) (lf 1351843)) (node (lf 14430052551) (lf 882802294994272292) (lf 14430052551) (lf 14430052551)) (lf 15638257831)) (node (node (lf 2885787659) (lf 783709903683698712) (lf 2885787659) (lf 2885787659)) (node (lf 128104984289417) (lf 9002893888271801679880) (lf 128104984289417) (lf 128104984289417)) (node (lf 121509793800333) (lf 9002902928456405270596) (lf 121509793800333) (lf 121509793800333)) (lf 7852433461)) (node (node (lf 9346788458504) (lf 6715389548831227346974) (lf 9346788458504) (lf 9346788458504)) (node (lf 11879686313) (lf 9076536752677232869390) (lf 11879686313) (lf 11879686313)) (lf 118211661586583) (lf 3326251)) (node (node (lf 118209782161559) (lf 7379517380278345973806) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107875993) (lf 14496956504) (lf 101717107875993) (lf 101717107875993)) (lf 53332622934096) (lf 810737553593761820))) (node (node (node (lf 2617368583) (lf 7379454313390888255504) (lf 2617368583) (lf 2617368583)) (node (lf 125906229469349) (lf 12349472795) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 8560172045895129923620) (lf 57729259986953) (lf 57729259986953)) (lf 7315742763)) (node (node (lf 86321394720907) (lf 8265105198911463276568) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745452171) (lf 81373255860236) (lf 11745452171) (lf 11745452171)) (node (lf 13557612686) (lf 9002983994349209714758) (lf 13557612686) (lf 13557612686)) (lf 7986815065)) (node (node (lf 936845489248239752) (lf 7527091324072197799966) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987297813) (lf 972874286468104212) (lf 64324987297813) (lf 64324987297813)) (lf 6510288981) (lf 3244369)) (node (node (lf 48929945346057) (lf 8265042163909842763828) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 2097336) (lf 1466539) (lf 1466539)) (lf 1925349) (lf 900806791725080606)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918829992434565166) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 8265105227498765598796) (lf 1286299) (lf 1286299)) (node (lf 565315) (lf 129756868477016) (lf 565315) (lf 565315)) (lf 7315693637)) (node (node (lf 79791760533807327459983364) (lf 8265060158517142978576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707362447522) (lf 118756383326216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912455598217) (lf 114361558761552) (lf 114912455598217) (lf 114912455598217)) (lf 15906709681)) (node (node (lf 7527046286980976582788) (lf 8264916049926136627228) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130304007577741) (lf 7969732107153134878732) (lf 130304007577741) (lf 130304007577741)) (lf 114912724066449) (lf 3260675)) (node (node (lf 99516071190675) (lf 7896107275837910876200) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 91270471270436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810643) (lf 3342703))) (node (node (node (lf 1089541) (lf 112163272949836) (lf 1089541) (lf 1089541)) (node (lf 423355409148067854) (lf 1044920335097200652) (lf 423355409148067854) (lf 423355409148067854)) (node (lf 125907571875973) (lf 135256305746036) (lf 125907571875973) (lf 125907571875973)) (lf 1892455)) (node (node (lf 92919001391241) (lf 6715371531134182948888) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 891809492369981448) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 1044949475108126800) (lf 1679437) (lf 1679437)) (lf 16577896691)) (node (node (lf 10671480971) (lf 8265042150715703230492) (lf 10671480971) (lf 10671480971)) (node (lf 97318524477583) (lf 108861181181966) (lf 97318524477583) (lf 97318524477583)) (lf 1761367) (lf 3211543)) (node (node (lf 47830836387863) (lf 8264961094718503436332) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 114360350015526) (lf 135802102669479) (lf 135802102669479)) (lf 761885) (lf 774708756306296856))) (node (node (node (lf 11074117765) (lf 6198808649475800924176) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 1269870) (lf 1351717) (lf 1351717)) (node (lf 14430036103) (lf 96768029999140) (lf 14430036103) (lf 14430036103)) (lf 1908841)) (node (node (lf 13624270987) (lf 7896017195049270280216) (lf 13624270987) (lf 13624270987)) (node (lf 8560081976655523119240) (lf 8560181037701221892104) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8117504253868195217548) (lf 9002947964452679057476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443654324)) (node (node (lf 97316511015053) (lf 7895981169550786134046) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 90169885884436) (lf 1466419) (lf 1466419)) (lf 972895731106496662) (lf 3195205)) (node (node (lf 100615985488007) (lf 8265042160611307880494) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717040758936) (lf 16376004724) (lf 101717040758936) (lf 101717040758936)) (lf 141302345474257) (lf 107212853379100))) (node (node (node (lf 4765048839) (lf 7379472327789397770256) (lf 4765048839) (lf 4765048839)) (node (lf 6641602578041397330052) (lf 1044942876092203076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333745221) (lf 8560181053094384680996) (lf 57730333745221) (lf 57730333745221)) (lf 7315497005)) (node (node (lf 112710479093899) (lf 6715326497336932417564) (lf 112710479093899) (lf 112710479093899)) (node (lf 1417261) (lf 11812306956) (lf 1417261) (lf 1417261)) (node (lf 53331750395921) (lf 972891876104011856) (lf 53331750395921) (lf 53331750395921)) (lf 7919698008)) (node (node (lf 10134659219) (lf 8265042151815214858270) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 9002983966861419020308) (lf 101716973740181) (lf 101716973740181)) (lf 6510288969) (lf 3309923)) (node (node (lf 119307280507029) (lf 963869282075836468) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058205) (lf 127556503011396) (lf 12685058205) (lf 12685058205)) (lf 1925351) (lf 774711505823563816)))) (node (node (node (node (lf 1335429) (lf 918833290969448500) (lf 1335429) (lf 1335429)) (node (lf 1286173) (lf 738675560167014408) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 17181638744) (lf 1614019) (lf 1614019)) (lf 6778560549)) (node (node (lf 79791760605869320014209028) (lf 7526974227183351070744) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1384489) (lf 135249057988616) (lf 1384489) (lf 1384489)) (node (lf 119311039013001) (lf 12349472878) (lf 119311039013001) (lf 119311039013001)) (lf 17248886993)) (node (node (lf 9961376916589078724614) (lf 8264925057125391384604) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8707655931444491223180) (lf 936849886958714892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15101206729) (lf 3178761)) (node (node (lf 99516071190661) (lf 1008898681950863400) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 108862657576996) (lf 65424633159703) (lf 65424633159703)) (lf 1728667) (lf 684626312694005776))) (node (node (node (lf 4630585349) (lf 123156241842260) (lf 4630585349) (lf 4630585349)) (node (lf 855771350710796430) (lf 10403086356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026930679425286276) (lf 828753601907441700) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7986864231)) (node (node (lf 6198790635083801870468) (lf 7895963151853741735960) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 140749300629512) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 140753059119208) (lf 59928551661581) (lf 59928551661581)) (lf 16577880243)) (node (node (lf 11745222791) (lf 1008892084881096732) (lf 11745222791) (lf 11745222791)) (node (lf 855780697969082510) (lf 129751902421006) (lf 855780697969082510) (lf 855780697969082510)) (lf 3468384250458863616022) (lf 3227941)) (node (node (lf 87421443301523) (lf 7896125292435443646508) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802505322663) (lf 11140972582) (lf 135802505322663) (lf 135802505322663)) (lf 123160135041180) (lf 89620398899224))) (node (node (node (lf 13221798021) (lf 6420178585559972954128) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414894044227608610) (lf 2097307) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933166964805) (lf 891813892295540772) (lf 48933166964805) (lf 48933166964805)) (lf 15638257865)) (node (node (lf 24740957888523) (lf 7527172385566955733016) (lf 24740957888523) (lf 24740957888523)) (node (lf 1400875) (lf 8560226073697495678984) (lf 1400875) (lf 1400875)) (node (lf 14027415751) (lf 9002983993249698086980) (lf 14027415751) (lf 14027415751)) (lf 16577880279)) (node (node (lf 114908697043081) (lf 7895990176750040891422) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148170899) (lf 134150351650836) (lf 12148170899) (lf 12148170899)) (lf 1777753) (lf 3162439)) (node (node (lf 7895918115861830975622) (lf 963865983540953134) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34088216248346) (lf 13289062470) (lf 34088216248346) (lf 34088216248346)) (lf 140752589652184) (lf 1008892084880957468))) (node (node (node (lf 13355786375) (lf 7527055287578597376016) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 1062977065811017832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 101166882275366) (lf 48933703852041) (lf 48933703852041)) (lf 130307900154029)) (node (node (lf 95118293082253) (lf 7895918118056491204636) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741830492172) (lf 114358605185036) (lf 24741830492172) (lf 24741830492172)) (lf 1513262256791027728) (lf 884828)) (node (node (lf 7748434236364146507923) (lf 963857187447930910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 108861718052886) (lf 103916265447573) (lf 103916265447573)) (lf 123709622509721) (lf 3309929)) (node (node (lf 101715094446217) (lf 7896107283534492270646) (lf 101715094446217) (lf 101715094446217)) (node (lf 516151) (lf 114362497499206) (lf 516151) (lf 516151)) (lf 1990891) (lf 900812289283219496)))) (node (node (node (node (lf 1335431) (lf 918834390481076278) (lf 1335431) (lf 1335431)) (node (lf 121506572181645) (lf 1062934733338279944) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 135255500439656) (lf 1613893) (lf 1613893)) (lf 15638241445)) (node (node (lf 110511187370119) (lf 6198817661073102192664) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112224777) (lf 7969732104954111623176) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 972885283463430212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140753327947984)) (node (node (lf 96216999387275) (lf 7896017197248293535772) (lf 96216999387275) (lf 96216999387275)) (node (lf 1433647) (lf 1153035863212032012) (lf 1433647) (lf 1433647)) (lf 14430134419) (lf 3244301)) (node (node (lf 810731505810817156) (lf 8264925065921484406828) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 531458844581478422) (lf 129753378816036) (lf 531458844581478422) (lf 531458844581478422)) (lf 6510321749) (lf 810737552788455440))) (node (node (node (lf 2483200005) (lf 5829855753602429288464) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 1441947) (lf 303139) (lf 303139)) (node (lf 12027664485213765386246) (lf 8560036937906308562980) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7986798631)) (node (node (lf 7379454317793767399558) (lf 774702704428941336) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160357) (lf 7305793433487435923464) (lf 128105521160357) (lf 128105521160357)) (node (lf 121510062301381) (lf 140753998643318) (lf 121510062301381) (lf 121510062301381)) (lf 7852679253)) (node (node (lf 9346855575561) (lf 7527028273677414498334) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524526737) (lf 792723703900438542) (lf 97318524526737) (lf 97318524526737)) (lf 135804250415303) (lf 3227943)) (node (node (lf 100615985504407) (lf 8265105209906579554348) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 1507504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1843297) (lf 734173611149213724))) (node (node (node (lf 1543577607) (lf 711647911599128592) (lf 1543577607) (lf 1543577607)) (node (lf 99517413531813) (lf 1062939682415673380) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874311) (lf 1107986674409717796) (lf 57729796874311) (lf 57729796874311)) (lf 15638012073)) (node (node (lf 42333143965709) (lf 918817892505059352) (lf 42333143965709) (lf 42333143965709)) (node (lf 90068884478223274941366282) (lf 1153040260990173192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13960298694) (lf 8560226107782356140102) (lf 13960298694) (lf 13960298694)) (lf 16577650871)) (node (node (lf 936828446616682632) (lf 810734799982854174) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308920467) (lf 7231862348601457147924) (lf 16308920467) (lf 16308920467)) (lf 6510288983) (lf 3293511)) (node (node (lf 7896026205551422750854) (lf 8264961099116549947444) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548443) (lf 15839199340) (lf 1548443) (lf 1548443)) (lf 827459) (lf 810734798842003486))) (node (node (node (lf 11208417415) (lf 810727103401459728) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 828740405888663560) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125765) (lf 1098975077242667046) (lf 119310502125765) (lf 119310502125765)) (lf 1067481769849749676)) (node (node (lf 112710479093893) (lf 7527028272577902870556) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577771) (lf 9396142092) (lf 130304007577771) (lf 130304007577771)) (lf 14027432081) (lf 2097342)) (node (node (lf 46732801155093) (lf 8264916056523206393896) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 135249997512726) (lf 134702591025301) (lf 134702591025301)) (lf 123159866687640) (lf 3244397)) (node (node (lf 828746454143238280) (lf 1008906378532257846) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 17181491270) (lf 4228309023) (lf 4228309023)) (lf 1990819) (lf 1008898681950724136))))) (node (node (node (node (node (lf 286725) (lf 94563637682220) (lf 286725) (lf 286725)) (node (lf 972878684850651272) (lf 8265105225299742343240) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819226783) (lf 135253889826896) (lf 12819226783) (lf 12819226783)) (lf 7047258181)) (node (node (lf 22541666230281) (lf 7896107262643771342864) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059360903) (lf 107761266884616) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 1153049059096592422) (lf 128106595147913) (lf 128106595147913)) (lf 201218077802542)) (node (node (lf 7527046280383705464964) (lf 7527046286976412385308) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 828752500785184780) (lf 97318390243469) (lf 97318390243469)) (lf 15101206673) (lf 3195139)) (node (node (lf 83418980840614172431630340) (lf 8264961092519480180776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 936849887629803542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 761939) (lf 3260783))) (node (node (node (lf 1335443) (lf 1008916280780783688) (lf 1335443) (lf 1335443)) (node (lf 8117414155484147122316) (lf 747682759690207244) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115943859833552900) (lf 16375513198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547813)) (node (node (lf 92919001325701) (lf 7895918115857467949080) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168335525) (lf 7969741112153366380552) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980235) (lf 936857586492899398) (lf 13758980235) (lf 13758980235)) (lf 1153051262549885104)) (node (node (lf 10671497359) (lf 8264961085922410414108) (lf 10671497359) (lf 10671497359)) (node (lf 97318524510375) (lf 91268994875406) (lf 97318524510375) (lf 97318524510375)) (lf 64327403610133) (lf 3277077)) (node (node (lf 30238247673875) (lf 8264952087519248678956) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091735) (lf 11812519974) (lf 105015777091735) (lf 105015777091735)) (lf 6241820701) (lf 734173610880778264))) (node (node (node (lf 11074084997) (lf 7895891089861657165840) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 14496784472) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 891809494249029668) (lf 15503794375) (lf 15503794375)) (lf 16577781959)) (node (node (lf 9597722763) (lf 8264925054926368129048) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160329) (lf 1153029265873731592) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886822541) (lf 1153030369411907652) (lf 130305886822541) (lf 130305886822541)) (lf 7852433461)) (node (node (lf 43981606076428) (lf 7379472335485979164702) (lf 43981606076428) (lf 43981606076428)) (node (lf 11879686289) (lf 101166882078734) (lf 11879686289) (lf 11879686289)) (lf 135804116164759) (lf 3277107)) (node (node (lf 100615985488019) (lf 8264961095818015064110) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973658265) (lf 15570698344) (lf 101716973658265) (lf 101716973658265)) (lf 53332622901328) (lf 918823944650850332))) (node (node (node (lf 4764852231) (lf 7527028265980833103888) (lf 4764852231) (lf 4764852231)) (node (lf 99517413499013) (lf 891820488761327684) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 9002893903664964468772) (lf 48933703852101) (lf 48933703852101)) (lf 15906726059)) (node (node (lf 95117487743115) (lf 6198817663272125448220) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772016811) (lf 6051198665889813790732) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 1153040265150922822) (lf 1712209) (lf 1712209)) (lf 7852597337)) (node (node (lf 1204243) (lf 8264961087021922041886) (lf 1204243) (lf 1204243)) (node (lf 63775231590436) (lf 936849887495585812) (lf 63775231590436) (lf 63775231590436)) (lf 53332287332377) (lf 3293521)) (node (node (lf 48929945329673) (lf 918833285667848244) (lf 48929945329673) (lf 48929945329673)) (node (lf 1400987) (lf 108864805060676) (lf 1400987) (lf 1400987)) (lf 1990885) (lf 918823944785068062)))) (node (node (node (node (lf 1106053) (lf 95663149137955) (lf 1106053) (lf 1106053)) (node (lf 1302683) (lf 1008923970718318676) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 14496415832) (lf 581699) (lf 581699)) (lf 7315693605)) (node (node (lf 79791760605864921497911300) (lf 963849490866536464) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 127552476479496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906181) (lf 118759605272664) (lf 128107668906181) (lf 128107668906181)) (lf 17248919761)) (node (node (lf 1171471) (lf 7379481341585722294300) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 8560027917512914272268) (lf 130303739076749) (lf 130303739076749)) (lf 15101206733) (lf 3318163)) (node (node (lf 99516339626131) (lf 8265042157312772997160) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 11812503588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810635) (lf 3252619))) (node (node (node (lf 872488965) (lf 963882481382768716) (lf 872488965) (lf 872488965)) (node (lf 423372451913875478) (lf 1062934733606715404) (lf 423372451913875478) (lf 423372451913875478)) (node (lf 1026932878649893058) (lf 17181868148) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7449944167)) (node (node (lf 110511187435657) (lf 7379454317788934766616) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289447) (lf 972874285662797832) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162629) (lf 1098992670636671056) (lf 59928820162629) (lf 59928820162629)) (lf 16443662547)) (node (node (lf 11745222795) (lf 918820091528314908) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 114358739402766) (lf 96218744414351) (lf 96218744414351)) (lf 65426915254343) (lf 3277079)) (node (node (lf 47832447000599) (lf 900814489111822380) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 118758396592166) (lf 135802102669463) (lf 135802102669463)) (lf 15101305037) (lf 810737553325326360))) (node (node (node (lf 13221601413) (lf 6641530507245635469328) (lf 13221601413) (lf 13221601413)) (node (lf 29140078370853) (lf 16375832692) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 1098975077108449316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7047274537)) (node (node (lf 7453250302387237781643) (lf 8264952076524132401176) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8560118005452542083208) (lf 9002902895471056437256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8707800064226900869260) (lf 1153035866970128452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 134706416615604)) (node (node (lf 97316511015049) (lf 8264916051025648255006) (lf 97316511015049) (lf 97316511015049)) (node (lf 3691421747) (lf 11812372500) (lf 3691421747) (lf 3691421747)) (lf 1108004270019068054) (lf 3227973)) (node (node (lf 118208171532423) (lf 918829987132964910) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716906541208) (lf 16510222454) (lf 101716906541208) (lf 101716906541208)) (lf 141302345441489) (lf 963859940924637212))) (node (node (node (lf 9597689991) (lf 7527046280379342618640) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 972886381565771846) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166948361) (lf 8560262117887677497380) (lf 48933166948361) (lf 48933166948361)) (lf 13429720636300764741676)) (node (node (lf 86321394720901) (lf 7379409283991684235292) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403964965) (lf 12349177868) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750363153) (lf 9002983999846767853648) (lf 53331750363153) (lf 53331750363153)) (lf 7785513052)) (node (node (lf 14161191059) (lf 918821191039942686) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025331) (lf 90170020102166) (lf 134702591025331) (lf 134702591025331)) (lf 6510288921) (lf 3178857)) (node (node (lf 101715094462601) (lf 1008905279020630068) (lf 101715094462601) (lf 101715094462601)) (node (lf 12684992669) (lf 134153572876356) (lf 12684992669) (lf 12684992669)) (lf 1990887) (lf 783718705078321192)))) (node (node (node (node (lf 1597573) (lf 98966985932852) (lf 1597573) (lf 1597573)) (node (lf 50579481247764) (lf 747682759421771784) (lf 50579481247764) (lf 50579481247764)) (node (lf 1630403) (lf 129757942218856) (lf 1630403) (lf 1630403)) (lf 15906709733)) (node (node (lf 84122371432583) (lf 702645110390882328) (lf 84122371432583) (lf 84122371432583)) (node (lf 22542605918217) (lf 17180983304) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 134152768061556) (lf 128107668906121) (lf 128107668906121)) (lf 17248886961)) (node (node (lf 9961448974183116652550) (lf 7379508363183486566428) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709976289488486540) (lf 1044936278015803404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14027399313) (lf 3211529)) (node (node (lf 99516339626117) (lf 8265105207707556298792) (lf 99516339626117) (lf 99516339626117)) (node (lf 531458844581576742) (lf 114360215797796) (lf 531458844581576742) (lf 531458844581576742)) (lf 1663131) (lf 702640711203520528))) (node (node (node (lf 1409392645) (lf 123151745450051) (lf 1409392645) (lf 1409392645)) (node (lf 87421510402190) (lf 11007123492) (lf 87421510402190) (lf 87421510402190)) (node (lf 1026932878448541828) (lf 7231871364596804927524) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7449927751)) (node (node (lf 7379382255801213173892) (lf 8264898033328603856920) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222821) (lf 936849886690279432) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912724082885) (lf 1099008063799459948) (lf 114912724082885) (lf 114912724082885)) (lf 1108019665060905138)) (node (node (lf 11745353871) (lf 8265105201110486532124) (lf 11745353871) (lf 11745353871)) (node (lf 855780697969049742) (lf 9530359822) (lf 855780697969049742) (lf 855780697969049742)) (lf 4353854988144777773078) (lf 3309861)) (node (node (lf 100615582834835) (lf 8265060173910305767468) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 134151559610406) (lf 135801968320663) (lf 135801968320663)) (lf 6510338135) (lf 83568521404440))) (node (node (node (lf 7231862348606289805445) (lf 6641539514444890226704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 747687708499165220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 972878685588357156) (lf 57729259987013) (lf 57729259987013)) (lf 15638257833)) (node (node (lf 15944059559941) (lf 900803493995544600) (lf 15944059559941) (lf 15944059559941)) (node (lf 3154485291) (lf 9002947931467330224136) (lf 3154485291) (lf 3154485291)) (node (lf 14027415695) (lf 1153040265016705092) (lf 14027415695) (lf 14027415695)) (lf 16577880247)) (node (node (lf 114910844559501) (lf 8264925058224903012382) (lf 114910844559501) (lf 114910844559501)) (node (lf 16308936883) (lf 135249863294996) (lf 16308936883) (lf 16308936883)) (lf 53332287348821) (lf 3211591)) (node (node (lf 7896026205551489900690) (lf 1008901980485746734) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564861) (lf 13960151120) (lf 1564861) (lf 1564861)) (lf 140752589652176) (lf 756694358199435294))) (node (node (node (lf 10134610055) (lf 783705505637187600) (lf 10134610055) (lf 10134610055)) (node (lf 1368103) (lf 76974940848136) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 936845490657034278) (lf 57729796874249) (lf 57729796874249)) (lf 15906676941)) (node (node (lf 112710479126669) (lf 8264852999531353325596) (lf 112710479126669) (lf 112710479126669)) (node (lf 59376648142860) (lf 118756651761676) (lf 59376648142860) (lf 59376648142860)) (lf 14027432137) (lf 17249001663)) (node (node (lf 1220629) (lf 1008893184392724510) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 114359276273686) (lf 134702859493557) (lf 134702859493557)) (lf 119311441666201) (lf 3342697)) (node (node (lf 119307280490633) (lf 8265042165009354391606) (lf 119307280490633) (lf 119307280490633)) (node (lf 516143) (lf 118760544075846) (lf 516143) (lf 516143)) (lf 1925315) (lf 918826693899681832)))) (node (node (node (node (lf 1597575) (lf 1008913531129298998) (lf 1597575) (lf 1597575)) (node (lf 846763051944411276) (lf 85221278859272) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412161093) (lf 17181769832) (lf 46734412161093) (lf 46734412161093)) (lf 16443613413)) (node (node (lf 110512261111943) (lf 6346391613663047041048) (lf 110512261111943) (lf 110512261111943)) (node (lf 57177356419108) (lf 9002749773083725561864) (lf 57177356419108) (lf 57177356419108)) (node (lf 8560262142083443769480) (lf 972886382975057990) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140753327947952)) (node (node (lf 9731956875) (lf 8264952078723155656732) (lf 9731956875) (lf 9731956875)) (node (lf 61026049810471) (lf 8707836057283482812428) (lf 61026049810471) (lf 61026049810471)) (lf 16309182611) (lf 3162383)) (node (node (lf 810733704834072708) (lf 7379508371979579588652) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957927) (lf 11006754852) (lf 101717107957927) (lf 101717107957927)) (lf 6510321741) (lf 918823943845543952))) (node (node (node (lf 4630683653) (lf 6641512492847125954576) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 1507355) (lf 319523) (lf 319523)) (node (lf 12027736542807803314182) (lf 9002758795676143108132) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 6912794663)) (node (node (lf 7379454317793767399556) (lf 7895981166252251250712) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447385737) (lf 7674728314962298044424) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323589) (lf 7674737355146901635140) (lf 130306155323589) (lf 130306155323589)) (lf 958565)) (node (node (lf 44531361898509) (lf 7895963155152276619294) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879702701) (lf 828752500919402510) (lf 11879702701) (lf 11879702701)) (lf 119311441649815) (lf 3260711)) (node (node (lf 118208171548823) (lf 810743596075876398) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 13154779204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332690018385) (lf 756694358065217564))) (node (node (node (lf 2617319431) (lf 8264852992934283558928) (lf 2617319431) (lf 2617319431)) (node (lf 95119098552453) (lf 90170356252708) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453641) (lf 140749837729828) (lf 44535120453641) (lf 44535120453641)) (lf 1049465172316979368)) (node (node (lf 42334217707533) (lf 7896125281440327368728) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745468587) (lf 1153049057083326472) (lf 11745468587) (lf 11745468587)) (node (lf 114362766901390) (lf 9002947965552190685254) (lf 114362766901390) (lf 114362766901390)) (lf 1112522164304265398)) (node (node (lf 7674638247921714299016) (lf 7896017198347805163550) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1482805) (lf 7969732111551181389844) (lf 1482805) (lf 1482805)) (lf 5973401673) (lf 3342663)) (node (node (lf 1253401) (lf 7527172400960118521908) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 1507438) (lf 1564851) (lf 1564851)) (lf 876647) (lf 878300893987373086))) (node (node (node (lf 13355901063) (lf 8264952072126085890064) (lf 13355901063) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 90169080578056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 140749300875302) (lf 128106595147973) (lf 128106595147973)) (lf 201218077835366)) (node (node (lf 112711552835717) (lf 756690504942682140) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 134149814779916) (lf 95119232770189) (lf 95119232770189)) (lf 15101206729) (lf 2015422)) (node (node (lf 46732801187861) (lf 8264925063722461151272) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 17181098006) (lf 103915996881045) (lf 103915996881045)) (lf 119311374549144) (lf 3342701)) (node (node (lf 972861642219094152) (lf 8265105215404137693238) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228243487) (lf 118761215164496) (lf 4228243487) (lf 4228243487)) (lf 8929278100447367282850) (lf 783720904101576748))))) (node (node (node (node (node (lf 548869) (lf 963864889196724268) (lf 548869) (lf 548869)) (node (lf 237595) (lf 963882476215369804) (lf 237595) (lf 237595)) (node (lf 1564847) (lf 17181573200) (lf 1564847) (lf 1564847)) (lf 7047258149)) (node (node (lf 40133852274697) (lf 8265042144118633463824) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875364007) (lf 108860778528776) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013061) (lf 107764488994884) (lf 119311039013061) (lf 119311039013061)) (lf 17248919785)) (node (node (lf 7527046286980976582794) (lf 774704903452196892) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577765) (lf 7231862344203410636812) (lf 130304007577765) (lf 130304007577765)) (lf 1712273) (lf 3219847)) (node (node (lf 83418980840616371656237060) (lf 7527172394363048755240) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 1098979474215436310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 761883) (lf 3285391))) (node (node (node (lf 1597587) (lf 112161125466188) (lf 1597587) (lf 1597587)) (node (lf 1302559) (lf 882790748511567884) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 16509747310) (lf 125907840344261) (lf 125907840344261)) (lf 15369543845)) (node (node (lf 110511187370117) (lf 8264852997332330070040) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402149) (lf 1153012773199069192) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925323) (lf 1098987173078532166) (lf 1925323) (lf 1925323)) (lf 1990771)) (node (node (lf 11745239183) (lf 7527172387765978988572) (lf 11745239183) (lf 11745239183)) (node (lf 97318524510351) (lf 11812323342) (lf 97318524510351) (lf 97318524510351)) (lf 64327135043605) (lf 3293461)) (node (node (lf 47830433718291) (lf 819749695819005996) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802505339063) (lf 12349390886) (lf 135802505339063) (lf 135802505339063)) (lf 761933) (lf 756694357796782104))) (node (node (node (lf 13221568645) (lf 8264825971336519286800) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 15570526312) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 972874287541846052) (lf 13490512007) (lf 13490512007)) (lf 16577781927)) (node (node (lf 11476770955) (lf 7527082313574408159256) (lf 11476770955) (lf 11476770955)) (node (lf 6789194545579406164104) (lf 7674737322161552801800) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306960629901) (lf 7969930296323065118788) (lf 130306960629901) (lf 130306960629901)) (lf 16443654372)) (node (node (lf 43981606076424) (lf 7527046288075924013086) (lf 43981606076424) (lf 43981606076424)) (node (lf 11879653521) (lf 936849887092932622) (lf 11879653521) (lf 11879653521)) (lf 135804116066455) (lf 3350935)) (node (node (lf 118208171532435) (lf 7527172397661583638574) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717040857256) (lf 15839133804) (lf 101717040857256) (lf 101717040857256)) (lf 53332488683600) (lf 89620667334684))) (node (node (node (lf 2617434119) (lf 756683907872915472) (lf 2617434119) (lf 2617434119)) (node (lf 125906229502117) (lf 936856485035114564) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 9076680879959936892964) (lf 57729796874309) (lf 57729796874309)) (lf 129758144315562)) (node (node (lf 112709673787531) (lf 6346391615862070296604) (lf 112709673787531) (lf 112709673787531)) (node (lf 15771984011) (lf 90169349013516) (lf 15771984011) (lf 15771984011)) (node (lf 53331750395977) (lf 8560262142076933308496) (lf 53331750395977) (lf 53331750395977)) (lf 7919796328)) (node (node (lf 1543675923) (lf 900806792530427934) (lf 1543675923) (lf 1543675923)) (node (lf 63775231590420) (lf 1098979474081218580) (lf 63775231590420) (lf 63775231590420)) (lf 5973385289) (lf 3318163)) (node (node (lf 84122774184073) (lf 7896125296833490157620) (lf 84122774184073) (lf 84122774184073)) (node (lf 855787295240175770) (lf 114362363281476) (lf 855787295240175770) (lf 855787295240175770)) (lf 1876163) (lf 86867056287774)))) (node (node (node (node (lf 1138821) (lf 1008901984982138926) (lf 1138821) (lf 1138821)) (node (lf 1269907) (lf 698134917183275016) (lf 1269907) (lf 1269907)) (node (lf 614467) (lf 134154915053656) (lf 614467) (lf 614467)) (lf 7852564549)) (node (node (lf 79791760605869319544422404) (lf 1008885487811330064) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322021408760414342) (lf 129751499767816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502109321) (lf 127555698294888) (lf 119310502109321) (lf 119310502109321)) (lf 17248919729)) (node (node (lf 25840603766799) (lf 783712102706954268) (lf 25840603766799) (lf 25840603766799)) (node (lf 6936768500368374268044) (lf 738667312084975628) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 123709085556881) (lf 3326211)) (node (node (lf 86321931657349) (lf 918826688598081576) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 12349374500) (lf 1499191) (lf 1499191)) (lf 1810587) (lf 3187075))) (node (node (node (lf 1409359877) (lf 1008918477656555596) (lf 1409359877) (lf 1409359877)) (node (lf 423372451913875470) (lf 85221547294732) (lf 423372451913875470) (lf 423372451913875470)) (node (lf 918844288368394372) (lf 17181884534) (lf 918844288368394372) (lf 918844288368394372)) (lf 7047274567)) (node (node (lf 110512261177481) (lf 7527028270378879615000) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335497) (lf 1044931879700856840) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388872717) (lf 1098997068683182168) (lf 44535388872717) (lf 44535388872717)) (lf 16443662515)) (node (node (lf 96217938911367) (lf 8265060165114212745244) (lf 96217938911367) (lf 96217938911367)) (node (lf 855780697969082534) (lf 118756785979406) (lf 855780697969082534) (lf 855780697969082534)) (lf 48934106488855) (lf 3178789)) (node (node (lf 47832447049751) (lf 8265042159511796252716) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418983) (lf 127554489745446) (lf 135801968418983) (lf 135801968418983)) (lf 15101304989) (lf 900803493190197272))) (node (node (node (lf 11074183301) (lf 6198817656675055681552) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 16509747227) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1107982276363206692) (lf 1646665) (lf 1646665)) (lf 7047028777)) (node (node (lf 1155085) (lf 7527091320773662916632) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034123400) (lf 1153030365385375752) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8707854109071898132620) (lf 8560262135479863541828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443539636)) (node (node (lf 114910844559503) (lf 7527055295275178770462) (lf 114910844559503) (lf 114910844559503)) (node (lf 92487031301390908245950482) (lf 12349243412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1108004270018969750) (lf 3293509)) (node (node (lf 118209782210711) (lf 7896125293534955274286) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 2097328) (lf 516147) (lf 516147)) (lf 1153045214430691536) (lf 1008892084880695324))) (node (node (node (lf 10134560903) (lf 774698306382430224) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 1044943975603830854) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 972867686848200740) (lf 57729259970569) (lf 57729259970569)) (lf 15906726093)) (node (node (lf 95117487743109) (lf 7526983236581629083676) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964941) (lf 107761535320076) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513262256791060552) (lf 9003056061838852423768) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 950380)) (node (node (lf 12013723795) (lf 7896125284738862252062) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 11812388886) (lf 134702322573477) (lf 134702322573477)) (lf 5973286937) (lf 3211625)) (node (node (lf 119307280507017) (lf 8265105214304626065460) (lf 119307280507017) (lf 119307280507017)) (node (lf 103915929829532) (lf 135253084520516) (lf 103915929829532) (lf 103915929829532)) (lf 1892547) (lf 810740302842593320)))) (node (node (node (node (lf 1138823) (lf 98961684193332) (lf 1138823) (lf 1138823)) (node (lf 50579481247756) (lf 882790748243132424) (lf 50579481247756) (lf 50579481247756)) (node (lf 1663171) (lf 15570157672) (lf 1663171) (lf 1663171)) (lf 16443580645)) (node (node (lf 92918464454791) (lf 7895909108658213191704) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241189) (lf 792723703497785352) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 135252279689334) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638077617)) (node (node (lf 9961448981879765196806) (lf 7527082315773431414812) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8707709974640019669132) (lf 7969876222341210996748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15101206673) (lf 3293449)) (node (node (lf 702645114753925252) (lf 783720898799976492) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 531458844581576726) (lf 118758262374436) (lf 531458844581576726) (lf 531458844581576726)) (lf 120960373571738) (lf 756694357259911184))) (node (node (node (lf 2483134469) (lf 123158389325908) (lf 2483134469) (lf 2483134469)) (node (lf 104464276209814) (lf 11141341222) (lf 104464276209814) (lf 104464276209814)) (node (lf 1630279) (lf 7305658340891777351716) (lf 1630279) (lf 1630279)) (lf 7449927719)) (node (node (lf 7379454313395251101828) (lf 6641602569237720039448) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 1044936277747367944) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886871749) (lf 134152767570030) (lf 130305886871749) (lf 130305886871749)) (lf 2007157)) (node (node (lf 6420178585566483398790) (lf 6346436652957855711262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855780147877691534) (lf 135249460641806) (lf 855780147877691534) (lf 855780147877691534)) (lf 119311441748167) (lf 3326245)) (node (node (lf 118207768879251) (lf 963864884029325356) (lf 118207768879251) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 135251071254566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510338079) (lf 107212584943640))) (node (node (node (lf 1105927) (lf 6715326490739862650896) (lf 1105927) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 882795697320525860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 1044936279626416164) (lf 40136939708425) (lf 40136939708425)) (lf 15638241481)) (node (node (lf 24740152582149) (lf 7896107267041817853976) (lf 24740152582149) (lf 24740152582149)) (node (lf 3154468875) (lf 1153035862943596552) (lf 3154468875) (lf 3154468875)) (node (lf 14027382927) (lf 1153055658179723332) (lf 14027382927) (lf 14027382927)) (lf 16577781975)) (node (node (lf 114910844559497) (lf 7379508364282998194206) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282388627) (lf 17181081620) (lf 12282388627) (lf 12282388627)) (lf 5973401685) (lf 3227975)) (node (node (lf 7896026202252887867526) (lf 8265105211006091182126) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 14497022040) (lf 1548467) (lf 1548467)) (lf 140752589619408) (lf 774708756708950046))) (node (node (node (lf 11208351879) (lf 8264925050528321617936) (lf 11208351879) (lf 11208351879)) (node (lf 30239724216359) (lf 828739306377019400) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745161) (lf 972874287676063782) (lf 57730333745161) (lf 57730333745161)) (lf 15906676909)) (node (node (lf 112711552868493) (lf 6641584557038233780252) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 127552744914956) (lf 97318390292645) (lf 97318390292645)) (lf 15101206733) (lf 2097398)) (node (node (lf 29139004497941) (lf 8265105202209998159902) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 118757322850326) (lf 101716973625493) (lf 101716973625493)) (lf 123709622395033) (lf 3178861)) (node (node (lf 119309428007061) (lf 7896125297933001785398) (lf 119309428007061) (lf 119309428007061)) (node (lf 516127) (lf 127556637229126) (lf 516127) (lf 516127)) (lf 1925283) (lf 92369916166184)))) (node (node (node (node (lf 1204363) (lf 109962102210632) (lf 1204363) (lf 1204363)) (node (lf 990878240020267148) (lf 698140415009931276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115943860034904130) (lf 15838593132) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15906676933)) (node (node (lf 84122371432581) (lf 6641539518842936737816) (lf 84122371432581) (lf 84122371432581)) (node (lf 57177356419080) (lf 1153011673687425032) (lf 57177356419080) (lf 57177356419080)) (node (lf 8560262142083443753096) (lf 972891880533196880) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 129757943038128)) (node (node (lf 87420906365063) (lf 7379517370382741323804) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 82472901722126) (lf 61026049777679) (lf 61026049777679)) (lf 1089988771729391762) (lf 3211535)) (node (node (lf 810733705035423876) (lf 7527082324569524437036) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101717107957911) (lf 134151425392676) (lf 101717107957911) (lf 101717107957911)) (lf 794717) (lf 89619862028304))) (node (node (node (lf 4630814725) (lf 6715299469142098378768) (lf 4630814725) (lf 4630814725)) (node (lf 352291) (lf 1507483) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 9076545771971115532324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577798375)) (node (node (lf 1138699) (lf 8264916047727113371672) (lf 1138699) (lf 1138699)) (node (lf 101716705222793) (lf 7969876220142187741192) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912724033677) (lf 7969885260326791331908) (lf 114912724033677) (lf 114912724033677)) (lf 958549)) (node (node (lf 44531361898505) (lf 8264898036627138740254) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879702697) (lf 7969732108252646506510) (lf 11879702697) (lf 11879702697)) (lf 135804250415255) (lf 3309863)) (node (node (lf 100615582834823) (lf 7896017207143898185774) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974313) (lf 13288996934) (lf 101717107974313) (lf 101717107974313)) (lf 436900847076180048) (lf 774708756574732316))) (node (node (node (lf 4764803079) (lf 6346436645261274316816) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 1044926383417786406) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745223) (lf 7305793448880598712356) (lf 57730333745223) (lf 57730333745223)) (lf 1925227)) (node (node (lf 42334217805837) (lf 963853888913047576) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234443) (lf 78074720927756) (lf 11611234443) (lf 11611234443)) (node (lf 13960298638) (lf 1153035867104346182) (lf 13960298638) (lf 13960298638)) (lf 7986913385)) (node (node (lf 936845489248256140) (lf 8264952079822667284510) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 29140480991253) (lf 8560027921910960783380) (lf 29140480991253) (lf 29140480991253)) (lf 5973401625) (lf 3178833)) (node (node (lf 13745439023113) (lf 900818887158333492) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 16376070260) (lf 1564843) (lf 1564843)) (lf 106994141370981130044981282) (lf 900806791724818462))) (node (node (node (lf 13356032135) (lf 8264961079325340647440) (lf 13356032135) (lf 13356032135)) (node (lf 100617059377319) (lf 91268592222216) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 1044936279760633894) (lf 110514274869385) (lf 110514274869385)) (lf 1648378493627318318)) (node (node (lf 112711552966797) (lf 7895963154052764991516) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125925) (lf 135249326424076) (lf 130303739125925) (lf 130303739125925)) (lf 1712329) (lf 2105569)) (node (node (lf 83417800140907063963435012) (lf 7527082322370501181480) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460757) (lf 6125057705276382412822) (lf 134702859460757) (lf 134702859460757)) (lf 1008925627905540248) (lf 3162479)) (node (node (lf 972878684850667668) (lf 918844280784126024) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292335) (lf 127557308317776) (lf 12819292335) (lf 12819292335)) (lf 1876069) (lf 918828892922937388))))))
set_option maxRecDepth 524288 in
private def p27622 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e2a704c6191c1110ce209804d086538b637f85d49c570fa41c54e29847a0e3c1d0827d06360d223a5c74b076517662ec843c88771c643a3875d081a10ea713c1f5008602d2702c06b1c0a382a712c2451a89388e0f380b89c0b38143a04e21882610ca3a5c1150e421d5a049c74b0f2201ac0494e1f807a148c0b3842303621d24394c78f0e5135766ae81369c2f104c0268e169c3b0c6c3404e1b8942137a1d3c6610cd90e861d083a7061138660b381b09bc7190420a84811bc50ab619582ac8e7f1cfc3ad4e17898a10c26bbc4150c7e12046bb43b38c6a10f21d7c3af07660f9a3b4c7910ed2177a70ac245051d384e320847d0c321972708c6610cf9024e3aa8da28123024400080929c1f0eac1474e0d881600cc2114d6b83d235aa704c41300a23822705c23d0c7a09ea595c6431655382624684329c0f1d6c39f82789c0b1d1c3ae8da29c0707e415f80ba9c03102411b430986120be41f34dff9a8e1d526fec00d00320dec0cd473f8ece1cfa381c7030e9137ee18584c5020914e629c85969bf336143b64df7861208646e44df58be61b1a6c7c41508fe363a6f9c6ab0c4617f26f8c523084537be2c084430af537b63118d909a1b104c68647178ece1c5a6f5c1ef00de02e26f4c64500e611326f3c041029236d2396c23d0e5937960eb81d50022049405a473b8e761c863c687209bc714f42264de1802200340e8472d8c62019c13d44958f0e1cb21c6c2c5092a02ea1c4c38d07ae0e226efc4430a91351603f8d449bbb140c2ea4ddb880e1bea6ecc0410166005c08241d9969e07945eb41d583b200640ea4dd795062f6414d8b8e9bab30b45d1836316ad374e121804b04d537462db85c09b9f128426e46cf97ae2d3c0f08b708d971b3c2f286ca9af3169c6bc4dcd89c2136c06581369b97189c1394dc9818a04026e3c6ab0d9137163558dc38c461b226e0c12b005136fe0e2816f07160f226dec3ff076d36ee0b581d29b73037449747758e8e1dd2654cca91955095611d803705e20952654cca90dca32b26dbc0c5026d36d606281049a53083469485969b670914148c647052136c62d685d09b5f163426d4dad8826188c21a4dab86220c6416f81028473101411c42238416088a6d4c0c50205325e64b8c8e9b4f091c16f80288c7318e402f843d1b2602426cac05f1b291d4e09081608e071c0c3a9843c9b4b006c2fe4da38c7a10f6206843c885b104c2164da1881a01ac21f4d9f86a20f9a6cec38b03ee065a43dc6c10d7e21ea6cdc2430bf91cc639887910e293666684876c8ecb1d9c3b24d979b0a1d7a6cac40d087a02346c9c7530f1e1c4a6c8c413091e363e02384329b1b17f435885969b171abc3634d8980161cbc3c787009a8708ec6a182588ddb16ac37644218816108221cc40d0871361e3978d858f1e1d4a422cb8d178a0a5c5d2483f8476095241dc845107e06bc41d471b88161814233842081c3038438d87329b0712842654d818d5a165a6bfc2dd019204da6bec16b032d042e20486fa820f041c007810a9a1f100468746f98db61be26bdc20907f606a41164d798cd61bca2dfc59f0b6a170a11bc20d046d15862cd85610b7d067e25386fb07be199a0ccc1990022067a05ec243008a18941bc82b904e102ee05e800d017535a603780ba8e0f0144217470580161c1c3824c97991a1b8c64b4d4d880e1bf25d4c61908592cae12283a905620a3a393c05b00ba017c02c80570e4e2cac5b98bbf17520cac1228bd305520ea41444b758c0e0952393c14100b601643938b7509ae2c7a393c14100ba015c6a68bc1175619243938bd49a9b050402e805f00b2015c6a68d690c921c9c26b8b288e4f09143934b3597660cac59a472785520ea4147470d8e1a1c9a6bbc53b08990ab61228643055a0a326bac3b50e6d35ce064832d026d35c632286ab075a1b726b7c351077135b6028819a9ad705ac0eb4d6989ae2c926b3c4130486014c0144d658c3e130421a47238f221c8a3bfc78f0efd358e313805308611d3e3b3874e9ac31e4439847378d561b72388c7110e6d033610880cc86530ca419283e69abf16b425084f70995357600f81da9ab70a4432386fc9ab3191c1474d57848a0a426aac16f03a1354e0b581d09aa30b7419c83329a9f0b741994d4d97822c9c26b8bbe8473083409a82389a97091432482908e371e3438d4d359a6a1dfa392c7870e491dee3c6877a9a931aac3634d478f221d2a6a2c649051d350e3a787670e6933f62d88cfc9a831d2c3c8876e9a7f0b741974d3d97b21b945eb4d3b81f6088a69cc24704920f9a69bc2dd062934d63c787489a671b8436f8c089a6307f41b582029a5f16ac696c6c10de134561f98d149a57096c1f4830e9a5305c411b4d27882e10642cb4d2586a2348e16e83e907cd348610385ab0429347e36086ee9a3b0fac68dc19104413466111821f07d6066a4e1c3f507e6270a68bc277174934561a683969a2716ac3784d118abe2f5a687c20d037608da686c6230865342e3978d098f1e1ce2683c16b0051341610682389a0709841664d0184120fdc1174cff87d20c4267ec20b01fe0fb41114cfb840e036410b4cf98be617ac1068237037a06ec36e42218416088267bc2070b42085267ac2090b6e0fdc11645c7816208122e2c5c70b061712679c66707ca165a678c4a709b5) (q (ReplayFast.packedGroup 6 0x2c340608113044e074c6dd816516be1c3e01a870e873f0e7c0eb4b218e3e12bc385c74d0e1613c238ec40b01821c7c01c871d0e9125860208e6c8e3b1c74380811302ca38d2396c1150e5a221624284e08e5b2e6473b8b3b022a39dc442872d18620454149896093e7123c62f496180c2113c4b0472d889e120c23f8c31188e0a4c37186e50c62310c6278c4d1cf6191439b876d071e1cb2442ce771676045473b82c9110a30c4227829300c625866228b751895221604e8293089e120c23f8961110a2c8459f86e30dca2d0c6b88b4092c32dfc61c86e30dca30fc6b88c3c910b311c31880630dc61b9444286050ca21dbc3b68d471a121d1413d8b591ad62e02442cb8318ce35c463248239bf210f23f1cd851b451f7e35886dc8f5f368c6c2876d1cf5045608a80711be2138238fc0391cc1183e3078422822b3a1c08a41a7834e25a40d489f2834f06b40d58960834706b421f4115964613847038e75110a2e540398e91017602e409c802b008e0104021823516da018408a81a312d21f8c0d387df01822b9a0d1c06117322e2c0d181ab15ce2e4411e8823018236fa08ac0610f5e2e2c5738b9d1d0a030418f871f02293a4e456898b035624e2748cb8f057e2e32747c3d507791c2638481149c0f39d42be8e069cdf18fc32e4e07972a381c0398de51cdd39d62708e751d1b07e45c74e8b86a605ca73ac0731bca37a473a4e898b62087a6dfcdbf1cc11f7e08987df0e131c843844dff807218bc7308dff087d1c0e01c8e610c5e1c0a743cdf709c13a16031823d16962b9c5b68167006a03043824e798c3e39426fbc0731bc937ce30c8e2098c712940664c5b895e10822ecc5d9084122166318df300de316c6f28e79008222145ca4df380de316c6f28e79008e00445ca8df703de37ca6dfc7010e91316e62d8c6380de39e40088df298b7316c5ca8e790022011c0208c63110b07bc04f8885110f2c8c09e8ae6910b22146df8887110615545cb4c5b9cf200440378df31c5e07b40f78c5a98c701bc6318df31d0707b40f78c549d03350473d4c6388e211946314e7f9cf6181401e876f1a8e108a6b5c38f1ad5235e2ad856d11ad39f625484de9cf718143284e799cf22e32279cd9709e539e60378e77017207b45c74e77857e2e3a73acb99172e1b8c5d04e6f973211c45cb4c5b98aa316c3718c568e7f1cfc7054e61895e1c6a70fc6b50bf913762c884dc9c0f2e5c22c8b9281c7038c014473b822a1cec13c4df79bee31a42288c609bef119422c8c5e8e4b1024682400b8e4a002a6f9c1d303ae10046824df18c9211326f2c641089936fe72d85d09ab7078470f4d3d82d636fa0b8cd2702e10a3e154828e8f23018c3c84d3b80ea379268cc20b1a312dd631a8e068f1f09146ad478d9a7a2f7a3c3c0411cdd1dae0368e608ecf052c6fb4763882637ca3adc23b16e90856103821484530824114422f841208ba3a3c5b11a75094e11d825284b308ec12c42518476094212bc23b04ad085e1038216883f102c20f442588161092116c209045908ae104822a84fb08f413e443f881a10fa13cc23d04f1110620684408e8b11ac6f842db8e8e0b6a387c7470e1d1c663a387188e871d9c3ad434f8f0e0d3a385c78d0ec51c063c787008bbf1dac2ef434f8e8a0d3a16dc74305b5002e385800a8e131c2400547018e02002a387c70f00150ece03283b29bfb07dc6fe4e738b5e17421c6c1f90719382e0358e0a9bd310546f44dcb8486372a12ac60d04a9368e0358da28e0f104c3834d65882635925d4c413175135ce03b8d7282e7083c0b942e9848e0ba2146c24505190a2e122828a843b082c10e421f8416087a112c20b044909ce121827284e3090c138426d848609b2137c24304dd0a261228288885f104c2174435882610d2226c4150899147e20c851e84d7090c1354235841a08d2119c20d046510c620984309ab301ec6ac4e2f8c8a38ba595c07b16550ab603b82ac8df3100c37c4d4b80fe352a6b1c4131ac535a6155814d1ad139c60d980289cdf0afc736c151016539ae08c80289cd307b415f8d688e730abc39c4e678a8e35c218cc071048a0aac195828c86270c4c1ec83189ccb163426f4e638c46363a730c2bf029a02ca72fc14d1c0537c601e8df09cbb120c20a853b1bd1396e2c684dc9c2f187c70b4d2587fe349272cc35d0335395e03882af1c1d1d063a387409cab0304089439d873a0f9a729c137069236dc064868f062d394625084ce9c9f36643284deb808e123c6f54d59848a0ed46ac4df99bf21942726c7050ea9392e12283ab0c8e0a2a147c245051e0a341ce83289c1f09147074df1881618146f84e4985521ce271dc40d1c7505c66c0859702e2147a6a2c16d0b2d0dd6122807f0c920aa46a2828d073a0ca41ba86ca8847102c211427b847a09ea723c2a907520f2a703c23d07660c7c7034e4582760232148c07b048a0ed41484e438c3a3522720c62f08791ce612287389c7f00bc0f2808e9c7b04b40144e3b8a5e10fa39cc3a91a891cb63c787390e59383e3238e0e8eeb1c643ba86509c7316b471b41b182ce07840d84e3183e638c26f1c07d1bc538be20a807d0a8e11323c8c23d0c6e0c7c3308e2f04f51de63c887789c6f12842cb4e35844e074a38ec78f0e391e0e3c687829c6707d4718c043017138be34087410e8e) (ReplayFast.packedGroup 6 0x152a79cc59f0de507362848429093d071e0e381cd00513cde1718332839f10040e782369e6b10040dd82329e6706f411b4f318b4233ea797c0fb04493cb62c8854c9e4f0cfc7934e1b89f2386a795ccc915a6115c66d4f29990e32342368aa89e4f09fc1984f258242112c2704f238bc217ac790c67b0d3d3c7e0c88388866b02ac1a3816286630cd41ef83309df70fac77d4f1d824e0d041994f1b80f2113278cc6ff1bb53bfe36d8efe9e2f100c36e4f158b5e3472789c0f5043d3c4619982a9066d3c3e37f8ddc9e1b191c1454f0b8b3e34b2784c51b02e53c1e27b85d09e0b162c2a64f0380ee0a22780ce2509c13bfe0e183ba9dfb062c0c98028819b12a40664efb8322087277cc62104dd3ac60ba8eb09def169c3794ef58ac62352779c3a900f6354a778c62104d93bbe13b83208a1b14342d68e2c9ddb0f641ea8eeb84fe0cba774ce2f09c13b9e25084c89dcb141c0b04ee38a0e049c26f4ee18aae1afc3744ecd89523b3276fc2851b793b7636a86d91db719dc33885fc9db3140c2eb4ebb84b60d4c1c14e9987da03cc10e8189031e3a642c68095015600a46d38ebb029a033276bc4030df53b562878db09d9f03bc7674ed385ba0cec0938ed1880e0cca767c0e500513b3608e80cc9d971b2c6574ec98c3e3882763c6ff1d590d9e1a683669d8b352c2704ec3880e0cbc03b83329d831da43aa4ebf8a06174263cc29518f13af62b189289d7703cc10e8315061e063c31082709d7306441c34eb784b60e1275ac50702c53ace22485fc9d631adc1c34eaf84ee0e52756c5050bad3aae28285d493bf1afc36089de9d53168c6964ea782ee0852752c38b1d470f8c1884ea18b463a7e35f86f09d3b1afc6894e9b835a0e5a74cc0f304453a5e2d782229d2b043c1174e9180ba118431e808f1b2610fa746c1e71b753a1e30d804504dd37de2428df69a0f01d4683472780621c543898d611a121d6c4f982d51d0d0246047872701213a1e318805d13e609ec1fc83228c1f149c3074e8582723652741c35d04ad3a0603e844303ad39de025826e8e631cc412b4685809e1a12572c61315c939d6313805316d939b60278625070209c2735c04d085d398631380530869396617483e69cab00cc0474e45805a01647224e4d856a0de41384e3b805a18b40a08e358eea0232714c62700a63882703c4b5097637f629b8596960f01345834df9863e27ca6ecc2fd07cd208e31688229b7f01446864d7588fa38825bfc2a716fd35c626c85968d0b0aec30d868386ee09c22eec6830bba1a126b5c6130841316e3098c5a9a8318d401681411b2931ae251866698cf1f8c3894c6580fe0a3a62fc6410902197262acc4f051e1784138826f06d20bdc19483e707460a22627c30306e209aa625c6490519311617b83e6988701641d98d93011530fe03880b8987710846a08650986f18941384c3587d234da5cdc61b090a190432e4b93836e05ca5c1c06f03da02e25c0c61b04dd1d4630c8d8e8e231d4438882568847148c2114b7f8c86186c5b6ce15051a09c4692826e96bf189c1384b5d87be0c525adc62704dd2d66023842e96870c141374b4180de07b40594b3f881a39343874b3b808a09aa590c071055602ca587cd6104ad2c360398485016d2c2e0238491016d2c260c883eb0b620882583c4bf085d2c0e01f86070ca21dbc6a38d61084220fc25582eb1bcd2b9601f8e5904ad27ce318829904f1221e38a87131ac2342412b883f04f209ec1af82d5110b0fe41e944d180ba0a6471f44cd899a163426847618c92049c14647578cf21a7a396c16b1cd636ea390c029038a04da38ece810e3d1c6e28e86b302e51c3e0348e3a8bb3191c6ba44f1807212bc27887610ebe351c6c285d88dc7191c146441b85ca17f208bc1730051044659d8110818f031c1744115836a00a2088c115022e04442708115090a2e62088c111171e1b8c72b8ba0844f156c4594111971a044459141138ab6158c4464111822a22143968b090222044c20d8b8b172e2e6408a848f089e2e546d187551a8e2e4438f822702a22b9a113c115089e2e546d187551a8e01943ae8741091e2e4438f863d081a2e3c3878043016637f451a8ae7173e1b7c1138ba08e1f2e546a38e85169600f438d84ab095a2b92381c4ad0e35106e7468b96822f045c5cb4113822a044c08bc4831725044e5848b9682232c243968115089e2e540378e8312c2221c38780650226044461d87031605044608a841b00ca2e54206806f12c2221c227823d0c7a368c3aa87570eba1c843a08b0d02221c7408b831f161d044e0898c39091e30d2089c065081a01bc4b0844f047a18f46d187550eae1d743908741161a044c2478b0702223952089c11318a91c3e3878c37090630e2387c9f31d0601bc11e80631616120c3878c6a9617018c11e8c6d0e3a2c2a4f9cb21090627ca590cc6908fe3182584c72d16122cfc5cc8b95022a154c20d849700e62584443844f16422b9a59fcb8b173218c45c781f316962e743a2831f0e921dfc3424b3b886e1382584cb91022a11fc2704ae597360c2c6ec42279c520f2a0b2c40307cd04466a38063047a089c0e981d51b7605941c7827d02221c145848b07007a2b92584c71f006a2d6a387c71d1611044e03781ed0f0e2c2c0608113044e074c6dd81650e1e2d72586c06f12c2))) (q (q (ReplayFast.packedGroup 6 0x3f463638c2c9f9f01c41444fcd81920ba27e5c3111f930da41f34fc788121bf27e2c369062d3f0e3bf85dc9f831b542fe4fbf89fe1a7a7dec27f01620b3a7cdc66b1f353eee0878fb09f730b846354fb7875a08da685c2571a1609ea7dac65b067e1a7a7d9cea113d93ec62dc822e9f5f13d47284fad821a34127d5c10f035208a25a1c04b16853ea60d785b904593e9e1f4825b06863dc41c54fa58b5633ea7d1cb5b04de011424f4fa1884e18a27cfc4e50d3d3e761f183168d771aec3b44f9b81ba0bd27cac3431f293e661f582209f2f13fc3514f958162096c1684f9387d20cf413382dd06213dbe27f869a9d2b0ff474a4e999f063a6271dc4751c7513c622884f098ab0a9462a4d3588b634d2307c6110c1d1cee031873a9dff18c47b74a5d806e2972632c64918c91d2e032874a9047116c411471d88ce1c726ffc45b1bfd39e62508e7885070cf41414da58c223692482c05f12093ae62018efe845716e41154eb787d63ae2048c02d012137e61f48eb689a311dc268476180fe1d8262dc05d1bf1108e01b8c5a873f00f4211416f82de0e7a6fdc04d1bf5235e2b588d6869f09041a742db847e0b6a7b1c5ad1ec535ae01f8d6a9e8318947a04ef383d23bca746c06f1d19176629f85d8989f0ad4627476780921d9a3a3c20b0e8d09ce31082729c9b188c7264b5b80a62d6a743c2bd1d0d37c603f8df09b97014c6e54f918a3217f27c7c5a91e7d3ac62d582151d62344a7c6c27f1b793e2e25084f709bd3d3e2d48f4e9f13101409a82329f0f136c2cb86450a82113273cce7909953e1614185fd06aa348a7c1c0f31df50a0e1418d3e9f03102409286fd1dd208d27bfc5b51efb16842e0403589be16342e7400b818200d40054f7b8b7206ac1164f79824a056a7bbc10d045d3dd60928d049ee706ec20083b69ee30f8c1eb825b06213a8e1f48ea307093db62d582169ed713940a24f63894213dc2674ebf8ae63afa7aec0771b653be677c84de9eb701447644f578b62088a7a9ce2909993d4627c8e509e9f036c10b4f439c36128477ccdb700f2136a734c071055602da727c045056e285a139c04b061a09ca260c4a10b2e12ec26f43cf896e13042cb439b854a383a1ccc39b079e0e62572cd6115c939360288434940b157c5024a2d841e08445164a31944204ec5184dcf809a04226d2c36304ad366630f8f529a6b01ac4114b75856a0e1a539ce4f04f1299e27a8dce94c31b4c2fe4a5f80ea076a52dc075026d1c460358b748c1f183c1b1871094b300fc309883e94ab01e47ad4a2f803a3692516c243009600a2515c61f009a131421a4a258c0a108250cc4791ea128560258a24942728545098a18942b285452f829514b1285614c829b14a9284e50a82971425289e30f842c944b1884186826e9447053451d4a1f829a137a50ec20f04223daa50dca37052e291a50bc3071df1283e3128e4c93e7188c7ae497987ca0f6c10582110206041c0258310920b115c21e48fb8b2a082c2c78211020e040402684c891170a54046485f8c6e119c14b871c90030ea4144473b863e18dc39d40d79476290c06b869514a5035e7b6832b06820cf418d810d0b2a163c6a084cf0d363d5c20a807913e6217c4458a47146e292410584b111f612c4107820b042218c414b88010f8a241401480d712f1200625880d901aa20044bcca1d142e19843818d350d0123ee4bc80d911f5222e5078a2d145e28945158a670cc218dc3008a230d020a5c3c587830e821dc413c865100ce113c7348a1e90bf16542c78d41099e217c5078a2d144a28ac5338a23052e21943cb8f631451217e105885f1116286c5308a7314ce0a5c52d488b841a12c442c83f7045e16dc37f888a93e735044f98141144d27ce5168a2f144a3d0c515863700ba27cc6cc8f6e944f289c6a0820b10be3dc42588f4e9ee3298414c8a729edb28ec7b68211041a3d5c03c813702720d140a68a431a8229247b884b114413dc66a08a11144e16542c784cf1e9f3d3c1078211144228dc5208f711ace28d27b8c2f1052a25e27b7c601053219427b6c59514de136a6a0ca3b0d1e294a625c5a11ba129c62d586f294df01fc6254a6d88ea181c14d8e3a94d711746a0400b80160612534c1e30a5e3a42532ca6514de11542358a6c94cb2994535845f14d129be5388a6e9ed7179c7b4c5e9005129c62298a709ecf105426d4a67808a299a7b2c4850cb93d8e10782110826011c014485f9096219406f885e9eb70f941f08211041a0cbc09b4a27841e08447ad8d67144d3d861e282c69ebf0f8437e4f5d890e10b2513c02d0066289a7adc031005a288a7a9c4871ea53d663b98e7a9eaf165426d443f80be10fa7aac50102c53d4630f8f509ea712f421648af915e02a44694f51897a10c26a1c5eb0cf5297652e825494af113c52b8d4308413d3e30584691e9b1c2c2104a5d8e6a1c5c0484a57841624140be89b0943b28740228a5c942f285c02980471425285e50b804514ad3d2e3a187889e9316dc1174e198a560e3c02d81df1c313d1e20a84e294cf083c1088a669e8b196c24d4a6784de090c2f380289003083c10887ff100200a2514ca29096212b45134a29945212cc5334f438d321a545148475145508ae0d5822a9ceb192403f8e749e830de41364f3f81be085a79ec66f0cea17f279dc419082a) (ReplayFast.packedGroup 6 0x410632d8f94a07f34fc6918647207b0d5436e4d118db63a846884f7b87ee3dea7dec65b067e3ef2688c57b11c23444506503b8cae1a7a81cc65706d540de1a88407067a28ec691503587ea0fdc4aa503382ea3484803429185221e3c818c0770469027612d82c905a202743c7502f8f1e01dc682502d88061bf2815c51f1c6d40a64cd8d7913a1409e4fc89d11322409613b8c72a0473a844ba5021848a17f280fc7e910723dec3dc43e587c60f641f2841aa03b238c0d788a6a0370f8c1ec8384825304a40145019831600a27a3c4171e8d405e11b8d2903ad405625283e307b23fa2806c8d113fa06ac4b24fff86aa1ad27f4c385070e013c1374fc18b4e16ac4974d51880e3f1c16e81351f1235446ac833696db129c333497985ba0fa469f8333186a0c4412280c500ee25e412d826516da348c2f78faf86a600a27a1c3e91a4634e41aa85fc8973169c2d18a0886db11f426642f586420e4411440d79f66035c1b682f51e861a443458349078a0afc802901104160fac2d882230972131424d849f1bfa15ea7a1c2f50cd213fc802866f0cea1bcc2cc85830b0a16ac2d1900714760fac5848faf1e86088a7d7c3eb08123f1c6938d390da2128c1b586d711c227ec50681ad0abe14d23afc5b10449128e1f585b11a72349c2fe83550d620f9c251859685eb1d7c7d7866905ea3f026bdc6f30b0616ac6bd89249f831bcc2d5900686d71b647e042f58cd228ec20385b107d60884111900106d6033c1f382d305e93ebe3478dda8ebf19a437985a30ebd0db67d980d709fe0db480284a111f6136c7f48349077e3ebc2d890109f5f128426d844508863ebc2cb8ef908121f7c37e4fe98d3e11f426684c9019e16c48064b358b22136a3afca091af226e21b6c4ff1ece113c18d84071bb635347da90050956386c25088fb021a3ffc26d84451fd21a541938c6b06da0dc41f58ff1201213bc3af877f0bba305c59a829717393fa627f8fe90d3d12961978ffd0665128e25184a505d10db669c836d07cd404e32286dca02340047d29006a01f35342cb86450d62150436e500d9eda401a47dc58f0b2a23ec267500b880e1b6436a841aa0132ffc5ca829717552cc65928b23052e2cc27fdc2211ff6088a803cea11265106e69c841b07cd35ee44c8d7b11e93e861fb83f312c90db61b6836906aa3e842fe4fbb87ea3eea802d0011af2400e7508a08a0033a844dc4fff80ee383a7fec0771c293fee02481049fef088c11080491b693fc64bd8fa512013fb64bd8d791321387e2018edd0df9035e1f480d70cd219dc33c8e1f060e1a44347868b0686042c37b86fb07ba0fc42018fed09c2110c222873707160f2c0fb8ff09fdb04341e58fd71fe23fb41c54ff183e6064c21a849e9c3f19e433b86710cd213fc7b38e1f09be13842c884451fe22f3c1ee86f50dde1bcc35b85a70d6a20bc2fe4ff194760fa469c8edb06aa0f9c1808fe195d62f0409e8b269c3f387c5e7810d0cf219dc33886690d0e3fc41f88fe10de53fc627f8f6714760fa437e8d391fe2096c7c28ff7013a3fe603b82ca9fef35fc6db8d2a9fe304347f886f30b06169c4e8897107ea08ba7f8cd3f0266383a70fc4ff1ece102408586fd0d0e34141f48669147634e40958131026a0fa411b83ad0522387c1e2825b059602a40148d3d1fdb1adc3774fbb87e6271270fc3cb178207c40d981ed00522a0424f804d02822baa6a7c4071a9d06161aa83e681af06141a18fed01ae1a5437d840307961a541cd83430dee392c27f83e9089e387c70d84df0b1a346c7f84e1f8df60f7c1f48e1f062e3be40628db70b1a12840068d1b0205387e1828bb91846301c6148b010c6e12c4330867d09de1d943c44d5d8b4e20ba06bc4ff0d363fb47b3834307360fa406b83dd07be0fc437a84030796357426f84e10b2216342538443088a387c18b80cf1eda346c49a88f51f76244a70fc24306f2099c70f4d5d87960fa40868fd71aba394c0368447093935761bb83051df635727ebc5751d4225d44fd8a0d035e08a26aecd5d0136373423f84cd1fe135760fe849d00ea110c6ae40d789fe1a6c7f6839b01ae386c26f858d0b2a3f5c7f8cea112663d3c50440d78dfa13fc1a183e901ae394c006806d088e136c24d849d09423fc42ba83c1086a3fd62f28ff38bc21b727f8c3cb0db615ea06bc343060a035c6224fed89fe3d9c1a183e9041a10240858d39188a1bf434a8fec9fdf1bc42cc82249fdb0fa411b8d05075a01d409583cb03d207c40d981ed093e12740148e67009a3fae7ce838a9fc3160c2d3822f12e13efe3bd8732830b0e6c1f48fe11f7e192c32b865b0ca61a4c7b381851fd60f741ef86f506220c5412183791df216442538e1e9fd71bf47258fe9889e2f245e08bc7174a198431b867d0f121d0c3b28da309de2efc256847d1779061620481850df93d9e20b8f66830b392c3688bc9046e2f1c5d28661075a08f431b83cb0cfa07740f481ed1d421b9c3c08b4d15021af435c87230ed200bc00481849f970fa47e54fe780f61e3a7f2c9911e9e24027f1c26706253f8627f86a09acf09946b380b309350e6e1f48407067a0b7469f8ec306220e6c37e4fdf8efe19f27eec97d116a261449f8fdb87ea3eaa622c3e906d231127ecc04d08693f5e1f4822304420dac1844fd5803e075a7e9c06d0469)) (q (ReplayFast.packedGroup 6 0xe0c31284030dfa266e36a86c68efb2744495439181a20d4475c83e90722414c3be899b1d62244a4cdc10f1d6223d23bed03506a21df44aa8fb113ad1df61f48eb10d790e461f4840306a208347e381bb1a721b6436a82350f9e096c6fc83830316064c18e85e70d8d034609c835d05f603443be8391021a386c814810f129a35e44b84743821e266a1c8c13906ba0bec068874307211fee02581048e8706441f5877d0272417c11280cf028a13943a1439181a21fec09c835d05f603443be83910dfa0f741ea905487230e4449549d193361af43e98fa513750e467dd899b041208a43688b2917ba3d747eb8ba707220f4a4cdc94d1f4a23d23bec4091f5a1df2495c99b1f4a244a3fdd06f13551df62048fc720220fac16c431d8262370216bcc8b0d260b3a148c92b1f4a26ba068c29102720d7417d80d107d20c7408686fd1c360f7475882d71d6e1adc37885a713a2043c4b8431da0c604e41ae82fb01a20a441f48fbb063a064433186f10d6e1df218ecfbb072e0c7437986f10686096c33486b71d451df675b83dd0df90c767dd839917ba0c748184701927e1f4c4ca46bd91ea1f4c49a42d7a04e043c47a429182720d7417d80d120c60a44087902285233eec36883e90522064433186f30de219a435b8f1f1f4e092c16b898513ea022432782a08cc716642c185a7044a08bc07f897085af3adc1a58eaf20d10a467dd86d105220b5c1cbc5830b5608bc47a42919eba191c5938343051503462048fc705220fa47dd8d05021a0b64331839701a21bca331cfbb0da20fa416c839705af1bcc16b83d19d4227ea1cbc20d0b323f0427c83959c3612840988f8685b308dc77d8d1b1c5e033c7b58dae85af40c41e880d520ce0d0c53140d585ae0b641e8823f0cd20bac2d58d13042a3db47a786b70c1205d406a8fa70cda1ddc1cb8eaf072a019c0b387fb0e0103461f482eb1226344c7b68f4f1fde1af406882db8cc60b6c3be866ca0630fa48038fef840e3ac41a583d29faf0f4418e83949c7b04cc71e4f2f841e0d4c691412f8aea080a094c12f0251344613281930711325e35f85690dd11c6e1f58353031a0e1c38d86c6991306547974b45968a3c0c63947d3821e0ff47d847cf9ee606ec818828c8ecb3c0c762439996523c0c5d342fb81ae3ecc8228d11013a0e6427f82fb0ec91e2608789648ecb40441f5819120be08943a1cef90942401217dd0451f66035c04e8d1117c64104175839909fe113c3bc82fb0d0e1a543298c911926322c145866118e618dc33e87890e861d946d184ef191212b423e8c8685f7064482083e909fe41443e7810d09be13842c682fb044a1bf41ee8383060a285434f47cf83223eec1f484ff20a23f5c3e782fb0dfa325c1ee838707061adc1828fee85f7110c37a8645207a0bea3e7cdcd013612723bccbbb17ba1a3c34a8bdb17b21804330862d0cfa1e043bc866d0b4e3d3c37887cf0fa61ae43b44399a0da10247e382910da208347dd83991df62eec51e834b06110e667dd904107d23f1c36890711fca409c83082771d5e0e641e881a10642043411a50719f761b4427f84a11c36418c26d810d0c8a110c83386dd06aa3ac2837cfa5124941b6808906ba0be3472834cea11325419e492890120cb09dc75783d10641418e75089d4a0c324947a789f8a04f244c7a789d0813b41147d980d71a22113c04e84ff17aa2f745f18bbb0d1e1a545ed8bd90cc21804316867d0f021e0c3bc8771204e19441498348a04f2f643008bbb05d60d0c7ee866d0b4e12c425686f115da2f4435b83050f1a123c6eb49c59b6e00346da409da08a3ecc06b8d111f7610247e386d10522027451e8ba706964044251c3e91d622494489827712020d0c5dd409d9f8e13fc204820d07d602744e283e71d36191422184a30db93a6e67884e102560ba24e2c4091f763f1c14886d1069628f204ec3eb08123f1c14884ff041a27141f382fb0bda1784329844509b6128404e82f720b9027634f809d204e19a477b42fb87d60f9c1708d3909fe2eec18482f705f60e1435b87630de2133425c4d679db640ec2fe49c5881208341f58d3902163f1c27f8f6707c60d4c4e283430d1e1a5474d844509c204c409580291ace03e418b4e9b86a60d541f184ff1ece1b742218cf109c217f4098812b20ae03e401449c5869610241068d391f8e0a443688fbb1d361b5c53189c49d370d541f184ff1ece1b7476d8443062233c413385fc894717942f984a32009271646289d71d362712531cc9314c631cc18e83d2a0bf16c4802505d8d8e0e1282dc25b0bfa28bc01184151acd416618b868f061d28f611b8bdd147a2e9c0d083d3072e0c744e2505787d219dc13383169a23344468784ff20a2415c80884031ece1bf41a883eb03223adc69c83830d6e1894378836b0b32129c77c8224a0af0d441f4905320ab3ac4803505387d2100c1a881911d6e0e0c12d82670d8e17b436a83b9077601ec1464d118806344437e50518422165426d84df088e04da827c657093d41363638386a09706340ca8028a08b035c7d984072089412610584a10b62411e80784daa08b13fc18d844f17ba2f542ee87890eca13bc25585a70de619a48028979867a3e4c4bc50438d8e0e227f9c20d07d62c240c88efb1a0a3ccc8218db500960e0c1c483551fe6362a821c33d207d) (ReplayFast.packedGroup 6 0x65407c821c9bb3376410e4e67974a2c9c18f8bc884670c741194b6187d22d82725c27d00de074270ac63f0df935ee6bf8db70629345e22184da9927043c5944c6b808202d2553c6c70715164e2c98aa696c3099c30b8384963f01b40598add801e04da54fc31d06a60f9a4bec23712fa3412526c07700f62c7a50dc0751afd12e600881d6853b01c470a41698cee3e4a07fc29d067a12e40b482dd04b60fa407f44b9853a05a410580c3143503fe187831101fe19a425c86f294370cf469288c587962eea3c2c77f0eed0a7609c80c306ba0274061829d0ef20d0c2c087850ade2f0a14ec0c302720d7404e80bb20d20a743bc80850f0a2314468c4030d7923162bf864f0ade2b6456d869515591e167508a028ef33a84470473d8b4e12c437947338b62394226ec4dd0a950e6e7868d4b051201ec2a7429d81860f2c061813906ba027405d8a83053a0e6c04290688d530214043898c8b272a7c14b8adc873704e405d88c511a222d446c827705420224551434f87962f8a14ec13901763f745418187810a022446c416982d20a7409c833d14760cf416e84070736061c1418f110cf219dc3388d2b1e8600546d4429d82d20cf45dd427d86a605ac1c1425387c60e2a0b4c0c307d205a412d834304fa2eec1df825307be0a741884253877e0d0c5e48a3b04b62e3414982eb06ba04e414e8fcb178e0b7c330834f0c1a1adc12987330ef619b41c9c5a70de10d3e5008343178e096c5c6829305d60d745e5861104a61ccc3bd8fa7009219b42558102853b19a46bd427d8686096c5c6829307d20bac1ae8409046e341403a8bbb077e40bc5d28fc7179218dc13e8e6706f62efc5a6806b007609443978d850fc61104227852b1a761cdc32a82ca84fb2e345e58d3d0c22075c129852b0e5e36142a38bbf00d611020b4c0c302720fa4175835d053a40d43bc83cb071e0d442018393147628e469c83e717921bf416982df0db6392c1d68593174a2dbc31b806707a605a4354834f0e7a1e1413e867d063e19845938bc7026e007476e439381860f2c1c986b70b261af636d86fc8b27344c35e43938df6030c1e58351206a0fa434786990d2a0e4c622838b02ea1bf436d8d210d790e4e09c85930b1e083c2ca8a4d148e33cc37e86db0daa392c36c8393203e1b9450d8a45146a15fc133905a8ef31de45f1429d81860a741e58a3d8802128e11b83ad0df90a7610683e905d60d7451e8bbb17c6128c347840107ce0c2417b8be3171e2f6c57686950c1a00dc5ec8bdd04b218b4330829c89470a842518ba6947b0d2c1ee83511f760a847e386d114792cd63378c6a964b0fa47ce83829403096c1a1831292fb06cc18e496b8cf20c4a4aac2e516d91e262c8854a8e032cd42a543f38da21bf21e8c10f05e90e5e2dc8d0087271c044be439184c20e0a16cc26107110a86204902e853b3f7c39742918da21bda125ce13099903560c98382818704e41ae82fb018603548358191078204e412582391f42101c1f9424b878a0fac1e0813904960a4477d8d1b019e16340a284e51df10a467508291053a0224327829f13aa09dc3c4429d9396043c4b5429192fa043c49f424b87d610247e38d05021a0b6206ad01101860f1406a818785ba0cf476184070522353206ac13906ba0bec06183c1078a40cc1f482a107220f7406a8e1b1f82409c8308fe50de209dc35b838b04960a740878b39164e2c9434c8ec481ab0e441ee83e905420f047dd83c5206604e40868f03072e1bc435b838b0496099414e8229034225542a981f901aa1b4437b818707260f420c3cba514fe1a641828bab02822ba206ac0d5030d25564cd80b703f90a764aa896512d624fc13b864f05390e4615083c11f760f1437e86fb0da2392c5008e1b204e41847f28d1704ee419434c8bab072204f47b64a0187823eec1e29033027204341cb81870de619a406a8553133604dc1088a0081ab03545b0898481ab03545b0c64f0dd503567dd83970de625f4480893f01aa0bd2500c3e91b6e35fc7e283e6933701b403a81fc85430f041e284091a0a3eec08682a107a125e60f8823685433f1c368906920ca418a148ce0f1a7d061e7dd89f5139641944c64183821a034622184e081870a440c883eb01a2030c1a88eb7070618944cd8d4c81870344061829102720d7417d819104260c6c0ee835d05420cfc7508c9316c217743c087230007061c00181828543353436889791af23dac7f682a114013dae27c904892f325ec4d782a18112193c15086e704961adc78f429181a20a4440ec33f17750a4609c835d05f6030c06882911bb62eec34a8bd90c9e3fc2331c2491f5d0fce1f4875f067a0b741998979021a19a433140c381a2030c1f481910ebe04e4203903712f219a440e8fa107e520762038ff31f8d0fce19e8d4f021a06441f483f30cc7198c37943f3867a101c1068fc71e6640fa061c0d1067a101c69f82451e5e0b746a783e90636030c1fb83f31ed6259440e820d1f8e04a4691864704ca0d5476d83109ed728ec69240c38186401a758c2e107cd0bd610482f507a53abe2d890029ce306e473842db8d6e0e22061c5ab07d20bac7f78f6d1e9e344c37980c30c120b6a6e0c06d016d1df618e8d048d7b1af4489475f81fe1d7a1c8c8f5021e244a068c0d107220d4475c8d0f0efa0d4475b819107d6)))) (q (q (q (ReplayFast.packedGroup 6 0x422422184ff1e8942260a284ed09d627fc64b88d2a10f06540088131025610248178fc720f20fac7fd821d1bce013402590870796075c2a38daf0d321a4c1655087881240bc7e3907907d6082c7998cf9078a07c47e68349030a1b7470a8087108a2f0c4c5c55b0ad6262a842c235038a12a427184df09fe38ba841c3eb032a41367ee904ca087065402290429fab005c7ea41d983b22a0a840cea1108541fe0de897d20fb17e42f786dca0f710047ba5079824a1c9282fcdd3099940467b68a71019e417a806d0112019416e3658c2d203b1b0482d4a2fa0ce28bc2fe4add80da2b7405a4a5f9692297a0e8cb4903a14046808901c831f03e40c7821ca0ef0eb41e45075952e0c3c0208da8a0e707b411b4d8d808a02ca5a4c01f003204da59ecd271b19163e25084f5099213342c78308945f28bc011813694f72cf45a4829b14f53eb65948fad150541c61e28261014a0b1a837c5b1031e41ba813c1b5204d40f60bb903ca0df03ec10f506d8c8a3632835c6c10d9630b23bec5a71a590f462f0862107a11d1e1058d390b621d1c2508d290ef941a612f82c8a0cf008400d8136a0c73ee41b550618d962f2a82fc6690625416e35f89eca0ab0dac37e50538a3a1ad2530c243145a00a41f3835b14c1411677c8f50a07f110c24e4365869a0d9281ec17b126540de12e80a505a140ce1218245059140c60208102a0531b6c6a642ef85de0f4a813c3571f1936e618786211b7139a6188804b1bc3186c1384db9808a09c2628c5a502fa085261bc2dd186d0fee1fd8fa8986f3e1c69f4c0180a62d7a5bac011003202ca5a3c3150622012c61b4b138042004c0814a0598a22f6246cc04b00920e0a40ec13f15011af65898ab502762d1a354cb75071512e617284b902090bee02182c685cb005c006810481ab098406a4187808239a2043c4ff0ca6111424d4027810e08e401340d787d63782061cc01008a0e0a013c087103a0ffc1ae8139004e0f041df80d70d5202ec5408a950d321a5435e8a89151a15fc5458471140a2362013c087103a0ffc1a8835d0272030c17d818704fe3e3419f83b9065e3b7c6dc86db07b20b940e98dbb004e3f741b54de1832239dc77d481d903a021c1ae813901860f2c19f80d70b022f0c2b7cde10ade15a45014de191c2159c46c4c639bc202d240ec0c3010e0d7409c82fb103a061e09c80bb030e2a0a2c2c073016d14d62c2853481d70b8c0758c628ddf0bb437750238c36185c1c444dd8886137280fc18d1e1140460d681a912ed3c067808330a00f17cc2f586dca003191c36e4fef85c6033276fc247048a0cba6dcc2851dbe01d4198492b9c7a24aa600c3831fba09ba530c9550bf9072e45a8dc8838b072c0e2802892570cc479b8285005122d6024804b07111d0e36f8bc481ff16045e14087810e03fc1f588b520be088a043c8b5200e1d0c2048237027203fc1a48293010e0ad415f82c105520d7408586990d1e3fc46dc80d718f11d0e043813901fe401c1a48293056a0afc16082a912561d0c06188b506ba404453086990d1e3fc46dc80d70942133426d80790b0204dc0078e210c463fbc0a08b9518020bc48004fef951a2a2c3728a9094c3021c09c80ff200e0d2416088b50df60f7c37b80ff12561d0c808808706ba04e406b8fef09f2128459a8f670d36136c33a80790c8a04dc226802114c1404656f8e1b1b71401e07f892b0e86030c45a808706ba04e45758b271b72035c7e9813909f2128426d8bc100f2050409b8a81001e02d253fca8d14fe0a5c53e500595d22bdc53a82991fe1400e4978ef91fe716342548ffa916b03fc04388b5081208dc07f835d0272035c63c9004916b04e449790048d5304e406b8187830e1aa445a4ff195d22bdc53a8ae715e62be4018860704ae11d46b0876f1dfd3fbe5808db99b72242c06d89b49fdb15a45064db981b236e2740c23509c234f47404ec59d8a02d2644c5b107d632221cac3951f8d3abe32d8f9693a3146c2cb439187d606541c8477d9a4e1df2043c35d02720bec7f68d79010e102411b8c792005021e0438fed1af20fac09c90031d5e27427f6c0ff20013ace26f84e1094e3aca73bcfdd1cee0e0a7f2c00f1d913f761c18625070d2746111892f894213e477c492589fe1602489c3eb032a0e24025821c91eb0e143108fe887a30b2416880711aad021e09c808701fe242c1ae82fb07a2102411b8d7918f224ba1e8c91311ea0f4446889d087a30fd448582d507a2249216cc19305b1021e2d58cfb0186021a495c0ff1255074603a81d085e70b541794fd7846e04ac0e3409d9b6e00346e4408781fe0d7409c809d1eda036c4da80871fa7102472cc23718f3128427c8fc71c5e136a043c8bf135e021c09c84a109f2386c26d8079026e003c05a8a828e8704343928742989312b46b54b4584ee2d12065c0cb094e39621cccbd907320a645414c31828229ea19cc2dd06720c42557cdb7001a36a254bca97189231e45574a97952e0a6414d8c309f97110c2a54fc59a6a2f4a63ec5a502f20852628c297174d2ace0df8ede86df0f8c1b7831095432acc63e829518a12a5e54b829715413eee21a8e61009a0c3a7d6c13b15d93e9e22284e09f3b3b6c5b685fc9f270ddc10e4f879a9a191c2524f4388aa2b1a788c351076d3b76355838a9d8b01bc7e94eb787d2) (ReplayFast.packedGroup 6 0xdec5b0869f09fe21d21bdce1b11a20dec3af84ff0d261c1c314475f8b7615ec270844710e91c6e10d83a106460fac10584031a723d1c196818d00521bf446885bb0bea15ec1a883e7071e129c33284e309be01fc223807d0d260edc1bb871a865b0e847a388d10b76100c37e85f50af61b6436a83eb041634e41a883e7071e0b4c1df83ab06620cb47588edb06d6099c1c586170d3e13fc38dc84511ae2cbc6068bad0f22302a1d0c01709521c6a10dc4030dfa17d419186d507d6082c69c835107ce032410d8699064e3d9c3af818d005201d403c807719e2136c1db8fcd0b1a0e8468c475f86a20fac10582d3077e0cb41d0821c865b0ba42f18b108437082c1f5840306a20f9c06486fd0bea0c8c36c86d51a7223440b7875f031a147c3d4832d1a4a3ac46798a2f04ce086a679c50701e6058a10dc5bb0af6082c51786770626086c2cb84d50d3e195c43ac8d717851ea603680291ece141c27f80b48ebf082c1f5840306a20f9c06488d10b761bf42fa857b0db21b5469c82d31a7a0eb41df83ab1a4a3ac43af87a91afe28bc10e8f9900f2099c2c6838b1df236b430b84ff1bb11ea628380f302423d9c11280290b1605ca2fac35107d606441e082d2865b0c8c20186fd0daa0fac1058d3906a20f9c468816f0b7615ec69e818d0bea24ac099832d082610547b381d309fe1a4c6de83bf06ee211443a856d0f5117d620186fd0daa23442dd816f04160fac1a883e71a720c8c69e818d0a3e15ec06482e9019617d42f1866519e600a42d8807500f201dc21a83b719e20efc1bb84ff0d26376646b88749a7b0d441f582d3075a0efc58885e70bc63f3449581730b163e62588c26f154d0c8e006819506461c6c51ec58d1f311c6e20186fd0db2234427184df09fe1132191c195002a100c37e86d90daa0fac1058d3906a20f9c0b7871b06463b6c13280f906250c8e1f5816f0416100c1a883e7032a1c6c64483231bce087238dc00d001e0c9c09b80ed04390c8e46885bb07d6100c37e8351032a0b4c1e0857b002a1b6436a820b02de1c6c46b84ff0646106c215904e864700340078323026d22f62ad88bc8e3723442dd83eb08061bf41a8819505a60f042bd83ab077e0eb436a80150db2082c0b7871b083609a410e838b009a390c30b869f09fe135c43acb7717d230244228bf508aa3a4a38dc00d001e04dc283832381da058a16bc5b71a0105be0b7872485a70e1c355904c82df05bc43a832305a610247e383eb041634e416b85bb02621c6c51e831d03ae17e42f38f670a7e2c4251ec3eb04160d4c0c68dd904f91c6e38d8f45124b3d9c4928f3a8e373fd438d907d06390b4e2048fc707d6082c69c82d7081235448178fc720f20fac1e5825b06860b4c11a8a3d05963b1427f8e811c861a7a51ec6930cb63ba2169c34304b60fac10584091a723f1c16982cb0d2638543438e9b1ece3dc4358831d031a1aac69e817285a70fac10584091a723f1c83c8ec5058a13fc7b3869f063a390c1a982d2864721d40b783eb0416102469c8fc70b7623441a88d0f0daa0c8c1f381310af628f4826818d1b4e179c7b38b118d8e1a4c3c642338466167427585c50b8616d4531c56311bd21d675b816e864313ac0a3423391ba3b8446d416f84720fac10584091a723f1c0b7835107ce08cc1918fb706410c8e7e38f4721090c860958fcd0bea178c18e81c50e350b4e0c6838a8467082c1f5840906a20f9c1698fc70daa343c46886d120f2003c0ca8c8921060ba41df83ad0cbe178c3328349046a04341198f290b7615ec363887507160fd45ad804b06460c8431b867d0f02351c2b68a6319362c4438f85c49e53423c27f869f0c96298e2b686ea869716d42e04233991222ba0b7cfc70812082c0b78c89094216c427c8e1b0466345c1ca42d7a0fe08da0b7c4091a0a10248178fc707d6082c69c90790b7604ac1a58db51df605bc457823314c63b14217858105ae3ca480f812b07d6082c2048d391f8e0b1c16782630d263d9c7c94f2986923234794856511050b5e83c8db51df6298c76283eb025604347e386d10416102469c908721120b5c80fc6950d320b347b382631f27071c38d831c85af2aa40a082d684670fac1058d39200e3f340c283e70dba0d4c2f7831c82df3bec1f5812b081240bc1058d391f8e41e41e5816f0dae1b4c1198a631d8a3a6c16586991ece071c7a2c31d06a6407a74dc3eb0416102469c86931ece0c740c6866694c70fac10584091a72110c27f8e9b1ece2a7a46cc353063922be2cf908c84670fac7c9416f82620fac1058d39200e3f340c283e70dba0d4c0b785ef04650d2e204902f1f8e1b4483c81951e8a236482186d321060d2c457908110ea298c13083890d6e15b43744a6387ea0d245314875992e21d2457c4091e8a3f1c83c902f11b2410c0869087032a3f1c36883eb04c222ba843c3491775410e1f5820b1fea401c33d8fcd030a1b748218e151a060d2434f84ff0b7615fc3638c95191a1b9464748d987d63ccc77d89131fea362c46c4f458812421c11b46678cb21a1c2fe86c7094e094c33348af915e3d14054908e9e8b22bc7a2822500aa163484582cb0d32345c847c56d0b8a13b42758c9713fd22be149908f0102051c27684eb115d423e7a282250b32423675086f3117619ac46d508b8cb62ea27a2c0cf009a)) (q (ReplayFast.packedGroup 6 0x3d1c10d8d1d147939de37e8185202534ae2e085b70b6a271a51ec4a90b1a0fac2dd8def07963e646db816fa0963c0c5eb40ff80063d1c07f850709c2137c2c684a904363cbc0b783eb01e6089469582471ced05be10d800301fe141c79785bb09c2137c2c68d1d1bde12a42538f471c3605bc1f5820b147a39dc00d85e91a72354c33d86f50d3e3cb432d8de4947b000c07f8507147a137a7fdc3eb04163ebe69c8f599f5e0f9a797c4df0b1a34741e584df095216342708f4707d636dc73b822501e6346a73bd04b00e6058268dc3eb044a39dc07683dd06a60d5437e80290c8a3c9436e40ff8006386c2cf821b02de0fac07f81911a36163427184df09ca13fc4cd8d4b1e5e3adc2178f590b893fe610281fb0a7a15e27acc5c30b6e399c5a68bbd0a462542797c3eb000603fc68d858d09be13fc2728e1b0b3e05bc797875f1e8b16dc2e1499b8662266c1e28e249e5f0fac68d858d109e137a4cdc4071a9a3d6419942838226110c0c6c5630ad6220a07fc0030b3e05bc07f8d230b6e266c141818c9e5317b42f086c6831b3adc7a383eb09be13842c684a91f320634781904b1b4e090c1888f1f8cd23ce2781c4470896235a6dbc24304923ca24cdcd230b6e386c2cf83eb1fe6137c141c4e50b8503fe2dd8003050613fc07f42838b763d142704003800633f4001821b02de0a0c34a8699068a0cf41a1899b124b04346aa892493370fac77d8d1b0b1a3be2492c10d05ae0f2c78185bb0b8a25145eb8ba717b237bc14c8dcd00da2a0a1d0c4431b5d0a0e00183a1043605bc10582830aa63c7c0c88efb133624946db4f1f850604340b78d5585ae348e2b6856311450a0e00183a1021a0b5c14143a19d6e0fac28380f3024204747b3821d031a412c6d38243061d0a0e001821b02de0fac10582831df6346c2c683a1124b101c61b8d2302d2096c78f43a1909e3be2141c0031d6e086c0b783eb041616ec1d084071a9a30dc6918f2f05ba3b7c09982831c7a06146aa89250db90e86001821b02de0e84427c4e50b890e8608685bb1ff20f2c1d08bc109d6213a7fcc25b178637bc2c08dcd0cb601b47fc4f938d6e1bc278fcd8b078a3c7a7b0c25b140234ac34383df0f1e0b2a7acc3e305a5214e12d8f60909f214c42b8b45109d271627585c48743253c4b18b451275000e10d816f07d60e841ee83f1080e1bd44e28507024204747b38f5900063e1e07a8f569eb30fac0a583471df608741e5904b04863ca62fd85e920b918ce12185fb0bd22a9a001c5071ece04740908139021a0fac109835d1e5207740c88efb1a36379c076858b0b1a136c6a5863317822d345d28a81005e11cc02e808b0e2a1c8c2b180028c6716ec7a486329bc70f1410282cf1bc607ea319cbc1179a2f245a68ba517862a04319802f1e7610bc2bc8bbd0a7a11a40b987e100513cee02e844f090211ec0458bc5177a1c5c14c8f589e53141c7b3811d024204347c38f2920963d2479d4f299e523e627c3cf670b763d2479d904b1f32163426d8f459bde2f0a79dc7e50fae32263358f38938b0e84203816f169227145848c890b6224bc68c49c587421bd420383f1021a086c0b783eb0b76167c7f989c51df6088c0e8858b1d36136c6f7854d1a4a30445e186951a661bc2794c58d0b16154c6928d170a9a1d7c0d082289dd3196c1658e61093d3b1642884eb128d3a6e27284ff16c2171269ec2290ebd34967a48add8ab6271a1d0c21b02de0fac1058d390dfa34f41d0868f0d2a1a6474d8add030a0c9c6924e9b89423dac2d8904495bb0fac7f9866709b6191403c8e2f089a14ec74d8ff309b601e4322844d0a7638bc0868b61181630245bb860115b93a6e0c88efb1bce07f256ecadd067e3a061e58bd695bb30345fe83491eba400c56e8293175a2bd454580671c7534f61f58507024e048408e8f671a4a412c7cc821d0b161634076866709b600a47178e8a87430e8437e83eb041634e4086821b02de35cc69e85ed030a1b4c69280c91ed604cc7f98e81089a136a6b9c4f909fe2d8269ec21b02de0fac69e8f6b0b62400c1114d3d87d63fcc10d86fd0cce0e84086816f16c11fee2b1885a87431bf41f5820b1a72086c69e8f6b026604b41d085f90ff50e8610d83eb041634e437e8d3d1ed604cc0968e81021a05bc2dd8e9b0d262f0c2c0857903223bec29f8105008207ec02583a1078a35cc758c84505ae25a264ecca1155a118c64e4e9b87d63fec2c684db0c8a1b74749c53b17853a061f58ffb0b1a13fc3338f670ff70d54355904b07161fec10e4d3d8dfa086c0b783eb0b76349469e8e9309f227147404e9387d616ec8018e819df603fa6ecc4af10e534f627f8667200616341114d2587d6082c2f98fcd03092d8616b875f864635e43af49c79d4225ca4b4c93b1af224da4a2c93b09d6213a437c6370e391e461fe8f488ebf25142b389488e3713b427589c68ccf13fc68b901309b5191e27589868beb11a430743a18dfa003c00a800d026e0cbc7c38647078a0984052866705a10dee2b1886e865b16dc2da89690ace25ca191c56312d9086e201820b07d60d441f3821b1c360e84191869909be1634253832d0612088a196c2e906823fea191c21b07423d1c46885bb08061bf42fa857b06461b6436a83eb041634e41a883e7065a0634014892b0e360ba41b58edb04ce) (ReplayFast.packedGroup 6 0x1ab633486f28c8f31cc5548299191d183e5d28bc1177a21145758bc50c621c722f9c44f021a1a7c1b6865b0902384c6fb80cf1b920124015804b0be6044c10b8143174a2e3414a88ff1dc223f22f9cc7719462ab464d8b63188e0a5430741cb875a3f1c32284090daa3edc0e543ad8cea40ea0e5c3510d8e072c1b6866f1e7a400c0128013048a3dcc0cb436d86da1a7a0b7cf67000616ec2d983ad02de17cc1f486ad10e2136c67885910b2a12a432388f51a9a296c2a848f587d21bd436b86d31a723b6c760892b04ce2abc1894647800605bc2f983e90c8e353437e8aaf07be3c7c18a464780063d9c2dd85b3075a05bc2f983e90d5a21c426d84a90b2a33c437a8ff51a7223d47fa85bb0af2167c7ae813714be2f0c036811311ae0cb410181fd10a60ddc73785c3108a13b4323487180f221c42248edf1a9a419c6a58d7b14aa146476d487180f211346f8864514aa35345a48d3a8d5b17cc1f4816f1ece000c35684db19e216542548c370dea21c469c86d70da63b6c81d8ec0986f0fa46a686fd155e04dc1ef905700da3eec18a8687093521c635684db0b2a33c42f983e902de0eb47b386f51fea34e443888f59f0a30da438cff509b612a42278f5d026e003403684350936021c34386dd0d4e1aac47a46ad8be60fa4001816f0b760eb42d98079088611146bf875f07c2101c37a8d711af621c434386ad0e872f343a18bca8ebf110c1f48a3b1ced17ce001816f0b7616cc08681070ebe353437e83e10be63ac426d8dcd0b2201d42a890129d632d242dd85b3021a136403c8d711a7637f47b04d3b889a17b428f45f39a9a17cc26d8dcd0b2201d42a88d3b0bca17844384d3b89b616446a68dcd00ea1544036800d0dfa0f742cf8435010e21c47c986b48be7110c22288710bca17cc33d869f090237dc5e18bc115d62a04631c14102251d7e001816f0b760eb42d9810d1ece1bd469d8edf09b633c42c890170dae1b4c76085e918c63d747fe865904c61a7c721875f0b020f1464e83888ebf152c5e181a10ebe34f61fb8d3c98c73d9c0b786f5000604341d68d3b0b7616cc76f8cf1202e1b5c3698ec109b6164481c869f1c861884631854b0b023ac41e282c898c701d480f82cb05920f1463150399ece05bc37a8003021a0eb469d85bb0b66041c76f8cf1202e1b5c3698ec109b6164434386590c36185c80f854b0aa60b5c2e28aeb178e2e341788ec4a03f01d46e6832f07c60f6480d838b03d20f2a80bc5bb202715e47b0cb6117853b7e03c8e578c8a28ec2a0844c9a771bd4001816f0b760eb42d98f671a76110c36b86d319e23b042ff86570d3e188430f849b1dbe395c5dd4edf908a3b7a797c8e7129231f444e4edf974a2f045e48bbf1a6a2f12760c5fd1dbe28ba69dc44f200e3fd433d869f0cb6194c7fe86dd0d4e1ac43558a5511e932760c581931c79295652a8d7082df16ec00185b31ece08342048fc71d820fa469c816f0dae1b4c2a08edb19e21a7c2fe861b138b185c6d5831306220124129416f8812083476083e91a7205bc1d68135205e3f1c2dd80030b663d9c8038ff51fe634ec4be8265032641c48098ff5085a41cc73780550d3e0c042dd8579138a41d44c549c5938a327483a8862938b327483a89c5130d34ee1f48131025604d47e38409046e34ec0eb801106a605ac08182d31ec20f2a760c16f08120eb409a813102563d9c7608f331e5d400e2fe86c704860e222a0c5411ae13cbe2dd8581178622be2b688ae9d8310248178fc7200e3fd433d869f1c2a197436e85fb06aa1ac47979071005239c46b3c18b02e505be7e38409041a0eb47b380030b7605bc1f48d391d82110c36b86d319e2359a760c409041a0fa469c8fc70b663d9c8038ff51d823fcc801897912fa404e6a48d10a007102410683e91a723d9c4be8265014e127424c8687009a0c4a7f9c4d920d93b067fa81310b6615ec11b901703ae1364008835302d610d4169849709320b141e5416f9f8e10241d68ec10886345c678859102de3d1e0de85750a9505be11b853f02de196c4624ec180060eb409a8fc7041a16ec2d990071fea19ec34f86530dba1ac46b88fc7200e3fd433d869f0ca61b7435586a7089e102481788f5978e2e945e58bc9177e103431a8da3047a19843048ec0875b16ec00185b31ece234420186fd0daa1b641d688f512562abc83388711db61a7c1898a010c3639ba495c2dd02d23b7c7ce48f5875a16ec20186fd0db223447b388f50af23d1c0998edf089a33c41b58ff31c8618844954ff39dbe16ec2bc869f0c36185c495cbc311ae0f041c4818b032624aa7a3cfbd1e8e0f047974fbd889a37327a3c07500ee3c42797c5bb0af221d247ac003075a100c37e86d90daa23442dd85b3021a3d9c4388133025a21cc72185bb11ea15ec1e08bba8ddb1afc37648f59dbe0d445e18a3d07823ef447a83d9065e0ed468dc20303fe029c80c4a3d9a460fdc692487388063b7c37e8f670d3e255481c48719692414428f85971ae2129c6e68a2f00da195c34f861f09350eb620186fd046e0eb45dd421b90e2139c439416f8d3e125c30f867a81ff167c378400384360fac2dd80031e8e03fc34c84df09c216342548a3d068a0d1c68e8def079636dc0b78d1a947b000c07f869909be386c1f58a3d06863fca51ec00301fe1a6426f858d09c2))) (q (q (ReplayFast.packedGroup 6 0xd241958955014a03f44b0847f01662dd426680130056010c28f85b306d635c42ff8a491442290451a8a3305e228a452b40fd821a127c07e81cd084e37241b5900501520db42b687a681fb041c80280a9147a0db2054ca7f2012318c3e740a596b6363424f405582d21a543478f6700060d742dd84091f8e04d409880fd09b6164425080a900aa0a4c1a1810702de06ec81781e9078a0b34052820103ce08da100c12b07121aac36385e9063a39c474541e9820e0a4c0f482bf016a011c5ec8bd517ba2f44576886f174d07a62dd858105263fc4457836c8377136c2508cf11f8e10247b385bb11a20d447db86d90e4215e417381bb1ee6091418c81e904010b9e2dd857911ae2fd4606863510e105be2508107052616440958135081208347b385bb04860a8c15b8261063a0d4c065837d02e606cc0e3858111ae163a02ac5bb0152136c250813508123d9c1a482e700aa10bc21686230bb101567b38409026a0d24173820d07d234e42dd80a919e204c47e3816f0eca1d8c02a81e907120b4c6c58f331fe90c2618485f5052e0a6c55145f595320a64619430998ae31fc14a8ab683d3064c0c5831c80ab3d9c09a834905ce08341f48d3909b6128467886d1021a41cc4bc823712fa3ccc0f48ff506920fa469c859f06ba00ac02a80cf06120d546c585fd0c561ab43e785f5116a181c12b872f1ac21dfc3b7865110ca33ac7088ce890cb13b42738864916b2e546378c61187231a43028d348beb339c6368ad916d2333c2fa8cee8d5b044c47a86ac8f9f1f3c45a829705362a9245aca9b053230e23e7cc6d15b20a546414763841a102469c8fc70b7616041e580bb046e375c13e81d70dae1b4c2fe85ff0e862fd46048bfd181a34d45d647438ada15ac45642e7841a0fa469c82f704ca2a7a0b7c20d08120d241f48d391f8e3d9c2dd88d106a23edc36c816f06d60c243e7828d04ce235c0e5cb9715ea2fa4604891f17f902a626d84a119e204c409581351f8e10247b381cb0e861c8481780a9086a17a47eb8ff4815302a424e8d03078a0b9a390ce6108121b547db86d90e420e2431190028e4304c4095813500a210d42f48721046d1d0e24b849b01620b9e2bd853f046d072e26d84a10b2233c47e3834907d2072c73082e70e861aac31186c68e8739841f485d9020610d418b8ff520363d1c1e545d987d201340288fea85cf08342048d3906a23edc36c87630709072e106840907d234e426d84a11ece125c24d903102de072c4be80b28397099402180a707962c920b7cfc7081223441a88fb70db21f3c2bd40fd9f8e10240b486950d1e000c0b780fd1cb20d0c2048fc702de191426c8d17039611fc213847b085235241a18dc91a2e0a4c7e38131025604d4204820d1ece0d741738667205e401c7e681850bb20b341e2900506da044c2b685f3917a156c06c88968bb3313c3c6458f95ea0db66048bfd181a2eb46058a8b0c02017471d42e788121b547db82e720360b3459a902085cf090c15187211e21072e7e384090b7613346e4804b015207342bd8979116a0b342ec823681fb04d420483491cb2083420483e91a7213647e3868f1ece345c07e84270852418c18e86671cee0d4c35582f70be60e1207ec20d07d234e4266858f01fa23620b7c4d9041a16ec2d98d710a821ac4694851e82d33d9c0b784a109b601e40e582e707d21d5c33c8d7f0c8235ec18a8311080e05a409680fd14c10b9e0e5816f0942136c03c8f6706da0a4c3a1892b05ce1a7c33786751386353449781371a96003c710863b979a2e945e08bbd15d62f1431d871c90e330245f48af50e3a2ff2173c4a109b601e47b386870cb20b9c4e18d4d125e04dc00788f885cf2cd44aa82e7026d1d0e1b681cb02de128426d80791a2e11141d6865b0d3e19bc51d890d1a9a1bf44978137145e100c00788711aca36043a14a5b982234cc60748719a9621c45dd490d9476128426d84451a2e16ec7b386f51c863b042fd86b11fe60f3c263890d177629561e282af0af6127a486c90d10e316ec1e2857b10e2127a48fcc0d10be2eb2486c2cf09061e321b6c003039605bc25084db00f23d9c1b6891f0d3e19bc33a892b1c4a270c6a6892f026e3f9448649c380f21bd43228ec10da61132495c8d10806113436c86fc923f128426d80790d0e3794320865d1c26234430d8617099a02746e48407094a01241f183d907150db600181cb02de128426d80791a2e11141d6836d0d0e19bc48f8d4d0dfa24bc5a4828d080624340ed8ba517822f245758bc516de11fc5ad8067150229b45c6491f9476128426d844500f23d9c37a8e431d8217ec1aa86b10daa3fcc1e78ffd098e2434252901507b20f2c0ee8c9d07163e8c1378e5d00562e945e08bc915d62a0431b81411e75243609b800f04de183a1b6c4a109b6111468b836d013a37242038d4d10e6129402580490dba0f8c1ec8edc839705bc25084db08123f1c0e58547046d23e634386591c42133247ac14508e6050a356c9c3042e243447c9065123d072e0b784a109b63f1c3228409041a01e47b3844d075a072c1f487570cf234e432d836d20c603f436e8e77063a0d5435582fd1d4617ce1c5818b0795072e0b784a109b601e47e38645089a0eb43688135081208347b38003039640bc80386dd0bf61aac7f985990d5a17ca438c2b90c1d) (ReplayFast.packedGroup 6 0xc44009804907c605a61ef85fd07161aac37e40c989c2101c6a683311e020a1419983ab1256406c721887280ab041c7f08a6f00aa399c709884510c10276001802b0b76386c26f84a70b2213847b38243013a096c13181070cf63f8434f82830c82196c1538e87178617f42c085791bc60d5429d83810d690276121802b09be129c2708f67013a35341988f01050a24ac1b5862110e502760158e1b1cc2090c00185bb09be12a42c884e11ece29bc02a826704ca040c7f08283178637bc04e80a98af2112c759853d00520d546b3409d8006386c2708a6f00aa099c26f84a904ca040c04e869f05fe090c7b38e1f094e3e9c22384830ebe17f401483dd0dea414c1bc86470c750276320865d09022f0a02ac1071fc22bac7338bc11bb22ef2015c00306ba04340b4868f0d2a0154015829306860cfc04e80a90192136c6e684a100da01dc7f882cd078a0b5c797836d0403037406c88ee81930d0c19f80a91692419c04e810d00f204dc007821101922db416d892b1a9608042668e210c46111415f83891c4e1e32222c2930b760b341e285811aaa163a100c079026e03245b68211001e02a45a485bb0b3e16cc2178d710402112428c8a2f1f2618a216dc4d91ece16ec68b82010b66133423f847b084e0b6c1668d4b0806415216dc29306ba0f141548ff10b1e15b42f98282840313646b8851f06aa360435886fd07aa1aa41c281bb878a065a054c09d052616ec15182b5056e098c05484db19e237342c884a100ea398424d81bb0af2154436b86d3145d06ee2c782030a96235a054c263169202742dd8079026e08440648b6d015238a426685b31ae234ec2248519145d02a603c813701922db410884d904c2098c5a4809d0526345c05484cd08f6163c0dd81310b8e297c1be81ee8377074c0cb86cf022b156c53140a989b2345c03c81370422419c0868f670b76167c2d98e611fe6127c37e855307e23d240dd402b800601540b486950d1e043401584db0942045410080a91a9a0cf419586d1020e111405d8dc1008e064c2de855303f20b6a2decb610395111626d84a1020e04341ae900505ae25a453f900902823b141b6c85901be2122193cb6105cf1f3c1b640a9822a136c25084a90b2204341ae813706922abc006807500da01dc1f48317085e40141f183df0dfa1b4417380a90aa60c9c6eb85c505ae2512193c55303ee0c8e1c586b70dd102a62a580a913160db2173c5bb0b02152c05482e68403000c0b4868f0d2a0154015811509b612842ca85910b7604347b382431c5208042038d4d067a0c9c1958269064632742228599808a3702222c20503f614fc2bc4323820e16ec2c083230a56152c0d084451a7a348a222cbf518122ff45d68be915ea01ac6ff43238b76160446b8bd684d30dc47e4420189b6128425485950b2204342dd8137069201d403683e905ee07bc49281310aa615e42e282d70aa2251437a8c45073107be1a88164822b136c25084a9021a3d9c08a8201080e353419e813306561b441348323014e111424b81f903de15d40fa8f1107123fd46a444458942164421a85e90c46327471e838906a607b40b943238b3e1274190c553063b15d40e642698b7609a405980470086125c2a9857b11a20f2c16dc2db0dd109a626d84a10b7612742bd88d107960b5c6eb896884032d2409b8349155e003403683e9062e126c24e83e3086a188c6ce901a822b136c25084a90b223d9c1218e61092e126c0368d8d014e07bc6e68c9d02273a2c014402b800601542dd81690d2a1a3c0868f6709b201e4015892b1c4a044c08a84071a9a0cf419386451c5e113429d8171040237040238041099a16cc8238b61148908061018d3103fa0dcc64e819307ce17a46e48a4911f6284c2168a290fe905c605d83cb1bae051e3a18bd6822701e449584d91ece090c71481131a9a0cf44aa8645089a1b4c2fe8269143a372480784cd0b65044e714824300f213647b38b491df204dc1a484cd0422032413385b316da35c469d84491f2100ae03c84d9000601542dd81690d2a1a3c0868f6706ba345c0158113022a353419e832b12aa051c33385fb06aa1aac64e838b07b6403c2cc85b303d205c423f80a71b9213320f4c553039b0b5c0ddc34b138d05c624f81fd0986068480280a906da05be67a8adc828f35340968407088a01e41a883c10daa0edc0da8147014e079c01485e92005051e26c810d1bae051c2a981eb07060e241ed81710b320d2c16b893c828f375c1ae849f040a014464e8dc90fd61e5c3de80d92009045672983e90691044e015844509b2345c03c800300aa16ec0b486950d1e04347b38243022a0fa419e8d7f060a099c8288b6d0bfa06141f884030dea297c0b78081090611fc26685b31b02296c0898321028e0c8c2de822e82df04c42a981358b3e34aa098c1fd06ee080a08ac4d91a2e01e42dd810d1ece0d245ad84071a9a04b4195895501fa3fd4137804b008a13342d9904705ae291c51b8a11053225a207ec24306a20f041b583b704d20452015c4d91a2e01e400180550b7605a434a868f1bde00ac0ea83cb01fa0fa419e8b491ca63be41328d8d032e1b3c0ea8b7117aa2a0c5768141107503f61e583491a9a199c355878c805701e41ae8351080600ac1f4833d1afe41441f3402b88061bf436a85bb1bde136468b80791ece)) (q (ReplayFast.packedGroup 6 0x164414182cd02920a042f685f10bc2385436382d307ba0f541c542818b760a3432e85e905a6408c140816903f21602169c043203202e2166c507175208cc166864302e10b362838121175208cc093828d02e32f040b88bbd08d22a02141c10d0c36197470a863f07aa0f7c1f8828302920c547434283848616ec0b1804b00520a0c2c08579059306dc2a842838a922f0c196822f15b90a065e08bbf08b205c2119c507175204842dd85b31ece136406486411bca19742f4861b0c2e0a041198d771ebe37f2140c11d0242288c76f8d710dfa146c1ee83d50052010c1c5423397862f1c5e08ba5171a2ef45408465095a0a544c341038d0e00ac0908127089e194c146810302e32f1c5e48bbf174a198431b80551b4505a65fe8be9175a2fd457a806b09e1040e01581270242194c146844f0d0e04742dd80030b66141c7b3813906ba384c240848502c6040c045cbc717862e945de8a81171a15b4305803f00ba022c14a87308207195c3298243145a012c0148d711702147417e8f9c813b1bd435886670a3e0f040da8f108057000c2dd802b09f213fc34c868d0d2616cc04e8169020505be16583bf0f1d040e001802b0d321a34349809d02060a4c5e18bc7178a2f24300862d0cc219f43c187710ad61942081c4f909fe16ec2d9810302d315e42958169178e2f145938bc9177e18b4330806500aa11020b4c4d3147637f2081c10317862f1c5e28b2717922efc316866100ca117c33e8f4b1c81040e0648bc5164e2f245d28e670c621774031878b0e82316c13c8a8101fa2112064c2c91c4902762dd8003005613e42d9868d021a135404e80c9020613e474d410387d2280412d8339155d032601584e50192154c2e240c9800616ec01584f90b66135404e810d0d1a1a640648bc31ae60fa4189831105ba2aba064c0030b7600ac27c85b309aa0274086868d0d3213fc2cc8bc31ae60fa413282d71b52348c18a8a1b0261027610684091f8e08dc2cb8d290d62151428f40559e9619f2015c02b0006386c27080550e4a02741a18107019202a415f8b2917aa04f457640c98b3e0a0c6e8885910923e3c42840a982d202a40648af2813b000c01585bb1c36138402a86950d1e137c25485950b3e027414083e902de37bc0b8810305f2012411981ef0dea14ec73b417187d241641ef86fd0c8a14ec1668f93203505be01584e100aa000c3478695013a0a041f48e1b09be12a42ca859f02de040c81882f9009201340f7849f02e238bc119c6fd07ba0a9a0b8c1fd02e105be01584e100aa000c3478695013a0a0419e8a6f07d2386c39284df095216447b3835d20b202941f183df048e0a0c37e816f00e608cc16980430052062c059423380e6191436882830b3e08cc2218e31054d08ce7b38fbd0ada08ca140c5bb1c36138426f84a70b2a3d9c1a48107080e353432282811bde14ec72e8579088e11ec16d8245064a38946ac8e0f03de0dac0fd837f0c510b6e19b83e307b20b3480d82d30d5607ac6de86dc859b0f641f181f707821cdc1c542819a9a137c25484e11ece0a041228e251ab201fc70788d11256346c5eb81158ada0452140c4e11a9a1b44203872509be12a42c88e1b0b3e3d9c1ae833707c60f6412380a5050605bc0398281017602dc0c982a79f260e2a140c0730506110c2b6823301863a340218d1b016508ce11980a703e607b408b416fa00a05a409e80c982762a22052cb2f17fa303457a8b9718122eb409e80c1052e1cea04ec0030056386c27080550d2a1a3c04e84071a9a0cf408380a50aa614ec3928134815304f409f8a74814b386c73084df0952129c2c884e11ece02940648e2f050602a407ec073008a02da054c1311e0624ac1e58fac814b090c2218447093e3e8c05280a71fea00a41a880fd076a359a04ec2430b7600ac270805509be12a42c8859f1ece0d2417b826704ca02746f780a909be16541f481ef0b2213847b38fa708863e7473b86f51f263ffa0b4cb2d15be050453c409d80aa0d2413283050056138470d8e610d2a1a3c04e80c9050616141828fad09be16541f482f703de099c12187250b223d9c1bc8c4506ee0f2c37a81fd1ffe0684759816e8193302c5978bfd15ea2fa460484b1027a119c440409d8056137c2ca805506920fa417b81ef04ca099c27082430952167c7b38fa70886111c7ce8e7700520d5437a8f9320a5015601584df094e000c70d84e100aa02746a68d4f06623c9c14081071fc20a0c064869f0cf63a4c7fa40c99aee2f0a04ec055013a000c0158e1b09be12a42708f6701921a7c1538169162640c470f8d4b059505a634f83e909c23d9c2dd8fe1061e0a0c1238e1f1a9605a2153c69f09be129c2708e1b0b76041c33d8fe10c3e0a0c0b48d4b054e0b264688df0854f13842218a5505a2120c5e1416985922f0c1e28dee8193015404e8003005616ec70d84df094e13847b386870c82196c32c80c9054e0fa45008f711b560c44589804902d10a9e0838fe105062f0a064cdef0af20f14468844b0a76352c37e82c707ba0f54713838280ab0274001802b1c36138426f84a9019229bc02a82a7059a0fa43438641138a1972153c0030056386c270809d0192015453784df0952129c7b38fa7054e0b3634f88450cd20b347f09031164e20745e042cd90ce1bb442542a787d21a1c32b8dab0626) (ReplayFast.packedGroup 6 0x141c26f84a909c23d9c055815d0206091403f8171125605a42038f1d07b2266a052c02b0a0e028c06584df095216442708f67019206ec34a8345034e0544039892b014a154c0e682d30226045c04f81ff046600a4717827d07aa1bf208bc59f017201147c9838882270f2c0f6809f0225029603985bb022e089c04f8233014a15e429d81f50dfa0f741ea80c2846701cc121826f05a600a42f0835317261132113c58117ad045e1e581f9013e02941b88369022d069e01585070196137c25481bb068a1a5405184e101923e04001815b019e042402581a70b3e089c6e89009042e0ed2113cdd111ca24ec7c78936839b15ac2b1881e837700ac28380a30196137c254859109c23d9c00181bb00e624ac113869f0466027c0e683e902be285412983dd022e36dc1698382822f07b47188633022d08ce05c804102bd089e03986870c8219742f4861b0c2e0b4c1c483250796073604f810902bd06ee0658ee50055069e2cf8217026b15ac75e40a38056141c06580a3068e02bc0b040a38056141c06584e10886000c0518fc703760d140e640a38056028c28380cb09c2110c26f84a9094e000c37a81bb0d2a0d041a281a70aa6341409a41a7888e0de405684431ece127c0d38ff5086a07340268f78839b167c695855b0ac624c44db8f3f140d069e1e08f11034e06d47b48434837700ac05180ad0a0e032c0b040a38056141c06584e1088616ec0018def01461a541a08345022a06ec37e84031d0106ee26f84a709520ba4270844706f237bc2ca86f5037605440528fa304d218943c641bb893e373c0ad41a7802610ac1b540a38b7600ac28380cb09c237bc221844700060584242869f0146353437e837908060f2c0af8bd7142a15b442282268147141c2708f6709be1654254844302c2121434f80a30dea057c08483e905b60c0473b4171809240620b4c92b1a95040e83888530211032e0e681030056047409085bb000616cc2838f6701961bf41ee83d507c205a42c0857905fe0f1406a84db1b6e1644164802882d3032c0e6802b02060d1c2838169015605c426d85910a9221d20b8c0030056047406586fd02d2040c05580a102e207341f083470b7616cc6b8851b10e905c61ea83dd0f52065c319416981961bf420181cd0056040c1a382930242049c09285071ece04e400185bb02d2136c67885910a9205c43438a27034e0f141e882d104b619ea0d3c8d703aa2fd45f48c0916ee30445458455034e18e20b8c3470d3e422c32a8d5702e105a61f08347023a048409385b30a0e35c46a581690d0e0b2c130825b06d905a61ef83d507ba1a7c5b686550cb2379428d85190bfa004c31981bb1b6d032e0e6802b02060d1c09081270a0e3d9c2dd86f5019616042bc80ab078a234429d86d70da61e3c67882cf058e19646cd40cb8dea07340158103068e04740908127024a04342dd80030b66141c7b380cb0d0e28ec1968cf105ee05a4055816f9aaa2f0a0b4c16f05a1032e1a385bb0b66141c09c869f211619646a480cb0156052415e82b3058a028476f81690712136c46b8d7d0f11032e28383470d3e422c09081270b7616cc0658233024e04843c7817086fb3a844e642338242395a065c6591a9219547b38351077e24ac36a8df909b633c4801859501960dac1be8245058d07360158103068e04740938507000616ec057865b0d3e073411983c505a23e54130836d8212058a119cdef02c608cc24d41cd8cb63ba424f849d1a9639841df82d082633364673846315a1040e0158507024e04841bc81cd020605340a583450d2a1a3c092810d0b76000c2d98f670262136c67885910b2a3f341b685530b0215e446882d706fe15440f8839917b62f5457684b112750dfe16b835d0da21bd436b86d30b8a0dfc802873d1276253c4b183f520c90ed647684e711dd0e063f084e70fc90dfe12182690bfa0e645e98bd9174e2f742ff8d3486f31d94371902c86db2d8418e43278e8608140c9818b005215ac3f8431d98122a2c2c78299175904c6086835d0b760324495837905f235c417f86fd07ba0f5418e83210a8604c419390048643113469d85ed0bc200440b68b10863b0f2c1cc8146839b00ac081814d02960d1434a868f024e0494086859f0a0e000c1ae81cd09361274730855306421bf42018765200a0c741b64321805604840938125021a141c001835d0dc64014190836d8b7615ec46883cb05ae3cbc173cb8f05e22f6a0e6c02b020605340a586950d1e049c092810d0b76000c2d9859f0a0e1364537844306f235c4173809d0dfa0fc469281cc85cf110c015814d02961a543478125021a141c1ae85bb1bde127c1b68e610dfa40141f88d2505cd0de65248a4b1486291c51b8a111442180402e82991c750db622184d9089e00ac0a6814b0d2a1a3c092810d0b76000c2d9850706ba127c730900505ce15b451e809d1ae229245098a3514ba284217fc4d905fd094e51d83e904a6058c07783011f5d094e04f825285ef090c31082f70cf50cb649582f8864b0fa475242538dfa34e47d78e4305a6094a17fcdfd0af10be66b886450a821f7a0a3c3cb028d0bde1f482ff04ca3d6216dc4031a72387a166c29912710a0e08a8bc2820700ac081850705033c7c34f42338c3e3f62081c02b023a048409381250a0e3d9c09c80030d0e040c5d4823309b6))))) (q (q (q (ReplayFast.packedGroup 6 0x17d42278415003a00545f98bf708de11ac5438bf517a607e405a8157177d17d62fa8c070c171a5c5e745f58d261a545e045cd8a4617d42e684150d2a182c2288bbe8c17104c5de45f5882a104c2fa8be508b62faa2fac45108ce2fda2e6c41508262fc42288bfa8a4f149c20a84130b9917ce2378f428b9b173455d8459157917362328453158d149e23685268a47148c2e4c415082e13fc26d45238b92179c2fc841310421b1c35f8d210a46303a2e4c553082a105c26d884f104a173452985c91a4d149e20a841308e6118465e44258a4e10921d1c68906250e761d1839c8bdb05ec0bb88fc8bbb260447b8179115117660388e3080b3016409f84750119068e6848d85034609ea2e3c6070ca116f6060813b0e9516560238d0c8843182c21045318b2a30245fe845b17e914b62968b730a622fe2296c52f0a5a2dea290c52316a214845a945238a4a148c5f6459982ce36222cac59517fe117c5f9459588e211645fb409388a2024c624458f8532017426144f19c3a29ba032c065027a13c22c2c0651c81108601c8420809f013c341456582ae02ea2a4c0330e0510ee21d808e8a8b18142378e0c834b0694382454398ce38fa28ec73f07a11366025830509ab052c6da44c9882a41b2016c02d02820232210c4b30841131e2278e28887b11bc72a400188a212b4305843d00021082262c66105e219b2261c63114e5121653f829b05322e2a223c5ad1bb9051e055814680df01bc0218e22888b11145678cc508da3392222c44515b6115c66a444588a6118456243f18a0e057a1edc03111150f4631e8da0876b2e3c5d3829515050eb601f825887330bc454743898ada17121bfc4fd0ba10de62b585c486df16d42ad85c086db0f0c813418782a2061a16cc3c505b10cb62cf8fc0864f00ec6d24325825a3fba190c03b110d0c7614c8726860301a459f42ff80ea1cb217cc40b1ab50bde1a28eb485b72afc2338ad885a3158c47840c983160322167c6bf0f950b360878790859337c427042c788ea218a0d3c1a7085d0ae62fe82e11f390ace119824b957e092c56c42a78bc21132141c239069109f62598bbc84cb11bc6634253a09608820b8c3e904ca34440b88382846708cc667845719c1092e22a8ac88467118c2378cbe8193146c06442278ad6249a0ffc4ed09d6158c4ff41eb9af221420f4cd63085a1c1c3118388839b18746fa867a8397185c30d8384837713ac27689ff0aca234a0d3c0530bb105c61f4836e82df16742cd882a82d30fac0ca804d04390576256860b1e9905261f58663070e0e14121904a828f0d1c0b04117881200ae01582368207036c473402b88123f1c7998d0f005641fa078c94b0cd625ba065c0f1005103261a98b92814717846a140a180ee0de204eca05171d022e007800d026d00ae2fd85f10db9000e2dd802b0a0e3d9c05184a11c363b8c26d810d024a048408e808b02d2000c1a3809d01e20524064858101421a7c16584c7048628b45e18d710052146c46b40a18d0e19646f28e210992162c05040c9878a378c163824302e102862dd80cb058e090c01480c90141032e2dd83c5014316040b7409d8056000c1a382930146386c09084a11dc6141c26d808b02d204940868f670b76058c19a80a10b0223e434f866f0cea3b2404e90330196235c22485fd0da618ea065cc0910e218b4606409d8b76160415c8d550395000e01580a31c36048428384a109b6022c4958ee302d20474092810d1ece000c04e868f0d2a0d140a5814d099a2d6c06583090206154c19341038b760c7416b858111ca3fe40ba8d2081970f2c2cf80cb039a3bf42a981fd1c5e1bf41ee83d5054d032e1e585bb063a15e429d81f70dfa0f741ea838b014b1adc07f409d8056028c70d81210a0e128426d808b12563b8c0b4811d1ece02940a4809d0d0e19e433a8d8f0996162c065809f0466183a065c5bb0b02051c05c80451089029601580a31c36048428384a109b6022c4958ee302d20474092810d1ece16ec0b180f101ee032c34f84c714760cb417f8d710dfa0f741ea83210a3602940e6802881971a1c3208e130cba379426485e90b1600a446280c986a605c45c940a585ae328463b8c9f155a11d4166409d84961a7a045c02b0146386c08e81210a0e128426d8ee31ece16ec0458347015e196c0b1869f01e2131424f8def078a0b3c8198d4b02e200a40da81fa811700ac28380a30942136c2218e1b024a04343b0808b0d1e1a541a2814b029a13345ad847b013a0b5c56e409d8f9e163a045c0a31c3600ac28384a109b6110c2cf8121024a043405280ad013a022c0f482050406062c0ed408b813a00ac28380a3075a04e425084db1c36110c3b080a5015a058c07b80f104de04740908f6706ba022c34384c7098a28ec17c849f1ae21bf40fb83dd07aa18cc588851d0051022e227869f0902384c045409d8056141c05183ad0272128426d8e1b089e110c3b080a5015a058c07b80f104de0d741a884030dfa35241e0809d1e223fa41c483db03d635c426384c3011502962dd8def0505028e01585071ece000c2dd80cb09be13842ca84a901463e040528347019216040b0815f012e0284495810907d2040c34f83011f5e0fc437a8bc311ae348c79685b702270684116410384b60fa43438659058a37dc7b88df91c96352479640c9868e) (q (ReplayFast.packedGroup 6 0x1f3441686330aee0b12344c20b0b6240aa2fac2390f4a0e5c2fa422b81b2037406781dd0bea08ac11c86118f760fbc3f245f58f9a0fbc4164251810a1fac12883c30f5617d411c87d71ef640a440345f5810a1fac128840307861eac25187fd0fae043c11588d1100d094609c85f50ffa094420087d720ce324a128c245174e090c5c780850fd617a4124838f07720edc128872f1ac234243b78e0b17a638bc227865b0d122f62128c03704a220fc1ae86110d9b371c5ef45f5810a1fac1ff8245048e0cfc1974521978e14261788b8c87df004c01285b11a3102a634880a88733033c3de8f570fe9079e12282490b623a2411181e707aa0eda1c6c6bf1029021609c838f071a1ea41228243010a2e3c04e82f10d162f6a042c0dd0526033c09c8245048602141e0834907fe0fbc1cc81410a121a5c3488485182a0bc45cc4509848a090c2fa8baa87df0a4c09c8013048e006c12480b703e607e4290850907de0f9c6a088fa8a4317a400985fb0486204c12686cd104e10d42908b9687df3a241f74399848a090c53f8a7d0d160e623d4c2930f520a0e14187cb0fad0216042829307991f2e09c8245048e0d241ff83f7066e043411785b71bb61bfc4044283852604e414147a982720e3c1c6cbbb00cf09145d28243171a091442282930026006c14a8a8116820e3405b80b3161a2c2c5b78bc3089e07cc5df8bbd00ce14bc5a6861305f1021604282930272004c00d80b30f962a52042c0cf048a090c0408085076a0f043d487ab07d6088c06e85b10f611f2e122824315021a5453f47bd8fd603643de47b78042006c00982470e0a04e4080824504862bb45738ae9077e0f040598a75052a1fac7d287bc8f531e8c06c87aa8f4f1b5c37b479784fe35ba3c8cb8516ca077c55a478f8a4e2aea3c5c44314cd1e2627d8e508f07049411a477189d616747a246178c2e352239dc5630e751d8e2da873a825b1b5c36985fc819b0b74074812d01991d8627e85d68ebf0ea47e740a78c7e1acc2fe409b814e026c01444ef88b613bc6cb8e40802b031402480148e9700ec3288e7f0ede05ec587473f83be199a39ecc05166e04fc549473b8b361702005cd2100163db207dc42901f6132a39bcf6d14e2033c3348f628e6316b428785d48e5b06d40df80ca8e4f129c26f47218c0a18b42598c3a8dbb07bc36e4015802a341a129c01504a5052600a81488573005415c4663802a198a382c0151ff50b4e00a82d2838b00540e246ed802a39c2371c01520a904a600a81288837005420d43e5802a0f921b5c01506d51b7e00a900a8d9f005470f46b5802a3b6a0e3c015038d1ac600a8f3c8d5b005476746ab802a3a6217fc01505fd1aa600a8da68bfb00542fe4029802a00a226ac30b09a91a3602e831d07b51a2631885c68d070d0419844f388b613cc2c24675827e365229cc2a31ce907c60f8848713e615f425d84b50a7119be03882ab1c6519b637183bb0511199e018805b011d194e0b581e700862b921edc05d07b5190e1df86c889870cac4004063863e018c261463b82a2380a31cc2bf0ac918ce27b84a11a9a41247c584db0db21b6c099844c8c5708d42a384e08c4b168410b44cf899e3d6c6c145ed87c60f641c140e780a62d6c61a8b5e8197005407380ca81c7005407680e28bbb17b42ee427d84fa2baa30dc61b0c4a2c642568b168c4b12c42598cc68c3733a458e84af19a110162cf85c08247048c20282dd06760cca2fcca3b07cd17be5db8c27063e2cda187c0f3061d179e2c9829505363212209c4131745111634c8bca859f049c1984015859e005422245c988b611d455d4111829a0442271c4eb180d105e20e8cd6882b32e465986df1975092e056816082df16847a240b58b3e3d1200ec4631579005605a85ef02de007420a85c90006179c2fc86c70b76005408b861b0b02092c4ef8c0e882b189420a841709c618a608682d68c4b000c69687dc8c1f000c37d40b5816a3a843e540238b3e0dba00ec415003a105c0118ddb09c6183c08581368c3f15ec609461b8ada158c3db460f8a0e3d9a2fac295172917be10585b11a4d148e2d880f5044911562048f3288a716c478944459d4220da20ccccd09662c6a209ca95052a2ee2162c5ad1e0d092e125845508b2114c20985f50589104e22284150826148c53284188a471a4c22244198832092c2b58567106d11562098453082a2f92229c24b08a611ac23284150bea2fda222c24b082a104c5fd845317e10b1620a8413058a33042388cbc858b117c22c8cc8849711141258455058a0b0c64644559812148c22a841317d1148e20a8bf4888b10545fa844f0bde179c32e8413181211545f4424b88261054125852304661a4c22242338466118423b846d1981092e291861b0d26183c125461b88261054222460f882a104c307852788a6117c56045238a4e148a125c4150826092a307cabb0b9b11ac5654523882a104c2918abf159211445684523882a104c291845d08d232fa291c4150826331c22b8cd8859f02d42f385f90dfe3c3c2d782cf1fa1106620b84190b96165a05ac523089e105420985cd0bea183c5f28be717d6118c22f8a8517d202d40fc8bd0816b104c00e8015016a055c5de460f8a4617342fa844f0c1e115c229845517fe30245468bd9003a00540fc80b502ae2f12307c5230b9a) (ReplayFast.packedGroup 6 0x1ac60d8bcd04f62a4c14a82c30c32218c0a0843315fd0b0e30c845d08e62fe462f8c1084f701b40a682c3161501ae5e6806b15fe01340a5827b152601b4176844f016d0bb60368bcd0296013414b86310c0e19443b687e30d762fe213dc06b15fe2f340a580c51bf6308414b86310c0e293c02e803108ea3bfc2c7876f0eda3584684875b04ae09ec176834d110901ae086806b1526017423a814114da1a32035c2970c0e1e745fc806b1046309a3cec047179a053403686bb88fe02de38280b68d73135c5fc45df9b323082278c2b71799107e149841f18563d045f0441f8c5a181420586b90bbe08f42788bb6800b0ddc5f04001895a198431684670c0a102c3ce80010e0635ac20f8755000a00f45d086bb16aa39b4615479d8cc23f7c3a4479b80e2011462a4375982229443728c2f17c230ac05e8ba1052e2edc1ba864b0d32125a3ccc699185d1c1615f8be0802b07940f18b55002a2dea306c33d1a6d1316258860d04aa3efc2624613980213321cac20d072903ee2d880fa884b00f4212452788c2149a2f9c4670be517661a28704814f092405342af855e17622c2c45b0b090eb630983ac87cb0f7c1f246738ce63ee23cbc29316890bd61fc82f4863b017418e44b99faa12e21cac4f9072905c60c98170834f289c0d3425387d6094a371c4030dc503561e280d48e77128427d84de8e0b03dc4b546cd8f32202c40787710fb11b1e1e28db6861f0fb4187414f848a2ee41218ba3063e2f3c59c8345068e05340a5814f152a2c04603829500ba29b43f58c1d05e21a2c61146898b52085a0b7c3f70b6e05bc09e822e87cf101c1f3432f848a091c19740d9848a090c5738ae915be2bdc57d831f052e1fb2042c0d9010917d6122824317662e7414b8c16865f101c19745598ab23dfa06dc0930152036c07f881881b734bc11540938456036c68986b71a4205d404986331d3a1cdc4138f8f1005036e344822b01b615cc2f485fb0d8e3a842d5821502ea18cc4018f8f19f6209c76a85f481b702a468940d981b2036c3ff46898dfe17c42fd86f71e2e1bea321c80b0fca043c3ce409381263482319c249048638aa308c1570bad182e1df87968beb3a743cf45218dfe042a251c5171c59121612282430431106e5e7824307de2e3420d8f6d14e20bc400188088837000c3e843ef8dfe2f3a1dcc5710bad0ed62908af90a122baa1ccc5b70e750e362f485fb0c8505de106817686c716dc1afc56d080908ae75087c682ef102469c4093812608ac3d94093812605dc40a433781522f2a141cc4d18f60a54558425188ce30ea127c6c10f3508ae3d6817d0f4505de0bb87c68433121453f8baf052a2e620a4c24504862e8c5dc82970c163072049c17902f61f0a042c7bf01ba1f12041c083010a2bb409c808301261adc009801b004204040a480a882cb1b044084093812617a42fd86c681272f7c041c0930526021409c85e9048a004c2fd8021071e0efc1e18083020a05943648bb517960b0415f8c19152218c402e827b1a121db41498245176a18c41218b9f0c0e13e432884751805059604983bf01531b041c640838bd217ec3648afd02ca0864054808315d60afc53a421984862b9c009802506c6066c57141658d821eb2054c24515d2090c573829315d60b0415f8af714ea181c318805d1a15024e09c8085012602a43f5838f0506019a054c7eb048a004c00d824300422bb408081050b6202741da8bbb0d2e0592049c085012602a457641e78dfe1fe2054c0a9012604e42f885e9048a004c123801b0bf6092412180210202082c5c78bbb06920ffc20d83b90e0a08643f78b4f06c61b32054c09301522eea0b2cb0b0d163b9a054c2450486027434a8be28127021409c82450026006c121838f02ca2b9c57480a900ce0a5c14a8af714ea2c3458586970d162bc45778af301262be2054c0a90fda0ffc04287b7010a05943f785e90bf61b243608afc82cb02a404281390bd2091400982470bf6090c010810102ca0f5410c83eb03ce1fb43f7822b049e1b243608bb51796375434c869518060cdc60c810d028611d42c7422b8fde17a42fd82430d921b045cf41e78272004c010810102ca0fac10c85e9003617ec121838f00ce079c5a5822b14fa1e1c0fc8b970d922e7c29286c1102908ae121824517160a645cc86951745079e09c8013004204040b283eb049a3a8440a41658272004c0108101041617c42f485fb04920e3c0f3806702ca0d220f3c20b015217c42f485fb04921fb40b2c3ff083502a609c80130042021418d80a90202082c16a824704920e3c1a4806714720fd41e9816504862e3410c83eb169a0d7c3f740a986922baa042c1390486021412880dd045602a43de839907d60d243f785091a3d02a6115825101b2037406780250bf6092431980a910161f042d884a107de165c1e18eb90a3d02a6067822b04a2036406e81390486128c39281e7078602a408786108153033c2fa8b27057e02a20f3c7250806033c122801b004a09241dc83b716521b6c09d810f03a62a0c3dd81e70fc9128e201824309460b9c5dd868f0df5128e201801b0042128c09b4633827208348338a3b147e28c415f8a108beb2c8c1788b3284570ffc1288245048e40a419b810d0472036406e80cf004a17ec11585f50c661eec34487e48c6734042db85b91072))) (q (q (ReplayFast.packedGroup 6 0xc42e387730e2e016459b832b14de0aa45f0403b80762f840298057176e0aa45e6405797c200b46df8c2b0282014c5e682bf00ae00b452881f701a61c1a02bc053005a29445e682bf152611dc23a8c11180a07dc05f813b0e0d014e0168a5100ae2a4c05b8bb700a611dc231847518222fe46028df10a6e135c260870680a7014c0168dbf18561afc4c440b7805a36fc61580b703ee050205bc02d1b7e30ac05b81418dca304205bc0b700ae2a4c016805114a21c1c71085e10282118c23a8bf9180a381c2264141805a1c1c02b8a5101a7034c05f813b896a12ec6a240d395260174318803100a600b46df8c2b0c06301403581b0816f015c5498053005a014400c80b717f201e46b680bf0e0e065c1b98c050e7a3e1c16340bf80a235b4383819706e612fc25d8222816f006402e86310062014c0168dbf1856180c23188ad016e2cdc03a8b7b03461cbc7418d6c816f1c4461340918c6200c413c40578476014c0168051055e2e0c71881f3176e2dec02b806d00e602ec59b8bf9179a10342b28151180a2bfc22d8585018200dc4568755034a3812029c02d05262f840298ba105360a5c54982af176d014e313804e805b00b45f0403b9c522e82017c23102fe306a016c231183605fc05b8bcd0462306c5aa8a51005a2edc15480d3152600ec0178ba100a6189c29c8c5516862fe403b807b15fe118c59b8b7b0276077c161403b816e00b45db8bcd0552034c54982311836181c14d809115fe309c05f803b08f6121c5fc8c0500be208a05fc231183602dc5e682a901a62a4c14d8b55017e11d43958c051ac212fc19389f3185500ee5e6802d176e0aa405b80d31526309c1188c1b0536024457f8e17184219843038b55007608ec3f985c70ede35843b4832704ae1a9c615835d1b85034e023848f03f230fa048cbcd005a2edc15480b716aa02446158ded1526034c0f2873f1c8a2dec59b8a4d0985034e5e6823118362d5405f84750e5630146b0827081232f340168bb7055202dc1188c1b16aa0c9c3978729012202fc549804701a502fe22782a908c62fe47248e251be238645bd409196aa0c9c39a8717047600b45db8bcd04ea2a4c39f809116f60774723402d8462306c5aa823d017e2e8414b81e104ea2a4c02e8141009a2bfc0f88c2b064e1cbc39a8717005a39146028b370fc61ae20f8c141009a2bfc11e80bf174208c460d829703c209d4549805d016e2d5452881e5005a1cfc60281f116f507961188c1b0c0e1dd20a0c23d017e2e841188c1b052e078413a8a9300ba2d5401d80b706022bfc0a08c2b0c46388423d848717f230145358433063a00b20a0c05d0462306c14b8b55016e0c9c39787350e2e00b4602848703ca0502180c23d017e2e841188c1b052e078413a8a930c0e2d541808c2b064e35843b78650860308c460d829716aa00ec05b8623086a388425f847b180a2fe413cc06b08662cda13acb55007602dc5e68047091e37b415f8e5f03f237ac05c863b0fe630ac59b8b7b00ae2bfc19380c10b31078605f8ba1016e2f341188c1b03c22a4c02382bf01a50786227823118360a5c13a805d08c611d45fc8c0503ca013457f81e104e302dc12a85de83cb286461081e505e22c1c57f41e58462306c14b8b55007609d43ad81e18e5e342413c84d70bdd02fe26380be81a7113c0fc80b90aca01cc602845b17f102fe31380b70462306c05f82991b222a4a05fcbcd00a6189c15a826f14a209c46228b4315fe283c61580b70462306c5aa80bf1526123c1a28e02817f180c05f8775012102fe0ee81df07960e945bd40b7979a08c460d8c1117c2034c1188c1b02fe304405b8a9316aa293c303829b017e2edc02e832109a102fe1188c1b016e2a4c14d8607179a02fc5fc8be102fe2d5460881e508ee00bc72482a916f607f44568a6f00b611e419581b18e7a38d20bfc62d184d02fe5f0823118362d5460880b715262f3405f80d39742014c507847c817f017c317843703ca11dc0178a4f0c0e0a6c04787150e2635846c28257087e0d742968321176e0aa41d483c6816f30445e6823118362d54023851d1742181c05b848d17f218bc5f082bf0b1e1d543ac875d0e46358424a87410b2a02fc5bd81ed1c8e0f2c5db838f052e382a05fc03b0476059c03481e10a5e06c4180838f017e0f2c1e380ad06ba09640bf82eb01a6084c0808afe8b2b30441188c1b0dca1654615458f8462306c3178047179a1c3c5bd8b831682122c0a68543980a161459b448d982208c42468c1a816f011c5e682311836113c22f847117f230140398157016d14761188c1b18222f8405e847c891b398c23ec6e51855075e0eb8afe8867117433a42ed8ea21382161cc43184d08c65e68695185d075e5158c20802b18f45e6827b15260a5400a845d1d0900565e6806b183600541608be082831f8c5fc4015979a01ac60d827b15260a54018805d0c320b0c0a0847d091a2fe46088a6916f60bb45aa805102d60054295851d07a23a441c7875d03ba354c38c8231005a2bfc3b384350e8e065a00acbcd00d6306c13d8a93052a00c40a0847d17f212346088a6916f60b0c1768b5502d6017452884330e2600b40478aff03ba00543b38dbb03ae100469c4433979a01ac60d827b1526050423e8bf905861f8a176cbcd00d6306c13d8a93052a304402e85428283) (ReplayFast.packedGroup 6 0x30843cc8c05095a00bc128871d007a00fc57f8b5517420c1415b80051675003e613801517de393c5d0803f000200e41188c1b0c0a18b461d865109561dbc3b68d471ac236143bf8a5905d61e64602871d15fe01040a88b0305ca041459b80210766018c5fc8bb709061924155829d1642304414683ff0dca0e7c18d8c2b16aa1a0430e81f30ca6197c2fe86af077500060008c21001e00ec549400f802e2edc14982311836294414d8bcd17c2003c5d0403b8002308400b8bb700720a4c1188c1b002a2fbc038803b17422f345f083750906124c0fc8bf9180a1e1c57f842300ca1d2459b8d85065639043af806916f500ee0008056802f08c460d8299052e2a4c0298ba080032f341498039002a2fbc1188c1b0c0a00045db8299052e2a4c5d08be106ea011405e81f90906124c3b58c2b17f2301459b84ad0b0a01943aa8aff1a8e0c146e9842506ee2d52000c293007200545f782311836005c5d0829b15260dd42418493184e2fe40008c04802f2f8400a8bef0462306c3028a51002e309c31686610f363154549804b15fe108425987490e9a1d3c6c2877f0ef60e9c175841f00d9005e149801517de294400b800d00ee01fc59b8bf917c2013c1828aff00761082027cc4f04d609bc1b485e10bc60ca414582e90739003e3108307142e09b4007800d06e20da414783290bd60ba41ce8288809300545f782311836181402d84d909aa10f45d080490e962d5201cc0390f322f3201cc039152600545f78231183600cc0288d47144a30142578aff0e06308402e84ab0a8a1814613862d0ca21dcc38b8059166e013c5d084d91799013e6b0801517de08c460d860504ae1b0c0278c2a80bb08c460d8293053628545d0405180722a4c1188c1b002a2fbc3aa8781179a01441498299053619345f08bb7174201b45288a6f18ca0c6c1818371184e3bc434086611841016e02e805b176e39245bd406d920a2fe2028c76f002a2fbc1188c1b0c0a05fc328403980722f32027cd471ac235ac52c84ab05d6073201cc01517de08c460d804f176e309c028818715fe00e43908c210d1e30ba028c05117f2013c5db801517de0a4c5e68be1030e2bfc0378c1103f2397c2b2806c80df013c5db823118362f841578b55179a309c0288bf90c5e00545f787450e92361438783b316f62cdc0f68d6880db2cdc0328c0480a32f340278bb71be214ac3248071048a00545f78231183618141558187063238945378b37071e0c940288c1100862d545f0873916f6018417c406b86ae3c22021c04300de00a40b6854c80a30aac537831b0c920c6459b8df10cde14f45aa8b7b02ce01845f0818715fe030400a8bef0072102c528879b1c062e8409c823b0e11013e1188c1b009e2e84022805105262f8405e8c2b00d62fe403980b903f20502035c01517de013c5d08231183601445e68e4f184201ac57f84210e923614149804517c22e0c5bd86310e1e30447018e5f02ae150a035c04f174208c460d8be1017a30ac5e6863b028101460278ba100a2015e61080539c9e2f32028c04f174208c460d8631002a2fbc30286510ede351c2108aff00a22fe427880fd02a22f32028c01517de08c460d86310f5d013e1188c1b0c6200545f78297009e1dbc73d404f8462306c14b801517de00fc6b0875b1a8e2894027866b1841013e5e6823118360a5c318801517de18143488c27180a217c0318aff16062cda01dc7491b0a0ecc613402d895a1c2c6244015805a00ec60d8015152612440298bcd04f60bb402b856480770054549803b0916013c270801515262f34029802d00a201b40a680b300af07cc5f04053802a2a4c3828bcc809f0054549875108fe00ec60d4015805a013c60d801517421a145f04015805a013c60d861900a200546ba8bf8802b00c4016804f18363824608808108c2005414a8bcd176e2f841568b2b166e1a5c5bd873d03c60b0a00ac02d009e306c7048c1108c2017c21b8031002a2dec29681e30875005600a8bb7009e306c5958be0802b00b40278c1b0c32014400a8c050912388200ac031005a013c60d8e09182229a431e8b7b08662cdc03a8014809f00b401d804f1c9a30ac02984870281014e0278c0500a639845d0404f809e2edc01d802d084e01ac6028053174202fc5f04053809e2edc0298bf90c5e0a6c0188433166e01dc02b406b8076113c0168487097e12f46088aff184201ac5d0829b14ba07740f1813b16f501ae25d84bf0076121c213804f176e0204016805100ae02fc00c807b040634640cb404f8076023c2138be1005a01ac0278ba080d701ac38b8773053218c401d844f0b8d023e14c803b005a393461586e5182211ec2438e6117f230140488ba080d7017414c803b089e020401680d3174200c41ed808f03ba01ac2438c1103c62dec05b813b82d6014425f84bb1a3235f2035cc0500d61cf2069cbe1005a189c027c04f056a2f3202bc057179902fe152804e80af00b40288a5100ae0a6c5f08c551741015e613805317f218bc040803b089e192c016805114a2015c608849d17c20aa462a8ba1017e2bfc0698b7b03c61c3c6c9866681a70914016805102d63bcc1d48289063604a42de8b36817f015c608802d097e02de726847c80af017c01d8487180a208c535860103ad014e01d844f14a211e46028c270c5a2f3429c8ba10536)) (q (ReplayFast.packedGroup 6 0x16b46ed8e1b1df2022c6af8e791c41034e2d186f2818341bc08b4045808a1bfc76c40b58dfe1bdc28180350b9e36bc3228f1a808b1bfc05a84ab008a030205ac0e30ae6012405a8f4f01a5038e7508517008a038c37f85a9095634bc5388d131f1e085c40b86b7100a033c25881a70831038e01b87c88183102c2068bfb17e202de217842d001a0a9a05ac0b70f29011605a80d920f213f402240b78f4231f43c94045818202dc75080450f9102de29080b681c31bfc37d40db86a20f0475c40c181b603046d88f4f01bf3a8441440db9ce6034a06ccea10fcd034e75087c88197110c38040c19d421e8205bc0b50aa61f9c2d580b6816b02d405fc5130dfe175a05ec6db0a9d02d62a98577016a1ed42d180b6816b15c405e85530b7202d205ec5530816104441886bf0b4614a205bc40b08221afc29440b5882210340d5853281670bf413440af85ba0f5c1ab83110c1a012c00d40a9922e3aa4496409d80f23792023c047092237ca031c063046d026e1f68222808705346e040138026010a049c01301350246009872c811f004c096408d8026038a042c0130195020e009825280ff004c15c407b80262cf2037c01305a5019e00984c880c7004c0e2405d80261bb202dc0130dc50166009812880a7004c1b5403f80261b3a01ec0130d6900ee00981c6805f004c358402d80261ab2014c0130d55009600982fe8043004c2fe401b8052004e017801b0042004c1c78067005e014c031801b052617c434382430bd21974227869302722e3401f8bc1178e12440168bbc80270084009801b05260f2a009c013004300bc5dd401380c6006c14980530d2617c43438059007a090c017824719fe004c010803b020217a432e803f092213345e38aeb004a09f4042886c807700bc00d85f10bd20a4c029865d015a0164031869302c6033c11580930076085a02cc03d0bd217ec124824307d606445534053805e006c1228243108900f601e803f803600bc1228243171a2e9414a8a80807b006c149802f078e0e3c033801b052600bc2f885e9048a090c056865d1089006e00d9079003601bc01785e90bf600fc01e817707d61b245e5824f01060f245dd403f87da05da00dc06f00f6006c01bc5af0945006e017824700de090c02e803d00f60c3c2fb85e9006e19ec7c3851100360f5434386fa806f0174037802f048e090c03d830f048a00dc272803f004a016c03f403f901202d43eb4037807a0174037802f178e2f0401b803f003500de0178bc704862e34037807b0272084c5758025006e095425880e0807f00bc123824300f60c3c2f4801301ea014c32d8381086216dc5de84ad0f6200fc02c407f82a60b2a02dc69300c5009601782430769006e0179033048e090c03d830f0bee17a400d83c907d63e1c790401b80f6090c0178245059602bc81985f1003609241df8403071a00941de86db0afe113402d853111ae059460740258036009446881d280f70124017832f20ce091470d8e670d9900f62f4805d00de17ec01e86c9005e0cda038c50b02c501be11580db005e090c808802f083501b62d0836e80cb000c0854063805e2f3a02ecea10fed01662b685c080a72024335882e80a30fac7c3403b8b421694419403989f603d4399402f807209141218053007600bc0a88412805f00bc01c850702b600ec0288059005e00e428383470be217a42708f650d35016601c83450bee17a433d405180b2014c01780390a0e17a425080f50b623d4426580511b1e138202cc02f1c36008401c834500260424031834100ba01643e0406380762c0202ec039068a0d0402c87fd01be202a02cc03b00b200e201dc053005e00e42838345068e0d0412282430d1e1a54732805d02a21e2406c85f520122cc4031806500da00ec18f84b117160bc43ff406d8ffa3e3c405406580720d043e287c1096200ea031c013004a087c68c8245048607cc04e405d8d2a1214029405b8fd21ee47bd883880a700e41a383450fd600bc70d8d790fe900be01c83470682014c01787ed00b3053c6144053807204940868347005e1f541fb822f0b6e079a028c24504861a3c34585e70b26310414c8c70805f00e40a68245048600ba027c4eb0b7d00fe2cf8d5c8073013c2cf8051007e014c1a1833d007208ac3788cf70d6e036c0ba86328073090c5d182451772167c009801b19fa1bcc3348039019e01642098149052a016c0598c07028613ac086881b1e6a190a02cc7f50ee2016202dc245177209dc0a484e31015014e02880531bb60d2202cc10b0fa9014e01f80510486013c5d182451772014c1498be3057e0b0454a8c1d006218c430382571ac21dbc2e3805789da0de2029cf0b009f013c029803e80a3013c01f805100a7009c40c8ea91065014600180a901fd013e04980498a0601162d78e2c807f3a843cf403d87d61b1a01dc24517622ccc18f8c1e8073091c12183ed062d00be10c86950825005e2b68dd0802b097c19c400f9e1a1bda002c5710ba100065f08231183600545f7800108de2a4c2338c0508d6304422781f90c722f32000cbe1046200e400a8005001e126c6028bcd17de2a4c0198001183600bc02d80170ede1dcc6a38717144a152438f808d0956308457f80490e79005e1188015005e2fbc0008e7b1835003e27f8038800b2f34000801517de08c460d8605001e) (ReplayFast.packedGroup 6 0xc30786f70f4e0f7436886d300fe099c19141658b3e37440b242198aa603a40c641ff90f61bc20f8c09b11a2074c0e8c6cb079221ec5ef41cd87922f5a0e2c4ff1b5d06ee1e48bd482df06ec5ea409b87da07142a98cfd0b3e026c22a801501d207fc2b585c30b6e050e750896681d313fc2218142813733f42cf81c50aa60fb40e9809b1a4600540b785b711a2170c27281bb08863f2c0e884e08137042c20481d30d96071467e85531aa2234437e82a107921b4c36b807f032e07340dd80cb088603a46d7809a839b0734656419789fe1a6434981970e8602ec32341c5838a33f42cf85c50b8213ac0f3c5b71d4225b20f2c3430dee1e9c369803d00fe196434e41e39d4225420f0cbdf11a20f1c1a18bca83bf23441e441d38006183c46886f717c61e9c1ef86d3079600f412d834319fd071603284550b76071467e81cd8d821afc4f28177119107166a884090dfa1b6c15083c90d9614ac6578c810b0237bc0e28cb7089e329c65a86610c6e01541e841c58ce219dc0478fc682cb216c0b2885483633a8442d40f98ac615b4421401d9e5617cc00e8cbc81d303a407c41879ae2152a07cc0f9007506066b88550828b07040a2416f87da162c28d809b044203e40cd41658d8a1bc20a4c4e70ac1005619e82dd080e353446886d30dae129401e801500fd05160db801a828737340e08700819713fc0654141822a3fb4471401980321132099c1150c3d03c66038691179d03ae6c383ac81c70ffc775402b875e1acc800400b8056002c07885210dfe0114099857701c603aa099c045058a03ae2d58f4f01d503c6015804900c503ae37886bf140d031636086bf13d500ae022802b0266061a015c133008a00ac06280eb0b3e03c46ed8003029103c62cf8cfb1eda05bc4a540eb867a2f2417580450b3e0c6c79c80ff0c12069407583a71f861dda062c133008a00ac10580c501e104ce11c802a81e3167c37986691a9a376c001895501e23dac2d88e1b094213e436c80531dce04cc26d8427089903c607887711e16279a062c2dd067a3b4408684071a7e3b0c1f680451e7219a43068311019e03e40a28b7f1f3d00ae022802b13ae03144bb802713de3a542c18d2c818b00ac0058045004e27bc2048e011a1e06844fe83f31a2900ae00580450056059479c80ff0c12060406282eb0c1e000c2018bcf18520d0c330800f177218dc0a1867d1e9e05020c0c0ff19fa07843b884eb03a625cc2e28191000614945ab402b808a00ac2cf8e011a1e06840ef80650812030437e86d1030235e469689e6830326a468a89a2805710247008f390cd206040d880651e9e3db406781cd005613e463c84290999063e204818180560fb40c74165808a071479c81650ee216dc07e81e0818b167c06282cd030107864b782cd139d077e0d8859f19f6075e75089b683a725743628972839b34bc4f341a5880e183a0cbc34320d1050e488892304ee23fa075cf4f0291002e00580eb008a050c28688dc8287169c7a786f3112e19a42d786ff0a061bdc34d85cf0da2192c2a986ea801703ac78c80eb0a1a002a031cea11261002e02280eb0286065c0314007800e002a031c0eb0286011403181a5139e26cc4b782d5021e0bd40e641a5834a35e44cc41a5838a06946bc816d1351018e0a181c70b4e35e44848d2d00c6268a0d2c1a51f56252a0e3cea1140d050e0a18521038a01140e3896f021e08a40d481cd8dfe1bec20189f6838f169c37986690a061bfc37d86a108060d0c1a741c587ee0fd44a941bf813a33c20d2c2d51f3505b620180e081d706940b680eb0b3e10243078d2d119503ae0b684090dfa183c3688c971e1627aa02cc05901d506c6204859f0c1e05220d2c8e3008a28342bd85690d7e009c0d1c6cb181d065e7d28f4f136506160c286dc82db01140b6818792ee009c4f783f71a5a160c2d3822f02fe282a0b6c16d030e101c1b1860f032b3c2c4654187880e167c30781819a5a25720bfc10d1c3505b60b68045059a050a0b6c59f008a2294379816502da23cc67e896f02ef13ac1c4416d98fa25ca0b2c669008a252c0788fa5094223cc2d884f92089053e0b78624829334b448d41439d42274a096cea111bd031669689be80c70fac74b85af1f3206540318ff7097208d2031c40100c6031468241299d6e3bec062805c815f00f4057411787ee03f67bb8e1a81b31afc20b40459d422232003c0d90812001c02285a11a5a3a84307881681b3036402285b7000e16841038411081e1622003c007008903ee22184a109ea136a059c5b10a16082c250878b01f6165c08e81210a36006a052c1171a01001e00381290ac61f22004c3090c8e0d145ad40078252001c2b6812c800f0524094814303220fac0528efb01fa12ac0ee820b000e39841c583dd0c1d001e1ae81290816002400385db16a22fb40c0870d0e6a1b845f88d7900022f4440282590dea02cc5c841438b3e050a0a4c563025103f60ee859f0ac620a407e81439a5a205a0a0c785074d04ee0c880c91df602340e0809503f904b62b187b48253011408480451e163a842cf86f30b8a19a427288170252000c368869b0c961baa094c6f71f8e000c3ed4117821a1e2a084c5b7080901160228ea11069041619e869e820306d40df808c81bf15f42eb40458a1a011406f40fd96121ed2071c4a109ee)))) (q (q (q (ReplayFast.packedGroup 6 0xb40ac415582960554732423f85c22db20bac21d02ea0d9a0c9c0950035035e1a880d680431404010418b8316064c00d423d85be3b32107c575041d08ee11f824107a5001627e8004841b128c763810f8dee39946d786a3024235da002c3a10009025e09080968177027426f40898ef23c641068779021e08ec11e80890b4e3a7c29088a28113090c2d382450dfe3a7c0448f4f112902262d785030b4e3a7c74a85b90b9e002c2b888b111aa02ec274808915ad091674f884284873a84461423d8dfe0d0c5e7423b8ef2043c1a283ee821f1de478c810e846b289c5d486a4821f1de411a823b11722304420810f0a422282087c2d50dfe043c17a86fb0806233a11ac779047600dc11a423b8b4e35e474f88ba846f3324673846d15a5059e15982330f1d001e0b38006846b224c2d582348137082c1f6809a846b3a7c46d423187621b7a115c21b002e065c0e34223835a06ac4b1421b8436167400b9079043f0dbc005421b8b3a0dbc00b835f1d4216dc4b941eb8cf63ed20cbc5b506bd05de0018bce826706b40d58856813316ec099404187962dc2018c2e3032d00860908098802f005c0208031002e01040108ddb1a5a000c463404184460e242b68021063614ac6ed8d4d0da21bac37480410c961adc19f868f07962f6c3c68bdd0a7619843168bd30cfe116c7a58438808315b41c486eb09ca192c1404017804208e400b8177008200546bc889c813302640b041778042101c2db8017008205dc275860f1e1620f20bbc59d0b85005e0bb8017008200540f540178b3a005a0cbc3ff1b3d02e61a08127043d0106020802106822eea020c04100420f241a08003032d01060108341024e141c0b0815f04363c9c7928041017108960938f26844740a4010421f8a0e3c020cbc1270a0e065c34182b10d45065e0938507032d086e09380f08433139c275886a82073a8444440dd81ba040a107c50109b9079e33b8fe2812f025c0b040698ada15ac77a4021804201a4107859f0ada079c2e0420f8042083675088da804312ac01041ff87d23aea0f2c5550ec5074e00a800a83a30ffc30541c9857a2e6a0ddc31b0f2d069e1fb822c833f07742ee40218042139c0cf8069034e0d8c0a141a780d2067c01084eb09ca034408682d703623c9446880d1088633c468b81c50b22043416b81a7037607246bc8ea1129107261a283ed01e608946a985510dae1b4c047803d207506ee75088f0834f167463e8ea71f1e25240e9895a833f0084273819f1d4223520cfc02109ca01a4068810d05ae067a034c8d100ae01a40854183830608ba010c59f1e8a00841c4819f9d42228a078c50101a1015e20481250a0e18ac37e4021a0f2234401040318b36236a010c069002a1bdc3d386d300ae0d7460384ff18522f3c07883490d2e067c6118293183a0084330862d0c02098c33e8ba30f02358412a8257160200c41728c6b152901a600183c91776000c00a834905261a5434c868f0792069c034810703762f645ed8bdd15da180426281c905462e3a034c0150d32069c6d78cf1079201a41a482930d2a3fdc1ea86fd1eba023c2ff81c997b22f545ee8fc5174d069e22186990d2a16ec6f781d10d960f240d38ca880d3000c34c84e11a9603441e48069174e2f545ee831f0e36086a0d3c4eb09da277475489fe815f0b74057419d90b62154628884883373ca420a41978d461a8427086150886112432e40af850a17e41ac8287015d063635f895a817b29bc05e839a82e70f8c0b986a882df110c72d406b839201aa095ce69062903e67648d8281d72d24045819a80d30f24594403b88ee11ac55e4015802a00ec034800300ff1bdc03ac53b008501a601d801502de01d42ba812b17e20d74175852b0dee14ec36986d70a7e30a45fd807f16fa18d41338069088203ac5d1407582de23440f2834e802b05bc60980f9002a063422a807481f3005407c8c1302df000c01d412b885a188c0d34015825600542d0814f00763d3c10b80cf02ca19e4500800309f2010c2668e130d35059674f896c826f158c47882cd121d00562cf801501f604da00ac0150256059427588ef073224b20b2c5c30b8a16dc1684137802a04dc2cd892909da04d42e24137802a04d42e285c109da16dc476812b80ca00ea082c56b12cd02a671483128087128427c84da807700ec07d80a90076005427c86790942234470d84db0892112c6bf81051df2022c5a484cd033a38a410c831307aa0d0c02186fd078e14ec2a381fb025504163398d4d080e0cf404784a50cb21d5a054c03b01f63f4c01d405787922f8a01dc6cb007630b443d80150152015a074c57501d102a6085803b807602a40b2855300ea0632054c0150076015e4688057088613fc270810d00ea15d41e48bd509d602a416b896d18a2256203ac4ff1a2e12a42c8844319e213846ef87010da61b5c0478075007a195c082813680af167c02b819682571b2c0cc83c9039a2d3c5ef856d0a4a1b04464403b8b7600542d9859f041a1c942048fc702561b4c36b807f0a8200ec0b781fe807713fc32b82370a7e00ec215849682df3f1c36b86d300fe23446a882a108aa05ba0cbc9df0de105be2dd8581079207340cb816e8387083c4e840bd838602f210cce291d920c5a0f8c3c52081026e16e83e6802b07c422a809b07da005410c81650322) (ReplayFast.packedGroup 6 0xbc7858ea113c900e62cf8d2d12b100be01c80450b62082c0b2802f00720552017ce3711a214647b5802e807301147c383d908a6062483780f509f63b3408880930071011606885b701e20112068c16501ba04ec4a080ff01a103760b280dd01a204ec2d08cfb03390376022862901b903c60868d0081bb03440b2813b01ba03c44a080ff98a22522078c16501e2081c67b8c5112a20fd408080fe81e316840b2813b1d3e256a06ec12700890346022810d05ae059409d8f0b11d101160b281070b4201140a78e1b01ba085a022c1070b4203c408985b71c36052443685c309ca08640688044829303c470d8107027605240b3404586de01120b3cf8f10f105267c78cf702fa2222089c10701e2044a083c16501e204ec70d81070292059c3b88f0b122d059e47780dd09d62c04575869915e50526078813b1e162132089c16502762154628885a82030d8412540f181e204040a48f0b0276044c4d041499e16040409d8e1b02263e3c4f241138ac6312a080cf0b1c360fdc2db81130276246448b85b70292079448a820f123503c60b28e1b01e204040b340f182ca0b4470d816511de23c42e281e509ce23cc07888ec82033144080894882cf04ec4a089591f1e23a202cd06f1f1206cc02c805c82cb3c2c03241558046002a09dc35d034a01d42cf855b06ba06941a58074826f0fec4d340318ab63742003c209045e08ec003401b878a0fac1a8836d00622acc1c8801a814b0f04052413583163f7206ec0dd0402251a018c211006103de1ae81a501ed04ce099883a825b0acc0b382330a4e173208ac45d19c104160e58fe88207098417d85ec81f306bc45540f780ca01d407b80f90a56045408440f983ca228a07bc19700e902160b0815f012a0212046c007045900be25084f900863be4224802f1ea101fe04f819280eb01fc005807500ca023407b810301f216dc0828d7904a62422082cd1d1df6000c0aa8bce8207002c644894b01f30d1428380031e3e1a8207bc21b0259023603f8075038d01fe03f806100ea040c04680f9020a16746e8850707fa16dc0c1856b0ac604d47c789ac811b005c07b801701920234082c59d059a37446bc837a820701fc03a85b700c23a5408183fd021208bc08680f10ac615ac4ff40f9820a074a07bcf8303a501fe032807501ee167c03f80f9020b0d1428380030dee1e9c35086d3007903e60b28c8911ce3a744a440f7802e032403f808d9a3a3bec04685070242112c72d407f8b3e00540d88165191213ac0c885c480eb01d403f806081330b5477740398b6200e407a80f880ff0ff42db80fc80eb019403a40718a2203dc1a2807104cd01d603a89730b363a7a03ac59f027601d406481e300fe064437881370ff6026409a8cf70a4a041209bccfb026d078e27c81d304ce02662ba809880ff000c03f41918ac6252209dcb0900eb348c03a409989f60262059c3eb0165026622180ad0f161264090811d013104067c7896c80c301840654071815a01c2052c35107d6064477d810101850266214801a80c3019404c81e30b6e167c1fb8ea119ea08bc084806103ba243c406800680c3156c2a98ea113a604ec0e989971af202941be400780c2001c10a40a58b6e15ac2b180a513910266032824306c6078a03fc07f182501d600186f7013201d460942758e4a10247e68cf91f8d019683c8064849b144407b83350499099e07b86791ea61762129c5a10d121bcc25885c281973a844de406580ca032c0dec87b01fd032e12980cb0812115470086fd0016068436885b50ab614d41b740cb8196008c0de800a843f156c20241bd802e03ec2d883948197019413380cb0b8a13b427581bd122a245c2cf80fb043d06f62e284eb09da168467d8f7f133a267c07d800a8197154c2ad856b001606f406589151e622672133c0650b76102470086fd20ee099c115856d008637bc5eb426791223cc445b425f8ab63df2129c02303a5093628880f70cf2184c2ec415b869a056c1b2424b8b5629c4177821682b71bbc1e9411189f63b34122815a816716c4059405f9f660d1c02f8ea91325017e1338511068e0d14125825304be1a5413a805f1d5226e202fc8d10806099c2888347068a094c126811100be09f417980cf099a1bf46e286d1075640743738c3d05322a7213ac6950682099c2888347078e09d40a68e1a84bf3b5c12f427d86823aa44ea425f84960d14754825f049a26e212fc2670a220d1c1a28253078e3172125c6691a3d017e1a38341061229bc09c8c5d18ae2a645ca825f18a61a3c53d805f02962c1412584ee84df00ec137407780ee138213dc3d71d1d09e6008800d03b509d61368308807709d401d823684eb11942388473158109c6569813108be2b1a137c2db15a109b653780a109c1097e12f8b9484cf0d1413389a504d335e44f442678efa091a131c347078d097e62b84f318a5096e33683b684b315ec5e1824f83ba093a12bc0ad1ea9030e0fd80ab018509561a082ce84a7372c82f411b82363cda088cb3b0221094628386a2816702cc291424f8abe05020acc1270e7502ce07a84a109f602cc267412582b2027c092412f815a04ba125cb9509623162124c32d1a59035e1e080d6848f3aa450442458242006a120c1270373140412541599eea1e0c1ef81b3037201740168ecc824b1e0c09281b30372)) (q (ReplayFast.packedGroup 6 0xc4b2412d8006257a094c0031199048e00189ee823f000c44c4119800626aa08bc0031299044e00189b88223000c4ca41098006260a07ec00312f503de001893e81e3000c4c240e980062472072c00312650366001899281af000c48040d580062642068c0031319033600188468197000c4eb40c78006272a062cea1124103060cf8b4e817b19c404740b187ca0cca057c3d516b901ce039844c81270d0c1f483c5206e05c406a865506aa00f2036c0ab02a636e2017c003015e00bc03689ee805f02bc01780931a5e3e3c28689e68127024c48d40af805e02bc83c80b11a5e000c75489328163000c4af891d07ee3e3c4f4817f1f6102be83c802f015e1bfc83540af816202bc2868f8f12b102be37f86cb015d02c62868d79122d024e754893080db34bc49a402f805e34bc001806d12160934124406d8a0a01b47548906810f3a84003406d8dfe0d14106402f800601b44d189ef068a145c37f8731005e1b2c4f580c5046a279c20b89e080db000c043806d00be2694058895f0246343c392811101ca276c0868983078e024a058cea10b720774003c3f70b56001c0d3406da0f201b203bc34500ed01b637f8517005e1b2c28680af1282255c4ad806d12b20d1420e823519ad02be1fd8c2d0d7e05b44ec40878006247448183450a2e1bfc398802f046a1b2c48c891701b2245203bc02d02c5012e015804a80db1b040c6404b80da012c34a8076809701640258015001623441e382bf00ef000c80e90608097000c82d80030036016400a800b08aa407404386cb00ee012c001901d0d962a4460c8bcb08ea1a646014087800640743658c2d00b2005400580870aea07b40f980b1078e40a436d80bd1e0a09ec11040878006016400a800b203a15d404386cb078e0a4c05780c11a9a151c27f849c81830054005845501d102be00a800b0aea006c0ee844f16f22a4460c80af1b962e7c30386670e2e1dcc328862d184902be222849e810f000c80e86cb002a002c02c801b00ef0f0c8148349179501b6001905a80b3000c365901d17bd012e00189af13c627d47d0804a807709bc01d8059046e11a4667405988ea0992027cd4b00ee355a018c6bf0d82260200dc01b005716bc00a8ebf0015008e3648677168d006e00a800b00061b2c80e81e0802b008c11c80151e2a00ac011804f0036035a017c5770ec100560118f19005e0054011823900610056001802f004608e44af85b9002a2694680810d1c3609a200ac0150045012e378858702b500be011804b00b2000c01785b9022d012e360802b009635e400182468097000c1c989b48057008c295802a8047008c025806d1e2a032a036c04b0a42012c011806d1e2a1f4c078406d80963c54011806d0a1a21e2036c04b1e2a008c0368d7910d101b60258f15004633f443c887b0725012e00180230096039401388768097000c0368d0f054210243928e010a56082c05783eb16123bec0948de71b6a09d437e816900960614794863f0c8a244c16c89790692021c0968a97131902be001806d0046063c4d28d79018227a2036c0231d42000c03640278006009a036c06d004e026e001888e80db000c43e87d312bd019600189ec80c3031c77d404f8006009c42e83fb10fd00c600189db07f6257a011c0230a42008c0018e010342343c20480c10dfa1b4468a877d13f1008e0248003004600be75489748047000c2dc80171d523a544ea401780063a84447401587da033419e83ff015e03da001c13b1e16019400a800302b23c2c03080f1002a16dc1fa80fd000500567858017002a227c0688023001615b408440158b6e0fdc036800b01fa005200bcf0b005e005c19e8d4f021a0b5c078402b84160fb4015809a802f3c2c030802f03a616d400b8031059a097c474403190aa00c442640179e16018401781d3037a33f4166804f12b1005600b8015005d04262dd88d1039a03ec2c0402b880e03dc0158d4c80a7014c37e40f7867a34fa03ac255024e0b2201cc3410a0e095409384e1037237c2001c00301ee005c0688195007201b62db821e8073000c83c80d101ee3c2c44f4003805e00e4001833b0481017600f81128007017400140318b4200c2001c00300ca01b403a80f19d42256a001cd2f0005016e01f823f0d3e195c02d406d80da000a01cc02f1da600e402ec5b7000616840ee8f0b00c20ff40d38ea1000d00e601c80030b423c2c032895706de01d201cc02f1da600e403a8559000500e62b5805d005e042407880388213000c2d0856b1ba100e61bc84e70071017601783450e4a380408f811903660174016809f109e058a001c02f068a000c050c02919e5000e0178345021214540568163020e04940dc810d05ae00bc78588e903e2000c05088e50d420c345504109805e0d1483c80710b3e04240a38d2d02ee2452084c8ef044e04220a3c02f0a0e0d142738bc082270f140c581fe822302ac1a281230e4a38042048d0f023e04640d9805d1fce00b412e833507460b2a083c507068a0b740938f1d028e0ffc780410181ba091207fc257004200b204cc3f9013103c628882668077154c01d406980d215ba052cf830149039603089c080eb0d7403a40dd81ca08f2068c1dd0455004e719801280570f8c015400985260022049c38f0375011613c81fa805f00bc785813b1d422682017cd790276) (ReplayFast.packedGroup 6 0x234029809311a201fc0c88c7d021501fe283805f14e23db433480cf0d3e058c0af8e87021a14247d8815480a702342d583e90126017c2018a71042e19a4067831503ce0b84029401f89f6025403f801f023a021203fc18b018606d4048807f02c5030e1e0835103f6030c05583d504b5026e365809b03322daa08bcad701ba337a08ace9f02d1038620480e102233a840b440e78b561bcc3348217019e0bc426680e7171903060cc80c0802b0054005402b97fe00ac5f3410f959a035c56a40c597d60314604401b87da006c079817481cb3a840bb40db9d4226c2054c5051cca3aaa01acb1f09c2120c01a4049815201240b840a991e202a44b6873702e102a604c8f4f10b5026604c8171006e23c42d583450dfe1bcc33481a0813325240b8803711e20bac054850d12d9017e750834720f20d1408980d900be0d040b280031af205dc06d816702fe026206dc171021605a405280e500d6036c0c6410b91a20352083c155022e01ac01e40fd823205541fd811681ef05c40b38fa9031903560b880cd9ef60632065c0cb01fe042c5fe40cb97d203345f340c5818a2ffa023cc1317e2042c60e402986fe13f40b74027804e0f040f9804711a200bc014845301fa35e406a4047804e23440408027078207e406586cb032e33bc6fb804719c6334c06b850719d9020608380f70319009e0138017017206940138017015a020408a8111021d04567508164822309dc065829e821f3a840b34027804e0f1a015c46f0055042e235802a820f159c015410188d200aa07fc467005503de2ae802a81e3118c01540ef88ba00aa074c45b0055037622b802a81af114401540d188ea00aa066c4710055032e327802a80b713fc02d405d9cd60172007cddb001d01d6283807481430d14050404b8272012a064c507021d031e37f86f6818b119401540718d7a01c46188ae0817f08140ec8088807700ec24f802a812b02543a940bd804e084c0ee809b1a4102a67c78948812f0664365819701362d9a038c13f027a29da02cc49d00e200aa00ec49b003a00ae02c850d00b200ac29081428057032402c80c5018e02a40158089017a022405f80590dfe025c75089c8818f031c064c0c51d42220a063cf4f1d4227fa035c207047616ac6978f7b00d60e5a062c0c500b23a844d680371af202a439b89fe818b0d141f78058817f3c6402c40bd9ef6002a04dc09b023e04a40be81688137067c04d80e8812f1be47ed809681533a8449440979d4227c2049c027002d023675080e480e301c4049808d012e2b2203bc077044627da053c6411e45015e2818daf1bb9015622a80570a5623440cb86cb0792042c65b80a7089e110c6538c950d1e32d4330863500aa10e2053c58100d232ba04dc17900c9015e22a8fc700ae1b4401380cd192e026a04fccb1195612c458a40978126116c56c400f9dae003a049c071011a11c422c8aca811b11d4239811480e309c4098847708c2336a00ec071003a17cc2e440879bfa34ea03bc223035225ba038c01d00e211a42288aca80e32b0422e8cc080df16342ea406d8b1a1742028cf1500a20222035c5b90119017651380a8807b3a8448340338aee02fa016c55702d100962bd824f0047065c0d14021868e0d4413f8f8d03a240a41188331004a3f72009c013068a0284017834500d60084283809302c2025c02e81008043141c01083e9068a04940358013004601c406e816102c6049c09080ef005a062c33181fb070606d46b18765006600f46458647190e11446f28469155500ce06380d1204a0622010c3e9068a01ac011807101ba04e42278501004203fc12b818b00220d4c1c383831b5a0c346458c87192205740198a8080d702b4055809501ba00a4009802f00de0fa4011809f0cc60e1c7ee85070af23ca4226865d0a62016675081828027008c06e806b025e016403f80c900be004a02cc0dd004601ac0fd83450a0e0584090818b00b101ae1a280dd028a027c0778eb48047041c1a280a1004600bc1e08125078a00f4283876506ba01c40ee806b027603140c985b9010d01ae035814f0196052413b868914e212c463a406b87f63a840b8403d822203dc1fd80f08047008c0e081ed036e00b417b4023868a008c038850702c6058407780f3024e048403b8a3b0192146c03681f71e1201ac36581970b66070c0c084a71b66029c34f803d05763782053c0f30cee0c3405382830596344c06b406d8046141c0b0812100ee28ec0b180f300e207f428d81f70b66061a01ec51b1e1205cc1eb8310804703740568095013e02ac03f8e3103f2032428d8f0902e6152c02f83d706b61124036803d02561a7a009c0dd00fe027c0a2851b015602540098f0902e60f5c1ad8023035d004e06e8071005216cc0a980950156004c05e869f0c2e06be0cb8bde817b19dc05e415381ba01fc28d809f028a01b40fa854b09a6070a036c1530a36027c04a8f0902e60f5c0368314834f16ac2d180e4834b3a8406c41a18a0e1a82001c0032069067e001903c80bf000c02f4089800602220cec0032019065e001901c832b000c7d04193800627f20c8c003114d063e00188be831b000c5064189800627d20c1c003140505de0018a0882e3000c4ba4169800623820b3c00313f5059600189d482ab000c4dd414f800624d20a4c0031415051e00189708277))) (q (q (ReplayFast.packedGroup 6 0x1160378002807f05b4001403d81be000a01dc0b5000500e62908002806f3c64001402f8946000a016c447000500a62868002804f15cc00140258ae2000a011c5770005008637f8002803f175c001401d8b5a000a00dcf63000500160028002802f1b2c0ea887b02662e1a00ac5d50005004e02c801c8013140c27f80088007006c0018013002a01fa009c01b000600b42bd80128013006c2bc80090006004e04980228013006c0404003802e006c00486fd0806353400180288013004c0048507000e006c0128027003e082c1f5802f00421a7a017c5071c2a196c0c28075005e06fc393401f804e004c283801b003e401c7fa803702b207ac03a4037811a004c00b801b003e069c0138507000e03f453882170cd2033c178869f00d62e3432d8f52804f006c00b8027003e0654014cea101ed009e0038507004e1a7c30b80251c2a004c004801b04160fac0c283e3020a00a480380b900c20f2a014c009000e006c00b80a50af600b40888ca30d7e0352013c0130012141c003801b0cd228ec01383eb004300a40f780210cca00be1748fcd1cf900a68038ff50cf6128402185b100cd0096009800700360f8420186f5200e3fd401281a10cf618fc33484a100f616c4013ca71011900260038027005200243658197192900a600d801702223a840668098804f006c01381970af600b404d4027803600ba004c029032e004c00d86cb004e141c003816301ea00241e1865b000e058c01c869f014609cc02782ca8053009c28381970026006c365800702c603b4135803904da0a0c0848ea901b1009e05680ab004d009600382508027006c00b8025002606740ea8029006e0232016c24f005a050201bc57b19fa2ddc12780888053004c00d857b002e00940ea819d0b562ddc1278114804b007c0798007003602842bd850700b633f401f805d00d2186c072401b80360094046802901263a840898d79016605da014c093005219a433c8ef701c900a600380f303ce0fac18a80af05c2023c37e40259d42006c1098093000e007c2d5801702ce085c53880cf0cd200940b480130a0e044c04882f102ee2e3426680fb1c51009604c83f7000e06a4114810d07e1006e4688053002e00940888065032e0654754804902ce082400d815b022500960cb86cb03ba077c5ef40178052073c83c8093002e00940704029a0f2005c070809300aa0f242bd824f032e3b2a00bd0790126005c0258064803b045c6664009800e0584041804500f2029c2264007806e00240368063001201b41a28007005231f47c7801d140d00a64db8c7d0079002602f80091daa00a401d800900be145c81f84430d2a071404a40298076002402f814d005100ee004805f0a2e00ec03b85d10d2a011a01dc00900be145c2eb834700be145c004800703ba1a5403e803a812b00242e9805e8013017c282801d001100ae04a802b150a03fc546402b81a200aa004c00703ba00241a3807c8013017c2b8800701522ea45ac81e90e0e10bc2168a271cd600342f086230012027c05e8ab50f2203c405840bd81a229dc2588ab88013001c1a38341051a00244c7897f02f61b0c5b340a980be15c41a280bd015205445ea8bd115da03fc06b8bd917a6036c34581c905cd02a602f8571015102f602f8571017a02a654180a917a902f60a88bd517a212bc57640b18a7a3292054c10117a101f646883ca80ef184402f402b97d60404015406d800e3dec02f834520f2001c1a3801d006e14ac0ee86ff02da07541e58b89035a01dc4758f8f128500de01b805e800f001c00ec4a100be143c223868f1ec6052c26f4007803a001a02cc05901ae03bc5624059959e0404662404580fa337456a80dd199500760b6805e800f0074044804500be15cc1a28059000e19ac0eb9079068a3a8409b8098800f022402f80450ae6007483c802f06ba071c02885b91d42001c496405994e2034c77b892c80a33a84024401d80be00740288262808b3b1c02f403b817e1c1c01d401d811201b400e8157029a138402f80ad1bd2031a00ed0790112017c03680590aee011428b80a9003a1bfc0584045885e1c1c02240b180be145c1a285d50d3639940518f1a8153017c04480590aee01b434a80b1013a02a2058c05f0d2a015a03ec07d198603bc561407d8202043a02cc06d00be022483c8203017e05ac0ed807d0a2e3ab434a805880db022402f85730a2e3ab434a806d017e00ec002870680db017c2b9806d143d025e0788a88812b00ac544408597e2301c06b8bfa810739ac5ac8162808f2d6402385cb01960312010c50707fe049c12a8f37050a3994041401f804201fc02f801311a200bc0428159003d0216010807f11a200bc20186fd0db21b540098d0f00be021403540919f1e044a042c3c106a2049c5598f1d023602c41ec813480d73a840468003020e3e3c0a3806b029101fe0498065811a34bc029cea100c9008602982390042014c046807f032231f4024407f87ee40a40058f7b1f6205fc0444021804201fc1e6809680ff0894029402180a6024c02f90291da60234010807f0112063c28880e680430efc071827f147e3bb4081802080ff08e40468c7d01a9014e029808d0b5601fc696812880ff01fc04680530b562344753812d1ef6048a03fd07b011a005c05e80e080a7024c02980e111a2017c12c40538006) (ReplayFast.packedGroup 4 0x16001800d000e00e40098021006e13fc37d8ed7001e0f5400c868b06920c1c02580050016005c01a830900e20054075821c8033008464c401583aa1b2c0608031002a2e1a006c039001900467fa801a801b001c01f800d004a013c80380110042004c00c8eaf0686006e014867a80330034012804f0022008437d83d507ba00fc009803709fe000c1e580450092137c6a4848101160e1450b86a2800f00840068007019200ba00ac8b301f2226a009c0210026001c0d04013807200840098ed7000600140ea865b0082008427f80470016000c00a8029011100560d58050802700847b7400d89fe00ca001c00300a6003401d4011807e3fd2006c019004e008c0ee8009001a004c0218ba90022016a006c009002a015c0068a431422034402c8a46802b0024015809d0012008400a4019801200840fc8023004e006472e80731bee066a00cc023005a015404240138042004a008c01b01de03445fb400d803a00641e78ec9009a0044006808680b72fcc04b8bfe80b3128405d8042809b12dc51340159cca0052025c30b0d35006e54680e9150d006600d804b009a38842f285e10032147a02bc089004e02da02ac48f16b1014e01380090067008400f40038066000a01ac0350005013e0638002809738e4001404980ae000a023c3b90005)) (q (ReplayFast.packedGroup 1 0xc0108005003e00f4000853b00910016001800d09fe00840238005007e0f22002c013000e013c0108ed7000a0d0c8038010800f001432d80211f2d) (ReplayFast.packedGroup 0 0x1082910012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27622 : (runProg 6 (evenMask 217) (s27622,get4 s27622 0) p27622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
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
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h16 h24 h28 h32 h60 h62 h64 h80 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u96 := (R u32 Z1606 32)
  have u160 := (R (R u32 (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) 32) u64 64)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u136 := (R Z3395 u211 211)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s27622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4336,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z615,Z5756,Z615,Z615⟩,⟨(R u93 Z1591 93),(R (R Z7463 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2523 49)⟩,⟨⟨Z141,Z4859,Z141,Z141⟩,⟨Z968,(R (R (R Z6781 u16 16) u24 24) u80 80),Z968,Z968⟩,⟨Z1852,(R Z7585 u28 28),Z1852,Z1852⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z294,Z5083,Z294,Z294⟩,⟨Z1131,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1131,Z1131⟩,(R u103 Z2063 103),Z3317⟩,⟨⟨Z481,(R Z5345 u106 106),Z481,Z481⟩,⟨Z1353,(R Z7308 u24 24),Z1353,Z1353⟩,(R (R Z2294 u106 106) u124 124),Z3820⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4564 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z720 u80 80),(R (R Z6042 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1735,(R (R Z7481 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2555 113)⟩,⟨⟨Z179,Z4928,Z179,Z179⟩,⟨(R (R (R Z1015 u24 24) u28 28) u148 148),(R Z6806 u24 24),(R (R (R Z1015 u24 24) u28 28) u148 148),(R (R (R Z1015 u24 24) u28 28) u148 148)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7667 u24 24),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u120 (R Z2890 u119 119) 120)⟩,⟨⟨(R u103 Z333 103),(R Z5131 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R Z1169 u24 24) u151 151),Z7054,(R (R Z1169 u24 24) u151 151),(R (R Z1169 u24 24) u151 151)⟩,Z2150,Z3385⟩,⟨⟨Z512,(R Z5436 u106 106),Z512,Z512⟩,⟨Z1390,(R (R Z7409 u16 16) u80 80),Z1390,Z1390⟩,(R u45 Z2333 45),(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4742,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z6310 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1791 u39 39),(R Z7500 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u1 Z195 1),Z4970,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1033,Z6842,Z1033,Z1033⟩,⟨Z1967,Z7735,Z1967,Z1967⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z366,Z5209,Z366,Z366⟩,⟨(R u120 Z1237 120),Z7092,(R u120 Z1237 120),(R u120 Z1237 120)⟩,Z2229,Z3506⟩,⟨⟨Z547,Z5516,Z547,Z547⟩,⟨Z1442,(R (R (R Z7426 u16 16) u24 24) u80 80),Z1442,Z1442⟩,(R (R (R Z2458 u16 16) u64 64) u176 176),Z4134⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4785,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z923,Z6430,Z923,Z923⟩,⟨Z1827,Z7524,Z1827,Z1827⟩,(R u49 Z2682 49)⟩,⟨⟨Z273,(R Z5037 u106 106),Z273,Z273⟩,⟨(R u93 Z1077 93),(R Z6890 u28 28),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R u103 Z2028 103) u111 111) u119 119),Z7776,(R (R (R u103 Z2028 103) u111 111) u119 119),(R (R (R u103 Z2028 103) u111 111) u119 119)⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z404 u80 80),Z5248,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1317,(R (R Z7227 u24 24) u28 28),Z1317,Z1317⟩,Z2253,Z3690⟩,⟨⟨Z569,Z5611,Z569,Z569⟩,⟨(R u93 Z1491 93),(R (R (R Z7442 u16 16) u28 28) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2506 113),Z4214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4350,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z5797 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7468 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2527 49)⟩,⟨⟨Z160,(R Z4869 u106 106),Z160,Z160⟩,⟨Z983,(R (R Z6785 u16 16) u80 80),Z983,Z983⟩,⟨Z1856,(R (R Z7634 u24 24) u28 28),Z1856,Z1856⟩,(R u120 Z2878 120)⟩,⟨⟨Z298,Z5096,Z298,Z298⟩,⟨Z1135,Z6950,Z1135,Z1135⟩,(R u120 Z2068 120),Z3321⟩,⟨⟨Z486,(R Z5375 u106 106),Z486,Z486⟩,⟨Z1357,(R (R Z7352 u28 28) u64 64),Z1357,Z1357⟩,(R (R (R u45 Z2312 45) u61 61) u173 173),Z3824⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4595 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z745 u16 16) u143 143),Z6070,(R (R Z745 u16 16) u143 143),(R (R Z745 u16 16) u143 143)⟩,⟨Z1751,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119),Z1751,Z1751⟩,Z2574⟩,⟨⟨Z183,Z4939,Z183,Z183⟩,⟨Z1020,(R (R Z6818 u24 24) u28 28),Z1020,Z1020⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7705 u28 28),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z340,(R Z5150 u106 106),Z340,Z340⟩,⟨Z1179,(R (R (R Z7071 u16 16) u28 28) u80 80),Z1179,Z1179⟩,(R Z2157 u170 170),Z3422⟩,⟨⟨Z518,Z5448,Z518,Z518⟩,⟨Z1394,(R (R Z7414 u16 16) u80 80),Z1394,Z1394⟩,(R u45 Z2338 45),Z4060⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4751,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z6330 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1808 103),(R Z7506 u24 24),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z232 65),(R Z4984 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1037,Z6849,Z1037,Z1037⟩,⟨Z1971,Z7742,Z1971,Z1971⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z380,(R Z5215 u106 106),Z380,Z380⟩,⟨(R Z1248 u96 96),(R Z7122 u28 28),(R Z1248 u96 96),(R Z1248 u96 96)⟩,(R Z2236 u111 111),Z3632⟩,⟨⟨Z554,(R Z5544 u106 106),Z554,Z554⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u119 119),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,Z2472,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4800,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z929,Z6542,Z929,Z929⟩,⟨Z1831,Z7532,Z1831,Z1831⟩,Z2734⟩,⟨⟨Z281,Z5060,Z281,Z281⟩,⟨Z1091,(R (R Z6933 u16 16) u80 80),Z1091,Z1091⟩,⟨Z2043,Z7798,Z2043,Z2043⟩,(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188)⟩,⟨⟨(R u1 Z420 1),Z5271,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1335,Z7272,Z1335,Z1335⟩,(R u60 Z2258 60),Z3767⟩,⟨⟨Z594,Z5620,Z594,Z594⟩,⟨(R u93 Z1531 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2510 113),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4430,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5970 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7472 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2531 49)⟩,⟨⟨Z166,Z4908,Z166,Z166⟩,⟨Z988,(R (R Z6790 u16 16) u80 80),Z988,Z988⟩,⟨Z1860,(R (R Z7638 u24 24) u28 28),Z1860,Z1860⟩,(R u120 Z2882 120)⟩,⟨⟨Z314,Z5109,Z314,Z314⟩,⟨Z1143,(R Z6975 u24 24),Z1143,Z1143⟩,(R u120 Z2072 120),Z3328⟩,⟨⟨Z497,Z5385,Z497,Z497⟩,⟨Z1374,(R (R Z7401 u16 16) u80 80),Z1374,Z1374⟩,(R u109 Z2322 109),Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4651 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z767,(R (R Z6110 u16 16) u80 80),Z767,Z767⟩,⟨Z1761,(R Z7489 u24 24),Z1761,Z1761⟩,(R u49 Z2579 49)⟩,⟨⟨Z187,(R Z4945 u106 106),Z187,Z187⟩,⟨Z1024,(R Z6826 u24 24),Z1024,Z1024⟩,⟨Z1940,(R Z7718 u28 28),Z1940,Z1940⟩,(R u113 Z2933 113)⟩,⟨⟨(R u103 Z344 103),(R Z5172 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1197 u119 119),(R (R Z7076 u16 16) u80 80),(R Z1197 u119 119),(R Z1197 u119 119)⟩,Z2199,Z3489⟩,⟨⟨Z536,(R Z5474 u106 106),Z536,Z536⟩,⟨Z1402,(R (R Z7418 u16 16) u80 80),Z1402,Z1402⟩,(R u109 Z2364 109),Z4086⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4769,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z904,(R (R Z6342 u16 16) u80 80),Z904,Z904⟩,⟨Z1819,(R (R Z7511 u24 24) u64 64),Z1819,Z1819⟩,(R Z2651 u56 56)⟩,⟨⟨Z249,Z4997,Z249,Z249⟩,⟨Z1041,Z6856,Z1041,Z1041⟩,⟨Z1976,Z7749,Z1976,Z1976⟩,Z2999⟩,⟨⟨Z391,(R Z5228 u106 106),Z391,Z391⟩,⟨(R u93 Z1281 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2241 u111 111),Z3641⟩,⟨⟨Z559,Z5554,Z559,Z559⟩,⟨(R u29 Z1477 29),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2483 u80 80) u111 111),Z4170⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z933,Z6630,Z933,Z933⟩,⟨Z1835,(R Z7556 u64 64),Z1835,Z1835⟩,(R u120 Z2764 120)⟩,⟨⟨Z286,(R Z5066 u106 106),Z286,Z286⟩,⟨Z1114,(R (R Z6937 u16 16) u80 80),Z1114,Z1114⟩,(R (R Z2053 u39 39) u56 56),(R (R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64) u190 190)⟩,⟨⟨(R u65 Z447 65),Z5280,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,(R (R (R Z7296 u16 16) u28 28) u80 80),Z1344,Z1344⟩,Z2273,Z3795⟩,⟨⟨Z601,(R Z5665 u106 106),Z601,Z601⟩,⟨Z1553,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1553,Z1553⟩,(R u113 Z2514 113),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4450,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z714,Z6006,Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7476 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2551 113)⟩,⟨⟨Z174,Z4916,Z174,Z174⟩,⟨Z999,(R Z6795 u28 28),Z999,Z999⟩,⟨Z1866,(R (R (R Z7642 u24 24) u28 28) u64 64),Z1866,Z1866⟩,(R u120 Z2886 120)⟩,⟨⟨Z328,(R Z5120 u106 106),Z328,Z328⟩,⟨Z1147,Z7009,Z1147,Z1147⟩,(R u109 Z2121 109),Z3359⟩,⟨⟨(R Z508 u106 106),Z5425,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R (R Z1384 u28 28) u155 155),(R (R Z7405 u16 16) u80 80),(R (R Z1384 u28 28) u155 155),(R (R Z1384 u28 28) u155 155)⟩,Z2329,Z3994⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4674,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R (R Z6301 u16 16) u24 24) u80 80),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1786 u39 39),Z7494,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u49 Z2589 49)⟩,⟨⟨Z191,Z4957,Z191,Z191⟩,⟨Z1029,(R Z6834 u28 28),Z1029,Z1029⟩,⟨Z1960,(R (R Z7731 u28 28) u64 64),Z1960,Z1960⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z353,Z5198,Z353,Z353⟩,⟨Z1228,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1228,Z1228⟩,Z2219,Z3498⟩,⟨⟨Z543,(R Z5489 u106 106),Z543,Z543⟩,⟨Z1408,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1408,Z1408⟩,(R u45 Z2395 45),Z4102⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4775,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z908,Z6378,Z908,Z908⟩,⟨Z1823,(R Z7517 u28 28),Z1823,Z1823⟩,(R u120 Z2667 120)⟩,⟨⟨Z261,Z5016,Z261,Z261⟩,⟨(R u29 Z1057 29),Z6863,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2016 103),Z7769,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z400 u80 80),Z5238,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1293 93),(R Z7203 u24 24),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2247,Z3647⟩,⟨⟨Z563,(R Z5591 u106 106),Z563,Z563⟩,⟨(R u93 Z1486 93),(R (R (R Z7438 u16 16) u28 28) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2490 49),Z4198⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z959,(R (R Z6733 u16 16) u80 80),Z959,Z959⟩,⟨Z1845,(R Z7572 u24 24),Z1845,Z1845⟩,(R u120 Z2776 120)⟩,⟨⟨Z290,Z5078,Z290,Z290⟩,⟨Z1124,(R (R Z6941 u16 16) u80 80),Z1124,Z1124⟩,(R u120 (R u103 Z2059 103) 120),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z472,Z5318,Z472,Z472⟩,⟨Z1348,(R (R Z7304 u16 16) u80 80),Z1348,Z1348⟩,(R (R Z2289 u106 106) u124 124),Z3811⟩,⟨⟨Z611,Z5675,Z611,Z611⟩,⟨(R u29 Z1564 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2518 113),Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4342 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z616 u80 80),(R Z5769 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7465 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2524 49)⟩,⟨⟨Z152,(R Z4861 u106 106),Z152,Z152⟩,⟨Z969,(R (R (R Z6782 u16 16) u28 28) u80 80),Z969,Z969⟩,⟨Z1853,Z7612,Z1853,Z1853⟩,(R (R (R Z2811 u39 39) u56 56) u63 63)⟩,⟨⟨Z295,Z5089,Z295,Z295⟩,⟨Z1132,Z6946,Z1132,Z1132⟩,(R u120 (R u103 Z2064 103) 120),Z3318⟩,⟨⟨Z482,Z5347,Z482,Z482⟩,⟨Z1354,Z7310,Z1354,Z1354⟩,(R u45 Z2297 45),Z3821⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4567,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z721 u80 80),Z6046,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1736,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1736,Z1736⟩,(R u113 Z2556 113)⟩,⟨⟨Z180,(R Z4930 u106 106),Z180,Z180⟩,⟨Z1016,(R Z6807 u28 28),Z1016,Z1016⟩,⟨(R u109 Z1905 109),(R Z7670 u24 24),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 (R Z2891 u119 119) 120)⟩,⟨⟨Z334,Z5132,Z334,Z334⟩,⟨(R (R Z1172 u24 24) u151 151),(R (R Z7068 u16 16) u80 80),(R (R Z1172 u24 24) u151 151),(R (R Z1172 u24 24) u151 151)⟩,Z2151,Z3413⟩,⟨⟨Z513,Z5437,Z513,Z513⟩,⟨Z1391,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1391,Z1391⟩,(R u62 (R u45 Z2335 45) 62),Z4050⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4744 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z6318 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1796 103),(R Z7502 u24 24),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u1 Z200 1),(R Z4972 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1034,Z6845,Z1034,Z1034⟩,⟨Z1968,Z7738,Z1968,Z1968⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R (R Z374 u16 16) u24 24) u136 136),Z5210,(R (R (R Z374 u16 16) u24 24) u136 136),(R (R (R Z374 u16 16) u24 24) u136 136)⟩,⟨(R u120 Z1240 120),Z7093,(R u120 Z1240 120),(R u120 Z1240 120)⟩,Z2230,Z3525⟩,⟨⟨Z548,Z5522,Z548,Z548⟩,⟨Z1447,(R (R (R Z7427 u16 16) u24 24) u80 80),Z1447,Z1447⟩,(R (R (R Z2459 u16 16) u64 64) u176 176),Z4138⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4789,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z924,(R (R Z6449 u24 24) u28 28),Z924,Z924⟩,⟨Z1828,Z7525,Z1828,Z1828⟩,(R u49 Z2688 49)⟩,⟨⟨Z275,Z5042,Z275,Z275⟩,⟨(R u93 Z1082 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),Z7779,(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z405 u80 80),Z5249,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1327,(R Z7231 u24 24),Z1327,Z1327⟩,(R u60 Z2254 60),Z3691⟩,⟨⟨Z574,Z5612,Z574,Z574⟩,⟨(R u93 Z1493 93),(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2507 113),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4386,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5802,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7469 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2528 49)⟩,⟨⟨Z163,Z4871,Z163,Z163⟩,⟨Z984,(R (R Z6786 u16 16) u80 80),Z984,Z984⟩,⟨Z1857,(R (R Z7635 u24 24) u28 28),Z1857,Z1857⟩,(R u120 Z2879 120)⟩,⟨⟨Z299,Z5097,Z299,Z299⟩,⟨Z1137,Z6952,Z1137,Z1137⟩,Z2069,Z3323⟩,⟨⟨Z488,Z5376,Z488,Z488⟩,⟨Z1358,(R (R Z7398 u16 16) u80 80),Z1358,Z1358⟩,(R u109 Z2314 109),Z3825⟩⟩,⟨⟨⟨Z35,(R Z4596 u106 106),Z35,Z35⟩,⟨(R (R Z746 u16 16) u143 143),Z6078,(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,⟨Z1754,(R (R Z7486 u16 16) u80 80),Z1754,Z1754⟩,Z2575⟩,⟨⟨Z184,Z4940,Z184,Z184⟩,⟨Z1021,(R Z6820 u24 24),Z1021,Z1021⟩,⟨Z1924,(R Z7706 u28 28),Z1924,Z1924⟩,(R u113 Z2921 113)⟩,⟨⟨(R u103 Z341 103),Z5152,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1180,(R (R Z7073 u16 16) u80 80),Z1180,Z1180⟩,Z2189,Z3424⟩,⟨⟨Z519,Z5449,Z519,Z519⟩,⟨Z1395,(R (R Z7415 u16 16) u80 80),Z1395,Z1395⟩,(R u62 (R u45 Z2339 45) 62),Z4062⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4752,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,(R (R (R Z6334 u16 16) u80 80) u119 119),Z883,Z883⟩,⟨(R u103 Z1809 103),(R (R Z7508 u24 24) u119 119),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2628⟩,⟨⟨(R u65 Z233 65),Z4985,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1038,Z6850,Z1038,Z1038⟩,⟨Z1972,Z7745,Z1972,Z1972⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z382,Z5216,Z382,Z382⟩,⟨Z1254,(R (R Z7188 u16 16) u80 80),Z1254,Z1254⟩,(R Z2237 u111 111),Z3633⟩,⟨⟨Z555,Z5546,Z555,Z555⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R (R Z7431 u16 16) u24 24) u80 80),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,Z2475,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4803,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z930,Z6546,Z930,Z930⟩,⟨Z1832,Z7533,Z1832,Z1832⟩,(R u62 Z2754 62)⟩,⟨⟨Z282,Z5061,Z282,Z282⟩,⟨Z1095,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1095,Z1095⟩,⟨Z2045,(R Z7799 u119 119),Z2045,Z2045⟩,(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188)⟩,⟨⟨(R u65 Z434 65),Z5272,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,Z7275,Z1336,Z1336⟩,(R u60 Z2259 60),Z3773⟩,⟨⟨Z595,(R Z5632 u106 106),Z595,Z595⟩,⟨(R u93 Z1532 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2511 113),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z671,Z5974,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2532 49)⟩,⟨⟨Z167,Z4912,Z167,Z167⟩,⟨Z989,(R (R Z6791 u16 16) u80 80),Z989,Z989⟩,⟨Z1862,(R (R (R Z7639 u24 24) u28 28) u119 119),Z1862,Z1862⟩,(R u120 Z2883 120)⟩,⟨⟨(R Z322 u39 39),Z5110,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1144,(R Z6984 u28 28),Z1144,Z1144⟩,(R u120 Z2073 120),Z3351⟩,⟨⟨Z499,(R Z5398 u106 106),Z499,Z499⟩,⟨Z1380,(R (R Z7402 u16 16) u80 80),Z1380,Z1380⟩,(R u109 Z2324 109),Z3975⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4654 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),(R (R Z6174 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1762 u106 106),(R Z7490 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u49 Z2586 49)⟩,⟨⟨Z188,Z4946,Z188,Z188⟩,⟨Z1025,(R (R Z6828 u24 24) u64 64),Z1025,Z1025⟩,⟨Z1943,(R (R Z7722 u28 28) u64 64),Z1943,Z1943⟩,(R u113 Z2934 113)⟩,⟨⟨(R u103 Z345 103),(R Z5173 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1198 u119 119),(R (R Z7077 u16 16) u80 80),(R Z1198 u119 119),(R Z1198 u119 119)⟩,(R Z2211 u171 171),Z3491⟩,⟨⟨Z539,Z5475,Z539,Z539⟩,⟨Z1404,(R (R (R Z7419 u16 16) u80 80) u119 119),Z1404,Z1404⟩,(R (R Z2381 u106 106) u126 126),(R Z4094 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4770,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z905,(R (R (R Z6346 u16 16) u64 64) u80 80),Z905,Z905⟩,⟨Z1820,(R Z7513 u28 28),Z1820,Z1820⟩,(R u120 Z2660 120)⟩,⟨⟨Z255,Z5012,Z255,Z255⟩,⟨Z1042,Z6857,Z1042,Z1042⟩,⟨(R u103 Z2004 103),Z7751,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u127 Z3037 127)⟩,⟨⟨Z392,Z5229,Z392,Z392⟩,⟨(R u93 Z1286 93),(R (R Z7199 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2242,Z3642⟩,⟨⟨Z560,(R Z5566 u106 106),Z560,Z560⟩,⟨(R (R (R (R u29 Z1483 29) u30 30) u61 61) u157 157),(R (R (R Z7435 u16 16) u28 28) u80 80),(R (R (R (R u29 Z1483 29) u30 30) u61 61) u157 157),(R (R (R (R u29 Z1483 29) u30 30) u61 61) u157 157)⟩,(R (R Z2484 u80 80) u111 111),Z4171⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,Z6654,Z934,Z934⟩,⟨Z1836,(R (R Z7567 u24 24) u28 28),Z1836,Z1836⟩,Z2770⟩,⟨⟨Z287,Z5067,Z287,Z287⟩,⟨(R (R (R Z1116 u24 24) u30 30) u150 150),(R (R Z6938 u16 16) u80 80),(R (R (R Z1116 u24 24) u30 30) u150 150),(R (R (R Z1116 u24 24) u30 30) u150 150)⟩,(R (R Z2055 u39 39) u56 56),(R (R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64) u190 190)⟩,⟨⟨Z455,(R Z5292 u106 106),Z455,Z455⟩,⟨Z1345,(R (R Z7298 u16 16) u80 80),Z1345,Z1345⟩,Z2275,Z3799⟩,⟨⟨Z605,Z5666,Z605,Z605⟩,⟨(R u32 (R u29 Z1554 29) 32),(R (R Z7453 u16 16) u80 80),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,(R u113 Z2515 113),Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4478,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z715,Z6010,Z715,Z715⟩,⟨Z1712,(R (R Z7477 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2552 113)⟩,⟨⟨Z176,Z4921,Z176,Z176⟩,⟨Z1005,Z6799,Z1005,Z1005⟩,⟨Z1867,(R Z7645 u24 24),Z1867,Z1867⟩,(R u120 (R Z2887 u119 119) 120)⟩,⟨⟨Z329,Z5121,Z329,Z329⟩,⟨Z1148,(R Z7015 u64 64),Z1148,Z1148⟩,(R u109 Z2122 109),Z3375⟩,⟨⟨(R Z509 u106 106),Z5426,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R (R Z1385 u28 28) u155 155),(R (R Z7406 u16 16) u80 80),(R (R Z1385 u28 28) u155 155),(R (R Z1385 u28 28) u155 155)⟩,(R u45 Z2330 45),Z3998⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4734,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1787 u39 39),Z7495,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u49 Z2590 49)⟩,⟨⟨Z192,(R Z4959 u106 106),Z192,Z192⟩,⟨Z1030,Z6839,Z1030,Z1030⟩,⟨Z1961,(R (R Z7732 u28 28) u64 64),Z1961,Z1961⟩,(R u62 Z2952 62)⟩,⟨⟨Z354,Z5199,Z354,Z354⟩,⟨Z1230,(R Z7083 u24 24),Z1230,Z1230⟩,Z2223,Z3501⟩,⟨⟨Z544,Z5494,Z544,Z544⟩,⟨Z1409,(R (R (R (R Z7423 u16 16) u24 24) u28 28) u80 80),Z1409,Z1409⟩,Z2435,Z4122⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4777 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z920,Z6382,Z920,Z920⟩,⟨Z1824,(R Z7520 u28 28),Z1824,Z1824⟩,(R u120 Z2673 120)⟩,⟨⟨Z262,(R Z5022 u106 106),Z262,Z262⟩,⟨Z1065,(R Z6868 u64 64),Z1065,Z1065⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),Z7770,(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z401 u80 80),(R Z5240 u106 106),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1299 93),Z7205,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u60 Z2248 60),Z3649⟩,⟨⟨Z564,Z5593,Z564,Z564⟩,⟨(R u93 Z1487 93),(R (R (R Z7439 u16 16) u28 28) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2493 49),Z4203⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4831 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,(R Z6737 u28 28),Z960,Z960⟩,⟨Z1846,(R Z7575 u24 24),Z1846,Z1846⟩,(R Z2785 u126 126)⟩,⟨⟨Z291,Z5079,Z291,Z291⟩,⟨Z1125,(R (R (R Z6942 u16 16) u80 80) u119 119),Z1125,Z1125⟩,(R u103 Z2060 103),(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127)⟩,⟨⟨Z475,Z5322,Z475,Z475⟩,⟨Z1349,(R (R Z7305 u16 16) u80 80),Z1349,Z1349⟩,(R (R Z2291 u106 106) u124 124),Z3813⟩,⟨⟨(R Z612 u80 80),(R Z5688 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2519 113),Z4295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4343 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z617 u80 80),Z5774,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z7466 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2525 49)⟩,⟨⟨Z158,Z4862,Z158,Z158⟩,⟨Z979,(R (R Z6783 u16 16) u80 80),Z979,Z979⟩,⟨Z1854,(R Z7622 u64 64),Z1854,Z1854⟩,(R (R (R Z2812 u39 39) u56 56) u63 63)⟩,⟨⟨Z296,Z5093,Z296,Z296⟩,⟨Z1133,(R Z6948 u28 28),Z1133,Z1133⟩,(R u103 Z2065 103),Z3319⟩,⟨⟨Z483,Z5358,Z483,Z483⟩,⟨Z1355,(R Z7345 u28 28),Z1355,Z1355⟩,(R u45 Z2298 45),Z3822⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z722,Z6050,Z722,Z722⟩,⟨Z1737,(R (R (R Z7483 u16 16) u80 80) u119 119),Z1737,Z1737⟩,(R u113 Z2557 113)⟩,⟨⟨Z181,Z4931,Z181,Z181⟩,⟨Z1017,Z6811,Z1017,Z1017⟩,⟨(R u109 Z1906 109),(R Z7697 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2892 120)⟩,⟨⟨(R u103 Z335 103),Z5133,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1175,(R (R Z7069 u16 16) u80 80),Z1175,Z1175⟩,Z2152,Z3417⟩,⟨⟨Z515,Z5438,Z515,Z515⟩,⟨Z1392,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1392,Z1392⟩,(R u45 Z2336 45),Z4054⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4745,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z6322 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1797 103),(R Z7503 u24 24),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u65 Z221 65),Z4974,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1035,(R Z6847 u64 64),Z1035,Z1035⟩,⟨Z1969,(R Z7740 u64 64),Z1969,Z1969⟩,(R u62 Z2965 62)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u136 136),Z5212,(R (R (R Z377 u16 16) u24 24) u136 136),(R (R (R Z377 u16 16) u24 24) u136 136)⟩,⟨(R u120 Z1243 120),(R (R Z7107 u24 24) u28 28),(R u120 Z1243 120),(R u120 Z1243 120)⟩,Z2231,Z3559⟩,⟨⟨Z550,Z5527,Z550,Z550⟩,⟨Z1453,(R (R (R Z7428 u16 16) u24 24) u80 80),Z1453,Z1453⟩,(R (R (R Z2460 u16 16) u64 64) u176 176),Z4154⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4790,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z926,Z6534,Z926,Z926⟩,⟨Z1829,Z7528,Z1829,Z1829⟩,(R u113 Z2714 113)⟩,⟨⟨Z276,Z5057,Z276,Z276⟩,⟨(R u93 Z1083 93),Z6903,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2030,(R Z7781 u64 64),Z2030,Z2030⟩,(R u60 Z3066 60)⟩,⟨⟨Z406,Z5253,Z406,Z406⟩,⟨(R (R (R Z1329 u28 28) u30 30) u154 154),(R Z7240 u28 28),(R (R (R Z1329 u28 28) u30 30) u154 154),(R (R (R Z1329 u28 28) u30 30) u154 154)⟩,Z2255,Z3694⟩,⟨⟨Z580,(R Z5618 u106 106),Z580,Z580⟩,⟨(R u93 Z1496 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2508 113),Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4393 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z5838 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7470 u16 16) u80 80) u119 119),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2529 49)⟩,⟨⟨Z164,(R Z4883 u106 106),Z164,Z164⟩,⟨Z985,(R (R Z6787 u16 16) u80 80),Z985,Z985⟩,⟨Z1858,(R (R Z7636 u24 24) u28 28),Z1858,Z1858⟩,(R u120 Z2880 120)⟩,⟨⟨Z300,Z5105,Z300,Z300⟩,⟨Z1140,Z6953,Z1140,Z1140⟩,(R u120 Z2070 120),Z3326⟩,⟨⟨Z491,Z5377,Z491,Z491⟩,⟨Z1359,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1359,Z1359⟩,(R u109 Z2315 109),Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4598,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z747 u16 16) u143 143),Z6082,(R (R Z747 u16 16) u143 143),(R (R Z747 u16 16) u143 143)⟩,⟨(R Z1759 u106 106),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u49 Z2576 49)⟩,⟨⟨Z185,Z4942,Z185,Z185⟩,⟨Z1022,(R Z6822 u24 24),Z1022,Z1022⟩,⟨Z1936,(R Z7709 u28 28),Z1936,Z1936⟩,(R u113 Z2927 113)⟩,⟨⟨(R u103 Z342 103),(R Z5158 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1186,(R (R Z7074 u16 16) u80 80),Z1186,Z1186⟩,Z2197,Z3427⟩,⟨⟨Z522,(R Z5466 u106 106),Z522,Z522⟩,⟨Z1396,(R (R Z7416 u16 16) u80 80),Z1396,Z1396⟩,(R u109 Z2357 109),Z4070⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4755,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z894,(R (R Z6338 u16 16) u80 80),Z894,Z894⟩,⟨Z1815,(R Z7509 u24 24),Z1815,Z1815⟩,(R u60 Z2637 60)⟩,⟨⟨Z244,Z4986,Z244,Z244⟩,⟨Z1039,Z6853,Z1039,Z1039⟩,⟨Z1973,(R Z7747 u64 64),Z1973,Z1973⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z385,Z5217,Z385,Z385⟩,⟨(R u29 Z1255 29),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2238 u111 111),Z3635⟩,⟨⟨Z556,(R Z5552 u106 106),Z556,Z556⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R (R Z7432 u16 16) u24 24) u80 80),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,Z2478,Z4166⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4804,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z931,Z6574,Z931,Z931⟩,⟨Z1833,Z7546,Z1833,Z1833⟩,(R Z2757 u56 56)⟩,⟨⟨Z284,Z5063,Z284,Z284⟩,⟨Z1102,(R (R (R Z6935 u16 16) u28 28) u80 80),Z1102,Z1102⟩,⟨Z2048,Z7800,Z2048,Z2048⟩,(R (R (R u62 (R Z3179 u61 61) 62) u64 64) u190 190)⟩,⟨⟨(R u65 Z441 65),(R Z5278 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,(R (R Z7293 u16 16) u80 80),Z1337,Z1337⟩,(R u60 Z2261 60),Z3793⟩,⟨⟨Z599,(R Z5633 u106 106),Z599,Z599⟩,⟨(R u93 Z1534 93),(R (R Z7450 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2512 113),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4442 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u142 142),Z5978,(R (R (R Z694 u16 16) u30 30) u142 142),(R (R (R Z694 u16 16) u30 30) u142 142)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7474 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2549 113)⟩,⟨⟨Z172,(R Z4914 u106 106),Z172,Z172⟩,⟨Z992,(R (R (R Z6792 u16 16) u64 64) u80 80),Z992,Z992⟩,⟨Z1864,(R (R Z7640 u24 24) u28 28),Z1864,Z1864⟩,(R u120 Z2884 120)⟩,⟨⟨(R Z323 u39 39),Z5117,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1145,(R Z6986 u28 28),Z1145,Z1145⟩,(R u120 Z2075 120),Z3352⟩,⟨⟨Z502,Z5403,Z502,Z502⟩,⟨(R (R Z1382 u28 28) u155 155),(R (R Z7403 u16 16) u80 80),(R (R Z1382 u28 28) u155 155),(R (R Z1382 u28 28) u155 155)⟩,(R u109 Z2326 109),Z3979⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4655 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z6294 u16 16) u80 80),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1763 u106 106),Z7491,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u49 Z2587 49)⟩,⟨⟨Z189,Z4947,Z189,Z189⟩,⟨Z1026,(R Z6831 u28 28),Z1026,Z1026⟩,⟨Z1951,(R Z7724 u28 28),Z1951,Z1951⟩,(R Z2942 u125 125)⟩,⟨⟨(R u103 Z346 103),Z5178,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1199 u119 119),(R (R (R Z7078 u16 16) u80 80) u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R Z2212 u171 171),Z3495⟩,⟨⟨Z541,Z5476,Z541,Z541⟩,⟨Z1406,(R (R Z7420 u16 16) u80 80),Z1406,Z1406⟩,(R u45 Z2383 45),(R Z4095 u106 106)⟩⟩,⟨⟨⟨Z87,Z4771,Z87,Z87⟩,⟨Z906,Z6350,Z906,Z906⟩,⟨Z1821,(R Z7515 u28 28),Z1821,Z1821⟩,(R u120 Z2661 120)⟩,⟨⟨Z258,(R Z5014 u106 106),Z258,Z258⟩,⟨(R u29 Z1044 29),Z6860,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2007 103),(R Z7753 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u127 Z3038 127)⟩,⟨⟨Z395,Z5230,Z395,Z395⟩,⟨(R u93 Z1287 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2243,Z3644⟩,⟨⟨Z561,(R Z5567 u106 106),Z561,Z561⟩,⟨(R u93 Z1484 93),(R (R (R Z7436 u16 16) u28 28) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2485 u80 80) u111 111),Z4190⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4819 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z936,(R (R Z6716 u16 16) u80 80),Z936,Z936⟩,⟨Z1837,(R Z7570 u24 24),Z1837,Z1837⟩,(R u120 Z2772 120)⟩,⟨⟨Z288,Z5068,Z288,Z288⟩,⟨(R (R (R Z1119 u24 24) u30 30) u150 150),(R (R Z6939 u16 16) u80 80),(R (R (R Z1119 u24 24) u30 30) u150 150),(R (R (R Z1119 u24 24) u30 30) u150 150)⟩,(R u103 Z2057 103),(R u127 Z3244 127)⟩,⟨⟨Z459,(R Z5293 u106 106),Z459,Z459⟩,⟨Z1346,(R (R Z7299 u16 16) u80 80),Z1346,Z1346⟩,Z2277,Z3800⟩,⟨⟨Z606,Z5667,Z606,Z606⟩,⟨(R u32 (R u29 Z1555 29) 32),(R (R Z7454 u16 16) u80 80),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,(R u113 Z2516 113),Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4496,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z718 u80 80),(R Z6014 u119 119),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1723,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1723,Z1723⟩,(R u113 Z2553 113)⟩,⟨⟨Z177,Z4922,Z177,Z177⟩,⟨(R (R (R Z1011 u24 24) u28 28) u148 148),Z6803,(R (R (R Z1011 u24 24) u28 28) u148 148),(R (R (R Z1011 u24 24) u28 28) u148 148)⟩,⟨Z1869,(R Z7653 u24 24),Z1869,Z1869⟩,(R u120 (R Z2888 u119 119) 120)⟩,⟨⟨(R u103 Z330 103),Z5122,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1161,Z7017,Z1161,Z1161⟩,(R u109 Z2128 109),Z3382⟩,⟨⟨(R Z510 u106 106),Z5433,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1388,(R (R (R Z7407 u16 16) u80 80) u119 119),Z1388,Z1388⟩,(R u45 Z2331 45),Z4014⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4738,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6305 u16 16) u28 28) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u39 39),Z7498,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2591 49)⟩,⟨⟨Z193,Z4960,Z193,Z193⟩,⟨Z1031,Z6840,Z1031,Z1031⟩,⟨Z1962,Z7733,Z1962,Z1962⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z357,Z5202,Z357,Z357⟩,⟨(R u120 Z1231 120),(R Z7084 u28 28),(R u120 Z1231 120),(R u120 Z1231 120)⟩,Z2224,Z3503⟩,⟨⟨Z545,(R Z5514 u106 106),Z545,Z545⟩,⟨Z1412,(R (R (R Z7424 u16 16) u24 24) u80 80),Z1412,Z1412⟩,Z2440,Z4126⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4779,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z921,(R Z6386 u119 119),Z921,Z921⟩,⟨Z1825,(R (R Z7521 u28 28) u64 64),Z1825,Z1825⟩,(R Z2678 u124 124)⟩,⟨⟨Z263,Z5023,Z263,Z263⟩,⟨(R u93 Z1070 93),(R Z6873 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2025 103) u111 111),Z7773,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R Z3049 u124 124)⟩,⟨⟨Z402,Z5241,Z402,Z402⟩,⟨Z1307,Z7208,Z1307,Z1307⟩,(R u60 Z2250 60),Z3651⟩,⟨⟨Z565,Z5608,Z565,Z565⟩,⟨(R u93 Z1489 93),(R (R (R (R Z7440 u16 16) u28 28) u80 80) u119 119),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2495 49),Z4204⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4833,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z962,(R (R Z6779 u16 16) u80 80),Z962,Z962⟩,⟨Z1847,(R (R Z7577 u24 24) u64 64),Z1847,Z1847⟩,(R (R (R Z2808 u39 39) u56 56) u63 63)⟩,⟨⟨Z292,(R Z5081 u106 106),Z292,Z292⟩,⟨Z1127,(R (R Z6943 u16 16) u80 80),Z1127,Z1127⟩,(R u103 Z2061 103),(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127)⟩,⟨⟨Z478,Z5335,Z478,Z478⟩,⟨Z1350,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1350,Z1350⟩,(R (R Z2292 u106 106) u124 124),Z3817⟩,⟨⟨(R Z613 u80 80),Z5693,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z7461 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2521 113),Z4314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4346,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z5796 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2526 49)⟩,⟨⟨Z159,Z4863,Z159,Z159⟩,⟨Z980,(R (R Z6784 u16 16) u80 80),Z980,Z980⟩,⟨Z1855,(R (R Z7633 u24 24) u28 28),Z1855,Z1855⟩,(R u120 Z2877 120)⟩,⟨⟨Z297,(R Z5095 u106 106),Z297,Z297⟩,⟨Z1134,Z6949,Z1134,Z1134⟩,(R u120 (R u103 Z2066 103) 120),Z3320⟩,⟨⟨Z485,Z5373,Z485,Z485⟩,⟨Z1356,(R Z7350 u28 28),Z1356,Z1356⟩,(R u45 Z2301 45),Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4594 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z724,Z6062,Z724,Z724⟩,⟨Z1750,(R (R (R Z7484 u16 16) u80 80) u119 119),Z1750,Z1750⟩,(R u113 Z2558 113)⟩,⟨⟨Z182,Z4932,Z182,Z182⟩,⟨Z1019,(R Z6817 u64 64),Z1019,Z1019⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7702 u28 28),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2893⟩,⟨⟨(R u103 Z336 103),Z5148,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1177,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1177,Z1177⟩,Z2156,Z3418⟩,⟨⟨Z516,(R Z5447 u106 106),Z516,Z516⟩,⟨Z1393,(R (R (R Z7412 u16 16) u28 28) u80 80),Z1393,Z1393⟩,(R u62 (R u45 Z2337 45) 62),Z4058⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4746,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z6326 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1798 103),(R Z7505 u24 24),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z226 65),Z4982,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1036,Z6848,Z1036,Z1036⟩,⟨Z1970,Z7741,Z1970,Z1970⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u136 136),Z5213,(R (R (R Z378 u16 16) u24 24) u136 136),(R (R (R Z378 u16 16) u24 24) u136 136)⟩,⟨(R u120 Z1246 120),(R Z7120 u28 28),(R u120 Z1246 120),(R u120 Z1246 120)⟩,Z2235,Z3613⟩,⟨⟨Z551,Z5542,Z551,Z551⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R (R Z7429 u16 16) u24 24) u80 80),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R (R (R Z2461 u16 16) u64 64) u176 176),(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4792 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z927,Z6538,Z927,Z927⟩,⟨Z1830,Z7529,Z1830,Z1830⟩,(R (R Z2731 u119 119) u125 125)⟩,⟨⟨Z277,Z5058,Z277,Z277⟩,⟨(R u93 Z1088 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2041,Z7797,Z2041,Z2041⟩,(R (R (R u60 (R Z3074 u28 28) 60) u64 64) u188 188)⟩,⟨⟨(R u1 Z408 1),(R Z5270 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1330 u28 28) u30 30) u154 154),(R Z7245 u28 28),(R (R (R Z1330 u28 28) u30 30) u154 154),(R (R (R Z1330 u28 28) u30 30) u154 154)⟩,(R u60 Z2256 60),Z3756⟩,⟨⟨Z593,Z5619,Z593,Z593⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7445 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2509 113),(R Z4227 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4402,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5954,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7471 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2530 49)⟩,⟨⟨Z165,(R Z4884 u106 106),Z165,Z165⟩,⟨Z986,(R (R Z6788 u16 16) u80 80),Z986,Z986⟩,⟨Z1859,(R (R Z7637 u24 24) u28 28),Z1859,Z1859⟩,(R u120 Z2881 120)⟩,⟨⟨Z308,(R Z5108 u106 106),Z308,Z308⟩,⟨Z1142,(R Z6955 u119 119),Z1142,Z1142⟩,Z2071,Z3327⟩,⟨⟨Z496,(R Z5383 u106 106),Z496,Z496⟩,⟨Z1360,(R (R (R Z7400 u16 16) u28 28) u80 80),Z1360,Z1360⟩,(R u109 Z2317 109),Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z748 u16 16) u143 143),(R Z6086 u119 119),(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,⟨(R Z1760 u106 106),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u49 Z2578 49)⟩,⟨⟨Z186,Z4943,Z186,Z186⟩,⟨Z1023,(R Z6823 u24 24),Z1023,Z1023⟩,⟨Z1937,(R Z7715 u28 28),Z1937,Z1937⟩,(R u113 Z2928 113)⟩,⟨⟨Z343,Z5160,Z343,Z343⟩,⟨(R Z1196 u119 119),(R (R Z7075 u16 16) u80 80),(R Z1196 u119 119),(R Z1196 u119 119)⟩,Z2198,Z3488⟩,⟨⟨Z531,Z5468,Z531,Z531⟩,⟨Z1401,(R (R Z7417 u16 16) u80 80),Z1401,Z1401⟩,(R u109 Z2359 109),Z4083⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4768,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z901,(R (R Z6341 u16 16) u80 80),Z901,Z901⟩,⟨Z1818,(R Z7510 u24 24),Z1818,Z1818⟩,(R u60 Z2648 60)⟩,⟨⟨Z247,Z4993,Z247,Z247⟩,⟨Z1040,(R Z6855 u64 64),Z1040,Z1040⟩,⟨Z1974,Z7748,Z1974,Z1974⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z389,Z5226,Z389,Z389⟩,⟨Z1278,(R (R (R Z7191 u16 16) u28 28) u80 80),Z1278,Z1278⟩,(R Z2240 u111 111),Z3639⟩,⟨⟨Z557,Z5553,Z557,Z557⟩,⟨(R u29 Z1473 29),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2482 u111 111),Z4169⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4806 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,Z6578,Z932,Z932⟩,⟨Z1834,(R Z7548 u119 119),Z1834,Z1834⟩,(R u120 Z2763 120)⟩,⟨⟨Z285,Z5064,Z285,Z285⟩,⟨Z1105,(R (R Z6936 u16 16) u80 80),Z1105,Z1105⟩,⟨(R (R Z2051 u39 39) u56 56),Z7820,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R (R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64) u190 190)⟩,⟨⟨(R u65 Z446 65),Z5279,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1342,Z1342⟩,(R u60 Z2262 60),Z3794⟩,⟨⟨Z600,Z5638,Z600,Z600⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z7451 u16 16) u80 80),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,(R u113 Z2513 113),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4443 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),Z5990,(R (R (R Z695 u16 16) u30 30) u142 142),(R (R (R Z695 u16 16) u30 30) u142 142)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7475 u16 16) u80 80) u119 119),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2550 113)⟩,⟨⟨Z173,Z4915,Z173,Z173⟩,⟨Z993,(R Z6794 u24 24),Z993,Z993⟩,⟨Z1865,(R (R Z7641 u24 24) u28 28),Z1865,Z1865⟩,(R u120 Z2885 120)⟩,⟨⟨(R Z325 u39 39),Z5118,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1146,Z6994,Z1146,Z1146⟩,(R u120 Z2076 120),Z3357⟩,⟨⟨(R Z507 u106 106),(R Z5424 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R Z1383 u28 28) u155 155),(R (R Z7404 u16 16) u80 80),(R (R Z1383 u28 28) u155 155),(R (R Z1383 u28 28) u155 155)⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3986⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4656 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z6298 u16 16) u80 80),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1765,Z7492,Z1765,Z1765⟩,(R u49 Z2588 49)⟩,⟨⟨Z190,Z4953,Z190,Z190⟩,⟨Z1027,(R Z6833 u28 28),Z1027,Z1027⟩,⟨Z1956,(R (R Z7727 u28 28) u119 119),Z1956,Z1956⟩,Z2946⟩,⟨⟨Z347,Z5193,Z347,Z347⟩,⟨(R Z1200 u119 119),(R (R Z7080 u16 16) u80 80),(R Z1200 u119 119),(R Z1200 u119 119)⟩,Z2217,Z3496⟩,⟨⟨Z542,(R Z5488 u106 106),Z542,Z542⟩,⟨Z1407,(R (R Z7421 u16 16) u80 80),Z1407,Z1407⟩,(R u45 Z2386 45),(R Z4096 u106 106)⟩⟩,⟨⟨⟨Z88,Z4772,Z88,Z88⟩,⟨Z907,Z6362,Z907,Z907⟩,⟨Z1822,(R Z7516 u28 28),Z1822,Z1822⟩,(R u120 Z2666 120)⟩,⟨⟨Z259,Z5015,Z259,Z259⟩,⟨(R u29 Z1056 29),(R Z6862 u64 64),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2010 103),(R Z7767 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u127 Z3042 127)⟩,⟨⟨Z398,Z5237,Z398,Z398⟩,⟨(R u93 Z1292 93),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u60 Z2245 60),Z3645⟩,⟨⟨Z562,Z5572,Z562,Z562⟩,⟨(R u93 Z1485 93),(R (R (R Z7437 u16 16) u28 28) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2486 u80 80) u111 111),Z4194⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4821,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z941,(R Z6720 u28 28),Z941,Z941⟩,⟨Z1838,(R Z7571 u24 24),Z1838,Z1838⟩,(R u120 Z2773 120)⟩,⟨⟨Z289,Z5075,Z289,Z289⟩,⟨Z1122,(R (R Z6940 u16 16) u80 80),Z1122,Z1122⟩,(R u103 Z2058 103),(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127)⟩,⟨⟨Z471,Z5298,Z471,Z471⟩,⟨Z1347,(R (R Z7300 u16 16) u80 80),Z1347,Z1347⟩,Z2286,Z3810⟩,⟨⟨Z607,Z5674,Z607,Z607⟩,⟨(R u32 (R u29 Z1556 29) 32),(R (R Z7455 u16 16) u80 80),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,(R u113 Z2517 113),(R Z4286 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4562 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z6038,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1733,(R (R (R Z7479 u16 16) u80 80) u119 119),Z1733,Z1733⟩,(R u113 Z2554 113)⟩,⟨⟨Z178,Z4924,Z178,Z178⟩,⟨(R (R (R Z1014 u24 24) u28 28) u148 148),(R Z6805 u64 64),(R (R (R Z1014 u24 24) u28 28) u148 148),(R (R (R Z1014 u24 24) u28 28) u148 148)⟩,⟨Z1870,(R Z7660 u24 24),Z1870,Z1870⟩,(R u120 (R Z2889 u119 119) 120)⟩,⟨⟨Z331,Z5128,Z331,Z331⟩,⟨Z1167,(R (R Z7053 u16 16) u80 80),Z1167,Z1167⟩,(R Z2133 u106 106),Z3384⟩,⟨⟨(R Z511 u106 106),Z5434,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1389,(R (R Z7408 u16 16) u80 80),Z1389,Z1389⟩,(R u62 (R u45 Z2332 45) 62),(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z6306 u16 16) u28 28) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,Z7499,Z1789,Z1789⟩,(R u113 Z2603 113)⟩,⟨⟨Z194,Z4961,Z194,Z194⟩,⟨Z1032,Z6841,Z1032,Z1032⟩,⟨Z1963,Z7734,Z1963,Z1963⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z360,Z5203,Z360,Z360⟩,⟨(R u120 Z1234 120),Z7088,(R u120 Z1234 120),(R u120 Z1234 120)⟩,Z2225,Z3505⟩,⟨⟨Z546,Z5515,Z546,Z546⟩,⟨Z1441,(R (R (R Z7425 u16 16) u24 24) u80 80),Z1441,Z1441⟩,(R (R Z2456 u64 64) u176 176),Z4130⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4784,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,Z6426,Z922,Z922⟩,⟨Z1826,Z7522,Z1826,Z1826⟩,Z2681⟩,⟨⟨Z267,(R Z5036 u106 106),Z267,Z267⟩,⟨(R u93 Z1076 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R u103 Z2027 103) u111 111) u119 119),(R Z7775 u64 64),(R (R (R u103 Z2027 103) u111 111) u119 119),(R (R (R u103 Z2027 103) u111 111) u119 119)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z403 u80 80),Z5242,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1315,Z7209,Z1315,Z1315⟩,(R u60 Z2252 60),Z3689⟩,⟨⟨Z567,(R Z5610 u106 106),Z567,Z567⟩,⟨(R u93 Z1490 93),(R (R (R Z7441 u16 16) u28 28) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2505 49),Z4213⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4844,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z967,(R (R Z6780 u16 16) u80 80),Z967,Z967⟩,⟨Z1848,(R Z7582 u28 28),Z1848,Z1848⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z293,Z5082,Z293,Z293⟩,⟨Z1128,(R (R Z6944 u16 16) u80 80),Z1128,Z1128⟩,(R u120 (R u103 Z2062 103) 120),(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z480,Z5343,Z480,Z480⟩,⟨Z1352,Z7307,Z1352,Z1352⟩,(R Z2293 u124 124),Z3818⟩,⟨⟨(R Z614 u80 80),(R Z5754 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z7462 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2522,Z4334⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27622 ok27622)
