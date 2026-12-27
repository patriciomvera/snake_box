import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s39035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443547838) (lf 630578718380752904) (lf 57349)) (node (lf 88859811084653856798556166) (lf 1008913530458210348) (lf 13288996934) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 138555109113976) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 9298167925027583557696) (lf 7986815079) (lf 7986815079))) (node (node (lf 7305658333200028598407) (lf 3457327) (lf 792724803277864972) (lf 7305658333200028598407)) (node (lf 11142328850567594852390) (lf 123154966773776) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14832738445) (lf 9371954882630858309662) (lf 14832738445) (lf 14832738445)) (node (lf 68726792233005) (lf 1130531058946473992) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 3244397) (lf 1062927584633225230) (lf 9346855575561)) (node (lf 1098977826827436180) (lf 9150548910053085855760) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038389123694614) (lf 1144046255204073512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057856689) (lf 1071941933398343700) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782145171) (lf 13087801408) (lf 882802294994272292) (lf 118209782145171)) (node (lf 2056347) (lf 139649654702126) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 9371954891426951331886) (lf 1826911) (lf 1826911)) (node (lf 136905775308983) (lf 1441819) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1335435) (lf 3547567) (lf 82472499068936) (lf 1335435)) (node (lf 57727112241161) (lf 1008913531129298998) (lf 1107994367903711288) (lf 57727112241161)) (node (lf 12027736550504384708614) (lf 7084324430306089467934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 9371954905720602493000) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490069641) (lf 3408193) (lf 8707908114877520871436) (lf 13490069641)) (node (lf 8781505959783715651750) (lf 1116971880478474256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978770662473870) (lf 1080959575597105192) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127590573) (lf 137998104985612) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11879456909) (lf 3424633) (lf 738671706507608084) (lf 11879456909)) (node (lf 135801968418983) (lf 105563719991326) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510272585) (lf 8265006130714777223212) (lf 6510272585) (lf 6510272585)) (node (lf 66528305913909) (lf 1062934734277804054) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 52228882882575) (lf 15033172003) (lf 108862657576996) (lf 52228882882575)) (node (lf 1564735) (lf 117659958689846) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8265060178308352278580) (lf 1843297) (lf 1843297)) (node (lf 8121147509) (lf 138005219033144) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 882802293115224072) (lf 9463472261)) (node (lf 11745452171) (lf 963882483530252364) (lf 134153572876356) (lf 11745452171)) (node (lf 4899512329) (lf 7084360459103108497438) (lf 4899512329) (lf 4899512329)) (node (lf 108807751488355205353373736) (lf 9371909876321398472788) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42334217674757) (lf 3293511) (lf 7231799294908138962958) (lf 42334217674757)) (node (lf 1080969475564880016) (lf 7527055287578597376016) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430150867) (lf 1135007169977434152) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143666995246) (lf 1130494775464869902) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10182981059645083369476) (lf 3506559) (lf 9932570644) (lf 10182981059645083369476)) (node (lf 66524279136297) (lf 13690830888) (lf 66524279136297) (lf 66524279136297)) (node (lf 778315) (lf 9298122878036193493036) (lf 778315) (lf 778315)) (node (lf 136905641205973) (lf 16845668388) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 123158188507280) (lf 17046683715) (lf 11140530214) (lf 123158188507280)) (node (lf 12819292319) (lf 116561655005256) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 7896107283534492270646) (lf 1990887) (lf 1990887)) (node (lf 16712106216) (lf 1044943975603830854) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 1543626759) (lf 3162407) (lf 127552476479496) (lf 1543626759)) (node (lf 130304007577765) (lf 1135030262339436640) (lf 135256305746036) (lf 130304007577765)) (node (lf 15772262603) (lf 9371846796239801221150) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 9372081028500401651824) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 3375457) (lf 8560036925811680657422) (lf 25840603766799)) (node (lf 64325255864357) (lf 9371810759746200797200) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319253) (lf 1080976068271767592) (lf 134704470319253) (lf 134704470319253)) (node (lf 16040911023) (lf 10403037198) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777031044682629126) (lf 11544059948) (lf 1107982275423682582) (lf 10256777031044682629126)) (node (lf 417835) (lf 123156845821996) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 7527136368864564609070) (lf 2056395) (lf 2056395)) (node (lf 69827109511255) (lf 16845684774) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88255274378863047984037892) (lf 112163272884264) (lf 107763951239224) (lf 88255274378863047984037892)) (node (lf 581699) (lf 131955623329876) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 7822320312737077985344) (lf 7315693605) (lf 7315693605)) (node (lf 139104664527037) (lf 1071986464089030764) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 6051171642093026263048) (lf 548871)) (node (lf 127005875364007) (lf 1008913530592428078) (lf 15839133804) (lf 127005875364007)) (node (lf 125907840311429) (lf 783713199668396062) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927751) (lf 7896125307828606435400) (lf 7449927751) (lf 7449927751))) (node (node (lf 40133315338245) (lf 3424567) (lf 96766418944012) (lf 40133315338245)) (node (lf 97318524510375) (lf 139647641436176) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663175) (lf 900814488306286632) (lf 1663175) (lf 1663175)) (node (lf 132507057873101) (lf 1130537656016338952) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 149534722326536) (lf 3244399) (lf 107761669537806) (lf 149534722326536)) (node (lf 65424767508531) (lf 9298167898639304491024) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804653068487) (lf 7084360466799689891884) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 10403086356) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237141) (lf 13423370312) (lf 11812503588) (lf 1237141)) (node (lf 4362575917) (lf 112162266251316) (lf 4362575917) (lf 4362575917)) (node (lf 8523604055) (lf 9297978767246163886132) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323415) (lf 107762541953080) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 7158066364012550996100) (lf 3260681) (lf 8560027915313891016712) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 900827140743299136) (lf 1099008059235991608) (lf 57728185999369)) (node (lf 15503909063) (lf 8855211861385427648542) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642341) (lf 8855392030659290234956) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885804043) (lf 3522881) (lf 6124985643284297842702) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 7379472327789397770256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679505) (lf 900818886352863272) (lf 1679505) (lf 1679505)) (node (lf 9298240007368016167084) (lf 1062934733606715404) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1450129) (lf 3375485) (lf 792724803814735892) (lf 1450129)) (node (lf 135801968320663) (lf 117658348077086) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967253) (lf 7896107278036934131756) (lf 8120967253) (lf 8120967253)) (node (lf 112434676557187077582258228) (lf 10403102742) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10551960982613777399822) (lf 16107044899) (lf 130852890460196) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 138550679928886) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 9298113875234985246772) (lf 843877) (lf 843877)) (node (lf 8121147449) (lf 1130512371275055172) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 10000375941) (lf 3277079) (lf 1098975075229401096) (lf 10000375941)) (node (lf 24741897609229) (lf 1135019269370642508) (lf 127556637229126) (lf 24741897609229)) (node (lf 128106595147973) (lf 7896026205547059920926) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 9150666041026793046100) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835723) (lf 3375437) (lf 9002686725987477143566) (lf 112711552835723)) (node (lf 3557187603) (lf 7527082309176361648144) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 1080969471201902632) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090799) (lf 137998239203342) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283283) (lf 13087408144) (lf 9076689878363098628116) (lf 117110136283283)) (node (lf 66524816023593) (lf 16107044904) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827037) (lf 9371954890327439704108) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 91269867438118) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1351843) (lf 1008895937332641822) (lf 107763280150566) (lf 1351843)) (node (lf 17114325151) (lf 136352864600136) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 9298059833138968330294) (lf 1925315) (lf 1925315)) (node (lf 2089211) (lf 1071965573368102982) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764917767) (lf 3424553) (lf 135249057988616) (lf 4764917767)) (node (lf 6936768500368374268044) (lf 1144052856904466556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 9298077834343338311710) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1130485978969063432) (lf 1941613) (lf 1941613))) (node (node (lf 9731956875) (lf 3514795) (lf 91268994875406) (lf 9731956875)) (node (lf 93091568025198314593337380) (lf 9150485859658302554128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 1080980466318344232) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129856946281) (lf 747682760227078164) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517546408279781031942) (lf 11678277678) (lf 10066788374) (lf 84023517546408279781031942)) (node (lf 1548459) (lf 139649520484396) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 9298023799943902789678) (lf 6510321749) (lf 6510321749)) (node (lf 69826975260727) (lf 16845766712) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125906229502117) (lf 123156241842216) (lf 130853695766584) (lf 125906229502117)) (node (lf 1630403) (lf 123159664394326) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 7822338327135587500096) (lf 15906709733) (lf 15906709733)) (node (lf 1139548160517701820) (lf 1108015261108060268) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 8559928836122088685576) (lf 1204357)) (node (lf 1035923583015338118) (lf 864790095440904244) (lf 16510222454) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 918821190502776862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 9150539933640156676168) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760605864921497911300) (lf 3277113) (lf 1098975075497836556) (lf 79791760605864921497911300)) (node (lf 97318524477583) (lf 9371657637358869921808) (lf 97318524477583) (lf 97318524477583)) (node (lf 1958087) (lf 1008900880973791272) (lf 1958087) (lf 1958087)) (node (lf 130307900154029) (lf 1130481581190922252) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316511015049) (lf 3457393) (lf 9002902898769591320590) (lf 97316511015049)) (node (lf 30239992635415) (lf 9298275985030361579536) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 8264952087519248678956) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880275) (lf 1130494776001740822) (lf 16577880275) (lf 16577880275))) (node (node (lf 10067542152) (lf 14227767331) (lf 1062939679261130788) (lf 10067542152)) (node (lf 8389107757) (lf 131953475846196) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 9298023803242437673012) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968363734) (lf 127553751547960) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 747672308692598792) (lf 2483101701)) (node (lf 1400875) (lf 963880277192015939) (lf 16375513144) (lf 1400875)) (node (lf 1646665) (lf 7379481342685233922078) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 9371954907919625748556) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 8707529813608332689422) (lf 7453250302387237781643)) (node (lf 132504104607919) (lf 8264916043329066860560) (lf 132504104607919) (lf 132504104607919)) (node (lf 1974497) (lf 1116991671687872552) (lf 1974497) (lf 1974497)) (node (lf 9298240007367613317292) (lf 1130537656284774412) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161191059) (lf 3473789) (lf 91269397528596) (lf 14161191059)) (node (lf 1107986125593821334) (lf 138549069316126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549291054145634376) (lf 8855355984270085161004) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905641320661) (lf 90170355810340) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12819095695) (lf 16643981347) (lf 891809494383247398) (lf 12819095695)) (node (lf 4228243487) (lf 116561118134336) (lf 4228243487) (lf 4228243487)) (node (lf 942187) (lf 9150593965840568942644) (lf 942187) (lf 942187)) (node (lf 8121032761) (lf 1130533261996294212) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 1098953083654176776) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 1117009268907638868) (lf 135253218738246) (lf 11068532857727317475340)) (node (lf 128106595147913) (lf 9371765731446508404766) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 9372062998708729348180) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 774698310208405636) (lf 3539277) (lf 7231862345302922264590) (lf 774698310208405636)) (node (lf 16308936883) (lf 9371756716550672252944) (lf 16308936883) (lf 16308936883)) (node (lf 6241820741) (lf 1008916274136809512) (lf 6241820741) (lf 6241820741)) (node (lf 17114734831) (lf 1130512367651176462) (lf 17114734831) (lf 17114734831))) (node (node (lf 117110136283269) (lf 918841536031588368) (lf 134150351650836) (lf 117110136283269)) (node (lf 11511308769138242388008) (lf 95669054717996) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1810587) (lf 8264952088618760306734) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 891803996086911014) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1351717) (lf 1144021518340046878) (lf 9002902911963730853926) (lf 1351717)) (node (lf 1441187619047702584) (lf 117661435084876) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 8855392018564662329398) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 68727329366109) (lf 16845946950) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 666609714423037964) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 95667175669776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124496039062568972) (lf 9150539910550412492830) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930661) (lf 96767426232328) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671480971) (lf 3228003) (lf 1044931880103510030) (lf 10671480971)) (node (lf 134702322573461) (lf 8855355968876922372112) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 1008923970718318632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 202317723697256) (lf 85222083723284) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 10671546503) (lf 12080930868) (lf 792724804888477732) (lf 10671546503)) (node (lf 1564843) (lf 109962840309806) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 8265060175009817395246) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672243) (lf 138001998282822) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1026919682631049378) (lf 139648916504616) (lf 891820490170613828) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 139652339056726) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 9298077853035035983936) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544902529086) (lf 1130538762373087342) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 81372987424776) (lf 1204359)) (node (lf 22542605918217) (lf 1116991674574110772) (lf 1044943972181000248) (lf 22542605918217)) (node (lf 12027736550504451858498) (lf 1116979577059868702) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257831) (lf 8855401035659521736776) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731907719) (lf 3506491) (lf 1098955282677432332) (lf 9731907719)) (node (lf 96218744414351) (lf 954842291477217296) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681671) (lf 819750793317302312) (lf 16040681671) (lf 16040681671)) (node (lf 139104396091597) (lf 96766418706444) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731940489) (lf 3277173) (lf 127552879132686) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 94568603549726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 8264961094718503436332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 137998776074262) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 14362001443) (lf 8781532974780047196196) (lf 1269907)) (node (lf 12685058221) (lf 105565330604086) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 8855337974269622157364) (lf 14967038111) (lf 14967038111)) (node (lf 9372063017957162926262) (lf 130852286480440) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 8707610875103090622472) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1144024264971190307) (lf 108864805060676) (lf 90068884478223274941366282)) (node (lf 7047028807) (lf 8855220868584682405918) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487820872) (lf 9372081008709192351820) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 42334217674763) (lf 3162439) (lf 6051207674188580175886) (lf 42334217674763)) (node (lf 132504104607889) (lf 6641611572038928285712) (lf 132504104607889) (lf 132504104607889)) (node (lf 13758963857) (lf 954863182198259752) (lf 13758963857) (lf 13758963857)) (node (lf 69826572574767) (lf 1130484879860072462) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 882786895388934164) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 12080021544) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549304248956256328) (lf 8855392013067104190508) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 134706483601589) (lf 1044925283906158628) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1843359) (lf 16912769148) (lf 1107982276497424422) (lf 1843359)) (node (lf 12953575599) (lf 136352327729216) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 8265006136212335362102) (lf 1990885) (lf 1990885)) (node (lf 136905708437736) (lf 1130538759554515012) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 107761266884616) (lf 1006706695)) (node (lf 97318390292621) (lf 1080981571400237142) (lf 135255500439656) (lf 97318390292621)) (node (lf 15638012041) (lf 8265042151815214858270) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 9372026976508780085344) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891648401540) (lf 3359067) (lf 792724803412082702) (lf 918828891648401540)) (node (lf 1482805) (lf 7527136352371890192400) (lf 1482805) (lf 1482805)) (node (lf 7852433429) (lf 1144024264971190312) (lf 7852433429) (lf 7852433429)) (node (lf 140203773485231) (lf 1130533258372415502) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47830836371475) (lf 10603749406) (lf 7305658333195195957270) (lf 47830836371475)) (node (lf 499739) (lf 109962706092076) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 8264961095818015064110) (lf 1826971) (lf 1826971)) (node (lf 9298276040562678857908) (lf 1062940781927301158) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 29139809902597) (lf 100066497314856) (lf 127554489745446) (lf 29139809902597)) (node (lf 12953575601) (lf 138552156323916) (lf 12953575601) (lf 12953575601)) (node (lf 7047258181) (lf 9150593966940080570422) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675216444) (lf 1130537662458789992) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13355835527) (lf 3457325) (lf 738667308461096972) (lf 13355835527)) (node (lf 61026049810447) (lf 109960827043856) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738501) (lf 9371909846634584522782) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930605) (lf 882790748243132424) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222791) (lf 3260777) (lf 11812323342) (lf 11745222791)) (node (lf 134702322458773) (lf 8855391997673941401616) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839052823) (lf 1135030259721961512) (lf 5839052823) (lf 5839052823)) (node (lf 16175194345) (lf 1044920335634071572) (lf 16175194345) (lf 16175194345))) (node (node (lf 14429642887) (lf 12214362166) (lf 8560036937906308562980) (lf 14429642887)) (node (lf 1466523) (lf 123156980039726) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 9150548926545760272430) (lf 14832804045) (lf 14832804045)) (node (lf 140204444672215) (lf 130853696135278) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30239724216359) (lf 900827139401121836) (lf 1044943977013116998) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 139653010145376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 9298113881832055013440) (lf 16443547813) (lf 16443547813)) (node (lf 140204310388959) (lf 16510050422) (lf 140204310388959) (lf 140204310388959)))))) (node (node (node (node (node (lf 155653) (lf 1148555359906676926) (lf 8559919828922833928200) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1080971124496269356) (lf 1071984266475061352) (lf 88859811120682653817520134)) (node (lf 125907571875973) (lf 139654620758136) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 9298239982621621616704) (lf 7047274567) (lf 7047274567))) (node (node (lf 1122313) (lf 3391797) (lf 747674507715854348) (lf 1122313)) (node (lf 11142328842320922066958) (lf 131951059927056) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15906480269) (lf 9150666011339979096094) (lf 15906480269) (lf 15906480269)) (node (lf 110016382146554406048989228) (lf 1062934733338279944) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1224988445433233416) (lf 3260781) (lf 1107963581578018830) (lf 1224988445433233416)) (node (lf 9002857884217955877012) (lf 9298122862643030704144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 1135043453861691432) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175177905) (lf 1130534358286712852) (lf 16175177905) (lf 16175177905))) (node (node (lf 100615985488007) (lf 13422362659) (lf 891809494249029668) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 100067638165556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 9372062977818008420398) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421719) (lf 1441947) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1597579) (lf 3383707) (lf 6125057697579801018376) (lf 1597579)) (node (lf 31338833158153) (lf 1080971125167358006) (lf 13288128568) (lf 31338833158153)) (node (lf 14430052551) (lf 7379472335485979164702) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 9298276015816687157320) (lf 16577781927) (lf 16577781927))) (node (node (lf 900799099506311300) (lf 3440961) (lf 127552744914956) (lf 900799099506311300)) (node (lf 8781442908838841073806) (lf 1143993478645350416) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679561) (lf 1116988373152940072) (lf 1679561) (lf 1679561)) (node (lf 130307497500845) (lf 1130512367516958732) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879456905) (lf 3449251) (lf 7231862348601457147924) (lf 11879456905)) (node (lf 135801968418967) (lf 109961766567966) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120967255) (lf 8855301941074556616748) (lf 8120967255) (lf 8120967255)) (node (lf 68727329169461) (lf 1130533258909286422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551816850382935736334) (lf 15033720928) (lf 8707908128071660404772) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 123157516910646) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818524) (lf 8265096207105371308084) (lf 193520556818524) (lf 193520556818524)) (node (lf 66528440393785) (lf 458779) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 10000343173) (lf 3293461) (lf 1044931879700856840) (lf 10000343173)) (node (lf 15772016811) (lf 1008918477656555596) (lf 135253084520516) (lf 15772016811)) (node (lf 57729259970569) (lf 8264952079822667284510) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 9150593983432754987092) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887797121270128132100) (lf 3342663) (lf 7305586271203111387150) (lf 9887797121270128132100)) (node (lf 1080969475564863632) (lf 7822203192758487072784) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16309199059) (lf 1144014369366392872) (lf 16309199059) (lf 16309199059)) (node (lf 13503584176538450182190) (lf 96767426281486) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1243039680132456452) (lf 3539327) (lf 7305793440084505690132) (lf 1243039680132456452)) (node (lf 35737953542185) (lf 14227767336) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007711) (lf 9371909854331165917228) (lf 1007711) (lf 1007711)) (node (lf 136905641205941) (lf 96768164585510) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 303139) (lf 17047249022) (lf 7305793449980110340134) (lf 303139)) (node (lf 17114325175) (lf 117661166649416) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 8265042165009354391606) (lf 1892547) (lf 1892547)) (node (lf 1024123) (lf 1130531063107223622) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 9003074032256896827400) (lf 2617368583)) (node (lf 103915728511117) (lf 1135030264486920288) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 7822338308443889827870) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 129752774959212) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961448974183116652550) (lf 3408225) (lf 8707610878401625505806) (lf 9961448974183116652550)) (node (lf 64325255864341) (lf 7822320286348798918672) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 1135019264605519912) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114718383) (lf 16845488142) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777044239291965458) (lf 11543273516) (lf 11812388886) (lf 10256777044239291965458)) (node (lf 94905178124558540946620442) (lf 131952938975276) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 7822284274044454305838) (lf 1663131) (lf 1663131)) (node (lf 69827109511223) (lf 11811618843) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88255274414891845003001860) (lf 116553870016547) (lf 108863462883384) (lf 88255274414891845003001860)) (node (lf 614467) (lf 136353669906516) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 8265042170506912530496) (lf 7852564549) (lf 7852564549)) (node (lf 1139548161054703836) (lf 1130534364192292972) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 6124958618387998687240) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 1135014320159031342) (lf 1108016362028974190) (lf 127005338427527)) (node (lf 125908377182341) (lf 810734797835272222) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 9371864833728054919240) (lf 7449927719) (lf 7449927719))) (node (node (lf 40134926016521) (lf 3473719) (lf 882802293383659532) (lf 40134926016521)) (node (lf 97318524510351) (lf 6420178585559972954128) (lf 97318524510351) (lf 97318524510351)) (node (lf 1958091) (lf 918828887084204072) (lf 1958091) (lf 1958091)) (node (lf 132507057873069) (lf 1130538755527983112) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956877) (lf 3285391) (lf 8560181040999756775438) (lf 9731956877)) (node (lf 31339772698647) (lf 9150666003643397701648) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 7379508371979579588652) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577896691) (lf 16845537300) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659209) (lf 13691543628) (lf 882795691481956388) (lf 10134659209)) (node (lf 8389140541) (lf 116560312827956) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 7822284277342989189172) (lf 6376054815) (lf 6376054815)) (node (lf 140204310323383) (lf 138001863180344) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1089541) (lf 3293449) (lf 8707601867903835865096) (lf 1089541)) (node (lf 10920724715757726105608) (lf 918844280247222307) (lf 15838576696) (lf 10920724715757726105608)) (node (lf 14430036103) (lf 9150359766565317345310) (lf 14430036103) (lf 14430036103)) (node (lf 62129454227529) (lf 9298113888429124780108) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9597722763) (lf 3547567) (lf 792714907807285262) (lf 9597722763)) (node (lf 106114751783085) (lf 7527046280379342618640) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843401) (lf 918833285130780712) (lf 1843401) (lf 1843401)) (node (lf 8855504637150434525356) (lf 1130533258238197772) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1543675923) (lf 3391869) (lf 747678905762365460) (lf 1543675923)) (node (lf 855784546461073558) (lf 123155906297886) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120868937) (lf 9150485875051465343020) (lf 8120868937) (lf 8120868937)) (node (lf 112434528969722038816768052) (lf 16845553686) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 86441664369572064459407374) (lf 16107462768) (lf 134151425392676) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 139650191573046) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 8265105214304626065460) (lf 942181) (lf 942181)) (node (lf 8121131113) (lf 1044942876092203076) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11074117765) (lf 3293463) (lf 11812274184) (lf 11074117765)) (node (lf 59926403915789) (lf 1144026468625399884) (lf 129755660517446) (lf 59926403915789)) (node (lf 110514274869385) (lf 8264961087021922041886) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 9298239993616737894484) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 95117487743109) (lf 3391821) (lf 6125057700878335901710) (lf 95117487743109)) (node (lf 7717953587) (lf 7822230214356251344912) (lf 7717953587) (lf 7717953587)) (node (lf 8929188018558074372242) (lf 918844280247222312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203907735783) (lf 882790748645785614) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12147925125) (lf 774708755769425936) (lf 108861583835156) (lf 12147925125)) (node (lf 11511308769138242404404) (lf 16643981352) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1810643) (lf 9298239971626505338924) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 137999849816102) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1368227) (lf 1008913529518686238) (lf 8560181054193896308774) (lf 1368227)) (node (lf 1581121) (lf 138551887888456) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 9371846809433940754486) (lf 1925283) (lf 1925283)) (node (lf 2056435) (lf 1130534361642156102) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4765048839) (lf 3457321) (lf 6124958620587021942796) (lf 4765048839)) (node (lf 8707709976289488486564) (lf 86871082516496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 7896161313535881281566) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930667) (lf 738675560167014408) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 96216999387271) (lf 3539297) (lf 96766553161742) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 9298059812248247402512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 1117009263874179112) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1657386792662171752) (lf 1130494775867523092) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10671546515) (lf 11677491246) (lf 107762206408726) (lf 10671546515)) (node (lf 1548443) (lf 98967723868206) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 9371810776238875213870) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162423) (lf 107763951951940) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 125905692565637) (lf 123158389325864) (lf 134152230699064) (lf 125905692565637)) (node (lf 1663171) (lf 131955757547606) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 8265060184905422045248) (lf 16443580645) (lf 16443580645)) (node (lf 9335178535360133824700) (lf 16846258284) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 78074452492296) (lf 1335429)) (node (lf 1035927981061849222) (lf 900818892459933748) (lf 1044942872669356088) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 954849988058611742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 9298113886230101524552) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205152082650513412) (lf 3359035) (lf 11812306956) (lf 9740205152082650513412)) (node (lf 131403519221927) (lf 783705503087001616) (lf 131403519221927) (lf 131403519221927)) (node (lf 1630351) (lf 1080958476085461032) (lf 1630351) (lf 1630351)) (node (lf 139104396091621) (lf 1130484879725854732) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11879456911) (lf 3482023) (lf 9076689875064563744782) (lf 11879456911)) (node (lf 65424633258023) (lf 9372062961325334003728) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951382) (lf 9297969755648862617644) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880243) (lf 96767426347030) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 14228414548) (lf 1098968476816965668) (lf 1269787)) (node (lf 12953559221) (lf 136351522422836) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 7527172400960118521908) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968363702) (lf 138004279394360) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4630585349) (lf 3244303) (lf 7231871349203642138632) (lf 4630585349)) (node (lf 3154485291) (lf 963880284506996808) (lf 16509747256) (lf 3154485291)) (node (lf 4899528773) (lf 7822203200455068467230) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 9150666036628746534988) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3260741) (lf 8781316789903305113614) (lf 1155085)) (node (lf 132503030849681) (lf 8855211853688846254096) (lf 132503030849681) (lf 132503030849681)) (node (lf 1843345) (lf 1135006070465789992) (lf 1843345) (lf 1843345)) (node (lf 1957999) (lf 10403020812) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3506557) (lf 96766955814932) (lf 12013723795)) (node (lf 1107989974220062870) (lf 139648580960286) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1549304248956272724) (lf 9371864818334892130348) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905641320629) (lf 882795697320525860) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8191210140077751713934) (lf 16644333688) (lf 1044931881714122790) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 117660629778496) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 9298167918430513791028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 13872496543863466164280) (lf 1071964473856475204) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 9127264264) (lf 13221798021)) (node (lf 11068532865973856059404) (lf 1135023667417153620) (lf 8781713156148537688168) (lf 11068532865973856059404)) (node (lf 15638012101) (lf 9150449838557864919070) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425608) (lf 9298167937122211463254) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918813498284261508) (lf 3359063) (lf 7305649321597894688782) (lf 918813498284261508)) (node (lf 12282388627) (lf 7822239221555506102288) (lf 12282388627) (lf 12282388627)) (node (lf 6241820693) (lf 1080973869248479272) (lf 6241820693) (lf 6241820693)) (node (lf 140203907735727) (lf 1044920335231418382) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087049461892) (lf 1008895936393117712) (lf 7231862349700968775702) (lf 954862087049461892)) (node (lf 516157) (lf 98967589650476) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 7084369475098456277038) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618382004) (lf 1130512369261789222) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 29140078370853) (lf 94568939094056) (lf 9076689888258703278118) (lf 29140078370853)) (node (lf 175926223028284) (lf 123158993305676) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876069) (lf 9150539923744552026166) (lf 1876069) (lf 1876069)) (node (lf 68727329366077) (lf 1062977065811017832) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355786375) (lf 3375405) (lf 8559955859918876213260) (lf 13355786375)) (node (lf 8707709976289488437388) (lf 98965710602256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285601153036) (lf 9371900839435329765406) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722662989) (lf 138000521560072) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11745222795) (lf 3309923) (lf 1062946278613024782) (lf 11745222795)) (node (lf 103915996881045) (lf 9150503874056812068880) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653250196) (lf 1080981565829988392) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132507192107241) (lf 137998641856532) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282224791) (lf 12080144436) (lf 747687701855387684) (lf 12282224791)) (node (lf 1564827) (lf 112161863598126) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 8265096203806836424750) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538391) (lf 127555161251944) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1026915284114751620) (lf 139651063988264) (lf 1044942877501489220) (lf 1026915284114751620)) (node (lf 97926681115943860034904130) (lf 131956428636256) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 7896161332227578953792) (lf 15906676933) (lf 15906676933)) (node (lf 14093884496544902398014) (lf 16846274670) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 6124994647185017716744) (lf 1335431)) (node (lf 57727112241189) (lf 1144013272338382900) (lf 1062958370958917688) (lf 57727112241189)) (node (lf 12027664485213765386246) (lf 1134993975837786142) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577847527) (lf 9150548940839411433544) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490004103) (lf 3522875) (lf 9395699724) (lf 13490004103)) (node (lf 131403384971407) (lf 963849490866176016) (lf 131403384971407) (lf 131403384971407)) (node (lf 13624729743) (lf 900815587817930792) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091565) (lf 96767426265100) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97316510998665) (lf 3309941) (lf 129751902421006) (lf 97316510998665)) (node (lf 93696104730989123407855638) (lf 95668115193886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272597) (lf 9150404810258172526636) (lf 6510272597) (lf 6510272597)) (node (lf 68727329415221) (lf 1130511268676403222) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269899) (lf 14362632278) (lf 107763145932836) (lf 1269899)) (node (lf 16980091061) (lf 109963377180726) (lf 16980091061) (lf 16980091061)) (node (lf 2089183) (lf 9150485879449511854132) (lf 2089183) (lf 2089183)) (node (lf 9372058511608756486326) (lf 138004682096696) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 9002758780282980319240) (lf 2483200005)) (node (lf 11745468587) (lf 1144024264971190339) (lf 127556503011396) (lf 11745468587)) (node (lf 4899528713) (lf 9150368773764572102686) (lf 4899528713) (lf 4899528713)) (node (lf 108807456308923179341512744) (lf 8855401042256591503444) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 24740152582149) (lf 3211591) (lf 6124994650483552600078) (lf 24740152582149)) (node (lf 864788446912544912) (lf 6715398548333900709904) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16174882961) (lf 1008906378532012072) (lf 16174882961) (lf 16174882961)) (node (lf 69826438324271) (lf 698140415144149006) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 3408255) (lf 891794094777892884) (lf 1220629)) (node (lf 66524279136309) (lf 12214255656) (lf 66524279136309) (lf 66524279136309)) (node (lf 778333) (lf 9150539918246993887276) (lf 778333) (lf 778333)) (node (lf 139104933028069) (lf 1062939682415673380) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1581201) (lf 16912449603) (lf 11812519974) (lf 1581201)) (node (lf 12953575583) (lf 138551351017536) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 8855301946572114755638) (lf 1876163) (lf 1876163)) (node (lf 16712122612) (lf 13154607172) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 9002902895471056437256) (lf 1543577607)) (node (lf 130304007577771) (lf 1135024766928781398) (lf 134156257230956) (lf 130304007577771)) (node (lf 1044945627757707400) (lf 8855337962174994251806) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742763) (lf 9298276029010826690656) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3391835) (lf 747675607227482126) (lf 1171471)) (node (lf 31339638579237) (lf 8855301925681393827856) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 954875276826345512) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040943791) (lf 1071941932995690510) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832446984211) (lf 13087522846) (lf 91269531746326) (lf 47832446984211)) (node (lf 1007677) (lf 112161729380396) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 9150404811357684154414) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 1130533259983028262) (lf 2023543) (lf 2023543))) (node (node (lf 29140078338053) (lf 105564055535656) (lf 129753513033766) (lf 29140078338053)) (node (lf 12953559217) (lf 139651667968076) (lf 12953559217) (lf 12953559217)) (node (lf 7047258149) (lf 9298167919530025418806) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050138345532) (lf 1130538761970434152) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208417415) (lf 3522861) (lf 7231862344203410636812) (lf 11208417415)) (node (lf 61026049777679) (lf 112159850332176) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480325) (lf 8855446048566051340318) (lf 15906480325) (lf 15906480325)) (node (lf 62129722466349) (lf 1130511267736879112) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745353871) (lf 3309929) (lf 882783596854050830) (lf 11745353871)) (node (lf 846776247694688404) (lf 9150539902853831098384) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7986667543) (lf 1144037459110920232) (lf 7986667543) (lf 7986667543)) (node (lf 132507192074417) (lf 1130531059751780372) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429905047) (lf 13087719478) (lf 8707610890496253411364) (lf 14429905047)) (node (lf 2056371) (lf 131953073193006) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 8855446057362144362542) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672183) (lf 138004682637422) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 25841275035655) (lf 918828892922937388) (lf 1062958375522631750) (lf 25841275035655)) (node (lf 97926681115943859833552900) (lf 136355548954736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 8855401031261475225664) (lf 15369543845) (lf 15369543845)) (node (lf 140204310388927) (lf 16846340214) (lf 140204310388927) (lf 140204310388927)))))) (node (node (node (node (node (lf 155655) (lf 9408965512754617893054) (lf 8707493781512778776584) (lf 155655)) (node (lf 88859811120685952352403462) (lf 1135014320024813612) (lf 1108013063494090856) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 139654889193596) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 9298276011418640646208) (lf 7047274535) (lf 7047274535))) (node (node (lf 22541129293831) (lf 3424565) (lf 8560036924712169029644) (lf 22541129293831)) (node (lf 11142328850567594852366) (lf 136349106503696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 9298239963929923944478) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824868412175078228012) (lf 1130533257969762312) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 149534722342924) (lf 3162479) (lf 9529917454) (lf 149534722342924)) (node (lf 1098981675319459988) (lf 8855446040869469945872) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 118211661586583) (lf 6715398563727063498796) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175145137) (lf 1130537656821645332) (lf 16175145137) (lf 16175145137))) (node (node (lf 118209782210711) (lf 13423108168) (lf 1044931881579905060) (lf 118209782210711)) (node (lf 1548349) (lf 105565196386356) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 7379517383576880857140) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421687) (lf 1441915) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1335443) (lf 3178761) (lf 792723703497785352) (lf 1335443)) (node (lf 57728185999397) (lf 1144014371850010678) (lf 1071984262045827128) (lf 57728185999397)) (node (lf 15503794375) (lf 7527046288075924013086) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 9372062992111659581512) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3473729) (lf 129751768203276) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 6641602564839673528336) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1843405) (lf 1144009971319816232) (lf 1843405) (lf 1843405)) (node (lf 139104127393965) (lf 1044920335097200652) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1187977) (lf 3187075) (lf 7305649324896429572116) (lf 1187977)) (node (lf 105015642742935) (lf 112160789856286) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120885321) (lf 9298023798844391161900) (lf 8120885321) (lf 8120885321)) (node (lf 112434676557187077582389332) (lf 1130534358420930582) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10551960965571011592206) (lf 15033172035) (lf 127554355527716) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 131953610063926) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 8855392017465150701620) (lf 1843423) (lf 1843423)) (node (lf 8121147497) (lf 1269816) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 11074084997) (lf 3162391) (lf 1062946278210371592) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 1008918479804039244) (lf 8781695123058330501190) (lf 8633859947400709554314)) (node (lf 7047028745) (lf 9150395795362336374814) (lf 7047028745) (lf 7047028745)) (node (lf 136904835915977) (lf 9298167936022699835476) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95117487743115) (lf 3162443) (lf 8559964868217642598414) (lf 95117487743115)) (node (lf 1466419) (lf 8855220860888101011472) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 954868679756480552) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735787) (lf 138000521609230) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12147925139) (lf 10939924496) (lf 8781541973183208931348) (lf 12147925139)) (node (lf 66524816023605) (lf 14362001448) (lf 66524816023605) (lf 66524816023605)) (node (lf 778267) (lf 8855446056262632734764) (lf 778267) (lf 778267)) (node (lf 136905641074869) (lf 138000521805862) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 319523) (lf 107212987236382) (lf 8560172046994641551398) (lf 319523)) (node (lf 12819226783) (lf 123158724870216) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 8855337975369133785142) (lf 1892515) (lf 1892515)) (node (lf 1040507) (lf 1062958374113345606) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 129751499767816) (lf 4764852231)) (node (lf 130304812916909) (lf 1135039060579942512) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925323) (lf 8265060166213724373022) (lf 1925323) (lf 1925323)) (node (lf 16040943787) (lf 1130480481410842632) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879698046982) (lf 3473761) (lf 8781397854696597929998) (lf 9961448981879698046982)) (node (lf 64324987297813) (lf 7896107262643771342864) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 1144026463994478632) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372026984762366017710) (lf 1130485979774369812) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10256777044238822162438) (lf 13087637548) (lf 891795194289520662) (lf 10256777044238822162438)) (node (lf 1564861) (lf 136350985551916) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 7896071250339426730030) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440148023) (lf 11812429880) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88255274414894044026257412) (lf 116561319460904) (lf 127555160834104) (lf 88255274414894044026257412)) (node (lf 680003) (lf 138552693194836) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 8855337980866691924032) (lf 7852564517) (lf 7852564517)) (node (lf 1139548161054703804) (lf 1099008061853302892) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 792711608869699592) (lf 1106053)) (node (lf 819750800901554310) (lf 1144009973803499566) (lf 15973351534) (lf 819750800901554310)) (node (lf 8412670172896167502018) (lf 819741997224230942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 7896161336625625464904) (lf 7986798663) (lf 7986798663))) (node (node (lf 9740061023700435124228) (lf 3178809) (lf 1044931879969292300) (lf 9740061023700435124228)) (node (lf 131403519221931) (lf 7084261372214724771856) (lf 131403519221931) (lf 131403519221931)) (node (lf 1663119) (lf 954857684640038952) (lf 1663119) (lf 1663119)) (node (lf 139104127639757) (lf 10402988040) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 97316511015053) (lf 3375473) (lf 8707754993589701623822) (lf 97316511015053)) (node (lf 65424767508519) (lf 9298239956233342550032) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 7527082324569524437036) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 738675561106538518) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237129) (lf 13690830915) (lf 891802890870915108) (lf 1237129)) (node (lf 4094074925) (lf 117659824472116) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 8265006135112823734324) (lf 8523603999) (lf 8523603999)) (node (lf 140204310192311) (lf 108862053597240) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 872488965) (lf 3326217) (lf 90169080578056) (lf 872488965)) (node (lf 10920940896786378440740) (lf 918844288233209928) (lf 15972810808) (lf 10920940896786378440740)) (node (lf 15503777927) (lf 9297933719155262193694) (lf 15503777927) (lf 15503777927)) (node (lf 66527500738633) (lf 9371900864724097204300) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624254603) (lf 3178821) (lf 666610813934665742) (lf 13624254603)) (node (lf 97318524526737) (lf 7822194185559232315408) (lf 97318524526737) (lf 97318524526737)) (node (lf 1974473) (lf 954862082686615592) (lf 1974473) (lf 1974473)) (node (lf 9298240007368015970476) (lf 1071941932861472780) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3422740499) (lf 3416479) (lf 7231871355800711905300) (lf 3422740499)) (node (lf 1107989974220161190) (lf 131951999451166) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967241) (lf 9371846803936382615596) (lf 8120967241) (lf 8120967241)) (node (lf 112434676557187076642734132) (lf 747687708499165220) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10671546511) (lf 16107044931) (lf 96768163774502) (lf 10671546511)) (node (lf 4228309023) (lf 109964048269376) (lf 4228309023) (lf 4228309023)) (node (lf 827427) (lf 9298122882434240004148) (lf 827427) (lf 827427)) (node (lf 66528306077753) (lf 1130531062973005892) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221601413) (lf 3359007) (lf 1044909887320424456) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 963886879429279828) (lf 9076870049835984470086) (lf 11068316684945203691532)) (node (lf 15638012103) (lf 9150404802561591132190) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 9372026969911710318676) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112711552868493) (lf 3457357) (lf 792723703900438542) (lf 112711552868493)) (node (lf 12282405043) (lf 8855247882485865283600) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 954873077803057192) (lf 1744981) (lf 1744981)) (node (lf 16175194343) (lf 1130511268139532302) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408773) (lf 900809545336029200) (lf 8707908119275567382548) (lf 14295408773)) (node (lf 11511308765289750364200) (lf 16912449576) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1810635) (lf 9372026947921477763116) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 882796796832153638) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1400995) (lf 1080971123556745246) (lf 8707755006783841157158) (lf 1400995)) (node (lf 1441187619047702584) (lf 139651399532616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 8265060179407863906358) (lf 1990851) (lf 1990851)) (node (lf 2056427) (lf 1130538759688732742) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9597689991) (lf 3162411) (lf 639588116658765836) (lf 9597689991)) (node (lf 8707655931444491223180) (lf 9664004112) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 8265096195010743402526) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 747682759421771784) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745239183) (lf 3162467) (lf 882802293517877262) (lf 11745239183)) (node (lf 99517816152213) (lf 9371846788543219826704) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 1135023662652096552) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 202317723713644) (lf 96767426330644) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 12282159251) (lf 13087653934) (lf 108861718052886) (lf 12282159251)) (node (lf 2056381) (lf 100067235512366) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 7822320302841473335342) (lf 8389402717) (lf 8389402717)) (node (lf 69826975031351) (lf 138001864065092) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125906229436549) (lf 131954482479144) (lf 135251742343224) (lf 125906229436549)) (node (lf 1728707) (lf 136353804124246) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 8855355995265201438784) (lf 15638241477) (lf 15638241477)) (node (lf 2089087) (lf 1130537662861443182) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 792714907404632072) (lf 1597573)) (node (lf 8486322024707295297670) (lf 954870335466537012) (lf 1098986069003108408) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 1008893184392364062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 9371900862525073948744) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205152083120300038) (lf 3391803) (lf 882782497342423052) (lf 9740205152083120300038)) (node (lf 105015240155279) (lf 819734300642836496) (lf 105015240155279) (lf 105015240155279)) (node (lf 1826959) (lf 1135001672419213352) (lf 1826959) (lf 1826959)) (node (lf 132507057823949) (lf 738675560435449868) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1187983) (lf 3539313) (lf 8707908115977032499214) (lf 1187983)) (node (lf 65424633258007) (lf 9372080975723843518480) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108003719927611542) (lf 9371756731943835041836) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16309182643) (lf 138000521674774) (lf 16309182643) (lf 16309182643))) (node (node (lf 253979) (lf 14227767363) (lf 11006312484) (lf 253979)) (node (lf 12953559213) (lf 138550545711156) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 7822320306140008218676) (lf 1827031) (lf 1827031)) (node (lf 9372063017957968232630) (lf 129752774836280) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 7305658325498614562824) (lf 1409392645)) (node (lf 3020251147) (lf 1080973874818842696) (lf 8560181070686570725444) (lf 3020251147)) (node (lf 57729259987013) (lf 7895990176750040891422) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 9298239989218691383372) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 24740152582155) (lf 3293509) (lf 9002677718788222386190) (lf 24740152582155)) (node (lf 106114751766673) (lf 9150359758868735950864) (lf 106114751766673) (lf 106114751766673)) (node (lf 1974417) (lf 864791188308672552) (lf 1974417) (lf 1974417)) (node (lf 69826572574827) (lf 16845471756) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161207443) (lf 3539325) (lf 891809493175287828) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 11543085096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248285167688) (lf 7896161321232462676012) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 139104664576213) (lf 891802896575283236) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302673) (lf 16643981379) (lf 1062946280223637542) (lf 1302673)) (node (lf 8523341855) (lf 123158187999296) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 9371954894725486215220) (lf 1892581) (lf 1892581)) (node (lf 136905775554793) (lf 1130534361507938372) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 7231862348606289805445) (lf 3490079) (lf 8707745983091911983112) (lf 7231862348606289805445)) (node (lf 11068532865973856010252) (lf 1144030866671910996) (lf 9003074085033454960744) (lf 11068532865973856010252)) (node (lf 13490495625) (lf 7822320294045380313118) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664621465800) (lf 9372062999808240975958) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7527046280383705464964) (lf 3211609) (lf 8560027918612425900046) (lf 7527046280383705464964)) (node (lf 16308953267) (lf 7896026197850478526480) (lf 16308953267) (lf 16308953267)) (node (lf 7852433477) (lf 1117002666804314152) (lf 7852433477) (lf 7852433477)) (node (lf 16175194287) (lf 1130531059349127182) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 1135014318145765392) (lf 90170020102166) (lf 1237015)) (node (lf 499763) (lf 100067101294636) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 7822239238048180518958) (lf 1827019) (lf 1827019)) (node (lf 9150688575524852891828) (lf 1044926383417786406) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 24741763391493) (lf 95668450738216) (lf 108862791794726) (lf 24741763391493)) (node (lf 175926223028280) (lf 131955086458956) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315726437) (lf 9298113876334496874550) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050675347548) (lf 1130533264412213352) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10134610055) (lf 3391789) (lf 6125057699778824273932) (lf 10134610055)) (node (lf 1433647) (lf 100065222246416) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601103884) (lf 8265105202209998159902) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129722662957) (lf 85221278416904) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 96217938911367) (lf 3178857) (lf 1071953477867782158) (lf 96217938911367)) (node (lf 134702859460773) (lf 9298077826646756917264) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 1080987063388209192) (lf 1761367) (lf 1761367)) (node (lf 16175194349) (lf 1130511268542185492) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429708439) (lf 13087703092) (lf 7231871364596804927524) (lf 14429708439)) (node (lf 2056383) (lf 116559910174766) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 9150539919346505515054) (lf 15101305045) (lf 15101305045)) (node (lf 136905775538359) (lf 138004279984232) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1026919682161262724) (lf 783720904101576748) (lf 1062957276011003972) (lf 1026919682161262724)) (node (lf 97926090784102505085681668) (lf 136354475212896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 8855392024062220468288) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544365527102) (lf 1130538762775740532) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 7305586267904576503816) (lf 1597575)) (node (lf 31338833174537) (lf 864791194952532022) (lf 1071965570347876408) (lf 31338833174537)) (node (lf 12027736542807803314182) (lf 1144001175226744862) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911047) (lf 9298122893429356281928) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731907717) (lf 3350935) (lf 107761535320076) (lf 9731907717)) (node (lf 131403384938639) (lf 1008885487810969616) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 954858784151683112) (lf 14966907023) (lf 14966907023)) (node (lf 132507057627309) (lf 96766419492876) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731940489) (lf 3252619) (lf 9076870019049658892302) (lf 9731940489)) (node (lf 93696104730988573316399126) (lf 98966650126366) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839167561) (lf 9297978762848117375020) (lf 5839167561) (lf 5839167561)) (node (lf 68727597867093) (lf 1130512368188047382) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1302559) (lf 14362001475) (lf 8781541981979301953572) (lf 1302559)) (node (lf 16980091053) (lf 112162400469046) (lf 16980091053) (lf 16980091053)) (node (lf 1826975) (lf 9298059832039456702516) (lf 1826975) (lf 1826975)) (node (lf 2039929) (lf 138005084799032) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 91268592222216) (lf 4630683653)) (node (lf 11611234443) (lf 1144024269602144328) (lf 129755526299716) (lf 11611234443)) (node (lf 57729259986953) (lf 9371729702649489375262) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 9150548947436481200212) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42332338626565) (lf 3227975) (lf 792716007318929422) (lf 42332338626565)) (node (lf 1080961229026328720) (lf 7084333429808762830864) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16175079569) (lf 1080963973643681832) (lf 16175079569) (lf 16175079569)) (node (lf 69826438291503) (lf 1130485979371716622) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1243039678052057092) (lf 3441023) (lf 1044916484390191124) (lf 1243039678052057092)) (node (lf 35737953558569) (lf 12885426216) (lf 35737953558569) (lf 35737953558569)) (node (lf 761931) (lf 9298113870836938735660) (lf 761931) (lf 761931)) (node (lf 139104933028053) (lf 1071946881670430756) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1843345) (lf 16913031292) (lf 891803990382542886) (lf 1843345)) (node (lf 17114341567) (lf 139650862661696) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 9298023804341949300790) (lf 1876131) (lf 1876131)) (node (lf 136905708437736) (lf 13154345028) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 108860778528776) (lf 2617319431)) (node (lf 103915728511141) (lf 1080987066810892384) (lf 135255768875116) (lf 103915728511141)) (node (lf 12175328511995280900106) (lf 9150485867354883948574) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040960235) (lf 9372081019704308629600) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204107) (lf 3490139) (lf 7231871352502177021966) (lf 17043571204107)) (node (lf 64324987412517) (lf 9150449830861283524624) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 963882476215304232) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114718439) (lf 1130534357884059662) (lf 17114718439) (lf 17114718439))) (node (node (lf 47830836371463) (lf 1335336) (lf 96767090032662) (lf 47830836371463)) (node (lf 516147) (lf 116559775957036) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 9371765740242601426990) (lf 2056403) (lf 2056403)) (node (lf 69827109511283) (lf 1130537658029604902) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 55528894341157) (lf 109964249595944) (lf 134151559610406) (lf 55528894341157)) (node (lf 106115624304816) (lf 117661971955796) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852630117) (lf 9371954895824997842998) (lf 7852630117) (lf 7852630117)) (node (lf 114852565098911132447113276) (lf 15570526312) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 8707601870102859120652) (lf 13355901063)) (node (lf 61027123585039) (lf 116557896908816) (lf 61027123585039) (lf 61027123585039)) (node (lf 13758931085) (lf 9150593953745941037086) (lf 13758931085) (lf 13758931085)) (node (lf 68726792429645) (lf 1130512367248523272) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 6420178585566483398790) (lf 3342697) (lf 891790796243009550) (lf 6420178585566483398790)) (node (lf 1098981675319574692) (lf 9298113855443775946768) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426781003799) (lf 1117024657037197352) (lf 65426781003799) (lf 65426781003799)) (node (lf 16175194289) (lf 1062934734143586324) (lf 16175194289) (lf 16175194289))) (node (node (lf 100615985488019) (lf 12886237248) (lf 91270471270436) (lf 100615985488019)) (node (lf 1400987) (lf 136351119769646) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 9150593962542034059310) (lf 16980353229) (lf 16980353229)) (node (lf 136905775440087) (lf 138005085290612) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 56628003282983) (lf 918841537910636588) (lf 1071965574777389126) (lf 56628003282983)) (node (lf 117111747322053) (lf 138554572243056) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 9298122889031309770816) (lf 1892455) (lf 1892455)) (node (lf 1148555360443678942) (lf 6124949611188743929864) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 286727) (lf 3162371) (lf 76974940848136) (lf 286727)) (node (lf 100617059360903) (lf 1144008874291871788) (lf 15570698344) (lf 100617059360903)) (node (lf 117111747289221) (lf 774706000279437342) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986864231) (lf 7822338331533634011208) (lf 7986864231) (lf 7986864231))) (node (node (lf 40133315338247) (lf 3359031) (lf 91268860657676) (lf 40133315338247)) (node (lf 11142328850567594819598) (lf 138548129792016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854107422429315212) (lf 9372062969021915398174) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 1130534357481406472) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 149534722342920) (lf 3211631) (lf 7305793436785970806798) (lf 149534722342920)) (node (lf 1499191) (lf 9150593946049359642640) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 8264925065921484406828) (lf 135804116164759) (lf 135804116164759)) (node (lf 1085498367919587504) (lf 1130538756333289492) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7896026205551422750854) (lf 13422362691) (lf 1062946280089419812) (lf 7896026205551422750854)) (node (lf 4362575925) (lf 109963242962996) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 8264961099116549947444) (lf 6510338079) (lf 6510338079)) (node (lf 135805995245751) (lf 2056368) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1597587) (lf 3211529) (lf 738665109437841416) (lf 1597587)) (node (lf 57727112224777) (lf 1144021519950659638) (lf 15570108472) (lf 57727112224777)) (node (lf 127008023060679) (lf 8264916051025648255006) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 9372081006510169096264) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3506497) (lf 6051198666989325418510) (lf 2885787659)) (node (lf 8781505959783715618958) (lf 7084324422609508073488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1974477) (lf 819754091852234792) (lf 1974477) (lf 1974477)) (node (lf 9298240007368016167116) (lf 1130531059214909452) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11879456905) (lf 3219847) (lf 90169885884436) (lf 11879456905)) (node (lf 135802505322663) (lf 116558836432926) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510256201) (lf 7822320301741961707564) (lf 6510256201) (lf 6510256201)) (node (lf 112434676557187077582389300) (lf 1130537656955863062) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10551960982613777399830) (lf 15033983072) (lf 129753378816036) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 136351656640566) (lf 4362592287) (lf 4362592287)) (node (lf 1843421) (lf 9150539922645040398388) (lf 1843421) (lf 1843421)) (node (lf 66528440295481) (lf 2056248) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13221568645) (lf 3211543) (lf 1071953477465128968) (lf 13221568645)) (node (lf 1417261) (lf 1080976073842098252) (lf 9076843028238220197958) (lf 1417261)) (node (lf 13490512069) (lf 7379517371482252951582) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803301) (lf 9371954912317672259668) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112709673787531) (lf 3293515) (lf 8781325797102559870990) (lf 112709673787531)) (node (lf 3691421747) (lf 9371729694952907980816) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 1008911876090232872) (lf 16309215443) (lf 16309215443)) (node (lf 16175194347) (lf 85221681070094) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295408787) (lf 9664225296) (lf 9002902902068126203924) (lf 14295408787)) (node (lf 66524279119913) (lf 15033172008) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608356753915930) (lf 9150593961442522431532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461525) (lf 91263223513115) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 352291) (lf 963877533244899358) (lf 9002893904764476096550) (lf 352291)) (node (lf 17114325167) (lf 131954818023496) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 9150485880549023481910) (lf 1990891) (lf 1990891)) (node (lf 2072827) (lf 1130533262130511942) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 134149546344456) (lf 2617434119)) (node (lf 130304007577741) (lf 1144046259834699888) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663115) (lf 8855355976573503766558) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 1130484879457419272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96216999387275) (lf 3490145) (lf 9076545759876487626766) (lf 96216999387275)) (node (lf 93089501971846011145191444) (lf 8855337954478412857360) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 963886874261880872) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 738675560972320788) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044239291965446) (lf 11677319203) (lf 1107967979624529942) (lf 10256777044239291965446)) (node (lf 1548467) (lf 138550008840236) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 8265006131814288850990) (lf 1810525) (lf 1810525)) (node (lf 69826975260759) (lf 11812167736) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99517413499013) (lf 117660831105064) (lf 129754184122424) (lf 99517413499013)) (node (lf 1614019) (lf 139652204838996) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 9150485886046581620800) (lf 6778560549) (lf 6778560549)) (node (lf 1139548161054572732) (lf 1130537662727225452) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 639585917635510280) (lf 1138821)) (node (lf 1035927981531652258) (lf 819754099167117364) (lf 16376004724) (lf 1035927981531652258)) (node (lf 7822338331541218279556) (lf 900806791724859422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 8855392028460266979400) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205138888510980100) (lf 3211577) (lf 1062946278478807052) (lf 9740205138888510980100)) (node (lf 105015240155303) (lf 8855148803294062952464) (lf 105015240155303) (lf 105015240155303)) (node (lf 1827015) (lf 963864884028997672) (lf 1827015) (lf 1827015)) (node (lf 139104127639725) (lf 16845438984) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956873) (lf 3408241) (lf 8781541969884674048014) (lf 9731956873)) (node (lf 65424767508503) (lf 9372026932528314974224) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951430) (lf 7822230229749414133804) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662515) (lf 747682760361295894) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220745) (lf 13691805772) (lf 1044925280483213348) (lf 1220745)) (node (lf 8389107765) (lf 123157382692916) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 9150449850652492824628) (lf 15101321431) (lf 15101321431)) (node (lf 135805189939383) (lf 138001997414456) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1409359877) (lf 3293453) (lf 792724803009429512) (lf 1409359877)) (node (lf 10920940888539839889416) (lf 963880277192015907) (lf 1108019656671526968) (lf 10920940888539839889416)) (node (lf 8486466154191170060422) (lf 6715398556030482104350) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139051561) (lf 8855401037858544992332) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11476787339) (lf 3195205) (lf 7305577264003856629774) (lf 11476787339)) (node (lf 132503030849709) (lf 7895981161854204739600) (lf 132503030849709) (lf 132503030849709)) (node (lf 1646737) (lf 1008905279020367912) (lf 1646737) (lf 1646737)) (node (lf 9298226494919463764140) (lf 1130534357749841932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5570224147) (lf 3441021) (lf 7305658332095684329492) (lf 5570224147)) (node (lf 1107989974220161174) (lf 136350046027806) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691900407449786155080) (lf 8265060173910305767468) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 139104933028083) (lf 96768030367780) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14966579351) (lf 16107724912) (lf 882802295128490022) (lf 14966579351)) (node (lf 8523341879) (lf 112163071557696) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 8855446060660679245876) (lf 942183) (lf 942183)) (node (lf 8121131065) (lf 1062957274601717828) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 1062924286098341896) (lf 11074183301)) (node (lf 11068532865973856059428) (lf 963886881576763476) (lf 134153707094086) (lf 11068532865973856059428)) (node (lf 13490512009) (lf 9297978755151535980574) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664621465828) (lf 9298276022413756923988) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112711552835717) (lf 3490125) (lf 738668407972724750) (lf 112711552835717)) (node (lf 12148170899) (lf 9297969740255699828752) (lf 12148170899) (lf 12148170899)) (node (lf 5704933445) (lf 963880277192015912) (lf 5704933445) (lf 5704933445)) (node (lf 132507192058031) (lf 891797947900542990) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295670933) (lf 900827137522073616) (lf 127553281785876) (lf 14295670933)) (node (lf 11511308769138242404392) (lf 17046683688) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2056413) (lf 9372080991117006307372) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 1130511269750145062) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1466531) (lf 1135014319085289502) (lf 8781541983078813581350) (lf 1466531)) (node (lf 1441187619047702584) (lf 116561923440716) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 8855355989767643299894) (lf 1990819) (lf 1990819)) (node (lf 2072701) (lf 13288824902) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 792714907673067532) (lf 10134560903)) (node (lf 8707709976289488486540) (lf 94567664025616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124504285601153092) (lf 8855392005370522796062) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792478765) (lf 1130494775062216712) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911371) (lf 3195235) (lf 891809492772634638) (lf 96217938911371)) (node (lf 134702322573477) (lf 7822338300747308433424) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098995421161226388) (lf 1144030862041055272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 202317723713640) (lf 138000521658388) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 14429642899) (lf 12080021539) (lf 127553416003606) (lf 14429642899)) (node (lf 1564851) (lf 105564793733166) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 8265042160611307880494) (lf 6241820749) (lf 6241820749)) (node (lf 113038991888536552793096246) (lf 108863463579718) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 810742502000967812) (lf 138551552344104) (lf 1441848) (lf 810742502000967812)) (node (lf 1613893) (lf 138552827412566) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 9150503900445091135552) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902529118) (lf 1108016360619688046) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 8707529810309797806088) (lf 1138823)) (node (lf 31338833174565) (lf 1008913530995081268) (lf 13153894456) (lf 31338833174565)) (node (lf 1630279) (lf 1080950779504033822) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 8265105225299742343240) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205152083120300036) (lf 3473723) (lf 1044912086343680012) (lf 9740205152083120300036)) (node (lf 131403519221903) (lf 900799095143464976) (lf 131403519221903) (lf 131403519221903)) (node (lf 1958031) (lf 810743593928343592) (lf 1958031) (lf 1958031)) (node (lf 132507057823917) (lf 1130494775330652172) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11879456911) (lf 3195253) (lf 9076842997451894620174) (lf 11879456911)) (node (lf 65424633159703) (lf 10603528222) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553853078) (lf 7822239236948668891180) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056519836713138) (lf 85222217941014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 14228676692) (lf 8707745998485074772004) (lf 1302683)) (node (lf 16980123837) (lf 139650057355316) (lf 16980123837) (lf 16980123837)) (node (lf 17114587351) (lf 7896107282434980642868) (lf 17114587351) (lf 17114587351)) (node (lf 9150697582724241866934) (lf 138004547862584) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2483134469) (lf 3408145) (lf 8560036922513145774088) (lf 2483134469)) (node (lf 7181017131) (lf 1135017070347386952) (lf 9076689904751377694788) (lf 7181017131)) (node (lf 40136939708425) (lf 8264925058224903012382) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 9372026965513663807564) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42332338626571) (lf 3342661) (lf 9076464695083194810382) (lf 42332338626571)) (node (lf 132504104607917) (lf 9297933711458680799248) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174915785) (lf 900819985864507432) (lf 16174915785) (lf 16174915785)) (node (lf 69826572574823) (lf 698139315632504846) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161436819) (lf 3359103) (lf 11812372500) (lf 14161436819)) (node (lf 35737953558581) (lf 11677319208) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549304248956272712) (lf 8265096202707324796972) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 139104664576181) (lf 1130512369127571492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1581215) (lf 16644595832) (lf 1098975077242667046) (lf 1581215)) (node (lf 12953575607) (lf 131954281152576) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 7822284278442500816950) (lf 1925349) (lf 1925349)) (node (lf 136905708437736) (lf 1130537660042870852) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1105927) (lf 3178789) (lf 9002893888271801679880) (lf 1105927)) (node (lf 97318390292645) (lf 1008923977362178134) (lf 134155988795496) (lf 97318390292645)) (node (lf 128106595131529) (lf 7896107270340352737310) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621449416) (lf 9298240000213807661152) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 918828891648401546) (lf 3277145) (lf 90169483231246) (lf 918828891648401546)) (node (lf 8929043885775664726162) (lf 9297978747454954586128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704818709) (lf 1135017065582231592) (lf 5704818709) (lf 5704818709)) (node (lf 17114718443) (lf 1062934733740933134) (lf 17114718443) (lf 17114718443))) (node (node (lf 30238650327059) (lf 10940039198) (lf 792724803948953622) (lf 30238650327059)) (node (lf 499755) (lf 105564659515436) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 7896026214343152943150) (lf 2056415) (lf 2056415)) (node (lf 9298262528114529304756) (lf 1130531060959739942) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 55528357437477) (lf 98966985670696) (lf 8707908129171172032550) (lf 55528357437477)) (node (lf 175926223011896) (lf 136353133035596) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852597349) (lf 8855446061760190873654) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675347516) (lf 1071984265065775208) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208351879) (lf 3440941) (lf 792723703766220812) (lf 11208351879)) (node (lf 61026049810471) (lf 105562780467216) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980237) (lf 9150548917749667250206) (lf 13758980237) (lf 13758980237)) (node (lf 68727060930637) (lf 137997836550152) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480967) (lf 3211625) (lf 1107982274886811662) (lf 10671480967)) (node (lf 134702859460757) (lf 9371864802941729341456) (lf 134702859460757) (lf 134702859460757)) (node (lf 7986667591) (lf 1117015860944044072) (lf 7986667591) (lf 7986667591)) (node (lf 132507192107185) (lf 1130512368053829652) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159239) (lf 12215148598) (lf 7305658340891777351716) (lf 12282159239)) (node (lf 1466539) (lf 117659421818926) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 8265105211006091182126) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672231) (lf 129754184507500) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1368103) (lf 878297596391964716) (lf 13154779204) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 138553498501216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 9150539929242110165056) (lf 16443547845) (lf 16443547845)) (node (lf 115457101795695841518534718) (lf 16846323828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 8707538817509052563464) (lf 1204363)) (node (lf 57728185999399) (lf 900819991971561526) (lf 1098987168514752568) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 6420241643651337650206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 9371909869724328706120) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004101) (lf 3375425) (lf 108861046964236) (lf 13490004101)) (node (lf 7010555477762724118670) (lf 1080943082922639376) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040648847) (lf 1008901980485435432) (lf 16040648847) (lf 16040648847)) (node (lf 139104127590605) (lf 85221546852364) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187981) (lf 3277175) (lf 7231799298206673846292) (lf 1187981)) (node (lf 100617327796375) (lf 100066161770526) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120885333) (lf 7822284272944942678060) (lf 8120885333) (lf 8120885333)) (node (lf 68727597867061) (lf 1130531059885998102) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 34636696838159) (lf 14362894422) (lf 9076689887159191650340) (lf 34636696838159)) (node (lf 1135012671898681516) (lf 116560447045686) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17114587295) (lf 9371846808334429126708) (lf 17114587295) (lf 17114587295)) (node (lf 66528440393833) (lf 135250333057080) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630814725) (lf 3195157) (lf 96766150508552) (lf 4630814725)) (node (lf 15772000427) (lf 954875284275494988) (lf 130855037943876) (lf 15772000427)) (node (lf 7047028805) (lf 6715425577628246376478) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487591464) (lf 9298122900026426048596) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 42334217707533) (lf 3260743) (lf 675618013189423118) (lf 42334217707533)) (node (lf 8855301943827497320592) (lf 7379481334988652527632) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080987069563076752) (lf 1116992771199516712) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 110621361578709332567834670) (lf 747682759824424974) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1243039680132456466) (lf 3473791) (lf 1107966880112902164) (lf 1243039680132456466)) (node (lf 66524816023607) (lf 13422362664) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007709) (lf 9371900847131911159852) (lf 1007709) (lf 1007709)) (node (lf 139104933028021) (lf 11007123492) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1843393) (lf 17046986878) (lf 1044926379994841126) (lf 1843393)) (node (lf 12819292335) (lf 112163608428616) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 7822320307239519846454) (lf 1925351) (lf 1925351)) (node (lf 16712122600) (lf 16845930564) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 8707908112678497615880) (lf 4764803079)) (node (lf 97318390243469) (lf 1080987068958376032) (lf 135255903092846) (lf 97318390243469)) (node (lf 1679563) (lf 9298059819944828796958) (lf 1679563) (lf 1679563)) (node (lf 15906726091) (lf 9298276037806919712880) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204103) (lf 3318163) (lf 7305658328797149446158) (lf 17043571204103)) (node (lf 31339638464533) (lf 9298023783451228373008) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 1008918473160097832) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773452463) (lf 1130537656418992142) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 1597480) (lf 891809493309505558) (lf 47832447049751)) (node (lf 516139) (lf 117659287601196) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 7379562416274619760686) (lf 1728667) (lf 1728667)) (node (lf 69827109511271) (lf 11141341222) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 88255274414894044227608610) (lf 112161125400616) (lf 135251071254566) (lf 88255274414894044227608610)) (node (lf 565315) (lf 123159530176596) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 7527172407557188288576) (lf 7315693637) (lf 7315693637)) (node (lf 139104664527069) (lf 16846225512) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13356032135) (lf 3408175) (lf 90169349013516) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 117657408552976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15906611405) (lf 9298167906335885885470) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429613) (lf 1044920334828765192) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1187857) (lf 3195245) (lf 1044913185855307790) (lf 1187857)) (node (lf 1098981675319574676) (lf 9371900831738748370960) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426780905495) (lf 1135039055815114792) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175177961) (lf 1130533258775068692) (lf 16175177961) (lf 16175177961))) (node (node (lf 118208171532435) (lf 12885450816) (lf 96768029556772) (lf 118208171532435)) (node (lf 2056363) (lf 138550143057966) (lf 2056363) (lf 2056363)) (node (lf 1135030266232471756) (lf 9298167915131978907694) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 136905775440055) (lf 138005219508342) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 56628540153895) (lf 1008900885470511148) (lf 1098987172541661254) (lf 56628540153895)) (node (lf 125907840344261) (lf 139654083887216) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 8855446067257749012544) (lf 7449944167) (lf 7449944167)) (node (lf 1148555360443678910) (lf 792710509358055432) (lf 1148555360443678910) (lf 1148555360443678910)))))))
set_option maxRecDepth 524288 in
private def p39035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c6602f92c905224802989c141107e223a986c007000217fc3d885db26194b262688085010e017402c805726260c1c96880ff2592124c86e848f0912111c1f490db0a0a10bc310861721ce1ea498c5313a626134498d44858be61214206531d8be6121420a531b84ea0fa41838085010e03fc02e805900ae42ac24990dd21b6111c2448491091e4394282842f0b6a188430b90e721c21ea435f90e308f61c0c25f8411037200440c34505888e3afc76090db0a1a141487385650f524c4438293198f7e335298bc5790ac94b3e0028001259d20fe493883ea62b0e4c0e0491b902e246a989c30725f7015c97d4edd8912123c28285649db73b7476d8564a623169c23c84bea61f176c16f930d8c7a078c985d12511ed4ad62fd805308211afe3038009000e175437486590c7a23d440488ed120a16cc3b486bea26b237c45a44d189a20c1c02d805d00be015c89a92b522b24c260e5820ca56b0c1c268913500b6017402c805725a247f624990baa26b021404380ff00ba017c02b8189226a47f495a81ad01fa008497e91d4a5ff135c002800125fd4bf602b820ca59f05049578534a31b2354892c92710b13b16762918d24421e9442f4ec58f623b1442f84d722494ad6042808700ba017c02c805721be42bc87e81cb042a135c30f8619221e3b1488551fd810a021c07f805d00b2015c1f492d10912124c248848f1d823afc85490db21ca135c76290e10e0a113495a513580ba017c02c8057259243bc8d8913523c6125c0e5821509ae47f430c8ec523f14b2696890ab89264362268c4d1060e016c02e805f00b2015c85592cf25fa124c97d90ba90bf17fc2ec800700024b2431e80bf11fa078440cc81910bd4b3e0c490ab259e4c14984805d00be4752984c085010e017c02c805703960a4c148910f215e43f426b8ec5260f215488553058312021404380ff00ba016402b83e90912124c248848f25f6436c8548ec121ca3afc26b8ec521c21c1495ac617085e13d4286850521ce15943d485a7256a11a425f52fb83964afa96dc19b01614b3e0c483ef00ba017c02c808300ae4c1407d92fb07de0214043805d00b2020c02b8491089a4b6c967530589564c0607f81c0a59f436c85490e121ca43de26b8ec4a1e70a3c1448382a157016c02f8059103e0624042808700ba017c02c8057259e210487791b123c644d424b81cb09ae47f4762885523f13b1600480010bb217fc3d893009083021c07f805d00b2015c1f484890926123c7628ec321b243ac855862509ae10bc27a850d0a0a43dc2b287a90b4e4ad4234846d097e43cc42086ff21e14b3e0c48085010e016496790f5801200042498491089a43ac85590f121ea1ec426b85d90bfe4c02981c5d9260318f495583f8a5ff14d446a8927107e04f297ed0c30522456297dd2db21bd4be648588d6a5ef0b8c6d348418bb20024002800107f222bc459880d102623544208535027a1ec4899520b8bfe180490552db83964b6a979c2ef0bf21c3c3ab52e789264b9a96dc2130c32189422d484da5b62132977c6b3054913462688307010a021c97992ef25ee2d62977c05d00b24bba97bc3b925eb0e541ee52f385562cd2411c84d10464bc647085a2a5df015c967842509264364975c1cb04254b3e1f7805d00be020c02b91b10396116c42ac619042513460db92cf010e02fc26892ea903f457c24990bc89a31f1402c805b037e207c59184d11789207e0df87c500b601642518bd3164a13462c281950346213442a8823103e23844a085a30fe613443b1876d25694bae1dc92eb25a62f32976c56d17954bae97586e30b360ee497452eb89462f6a974c7c910054b9e24882a4a55b1e9430092aca5cb1f2410a861f0c462012971c62304254b860e58214a5bf06e459052cf87464b3c0428b3ca5bb03ec15252db9272238296ac147029a00a2967c3ad07564b3c1d683af25aa0e8496952d98af213aa96bd2bd0b454b560db8b32a5a71f242cd86e310054b460e5862504294b3e0db8b1aa59b22bc493888ea597130427852c98bfe4ab2963c90b1081240648e8900a58b4ac429852afa55e20fa961c7c70fd14b0649388aea57f189410948d39272234a43ac92d10e94af649588e2a5772ccc0db8bbca57322d446f885ca56f15f424352b5801200041fa92b38a6a4ac645792af924e23523ffc7c90ffd4ab600480010bb20fdc31e92ab915e249c47b4d5f87520ecc6af52a98e3e0e3c3ec52a78cba1aa2952c9370dd94a8e4428923125d4a8611d82a08caf16d43c946558caa16d432b529f8c361e4a49bc93712722432488c6ed103b2074488529da4d224a294dc1cd039e0e0a94cc23b04dd4a5e430892511594a561b482a0a5271f1c1ce86a50fd54a161d19284a5234a1c1e7528f914e041441dc81f107521b6404886d0471220e4968882929f0fac1f68564929b253c4a68028a4e749cc378528d859a4a22945c38b17954a2611d839907054a1e49588a0a50b0b1c18d52838bee104a940c85724ff2494430527da4ca0f5293dc94311530f3c410c821115149e640488ed0b652206489888090fb24e443e5277898213b293ac6ed0fb649ce487892b925a24aa938c89f24df24e4426526d928249ae4748854a4d324e449b526787a6499649b8939113d0f5e0b9879687ab0f5c1a983d4a4c706542c383a7034d) (ReplayFast.packedGroup 6 0x47943d4920489c71ec43d291ec89a30f1c28344958bda103214ac5ef0ca102162ed81e0800f001c02d808500be45b2147c3c30ffd021e40b8842810b001c02d805d00b247f4042800700b601642498491218d021602b81cb0c4a084414a800700b6016414880850f3a021c38280b1889a1952043d0c50f6242fa042c29505224bec003805900b63aec75e8289051e18940e583e9010a021c07f80b30106015c244848f016206cc0c884d1092a00a48628051029a1c1422690c1199a194426a85eb21911256003805900b60a4475d828f036602cc14480b11d7a072c042808701fe015c268802900a2013c24a90c089a30b4c09888ed21e5125642f90b8852b001c02d805f00b2207a003c4d100ba017c00391d4842713742718564841b16840e0400789a2017c02c80570396001c877820d221e0a4c30f8210841b134402f8059000e43bc106832921fa444c109879d0f4e1e8c88591110e0a186475c421389a2001c02f8059041a43f418f832521de072c14a80570426202488582110b6a2102109c05900be43f418f83251da23b3c0e586bf21e50836268800710b2072c02b820d09a2017c02c800721de0a5487e805900be072c02b93070c4e017c02c8ed11d9e072c042808700ae062485784952636084c65f90f321a6170431187bd02660bbc16b48598396017c02c805721fa1ea497191129083017c02c8ed11d9e02140438189215e43dc24a931b220e0e0c869910d04ae07ca35fc3db00be01647688ecf010a021c07f8189215e1254885870505864a3412e90d310820b7c8559106892b0214043805f00b243dc98d910721a64434482400789a20a54042808701fe017c02b81ad0532429c7a8829101fa125c2468495001e007c0cd8189030e0ca4192831f10121afc92692451f9648743d380068d7f015c40488591f9a3e3c77b8fc30f521afa42cc05710120e0c00390b10f4a1ea490c48098396186410846bf839643dc98d8fa91e6e17ec36181f5099a0b6435f400781fe001c000838307b620248598ec510b24934922919d228a235c90e4859a162492442c92229d8b097415d48598c0e1efc00380011d8a46842ed863d11ee203442c81e305b20b8416f9147228617dc38684dd0ea942c691091492162491a859c705058142c60e590f7263648dc8cf89058bf62412855c4531951429e7a8829102f64bf214cc0af053203f27a8c4d100be480275cc5eb0c9d002600480012605141616a838289a3134402e805900ae124c86d85050f521ec487390e10a1a142a282c4d100b2017424990db031242a41f48085010e015c282849121ca142c870931b21ee432c86e81c9088e014c2fd842f19aa1b0c0fa86210e8a1ef2285c3e9089a185c217450589a2016402e8493031242a475c8085010e03fc27a850b25fe437424485049d970b3419648099012159275cc4d100ba01648554eb787160f4a482c25d03e5235e300930e9123449444748139026235c29a46bf800a0004989834c89a318940e5805704221afc07f84d100b2015c97d831f092618941f4817b02e610bc25584471d9a3b2c87983db03811afe31281cb00ae1afc10848418bce002400084d705be0fe4966834c900b2f5c05f8b648d7f189402b83e9100a10bc22684ad0946124424484d109264bec18f832907de021404380ff016601640418057001200040c4816d10821afc48285d91122180431e90b311ee135c40688af07f1241614481cb1da63b5405890f300520f6c02a825d05852246303800900021764956885f0c7a11b447b880d115e0fe426b84d51d723adc85390b1216a43cc13085f50fc21ac2420d1172206447487b90b6900b1344211817b26091afe3d487a521fd141e3e4880489a318941f48295010a021c02c8057092613448768447085e05ec65b44d180b2021c042862507d2015c268842f031243d2268c4230312210223cc90b11210a56183805b00ba017c02c8057052a11e4861915f22b20a449844479860e016c02e805925f647f214ad2c909a20c1c07f805d00be016402b86bf23863d448d890df1ea60f9c0d6829501fa123424a8189001e007c897818708f21c1422985ed26224c8223cc4f500ba017c8de805921be12542468f531ea202148e587b108f2159428384c10d8617dc8e887bd09b233aa361c3e7263111e602e805f237a472c3d8805921be125c8e783e7010a11e4361931d081e10548e684ad0bee1ba48e884d919d11b0e043805d00be133427192cf05c6474214ac05d00be4b2435f91b100b2437c1458295035a3d4c7a8830701fe015c24684950d86061c0998135070623b62b283db1013169c0e046c3a592017402f80590d7e437c26891c3236203cc24a848d052e473c13a83e71ea63d44042808701fe015c0048007000206240b7912f237a4c8c8bb82df261a472c38284530bda4c442b285070982474c206860708f6473432c824b0bc2078442b880911da24142d987690d854c8e1f381c900a600a2990c4130982159235fc30700ae072c35f820ca63f1c0c35552fd83964bf298cc4150946104a35fd2c909a2017c02c82752632441c87782930d7e443a886c085010e017c02c805300a2434c98d90ae8d7f072c1838085010e017c02c8057031242bc87e82130b6a16fc31186192226442c3d486bf221a11ec38186ab04c2434c98dc2df2619)) (q (ReplayFast.packedGroup 6 0x7240f841f3839207ca207c3e7081d10561f384148ccf1f3433347e78f8e1f9a3f2c7c70fc91f8e3e387e2885f0fa421742d7839e0b5a265c3ed099507be0e481ee8367065c0d947eb8f8e1faa208c3e7082110361f3840ca5c701ec97149278b36249a286c6210a194cee03b933aa15f0f0c85740d98f920362968c07f25a14ad61f392b4a52715f4949539988fa10429cbc37706e20cb29cac0290b8608429c9c4c10a1d4e0e0b58028a1eb10fc9c142038c0a071487a820285e30bc41c1427380e2072c148821084db09b41b48272a7234c0c9588538a7171ba431c48dd8a8e0d8c9c588dca5a710fc969538f807a4b4a9c6c65d0d4d4a361df928ca71723a444c4867913a219a9c4c54b0a1d4e1e2cb84d0a70b186c32e85d0a70700f485c92ab25a543d687a863ca5c7072c19492e2a703202c45d537f8ab614629bec5950a254dee13a80e2a5a70f7c2ec92d2a6d306740e044e587c24da209ad0bf0aca04d426544df89ca137a9bcc1c504f608021fcc3df07f14dde0e28202a6eb0e6c1c153738202024210ac07b03960ca410a53718c0610729b7c5d70f5647329b6c02f01254dae0798028a6d313e420f53058c064c129b3c65f0ac923f647e882c924f1b8c2684509a1ee024a281c5090a05127624e85648a1b0fa403e850d085d23be36085b3120e249c47753658af213b240bc585102d4d8e37d865091ff249c47f536188be1592430c21d061a218404a4831924a20c2484c91d1211224e49c889306c52126424890b10514d7e26b803d02814d761468382a6b71c2c3c848bd917a4cd29acc5e90cba1bcc35548b9805e22e29abc39b05f54d561859326a48b072c92248558f020cc2279c1cb10a913be277854b09e54d4e3c0851488270f9c2095351883a22f6071883311794d3e30a864ea69b156c2aa850ea6970ddc14f53498bd6194a9a3c03d09ae04ac1fc8165115a21164928844a68b01240a945ad8b5a16a41858202a687156c287534184ea1b0204ac1c5012922be45784d7124e235429c533f8cb21a0a99ec12b02c94cee1488808a673170c2e28028a6234c44460533780b6024a281c5030ac94c662ca8564a1bf212448590de9173443c98c88b8a66b182420e53338092034a998c7710ba14cbe02f9320a2271c04327432786420c9c1c144498892194248dc92711de16ca45ac91b1169183e87b808e812f071402e80958c1e444a000c0950002025a996c3df00660fe2995c243070543de87b88aea65300cc9815327838a1844101532587c207143088203083e0c1c27a8796a6430f8430684f7083d4c6e1498808a5ff4bfc0495319924a2094049531384c609641c1531191be2192987c5c70dc94c362ea863ca60f18f4982c41d218e23d2981c3df0bc613541fc52ff905a2274461841c88370f8420d50df87c222fc20d451787d2112c86f45158a2a154c28b52fd8982144a97dc70b0bee1742969c4d707f14a0e1f39282a59b00cc04952c987c2107c0b08305117d4afe8e6805f255b23ec049882b91be20aa199c62100e610ba198c33106de0cca419c91d106549d62e785c1052201dc108430592162122180c30506ce0c02926c1950f8a16141da87f324da069a923c5950846143a922c07f257d48de0ba85990a2548762cd86d10ff948661e392d2a3fb114c2f6864c9a1347f46c883911a1147f61c583870712344a3acc54f0a920f0c400428f8ef60a3a3a9c1c9009607ba358c7590b721d4a356c6b10b6e1ab2401c36d06ca200a8e9c7c30ae602fc7a8868104a647464988879922621e28e7c71f0e4237e243dc8ab10f54736301863ca39708cc14244df89be15928e1c0ab01a146f63858750a3630efc195519f8b9e00a28cec5b522ef16dc372515f817e2f4a47ec89d11f907860e18037049607828a4c0ab01f9035605580d4a28f4a6c1c1871305ad1e6638587548f2b1e542e08798a28b072c10ac623042911d61dc84749137250c1b188ab113522264918888a2871e4c3c883290a2144be05580d2a23b066c069491789861c5a35fc927122d138e27186bea22f073411e8028a1df017c8775113861a080a888c01b0ba1443e308841d87c21072886c3e100d6107a885c85b1233242c48c5107859a0e0a881c1cb0c3e174287ed27f104943de4938826a1eb49fc47a50ef87c2107404890ed9172249441250e58f8649d286fc04708251c462e887cb0e221592869c6130c9d43260e192b903c924861d283ce9037206c49047d58ada1f521fbc3df07ed10661f08418a18f249445c50c5861a32da861c1c303c11f5e3e187d68fab1f0c3ea50c18f860e3c3eb50bf8f961c342b250b98bb210fc31e50b7838a019c185820110c30d344308925111942d611d80af01f942ce3a587e6a16305d42cc81b281b3167c1e4880281af035c00780d8a15f1f242cb878d100142ae1de87c90ee2200275bc3a51d6d429e3a387350ba13d461c886810fb53bde1c5856d1d9f160c762c5a31d770f4c29ec8e711d2229a23ac23b05560a92238c4710a7a11d275cc7c70af61cf43f549058ae619dc93a48ed877a200a3f4c57d0fd1235e23287cd0b361b5c40183710ccd217e3e387e70fd21c2c2f885d090b30ac4383484380a2103a420c4c909261442406c8271017002c406880a903f1f243b888010aa61c5a40bc5a30fea1e8e93488e08d7f) (q (ReplayFast.packedGroup 6 0xc62a33c7630c661ecaa32c0770051518e35c92a491170a1c440888aa8c31a6c961545f819a09ba952d2a50fe95176463847290e30b1c0fc887111020a02618c3b3076a30c2a2dc3b50fe649b40d4545986ee09aaa2bc4c109d151561b8826aa8a715c438e87d8a8a31504239544f8d022ff2a26d29d0fb1512e40d893ca8931db43f95447875e51163b187f2913b227449954438bf207c2a20c931119611ca97dc4ed09d2014497d543f82aa1d6c197543d8d024292a1dc5ef03e150e60f881ef0b6a00341085159817e03840d49035820a407641c8852a037456480e806b00d2406a80ed159206a019c80e515980b6017402f9158a1db017421d8611012643b420f453989ae14e497c803d11664f6a959c4d7007a4acc1fc54378bde50d602281f2a71f11449c744498bda1122448d40505c22242a19c03f280a4ae49815431826200a2a17c61104014dd63aa874f059a4dd214ec077053900060008092a85b2204438542b8b262002a14c6f90ca1509e0198509260543de017936d21ee4b4a9cdc4db27354a1603b9284a84b18143d890b8a847171c3aa542188be1042a0fc04b03e5503e2fd940ea83b00340fa541b8e1e0b5aa0cc211251a4baa046c82b0119505e02785f905f207d2a0ac04d081d504e2fd8053082950463328244a7830a449e05373805a01649b94001800e0002a07c0530825503695583f6a1fb43f40f1540b8bce4f6aa04c5ed08a61272273c05109cd1276026891c8937126c24e540585c25012a03c5e707ed0246305802d02020242a02c5e503c5500e21b841ca80320b404953ff8e0a4ff62298650a7f7053c17f53f988c2199a9fbc6170ca14fd6166832ea783045c15e489191220d3287ed3c10281024613d809121fa08029f9c62504214fc602c932f27df43b404753ed807a0b7c0f1537780ce0c2c9bb53eb8bf207d2985c03f086a078c98591cca7d30b341df832ea7cf152428953e587324a629f1c14f24ed4f860b78138a7bf17bc0f9531989824c629eec8b71032078a9edc4d707f10d464488350a7b318642f793d7a5d608440fa928d03e54f562fd81f4a7a70dc413753d18e0a19429e7c04708aa028a9e6c5fb03e5002e095800b02c94f2e12f81f2a793139427c8813902622fa9c0c12b014a00d41f0938109c94f1e02281eea78b165428753c380e6114405153c1a58e216a9dfc04708ae028a583c05d04424db21fac03d07e92c065808b070a362bea14ec29d0c3e4b82942c29d2509139603484e4a77b1cbc2e853bb859a0bea9dcc62304214ede16a85e0a76b090c2e853078c06176498353b38b3a06ca9d8d2ab0c714ebe3a284e8a75b184c2f486f30c9d24b630883e100c60714095803d1016037449653ab825624b29d4c6fb21a50fd626b83f4a74f13e499e53a58bd618543da864ea7470f0c1c1539fa64213dc9cf53a18aee1f8a9cfc8bf25f214da457c8af11554e762ba84ea82b3056440352b1a5620fca9cdc5e307f1203e2ce83c10365038e40780e2a733011c9adc5ed08214c461859310815b117c05680d2a57f01c40514c5d8c2a1ed49ad4833a57e45fa407c833101d190603892a88c7f19042d4863e89cf139c9414c47981e311c1a08c5ca71f01cc889536f8b3e06ca79bc46325b5311679a8f370ac9002e182800a987f30fc1a08339188930fe6268347187d4d8e44f83d0a6ab176431d5311a21e4c4499353358f821c2c3df5325a5be443a97dc5f308214b96183879aa5bf230c964c86704014afe8c2821f22e14aa614992858c3e08428e9d2c70015450e312842ea227185c21750b38f6243d27a8c06b264904d64a781349273188c8a1492d80d24b22492c43d257d24163e1890490c3017443049238722474a48fc1cb25c924761f39398922710e49b7490b8c264d8a2d6c0670b5923ce2f4911291e30f9c97d48e980d64d52042c1c30109239e3e18f5091bf1f1c85948db837e4b7a0d1c195034506a60ca81a88fbb1f0c3ee41df8386077a0f2c1c303c9078e0e181e287e70f7c1f943f587be0fd21fdc3df07f5236619b9284835706540d541a7832a069a0d2c195034908160e28204883f0f8420f4201838a08023f8c7c50fe11fde3e287f68fe71f143f947ef8f8a1fba467c7c325511f663e187d888430f8421047db8f861f6a3fac7c50fe922ae21f938e907b22ac41e48cd91d2239a44ec8e9119d20b644e882c912b237c44a481591be2052460c8df1181212e46f884a905f237c41748cb92262332435c91310d520e64898838910b248c4424869924621a244bc92d112d21be496886e918f24b446545479272151a443c939110d2316485891e90232474408445d924a1172403c925100d16ce47985b2913323c42d9454791b2151a44bc8db0a8d1176462845c912b231c22e436391320d8a438c89706c521be44a8362847321c411c481190de08e2005c8110015203e407800a900f201c0054815902a002a997c06526694c9e035932686670fa4199491788764cba2f0c7cb122d07862f081e0a43b1f2490e510f80d6443a401c593100542c60cb90b08fd31f1c3f4484387ce210a476c7c911d912161f38484a63b0f9c98e449587ce125214ac61905290a6603b82988273066409c47178f961c5a122c1cd04891ff63e487fc90031f24400421183960842107c1cb041d07d60e481f483e3) (ReplayFast.packedGroup 6 0x1a54a048faf032e00cc2788f5900ba2b2c9908fc5086e18448878c0f21de230c07f8867040209d407091491dad4c867ac8acb28123ebc1be83730926124476b8fe1055209ec2208c9a959708647bb8f3b0096097c99044f18d2a50247d7837d06d60dcc2a883790abe186410893bf07d24b9ca9a87050242012c02486511e763bf42f58fe5060613c417284db1b2a2b2c0458caca77f54f47bb53738bce066c86193ed048e3bf402480d08d2b1a547e284931dae3aa41f493731d06040430b80010e0a11247d78129088229e29b9c0010e0a0df41b581272a2e54e4138953b097d1a560008ea90336065c20b953d1eb201ac308953f221e22ec46181292582219c41693bf040209d407e8ed726e63a0c051869501c2303a9dfd5311d06028c9df818f005601147d78efd28163ceaa9fc00108763a0c09393bf08663ebaa9ec5630ab24cec98d84a0aa7706fc16155398e0a158c1be819906d60dcc2a8819b090e4c8c2f693ff04e2184c30c82a9057954de08e8041014554d60cc819b039601fc014550baa16430aa8bc1990336545aa99cf592a6308747ca552f8b1a06a2a96cf5904423f4aa95d3cd1e7554a62ea82210c75549e03f93f2aa4b065c0e051d3a3a605029d6c65d06e60de42f493ad22061dd419755238bd21942a90c7790a1d3d9627c90ec9aaf3d0c789837306f2065c7b2832b0616312662480e11aad547e2dd85bd00513dae2f9804708aa3daaa8ec3e90ab215442af818f031a13ac77885111e2e3e247c684d72a3713e452755198332066c1f380470051545e0e48045005154561be83730336065c07e849f0541544e3978716a8b71634a2d55118a1a0642a87c3371f4954361b5837928764c8402782feaa174a041004e95806200b474a49e589aa27929a8c06526a1107e02f841eaa130be40a955078cba440aa82c3e707d2116a519c4f914654ff62f98f6aa7df197497446018c021e9431e533983ce09a28cfc199033617348cf4f6b88f61042797c05f1ddb088c0494e9b843a024a738c19903364ce24fad3ef122d023627b90ec800327d47bb8e9b1dda3dac0238e7100a63cbc015837d06e6000421d84451ede3dcc249861725ce3b0c02c8101011a08641088f428003011c73880531e5e00ac00082231ec9000600081e09ddb3a6c7bb89f50ac615442af83ef08da121c9fe824b1e5e013c77684eb09ae2f3a9fec5510ac60fbc2438e9b1eee11b41b5837d04de2d6a7bcd0c907ed39e62498ed6811b0784046885c80032174415800093ef27dc02980471cd527de73c80451e6527d6a8293fd06d60df4137856303320dcc2a8819b032e3ddc74d8f791e5e27dc125848707ce00a40e582a11e8627d413d8ec3095203f29fec36b06fa09bc2b181990aa2066c7bb8e9b2a0a3cbc12589f7090e0f9c01481cb1e8617142de89d304363dcc37c93fc93ef3cbc1258199033627dc2368f6b07ce00a40e585bd1e86104422a8e710432274aa82ce9b1eee158c0cc8551033607249918029090e3dac236898ea64306640cd81f3039216ec01449fb874e0f424fbc199033627ec4fe802893eb06640cd89f713ea00a246fc57b0736237a409c4f710264c82574c5270a522ba234ac09f152d1a2634486950ba1540e1f683e90a2154062f985f109d152362b6948ca9ff222445154fd8f9a53ee331856482a305443a284eea9f3130427554f78d261a1c2e854458e6e1d242e8483d875e511212ac83d11d5094612a835704a153d6934926f076a53240d486b301b612829bfc59526fe1282a79c4c10b2a108c9238511249b1d6c0aa924ca9e3117c24354efa3c2110481f54ad871252b28bdd02b234608848bd42a78ef2165c40042a3854e0dc415154ed8b2a05bc28954eb8ef24872a74c779124d539e33492c2a9cb1b4ca7054cb8f1a532a0d5c15501b606aaa71c59329c30f1c97454b38e3e0e4433c87d7125e24c444288792965537e1e794dda4ca1fcaa6dc623041d53662b688cea9af08cc4914139899204e2a6ac1d3068e18cc8c754d3817e4292a68c3972585533e03b9308a99b1ae4a6454cb82f60cbaa64c3b50b1a1fd2a63c633240d53162cb88eca987119c96d54c18bea07caa11d2c30be2508c355530f8b824c3aa5fc5730fb5226e3e28763058e226c3f952ef81b64bbaa5ec59b11d952ee8c49209297317d40f854b78ef62002a5ac1f904fd4a8e95182e8a967074c12794b186c20ba2a57c1f10bf217d43f554458b0a5112a56c23304a552ae34085730fb9239e2b988e6a9531cfc3f354a78cd21faa074c46701d24b6aa52c2072361528e40a85b28d171a5c34585d0a8e71624a3954a187521fca912c633060e07e41a091bf28fa4892a2ec38f0e461f62487d2a50dda1504a2e890ea8f315dc1ce859307864b0c40092e90d1e51e2a4cc0cb2931527e11d82ad01da1b8c1e382a4a93b0d0c1e7549b8d721fd2a4cc0c50051525e16682fea92b4a1c3ec54938be6104aa48d2910fb1523e2c69446a91b0f3ca45d2870fb552262bb87e6913b22742375487829e13b2a42c1f70631520e1d6858b02be1d940d5831b29032224428547f8bee1042a3ec61f041d51ee48d88baa8971d8c3f9944b0f6551e630d885ea8ef131409c5475843246caa39c7610fe551c613782690bea07d2a37c6330de151b62608510a8d7233c5c3546983f2)))) (q (q (ReplayFast.packedGroup 6 0x10f404781011dae4ceca99443d8402003402580010016011420b809108b61c142f78faf009e3bf426b8e8300be00ac2188827104a4b04863939b122e3f947f48449269d080621e9417001610c41008fd3089a3f1422c8e8300be10f477e80911f5e135c224855f0aa213ac2f7836b1f2a13c47f4870b123b4b0c3a744f18f52204a224c79d0f6a204c92e443d84023f4c005844d1f8a1164741843101223ebc7f29329115a431c48b8fe9116e20b445992f909aa017c0198f950f5e3a6c29a8f5909f210f2100c1c901223ebc00581990ab215442af819b04023a0c2278fc508923f9427484d509e2026c0c580291e42540ca8d44f180160804741844901223ebc2278fc50c0617640e4843103320dac1bc819b1dfa00f49ed88ad218e1394790806f005216ec17f81f48893002c1008e83089e3f1430180911f5e17642188f950f62505c77e90f52566087c27b84f91eb23fa421ed2e31e4108060488faf0bb2189c0e4800b086206640cd803304023f141f49535005254b402b90f71dfa024c41392c107f24ca426695091fc9080604880830c4e002c20b845a81230244754811f277d024600584551d06114c7e9892d00161154741802d088e3f1402f84531fa6180c21892fe81131ec47ca400b840202440058ed700f201b404440958bca0b9487e400b812208040058f2100de01f4044ce8308763f12005c0951f5e0804006800b01123a0c018802d1e763aa42fd891c8113002c04a8faf040200341be836b011204740938ea904de00dca954089801610f404880951f5e03fc04493bf1d063aa401a894c80171124741800b024a10f61008073087a3f140aa8f590ab20dcc1bc855f0a223e5419584f906162b52005c20108923a0c0398fc507c210f47ac81c5012a3ebc02b80ff277e3aa4052818f1f2a3bf427c830b0015112604a8faf089203fc08093bf1d51112621e81550402036c0418081012a3ebc7bb84f12a5a185c382844889e310f40aa820101b6020c0408f5906fa0dcc57284f11526124415444f184f628ca21ec091012a3ebc100807f00e23f14741843d1fa617b430c93ff1eed02465728201012201dc76b89851d0613c404a8faf277e3aa40808a968123261474184f1012a3ebc1008f5901223b5c08a807900ea4efc7e28f211d5200b47b240919eb2261474184f1012a3ebc10080911e4201f47e2861115ca4efc754802d020243ba048c0db1eb22614100815501020244572c1291eed02464c28e8309e202547d7820100ae4efc7548091146712447f0498589e2065c10080570ab2157c036807100e601bc0928ed71eb23f1479085110c2213e42728c5715ca230c07092c889e302547d7820100ae13c4741806d00e201cc03781251dae3d647e28f21277e063c0e286111d524e0477e44f1925a13c47e9492d84523e52278c0951f5e17b47bb93ff0c3254ca04acf7709e208042ac855f02520254741806d00e201cc0378ed71eb23f1479085110c2213e42728ae5117624b44a6c18f1df902567ca80951eb2253411482231fa63cec3828294929b02547ac84f1040201ec790807f1f8a15642af84f90a22333a04ac03309e2080402b8f95129a087474d8f21104e2094415807d258249fc86388fb1f8a4ca404a94251fca3fa47e986150e161ed47a8494d82aa13c40fb837306f23e54195821d061632da278c4f108823a0a34ac5ef27a113c6100807308663f12100c2011fa626147d7843f09e23aa41008fd300021a544c28faf129a219c76b92df14663a0a96fc94d130a3ebc2a8855f008613ac77e84d71781219e0cd8197092e03f42498fe105223f142ff8f59086a01ac433822104363a0c0228f3a929b26147d7869509e200041008fd30336065c4a6849301fa3f141488603086a3d64035886704424b7a4a6c9851f5e08047e9819903363b5c4a684351f8a0fa424893730051253634a84f11d5206640cd894d02024b7e0518e82930b08047e9819903360f9c96f802926464dcc2488fc5087226129b9ced703963d641be83731fc20aa413d8968a64713c4000869525be08047e9819b03324c8c79d83e70052072c7ac821b0c0a124c7e2806b0872219a96fc4f11d52066c0cc93231e761a541008fd3008e3a0c96f8fc509263b5c2228a32a5bf08047e9822709e23aa434a80010c0610f402f88671dae28ce0808a7890cf066c0cb80fd04ea0a4420e92df1eb11a5634a84f1823e08047e993bf1f5e13c40158041009601247418f3b1dfa089c96993bf1f5e22dc40c93731f2913c61008fd309e23f142488fe10bfe0fa49df8faf0bb206640cd80d12a6a00a424982471eb2072476b8f3b00c609ec01f821b2a1513c61008fd3277e3ebc2ec819b14664fb4433846928020344123825f1e7600fca0388b71032430c11384f0a8034fb49df8faf0bb200ac020804b07ee3a0c79d88b700be089ca0048678c064efc7d785d90336034c06b802b0082012c1238e831e76017c11390c310ce215a9dfc04d277d4fb621e84351d063ebc02093bf88fa4472519c2011fa64c8423e8faf086a4c8423e8faf08d2105c1008fd306fa0dac2ac855f03364efc741804101a206341358f210a2228cca8b53bf8bb2180c0198acb07ed4c861be836b0336034c06b804b04d52b2e02f88ad10cf431ca01469582520002100c695040213c6a9b8e828403) (q (ReplayFast.packedGroup 6 0x49bc23a80db03513ba63d187f29dcf167c1e488009db71d14a434ed782e60f041954ed38e7e1f92763c6d101b13b0e15082a501565192756c39928b20bf2754c38b28a53a9636e87770ff93a7e3bc87ba9d2b041441a883724de231ca2881a89d0701dc8a24e7f8d4a1fa273cc6d70ba139d641181a89cdb1ddc9984e6b8792167c06c88010d964cc2731c3c926dd249601985d90c06024c4928827104a4b0486383f90a3e107a706c0310bb624926dfc5d926521eac9d84d57889e54da62bc5d5271531162bc845f26312b961d98284949b0b940f1490b80023e0c13085f506d60de448582ff03e128ce09484be84070c2c1014a158e7a1f9a4fbc075030d25362f3894c925b01ac496494d807e25324fac03f0bce430a03cc0792a29261600e9110929b0fdc95c90c2925b1844992491d8bb20fda46ec44727f9183e223826688934b5c3ed426788f64ad208bcf830002112408b82670ac702244224267822e002c027860f0bd209840f8870104ce16fc35486ab0e7e128c32a42678bd209840f887012a46193c39f84a30d59045e0d08267089a045a133c9f5129a17a438086190c9e24743da892d00160984006950c822f25344fa8fc90342099c2b181170aa215642af8edb0862247446e8e95130927d630c92a90526007403d93ad041d261602c8ead1fde04044fa48dd834210c408b85630ab215442af800b009e2374006931b1db63f247f78f011f663e6402c84d709e125360d0844d022e2532133c12104cd25362b185590d661282133c2670906035a496cf3d04463e6248ec0891d19242e027800a91bb014c005460f81120dac1bc884505fe0984a1d44498892000208bc077022d064e03b8192822f045c0c944498112183c100c44904022372224ce75089239fa307c089099e002c130804f00960034015805325521c0c9e08e8d0112133c485891d00b2183c7528fab08820294080808f27e220947e0883126f6549a307c059088a08a47788e9f1f1222ac080860e899f133c73f8e6d043e39d248ecf9904523f5a485ced304523b1a422c90b1cd639b410b8e74899f133c422490b9216088c10e8f2c92173d2410c8f3091bb3e441138f30840308a410048459f2208847a444cf845208747aa4449844a08a473542019cfe088c79c41a18e021864a9141938336065c14880fc811306340c7819308b202240d085e90ac6156422492bf014601b4039820108d63d0a100c2010ab2157c288837906e60cac1be830b099e0a7c7b78ec309f2355c56a44cf8bd2158c2ac846b92161282100cf0f042e3c4c0a98f0c834308040d0844982463e0a100cef11e2e06642ac85510abe066c22b845109d63e242888f8d09ae13e45278a4d013600a20d0cf170ab2157c05180730a223e3427c8f6b1de215442af84eb1f12135c2198e0c8113011c7c187010402068478b8ef11f123d2403384d7013e0224a9186551f1a18543ce843310263e7a100cf830e0217a430c809f0ca106862af8551008e13ac7c1836b06f2011417d80830ac615641b9832b03423c347738f2d13ee135c185809f011236fc2198c448343157c2a884eb042e3ba47a682df0401064e0d080450326092421ecf911e72085c7aa42498492089410f8f2c84933cc410d8f48832701140238249087a3c5c778800d1f0619047cc85ff008e3e2401592d3087e22b4863884509ca3e349f9924503260a4418384f51d8e018499e443d801a011404182251e1a3b9c4fb85d90f6210fc95984f509f2064c79a424986d60de417d8ef91f223ce416f8fab1df215442af84eb0403135c5c541a183320dac2a883790abe066c0d08ef91f223dcc0a982fb1e72085c16f8f55039601c4a8c80291f5613ac26b8a1483433e0c0cc819b02a60684112821b1e92072c03895192a3a00a20d0c563033215642a8855f03363c347738f31043e3cb40e580712a3200a42758f3307d2540c26b951b1889064e227914282a7011400540b982460b0a048c7010bd21aaa044c7010bd24fda042c1990336547a005c2612981000600582011e76000474184591fa602141128f94810b002c0008e83089e3f1422c8fd301223ebc1008f3b0bce10c404292c111ee02248e6408580160004741844f1f8a11647e980911f5e080479d85e7007e10c40cc83f927b6133477e804302a60b647ca87b1261500060008fc501223ebc1008f3b007e002c21880851e5e3e52042c00b01060004048845b1f8a3ebc1008f3b0bce00fc218836b0aa2209c41292c1218e4ca41fc89171fca13347f485eb0e161ed448e400181223ebc1008f3b007e002c218844d1fa6089c21e8093087a112477e82011e76002c2268fd3044e02447d785e7007e070c1ef84311cc606640c98197104e4b0489283f907ee078c04284cd0ade133c16c838d02a64d140068ea90002092405f846b0172202c16484931dae04a4535819f03123c820cfc19f03422372433c529165d11261008f3b001611347e9822701223ebc21890f7087b016473c420181223ebc005843104020034015804b008a013c0008e831dfa10f47e2844d1fa622ac22488b7105a2c1c0478f5900b24fcc1488ed6889308040228e83001a012c0008ea901223ebc07f810110ce3b5a21ec201008a3a0c02f8417009e3bf4006804b00023aa401580911f5e002c21885510abe135c22d84eb1686) (ReplayFast.packedGroup 6 0x2284495889f24d21fd491687f10a761bec18b87d9244e1e7c6ec54078ef6523252fc6790466093a52eca5d280e0b347d98a5eaa6322041435407859a3b5ca98861f280d31ee63d8d7a94bb4c04a8f80d90792167c14e80ff05822972a9ec2c1297e47baa9dc18f0601547e368951eaa730e641c182fb03ce445aa9ac7430c8e1f02a91c1e90e860c0252fca5f07160f4ca918b78aa67166c9745523913e49bca915531859a4dcc3c59406a7974ec41c583d311424f2ca96c4a717a554ae0b59476a90f03dca435529879a49c40d35509910e21f40fc833d2a11548e595930b17d15476a8e8b78aa3f0364980551d81c22caaa8dc2c5112554661b0827706314dae1d881a881f303e49b5551783320b3c94453d784fe0d8418e40f5a7ae39b2077c0f501dd54560f3814b0601543687594cf23594c2e07083b12615501e76b8173280e08423fdc4ad0ff552fea8694bf19ed54361a4833d1bb1542e5d18b4703f25426a34836104fd540e0fc8b46a9db1c643ec54cb80f60842a60c74f05fd02ae1578fe9015552fe19f8cbaa96b0704a55c1731e41517693883d2a7e70c04953cf5509dd45668ac8bde93ff199c2e847fb971e2fe4a3289ff0ff64fca52fc3a5074e30da3fdc38b29624a9c9d883d3114224ac5f991cd0ff60afc52f945c8ff71f243fd87f917e60b04a5554b382ea0702a55d52507324a6c1c593b107a6228449594b3070608fca5a870b29560bfaa59d1ef071610c4a59920f0f5e376419e8cf6a9670b441bb83990c3652cc177865d04d54a9ea5887f90ff61f243c28bf3297e0afc953893510423adc68389230cf2297c90452a7a3de0e2c8e68a5f241219e46a383491921297e21886ad254e174c2fa83ff0bd2297aa5fc2cd2a4a0e6494d8383047e0b04a5ac61b2a4a0e2c21891ef296a52cc49a88211d6e35f41a48c9ea96b0e6417e82ff03d2063c2e890d32a0952ce8e6871911e21f5c3ec86710ace253c2e881e90bd6297a63dc0e118f552c677381c0a957053c9f649ff97f227fc9f9548781e200a248fc215123e501e03b8e6293ff51945c789ff17f14c8e32487430f790a7614e891f00f606ca52ecba316f2526c5a349ff93fe16ec2de85b727ad27fe99192a703820afc1e48ee72896186c52e92090cf21b5c4ff4a5d8dae2972991c399290e0b040e087c9032e0f24773929b0ef61ed48f786d7280e4c8aa4dc1f9292b0cf48d654878f821ccc3df87fb0ff25494a43548d8b362002a43c61b07321f2494d838b0e321b5c2e88a09129e3adc2b39494a8cb48645fc546386ee0da41be93b481df03bc014545da41247bc33c8d19067e351aa2cc2d10e2d4f761688a0185fa0bfc02781f293ff27fc50085d094bf46248f791f7240e3e3401f822527b9297652e8a5f0ba1512e1688733103d512638c87450fb215c45ef542f8fb64bfe97f8934a84b0f1c9b9823b01f63c8497182a8a70f1de49c353d78e864c8a990c4650ccd02ae11d839925420a949f2826b039602ac03b932103ce4f5c94485c328170b3c014540794420cf44f554038b3e05c40d95401867a47ba9fec59f27f94ffe1cc928925360b442e853fd831206ca188c27f0622068a9f9c0d903814d3e3c5934e907720ec45353f185424f3415253ed97ea3aa45ef53b5a5364ed41c153db80964f7a9d8c3a527614f3603b92eaa79724ac4738b60a78308c413853bf8ae62f4a9d8c3a31ab14eb61688382a73703840d44c7d9afa038463e5399a1860c0a9c5cd7d19ee37641d294b4a70b166c3fe538183f246ea9bdc07126114dce2cf83c90a0d4dbe36f85d0a69f1e142e853318d661bba7f7c6811fdd4c9611f93f8a6471f043dd86491cd94c6e1d19290a617162c0d453078db24fe2491c38b11ce248c49a835f25ff20841e952df87820e0a969c23f0ccd4b2602593caa52b057c939c58b034d474e33b9273239b19dca5f515987fa45160a784eea2871d6c3de5111859a05cc19750fd8d660a0287bc3fd09dd43be2e8901d04120cb2861c37704e140763ba877f0ba13fbe05f82528d9b0a1443e889e8d8f1b1c36685d09fd30e6415781e91fcb08ec13546cf88461452364c6c90d9e17427f0c3b122b13f5e1d994629fa70ebca2548178f8a205a77cc3b91df1249621a89249b7f11146df4fc98c0a54a2797c38b29193a6e02e8e9a917b10ec797406580ca22f2457c43f115d3f1621a93069f830ecca4d4c578bfe315a526c5e514993ece1e194ca9f5f1324a764fab868e52ca583c445160d02b602480ac9f3317b49ff4f95807a4f6a11cc1c7047121b60e3886c9023071c408489587c6225222ec3e308b93cee2c68f3a9e6b0ebc79a4ed387363b4a752c59b1d49355e0398d569f1b00fca034f8980d650ba7bbc57128b93dbe22093289ecb0e44a5548f38c3223ca790c59d1e413d661f495349eab014c9e6445788ae4e627a8c07f22853d361de88ed270a20027a4c3b524de49a42c68f3b034e1d6c0aa85129e8715ac2d14f3da962093279dc3b50fe53ce61cd814f0e960bfa79ac58928913cce2c983c310013cc61c483cc9e5b16349379269034e0c3c3f94f21878a03ec0d94f178e8a13b2789c6d301b13c3e0c2880e862749a43fa87f10a8a0c4c4494f0d867a0f52780c1a9203a041a77ec0a5006a474a77cc2b1252a0f72778c5870f8a168c40b88e10d66))) (q (ReplayFast.packedGroup 6 0x556c6ed542587161f629d5c78d0a0d4b763688506921721e4429479f8a8a1fca189c89f07a9002e3cf800b12160c4c43583a901fe0f4c44f926f24d24eac5d182cd077e5512189c86b07520f4c189889f059a49bc43e8bf316f22d849cd86b904662cac14081f71dad0c4e43583a90f8a0f4c44f887d17e62de45b08ba30d7208cc189520b8daa4b72485c0ff121652d43cf800b121621ac90553e58eb63cea485c00b10d654f43cf83a901fe0f4c4508875094e035c5bc890b17a62d8405f94ad0cd23b4c5e980bf297e426a485c3a910d60f4c44f926f273621f41668b61165608cca9f486b87122d82005c86b2a7a002c39f839b0f8e1e7c9f282cd251a0bf42a894a712154f9607f8ba3168e3c3444f93aba4d2553a905c3a901fe55427f4c75b14bb0554367486baa7a002c055873f07361e7c07f82c110d60b349e582fd0392269ca12486b97462d1c5bc833d03f22fcc8d686b928fa47a2055c69b1da5002e07f800b01560704364c1891e4102ae05580ff2ada55aa115d093020243e2055d53d01fe02ac3cf953d001608acab683a907aa227c9379269059a0e6c3e38b7917ea4e6ca3986c90e6e1d24ab08b2a8d930b341cd87c705fa07a45958be91dae0f04ab090b100ee1704108422b8d360e6c3f2871905f252fc1ea91951146063c40d905317ea2e8c5a38763044e1eca005d53d0f8e002c52e953d0736002c16682ff0e921cdc3e380ff2ac5002e115953d0f8e1e7c07f94bf2a4a0f54451881b015647bc0e083c52512002c180871917e62e8c5fa9467168d002e1cd81e700160bbc3f240abaa4a08ec1cd87c70d360abc7f4826b27ca07240f381c1078a4a2416882ef252602ac06980230d9108b6a8c87f08457554ca9e879f174652fc1ea889f24de0ea45bc939b297e0f5444f888707360ea45a3822b05f60b14aaa946884570744a5f83d5113e49a479a88a510d62d1c0fc822d0456022c84d825f226646b4922947d29b64c2403d91e324164eac8ae5553a97e54f43cf80ff2ad652fc059869b21862e8c5bc83d503a22294435955302022d1c0fc822aaaa7227c1d48b472aa62fd2ac3c2cd251a0efc3e690eeab0b1d6c36755838e8a56060a78300aacf186c3cd551f8d661fda861c39921860bea9ffd37b23814ff69ac87c0a7df1b7c36c93fe923f1dec3ac87e68f3f2fe4a9e839b123e1cfc3cf956701fe3b4c3f385490aa215f4ac0951f27de05140a581c101b20f249fe865d2536521c2dd86aaa7df0c0417f85f506de4fbc3555581aa7a247c39f839b0fce1544769879f2ace03fc350868f0382036477383c90c361dc494d89a70ba139ae06c86c51cd555fe22f84870946503aabec24326413a562b78e94aaf719eca37557981060642abbc75b0a0d55d623286d70ccd55ce07090f8aae31884250556fa20a533c8e04a5d81fe2972ab6cbf506922d1a48fc91f17f203fc0e082cd02e63b5c06c9285a50a398aa9ec79f17ed51964a7885e923f5194a9e429d923e0a749b9555d8e9643daa9ed55d01fe54f2ab5c2c123dd55a61b88270aacf1f243e38e5caacb1b44a995563838255860cb81731dae0f041c1832f0c4608fc4c28210aabf1a643f4555d81fe07047638bf8aab733e40fc8d7eaab31acc3ad9372aaaf0c0c95a84eeaaab1d8c5fa55538ec65422aa5cc9f01c230523cfd54b0f3e03fca5a554b8f3e0e2c07f954b075255461e9889f24d22e8caa7cf3517d25536a0081c0aa972fe490c879e8287491428a413f8286000c09f55499e76551e93681a6aa8b52ac595858d287f3ceca1f81a6aa87152c2ad8486aa57053c167952aaa831de4400550b831a398c0e0540b839e502aa12d50b03814e0e1d49382a5df5324977952ea80305d47904e178dc6509252ed52525191e7e5bc8a5d0f3e03fc70b8ba3058250045a3553f87823b5c0b981f704fe036c9d9479f96f21e7c52e8e16aa17065c1e08173065e40749f6c7cd047e0e0a9e5c39903d21d0c17e4e17874a0e2c1e9889f24de49a45fc93cb2a3a385a9e5c2cd07823b5c0b9832f0eb6188c3f98581036603dc1084311832a49bc43e831111254e6e2c6939a86270c4c140479f8f3e4f2a41dc83b020d4e0e494893511533cb44544e218c961ef23cfc79f2601385ea978b2a8f3f1e7c5bc4cf182e24e0a3cfceb7114a21ac450892b113e49a43cf80db073229741c58cf1029e2fe45d193ed1e6a51245f490b106de2d1c17e833d03f20744115808b095a2f12678ceb7114224ac3cf80db07324ec452e838b17f233c4a2482ff06de42c45d18eb7113e49a479a8be899e30e2c75b88a112562fe444f926907321f0ca5f8fa319e20c0417d8719058a1f64449853b04f21fd2678d1ef114a21ac0e8825f2136040437e922d04f608ac5a3479f96f24ec41c58eb7113e2284495879f029e2e8c9f69449168e54243fdc75b0f751e7e75b88a510d62284495889f24d20e6452e838b01fe1fec3cf94492a2a0bfc180836f03a23884a858ba31e6a33c40fc8e16aa1742c40ba8191271701b40514e179c2e33c419e938a9c4337747108cfb067a07e49c5c08b04551e7e52e879f17f11fee75b88a11256227c9d8838b0f9e0b6407f87fb0f3e192ca2487bd0eb62e8ca848b468f3f3adc44f888710fa4ec41c594bf220a47bc0d694cf22d247043cf827727162e8c3b1950a8f3f) (q (ReplayFast.packedGroup 6 0x312c15e86e716f254745d195032b9e440487f906d201e43ec86d85d50c0a110c31c940d88da5032ae7cb472a9707e487082292015540e07f930918961c1415e4cfb81fe0edc1dd930901fa0f646254cf799f632ec60a954b1bae33da625cb792aee540c65d8c4b01c24f5aae6c6230f71243e1d986b9121d56e636b95b8ab874524006912ea94b49142505475a94a4614a3a9042a94b570c110822722e105de0bb94a4ab970ddc177826aab931f1c77380d90b3e186ca3255c7820240faa2ad45507b9571682591bb04324622ae1d025043640ba20ac4152826013413455c185560e64adfc3b907b93dce3198f72aae355c43c855bd8c3e1b92addc59b25d2200436b934eab731b74a2255b787321d2435087e4aaa74fb4372520397f20ec4aa98bf2a3d318643275047841e51f49bd8619208e47a41149202aa9316341da82cd065a569c3ad81552a9156d634d8706ab2b1854aca8792a1e31134250400b801643c41dc83c5260156ce3b0945aa1e343c4a9855ad97e62fe4ad5cb792b3e2caa63ac61900f631d2878c00b076e56b40fb95ab041e533c9bd8619076e0eeca8e90f1168d56b600583b72b5a2e8aad8c4c70ee61ccca2c55af8d164c842e855adab562d1c8dd81f916f156ae1ec800aaa8f0ed42c680f5aa8e5322005c00b01ea2ed2488c6691221566e15583dc81eb03d4155959aa4db0ed493655a9893e1452ad3c2cd065556960fc902e845708ac82540f581ea54c2ad1d487276503d607a959b87320f72acbc5490a9a1282a25c3992895564e7398f6904523dd2ac6c74f05f9562e22f84a0ab13158425050f1a01a543411490f0aaef40bc86c810121013d167b48f45043a39caa9cd1d31ae14f5e86c900d043a43aa85ec2c510dd39c687590bd061643626ebc76328b50806aa580e118fa312c0fc8341235903d6a9882b701ea072c6eb82cd168e565c738832f0c46084400e807700e20802804d009201e08948084201859a0e6410093d70c9e512e0f485eb05f94f5e10082cd0732512c3da93ed05fa097c942d3d71dc10806166839904024fb4a25928520260e0c63d8c7d04ae18cc830922704464692a25c2cd2b110806100825f20264f5e74681011d6539c607a8dd7168e0b3403d88090422063473852af9f4e3f7c1128f409ce30e640c482fb03ce095c7388383250b3e9c7ef925f84523a3a8efc62300ee0842898d2e32509375e07a95272a620adc107947d29b64dec98494cf0c3201ec89891df0ffe31d663a937f1b0131d68098dd718f60384640937f0d7231d43b6925ea3bf1ffcace5131ab1603d2809d013223208a488240f5aa620adc07a8b4722620b34195832d073205dc0b6817b031a062417f82fb0e1607a40f3825723be1f2484384cf0705477e3c885c31ce254e4acd8fa6a2630b3419693cb06560e640c6818905fe0bec3da81c9099e4fb44d3901c9ab307e48e040f5968e03d45d18d5916f1421e32790d30c2a1ffa428c59b10a135660fc91c118b30d045fa49ff8c2a1e4a4fbc06d0146003c07e4851875a068c42988511102222414393d70d6655da4e4c6310ddd05066eb8d5881eb565ca9882b7168e05045bc89f717460a9c4ff80f502be2fa207ac2a7289627244e58c750b3639e440085b72a4603d40a78c590a3a31b27afc6b3297927fe1d58b2b01c2068c42988511102222414393d70d661d6c3ff49f783f22e8a0a0c9f709ea27fc0a08b789dfb136477e41418732375cad1915b1ec247047af830f23be05040c795932b1d05067af8f610f3a0e6416c91312b1a04ac12f8257210e0e0c01a82ef23ba13640a092af0a6527fe4fb818d02f20624a9189ff2b462de24ffc39901fe3d847af903d2b1e4a6c12f825704c2421c1c1810105a20bbc87487bb01fa125c246877d004627fa4fbc9f71b02375cad1915b23823d7c18791df2b4a563cacd82ed032156967af8f610732063cac6825707060b44177879b0c2a1f024fbc18d13ed3afe7608ebf070527de1cc8d812b4640f47b0958f1ebe097c12b90870706040416789f721d139e62cd8ea51cf24ba2ad1c1f91bad36066ac8d771b0230dcad0c58b076a3cd40af95469baf375c6258ddd2b3f0ec4aa9559d993e33d465d8c1519f60eacaa9559b873256641c1825705fa563c62e821f043a4182accce8f043a3d82acbc1b72a6156562dc864eab27095cac8c2ed070514e6898917d2392179c29c4f4d8e163d32ac7d1c1207a088c8be558da38245f418082250f6a4762ac5d309299e01ec9d95589a7964072ac3c2cd0ef60cb2ab6c6b325d155163139544aa83186c9878792aa63002c5da548381c24e6c35c953110a5222e07083ad1116396ca41885311020a1c3599532a907038498581a91ca61604aa0488b875a0d04a418e530b2e2004974875b0d66222ca34528d9f064a32a9cc399070654e40a59116a16b01d485a526d84760a7c95080db0d6649b4a97556b81b61b541525563a376533c87c5561a8fa536c3ff555b80e24baa9ffd3ff20a50c76a40831caaab10c431e400b8796002aaa9c6b9273649b693694c8a7df0f1c9f755518ef63b9aaa7c4d5242d551633486f0a4170abc11d920aaa7f0f14944520b878a482aa9ec781030a0cbaa8cc3c32ac952fea6d92d1261201ec28a54ad859a4f2c94687cb2b0d529e885872a853b167c1e4829ca8cf) (ReplayFast.packedGroup 6 0x2c5fa8285077e0b345fc8b612a9243341c8829312521f5ca2995a4a8930a141df82cd00162804a248285077e002cab68b609403280417e85ef0f815126ac38293051d45662cf80fb1e421b8c4938809ab16128c28644f387460f32228d53108a250fc14282b1036e20242798bf699f317bc2f5830089e70a1490c84f290132fdc1429219165620245d18bf9075e16345a3808b178a45649379269034e3cd479d81552b0a2fa2228d531050a486422881b7050a50fc158800b09e6376c67c8e5b18fe397472b83410c6616348298fd3244e063c38c9437060113ce0058ba316562fd45fc948f127649a44958b612892239c2518bd288a30a1490c8bf717f250fc14282b1174606dc59583ad0b1a1144404944924de49a479681a71e76414c3ad83170f7e470403884f2a89324345f98b47178a19e431a86f088a32e8c59583ad0f3a10c4404915924de49a4796952f1e76414c06f875b273e1efc2289222a2b30e444948bf32892239c33c8bd322b21f6aaf0c6b301b60a8aaefc4c12bbb0ff496c55db8be21aa2ae6c6432b99576693d87f4abaf0904a6142a1839a072c15055d588ca4c62ae9c5970a0d57468f3917f04964222ae7c2fb217a07caadcc5f50d5150fea1f95308fef1db43fb532b8f9a4caa48ac87b1229569617f814f17bd1f5e1c882cd050a1c645fa89a317f2269c5959549219a082449488e728a61f5c5e98bdf0cd21d3439c85d104864fe2ab6c391059a512449490cd17f1552e36d86e10ba154f6260857907fa13a2a96c39307b945662b89158830749a4a64417d830605f4014550381f63c84a5bd41f00f60a7aa1fc3932b7e0a1218ac3af0b1a3cec18a81a6a75b1f2c9d6541f854a0a7c30f92eaa8230e6ca5452dfa2be2d82057c0af2821480e2be87e90d1a57228e8c0d72125470e38586570e9d44062648564a1fb499487dc38907a5439e937887d034609fc0aa90e383ee0caa86ec67b21b943860fb90fca1bb02fc74a4a45878254f2521ca43148a00a286cd0bd283e0bea866c58d076a49bc934943ea1970f0ca5b50bd85f617e417f50bb8eb614620d7c1af026940d623384a0a0470b3496f4d47a7360d8e9358362921f0bf42fa8a008def02fc3408250899f0384a2d4285aa62002c142839b01fe1bdc26783bd057a0f72267c285099e0e6c3f3857d17a61bdc5f985670fca19a45bc8bf900162d8405f890e8def133c142839b0fce15243f286f7050a133c1cd87e50e060a14267839b0fce15f45bc800b16c20f741dd902294bf49a479d46f7a0221bdc4764285aa6206dc6a390bb17e62de40058b6117ee133c595951d0b360ec40ca83bd07261f0c1c88233206a23b443986b314be0a140e8887f217a0bf26a3d0bb1a8e2de285dd0bb20162fe285dcb7907662fdc0058b61072208cc0db8b2b2736213c43a8fef2a5942b61d483d2845b0eac9348887045a224a854c233049941b63bd832e9a8f06dc6a350378c961f02267c4cf2a6140c631886f09ecb0e447b291d11fdd404e3108792899f06dc26790311346269c8095035876249bc43e81a9050a1604ab6503190122de41c98d472abe408e7648bf9165654745e9939b017e40d2809d5b92979403e3118792901b20340494d47a4062caa404c00b16c1133e0db84cf1a8e403c4045011877a0f72807c393059a0edc8078c4b83120bea404c00b10122de45a380ff057a133c1c98ba318960f72806c2252365351e07f800b10120af4267839316f22cac0708d47059a0bec0c7900d168d351e5a38cfba19a43ac806821726f64362625c39306de0bec0a78cfb041e536c2e085b50c32351a404c1b71012312a807c2cd2b4e477c197480990120edcab24c4b98962d1a806d00d21d6088c8664c4baa3a2de46258ec987620ecc6404c4b98963b22404c80920170ef4ab24ec9895a39c6083808b17892026267880916f2533c7388ba3168e3b060fc958e9ce3036c5bc8ba30756312c041810698bb40c48118225206d202640484cf001654745bc8ba3168e3174107861926f6404a6a3c7bf0e9d31760fc8c5d21b2436c865906b20160d04112818d21c242ec380830f21c6439c12587b51a8d33ee1ec818f03f256948b88223235920260db80ff0016133c1c9880919f60b3417d814b01a2005c0c495a727720cba67dc8092aca54740598b7917460eac625810498bb07e486d82232195312e41a926f16564e6c5fc480981fe002c267839306de0edc17d814b2386034400b93092a3a0edc5d183d9031239c2267c1b7001617e40f9800f001a01140258cfb05de0e4c07f80fd099e1f24ab282bd1f060e0c12285bf042254749eb8b46899f312c07f85f9001607cc007800d01fa0be4022804b19f60bbc7aa83932a3a202426782110b8216fc3a78245115e0e0c2af855109d522be2ae854f09d5133e00595a7065a05ec385879118ba16fc1228b47099e22bc7648382915f133c8088ec1070520261e588af042220243bf87be915f1e7418382d9065a1ed480790ff215a22bc87d500f8696223c960900f168e404610f821d2021403e85490dd11564382625c0ff0bf2002c0f9800f001a03f4022804b19f64c2462582bd201e559407f8c4b057a33dc5bc951d174607e486d87052a95403e07f800b0bf207cc022804b001e003407e802b1eaa03fc9848c4b057a1c0c3ce80ff2612))))) (q (q (q (ReplayFast.packedGroup 6 0x14e443881b701fe0af444592310e3e15640fc956f1cae47022acc71f0016341c6be81d30f8250ec8ca45398a7247ba124cba3026e21440db85591afe1c7c16391ef07b20adc12495611ab235f461b82a7075a1eec6bb875b0637057c2c5831b2902069a124c71f071e1c8c12481f927fe470404192d129b6083ca678c75261109260058d731afa35ec1248d811f4a1f043138c452a71395e63e95cd041d35fe0db8d7e9b73004416b4d7f801635440fc8c4301c255ba428c137246215660058339068206dc6a88c431b6207e407085590016354407095628ab30adc1ec8559054e36ac0af8850826f2d1c09b8ba299f70ac4adf4137801604dca21888b067231fe5b089eb83a64652445c00b171d21c65d18539801644ba09bc0ff026e070429c8b4700160ffc1e2823b032e3e9c1c1941b02663c8229ccb47001604dc29c800b07fe2de46ac8ba28a73536c10786190b8216d43df875087ff0ffc6c383431b710ffe19c833d1b1908060fc8339058e43ac7b191ad208e09e44494137826e05061dc959a826f06dc10083dd026e2d1c11882b70282558429c83ff1afd14e65bc8ba3046214e42cd870f892e4ba229cc1f907561f0c29c838f06723d1c7af88708a7307e40058c4301c243a20a0ccfb02822de476481f916561f0c0ca80e10ab209fc1c782c7285904de10083dd056e395c09b82710be214e44f489eb2b3a166c7a688008a7317c4334800b022e14e43e4929b07061c3ca0d8751004e39e229cc00b01fe050429c930916f207e484a80e10ab20ce47a590db070603f400f941a8ab3002c6da959f1b5d14e60a0800b0032506c1c182491d7e07e403694cf2b1d09266a883391f4d04de5a38e57263a55840058249026e2de21ffc00b1b66376ca338c7f058e222a09bd31d2ac204dc7608ba2826f03fc98e95610f92002c0c780410146156494d83830e1e506c09b801f004e034caee86b1174607e4218879d1cf20ffc29c45598abe021488e919f2bba1d5a21ec7410ba109263e4801928364c4c2af8559108a092440092e9031a01cc385861b0a221e5c3da843ca63b03fcace814116f24c740fc94cf229201b4ac7531d801605045bc81f91d7e4c2484a80e121b644be19c8b8e9d7f0504005801928363afc968937b29b6083c63ad47d18e9395e00580ff039217e49f5800f002a004400680fd2836395a75fc1f9212a038475f509598860ce48e04f39a50a0e0a72bd3090016395c3e483830ab220043858e790ea1395e72b959c99f735fc72e83b319f5395e0a08b7903f2547475f420186e20ef41dd83d9040256b267dcd7f28ce397463f94831cad33de137826b00964faa100c00b04021a74137826b019e4faa100c00b01fe3ce467b8b79212a003c006930901fa080467d804527ad425607f93eb04d244bc06980172612080467d4f3981fe002c84a826904de4fac007800d008a4c2407e95771e721bfc5a3821f043a410a84ac0ff21ba425498e800d0082012c984826b0dfe4dba98ec00b27d64c743df536fa8ea2d1a98ec6ff04d54376010801301a542563da870b29b6002c07f90dd01a64fac00b8b47212a51d286ec01500220034020804b009209ac0c8868b0efa061a84ac4ad2a6d297e1f683e709d11cb6025804905f51ca652f889e8b571cb42d58728a0e30e241274f39a112571c8754e958db24dba72cc4a1084612fa228d4dd07a90bb632f84a08017002ca98428d85fe013c17e428581ae4b7c84d400b850a4864005415380460054068400b97f203fc005828508a21f1c1cd83b905da0a3416681b72ada054c48787491d2a1a3459595490396082472c4f2d8b1a0ed40d34e95a5be1aac759932a9cb3269ca22428d859a43640a5818901a246c4197819b04820c9a0a9c45105da054c142839b059a3ce41dc87c707ba1f94a6887370e9215242a6855126ea43cc146828b2b4e0cb40bd95709c8f0e6c3a5857b0fd5136e10e958e85db2fe40a981b72ada11441cd84db0afa1f9c38c8b2b17ea16345d18bf3168e0bb43198fd29a6f0ed47964c81831e529262cc041257d28061da952e89b7002c07f80d725be426c0a982ed968e31645d14153801655b40db8285077211441cd873f1da61f9c50088df07ba15242a6857d06ee0b340a9958505da32046a48e591bba391c71883ad2bc64372176c00b08a20e6c39f87e70afa4b7c07f80d714023b4c46f879d0f9e0b6469b909905da074401885e50602052c98e909508824c0c26a88b312321cb2176c00b20f23d54176909520e2136c5ef4d37850a0ee40db845100160e6c39f8a0106ee0b343f3857d25be34dc005845107361cfc3f3857d25be280416782cd06ee073c2a685491da619a4142951f10f209440e88223060227ac0a580f92b4934de228839b0e7e1f9c2be854d0a923b4c33488df00160a146138d371a5e0ed474a95e381b656969fe87d6ab0b002c228839b0e7e1f9c2be92df01fe035c5fc95852001054e0c7815306015616005845107361cfc3f3857d25be15342a482852b0a547e49f885317462cac1d7858d2a5e069c06d830f2a3e1f5aac2c839021155b614283b908a20e6c15883dca94b573c02282faa91f036c3eb544980f60aa23ebd4a5055111465fb87d7050a52ac228543f843e40f29aec1970f924d7406c47d781fe0704142943f08a20e4c59594492432) (q (ReplayFast.packedGroup 6 0x136e1d9939a84cb222c26d8265001603fc1e582c317e62d1c5b081d3231250eca638bf49b030efc6c04d4599ea074c6a2426589b603fc1e582c300162d1c6d18b6103a6462413281f1208e457a6d1c3cb01fe0b0c5a3800b17e62d840e994bb0cf22fda26dc4db1115214638e8da289b7136c5da8b61168e002c0e98851072e52e4061919490a32d1c5fa885117ed136e5da8b61168e002c0e9822f072e52e426d919506722e8a26dcb4703a6002c1cb94b91e7e1f1c07f83b72aee0af48ca929b21ce457c4d384daa973510ca5c87e4a1cf0e5c1db87c71e7e41fc94d80d702a6136e8738f67031a082426d902c845f08bc5a350e7872e439c7b38209066155de1cb8200aae30e5c50a556f84f646ea3cfc5951e9108b693487c50f3e08b2ab6c42b010155ae1c383d2aac70e2c3ed4167a4d2059c2a29446aa931dcc263850eaa731dcc3be868a8e2318843884ddd875a0ed46ee553184660e3443747dd871e1f7272cc5951cb154be3be84290a2939fe1ce8e7eaa3f0e7439787e6aa3b49c42794a61a5360e74530550d873a0e0a9e0c1d12781540e010801b01f9521628f8bdea8eb1a3c350934ea1c70f243e48197253651d496142c586c20b14871827ea9071de497e54818f7a189c3775011872a4042a3ac68f2b9139163908e44a8cf166c2e8934f0dba141aa16c78d25f91c5638a84c905ad501e34d93ff99ee1f92394c7630e514f5e16a832ca7ab0b1c17453bd8752576200fc01f0022034a94ad26f24d20a12947c387251d1fde2c487f682cf0b1c94a416382ce00140b153ab8f8e15ec260849b0a214e5e39e9292a6eb0e3c8e6536f82e64c4a9aec17327654c763c087bea627125c9d94a158af62852977c04101a54b7e2da86e4a52b1f143b1822ca51f0ea48cfc34507a1461634c87e291371d8c44d512f8eca2362874d26f24d22804a6480db21d1447694783d4a1d739b4823c57d208d43a635982a8852f036414b81731cc5439e3bf8f6691370ebc19d82c7032a163479d945b113624f406d82311112521414f50d58cd21c643f550c18e161e4a84ac66929a1411e34f8fab8e761f8a7d1c3c327553d9e2be87e90fce1a3434f93bc9ec7185c2e842878e320a1a7afc73d0f813d3639e87e29e8f49a47e04ec98af61d52760c89f1e613afe1e194069b731c4c6dc4e7184660e9413f886f03ee0b1476b4e538eb648da14dc7fb294102be14d80ae85b70d8416d824c845f06dc1174ddb863e0a7a498c2d3070524be135804b10f317bc0fa487385aa21a639885e0845f08bc5fb475385124e5a132d0930ea64622117cddb04ca029c1db8e5305560f6c90c80a700162cac445838f17e62d845fc86791f56074c2c683b517ea21cc128824f046221e41178a0128b6213c3ad892b126108be08b80db02024a9435982a903ee0c9c498892f10d208bc72bc6270f7d24c61e690c090f33faca5c8f4090e721cc43c926912623cec860875b0799394e6ed80a7076e0f741ca800b171e2fcc5b081d30cf252ea6edc2650562029c8f7921905620edc0058b8f1656030c5fc83dd06d20e545b081d31bb6214c41c956b020e022c1148bc5206e192ca2191849bb755ac5004d81a4de49a48668377050909960db8bf704ca029c1db800b11162de44d189a717e62cacacf8bf9280e2fd4061871f0c6648c491385eb2b750a1e0e882e885070a1c1af828298ff1e040bd88552a4e1452572c04b03e921467d58bf2905f17bc136426597ee099415b80a7076e06dc0058b8f16f226944d08b612a3a2cac417956517f120be1d881950466074c1c787c32736213c429887510de2204126824f05960b24572827f017602d433f866f0d7a07eca51465b84464352132cbf7036e002c5c7838f04ca029c5bc8b2b076254745b0823300162e3c0e983b707ba0d9c8738873049a4b7c5bc83b116c208cc8738835096e39c21e6c7190f7509961ca80a704030edc1ee413782f6165497e40c3971e0d1c5fa40a7968e04dc1c2800b01fe080442881c107fe0e7c0538ddb1c020e8c1e6889f24d2385c72e8f352802394a053cba30f8604dc0058851073e091c1ff80ff0382080413a836d06d60e141b283671b020abc989826504ba31fc1638bb517e60e8c1e8889f114224ac8e68fa3213648ac8ca8893006e029c061865b105e08e263fc00b1c2e31fa6c0c13710a203fc0e0820106d20d94a814c758bd61d5a100c137001621441cf83ff06da0dac1c2836506ce2e3c5bc8ba3176a0eac0fc83cd113e08049898c749aff167497e4c7598ea426a6bec7410f8135de37d80d898eb55bc08093fe90a304dc1ed800b171e2e8c19c91ee850b0ed49774249875a4a52100c3ab1ece543406d8200826f2d1c5fb800b10a20ffc07f813723de0b0c25380ff050904de005885107fe03fc0e08249026e31d46bd8d772462341c6c34d7b878a4d7406c8ee7052e1c4c731816b05ad35de07f81c1001648c463f8d0781f63c84882818d0312414c8a0810105ca426c12f919498ff36346da838b07460f3444f926928023cd46d54c75847630de1e2950290a321445fb48718c2a1e6a428c24907720f74155813710e2222c00592310e3e2fd43e0943b18fd09265d18b7903f2092400583ff23820ffc10793090c3216d400681f5232a4ffc2acc227244d14e602993d484932fdc5d18249026e) (ReplayFast.packedGroup 6 0x29ea811c1972045567634d8e46ab1b16142d153a38732079ca8a93a305f537a62b585691bd142b61c590aca40713249015585874a43ea424c84902c155861c490acaa072efc2968bd6a9832dc42968b7ca773533c9dc93f4a9772cfc2968b4aa96305ecad354698bd617bc17e54658bda104aa1ac38916c9500e1d48ec8a7c30e8c76450db8ad615a45e74c7780a6436a638c763174131ae63885230a5231aa638cc710a3631da9d1c3992b95395672a85230a52390272ace550a3639429ccc39b288a1faa97fc2150a1d06962c3882303494bd616683c3065549ee2b68b4ca44b16f42e586aea42717d4a1a5203859e4f828dfc3a707a546ce39680d2a31f15b42b58bd885f33d5427582f909d103f6007800d01f945e62b6856917c945de1c5917397de44f62918c00a263148c2948bdc8be717cc206512ba5de4ccc0c8512187120e2c5b3511b80e6446602280a2909b21340d3504d817e2c92814c0452715409e3e482cd27453176814904d204e086c1138c5ca09b40a4114821f18b9409e813822122e540a6814904d042e088c62e504da37e08648265029a31e45e410e9028a1ff06b40c850eb82960514a4350db87320134028939886070ddc1b48302a19f07a42f58eaca05f433c8d691b3045240ba867d0cf2086087c81f50cf844208748f250a5828a052c07c509582ea1442843cd650492354a804c56d28493e462609319091214427a6c56d0ad637c2574c8cd0b452b8e5748afb0a5a2b8a715c1c9039e38aa764c38b25fe5092722c07500da0642715c5cf0b7a56326f0cea907164a426dcc587074e39d26d9cdb31bee149c6f34db38a5a14a46f04d7b875651a26b9c8eb10420f52550c56d0ad615a47154a9b9536148c5504d07874e06a4189d26f062532be2ad84a098fb0bfc3858c7ba17a5302636c38907162ada41dc83b07a90a16934926f04760ab41df82848e63152c38b443d8e6210f2530c3a924f651ca52bc3c9240528862bd859b11ae1f8c96190a706ca1b749744a178af63d32504cea50b36282434688d694133d9c8758365100108be0cb822f036521462a89095022d21162bd90a70fcd1fe6869861322ed1e160dd80891501196e0e98d8c8ac717a42f887b887ff0ffc7228db287ff1c7c428429985320c9a191d1190f62441214bd5031af61742117c0c3070504ce1ff8cbb195e0cdc66340c3864604ca053d0a50202446a044c0ff045e07045a380891a0e3b9c06c83c9014e44c40614265a7d607d42fa87e4818746ec8f78217043e462412e9206814f341c06c8ee70c360f240cb8b47045e022400582650f920a9caa883ff2806029c3e7839d1396298406191ad2b0a45fa053cd072aa2029a061c0c3142e39b212ec5ef210d08be0448d07077a4bd413240c38b6e4fb46dc81f4811302241328d0701fe030c12e8261045e0b0414b81c0845f002c1de822f29a21f942a4857b0bf21e6440040c381fe21140e08d07077a5234683826505562d1c0618089045e52ec2cd88ed0d662fcc5bc8ba3244a2fd2061cd07011209941ca822f00161e1480480c30b6e1974a688ec90fc9030e6838265108a0aac1de8b47072a08bc0448e7f29761e2c32d90090ff21f242b185512536030c3f289a728e9030e68383bd168e09941ca822f0f16022442282ab1cfe52ec32d80ff14ae40243fc800b018628222b1d4d10ac619a408b929a9413341c3e48a0918f631f4319918f237e3e4410c929b28ca4134478857b031e484c51084d71ae603846365009a97a341a52bc78b0f0a39fc1ca83bd2a06570c2cd88ed0dae295c13886a128ea35ee4c2802301f9295e1bb90b50655158ea32856329a1196e5a3800b01fe084400b800d00e201dc0698a570cb631f41a38c4301c2354232dd0090452196a52bca5718f631f431990970202413252bd0cf21fe089c804484584ca341c07f81b705820a5e14b8844944344ac89e821b2241282686d90cf043643fa044cd0701fe022450494b0942f00540fa4a099a0e03fc04482c104ca1dec0e088458016029c1ce8d7a8637166c24888ec811309941ca8d07077a002c3e4822f2b3a272c044826104ae07d4a6887e50022154439782d785ae0e0a044cd07077a523413283951a0e0ef45a3822f13960aac0db959d2ac2002c3e4875b0ee20224422929b0636285c73c431b9a0e0a9c005831b1cf10226683877104ca0e545a3822f1396002c0db959d055639fc07f8a090112285e50b83391441282668387710eb609941ca83bd168e08bc4e58e7f054e002c07f831b0111272e350873b0fc902261ca83bd0f92569473c81cd25360224138431b9396285c5048a2114ae0ec418d55a5a1ba4bbc0118e78ab3b3afc683540387924bac9e69402ab0b086c10c91e5207e4e3c3da818d031e478c8f5915d226613e41728daaa98f42047ff82212119480e0cb87c92536480aa5dc3bd072e421c2f585e90fc9506e1d6833906370b1c18d413382661c4c16b539b858e0eb418d515f83a6331a873c57b09d13c063a293fa9a0f2fe40058b8f1e0203fc0e080ff1e025494132915f04760f149cd87c7073a0e0c87394ab001647bc7908d0702d6506c91850e79e02439c5a3539b814e52ac8afcf0101fe0b045a38bb5068647ba873c34317693c061328395028206dcad58bf28fef0ebc3fb4da387661634445c0e11e01))) (q (ReplayFast.packedGroup 6 0x13a2556c2110c8e2ab45f04ce585562a5a655c58f28d92c16b17925a957315b472694551ba12abe0448b04955b17b43da8819831e13ba1a5c3932bb20f7213ec223230d08462f48211241217bc2f482b5042232ac8328ce514663372108c27d0bde17a430a87b50ba6192432385ed056a339433c81bb155a2a5c155846907961e7455788191a020d2c8ca9053007e3e3410c88b7042247021a5cab91a6a3e3411194db1166419c183847905c20d2a55cd02d23563dbc019821d116e45f4108c82d0422015c047481999ca1ed42e986490bde191c2f485ed056a19e40dd8aad152e2abc13e82ab08d254ec51988191a6a45f48d584d515720fcc1fd962300564f0a55cc3cb0f3a22cc23c8ab905c6063c8934ab9957207e41a54d35807e085c69a91dd10ba13546b6d13507f520668ca9231007e13541fd88b710320794172818f228109f63238ce50f6a174c32485ef0bd217b415a867903762ab454b81bf055611a4044827d0a4e34045578a3307be10cc0c7818d1562124c6ab93c300560fec45b88191ada4654918914105ca07926b6cd3522aa435c8be907f2356449c03381c505c604ac77e4d3583ca085c17091dc9563588c8ea8217244509f632487b50ba617bc32385e90bda0ad4672862703762ab454b82ab08d21d6c3ce827d155e2ac426a84d7235648c48a8822318ab063c8334ab1a56214d2557c2b50bda17bc8cd9217042e088c8e48a3320b109f6044851b0112160c2b685a311c22394937881d0dde1acc13e8d6d0d724c2c70a80d918a909f635980890ada168c472883911c249a42bc84e929e2154c05988ed020a2f345b8827d0fe52ab633c81bf16b219e4558856d08d21d6c2908527155a43245578d350f021de468b8d3f28ab0ebc9c8c5851dd12abe2bc84ef029a53c4af880a2955b2ab4b128aae9563022455852b98af213a42ad8121090d476e2bc84e8a19319e40459059205a414c8338cf5807e13541708cf49a033404220903da336088c90b4d01a0b240b48298433042e4174a93903c99eb43241fd4ce58c8e19240dd81bf097d337691591a7042e476a655d1a7044648aa647cf51191b1e049224a9d89aa4e42519c61500e24bac3c0938f0bda17a4324933b0c82046cacb94f0856b17b42f486470bde19243da96271466129415a4a97872a51521a8c441242d0ad63da86490bde191c2f485ed2c4e28cc1e5879d19560d4433c8a9d0ada323426685272bda32240db8779056a303caf48a972b3e3bc464d4c8d8f3a0f2c1a88679153a32341ca9455056a0aac647857909d213045a28521167d323e66695eb153232743bc81b72bd2567c6094c8d99123234290857928ae323a54ec08919222a7415ac0cd056a09b2655c7b50c9217bc32385e90bda589c5198cd3195633d266dd2b907f532ae293852119d258946794a33837e28cc655857319b6334c6748cf50a4233cc0db87790982581c60b962b1a01336e655867707961e741a8d25b2456469c91e82e1007e0d44a024cab9466587c6658cdf19b656fc2908cdd036e1de42609607182258ac6724a33ac5a1c8cb188cab0726576451983dcac6358c433b962f89aa48f2b16d62d2c5e58c6669852719e958be33b925aac5b332c2938cdeac5713a42a48e26992b19ec64a5629a21616aab13c7b50bd2587c5a656258af2515ab11d1a10866466ab10c36906ca19242448493091e1f5c15487811ea1587e1cb87e4ac3b15d493b5367aa021a9c3e69366ac370b349fd548b871619e4a4590faac2b1cfcaf155ad8dda207447255a5ab5a56942b48a7d2c2a2a1439e87c70ace586c53f84c109d211ec75c836b18891a6634c8a16ac37569425196198a4229e2b0bc52314fd5856ad284a30a5a29e2b09c3972abd58462918a84ac1f0f1c3ff4a61870e0d14530560d8d1a4fe2aebc69f0e8e1faaadac3b528e5467e1c3919e901f477c407557d841e4c242da941c83e307bc0f8800d0b6a4baaaaec2b72b6938360a7955c924b017c4924c59844e383245ec0311179272e1ce89ca8237046c62c530784864c1a9dfc56d277d293601d8a4c81e703ccaeb46db8db655f2778c3b51de1067e0ca819e9d870a847614f3d871a3cf2a7ac58d29e94d1e1ef9346889315b4224543197a24ebe28d8bce9aa70ebc6a941518e8a297c0a893af286213ba6aec3a9074a0e8c6ae560b87221f62b04c17b26a54a9e0a78745254e560ab03c5850b0e3072b02d38311cd580e0f382faa72b072c9ca560190ce2c9a189c3131401480e0a29202abff49a441e55fda08246bc10e91e098f316142c3858318f157ee2c2858715214dae070936aabf3038459b55f791c6168aafac5950a2132be2a98caeabe701f421755f1802e003406840f598d639542c383b501e9389e7a492f0909b21342d14e1d8c4a17426e4c3a721f5317e62f8e1d1c4e56846e455efa5c6143aaf6d5eb199a146c66755eb8a4e148467355e999b2149c6774c7798ee103aad7c5d1047e56baaf3c5851d8957962da842eabc70e6c3f54ae995d22502774cee90b4557762c294a0a6bb0f049ae480fa5c6203ca6d4cc1a8063302aecc36f06ca0bf2ae6d2d11e1e3d429a1d3430941572e2c283a907123b12ae4c58507523b12ae3c3a9102d4ee603b93b8ab7f15b42b58ce2ab5b15b4543414980220b3c0a495ceab570ed465255a58ad6) (q (ReplayFast.packedGroup 6 0x4c68c984d5231502a60548d9d142e272c8238d951a16364c077c67b160902a67698bca80930ad410885ed0bd217bc32485d30f6a2b3c5d68049015232a4581833d1b0902a602487b50c9217bc2f485ed04220ad45d6838b0ba61d6c07783430152485c918922b232a0ea41ef871b0cee19ac0e1949d1f1a227c456926924f21adc3f840ef996e0cdc90b922b232a19dc33c894c8153012415a86150f6a19242f785e90bda08445d685d3068647bc90b9231245646541ef871b0cee19ac0e18f8d115a431c93c80ef238207fc05484f515d103be9e6924529b644149118293265e48b2054c2190c22414c9c7922280930ad43da86490bde191c2f485ed04222b3c5d685bd0b761d6c3c0877b01520f040ac815d19b20d0c8f7923124563e9c8ca8ad70cee19e41728e151c1634b48a08d010af2121c95c84e90092096413182c10aa604c4077822e82bb1d6c3da85d30c9217bc2f485ed056a08445678bad0f021dec0ac838b075205746678a2f14620d0ca4e9217246248ac8ca889f0e3619dc33592691f1a1fc445686b724f105763248211175a1d6c51940a98ef61e0415a87b50c9217bc2f485ed04222b3c5d6875b015205666cf8a331b2d02a6324877b0f020c1c3da85ef0bd217b410882b5175a0e2c3e1875b18aa33645748a3b147231841a18195074e162c1ea9217246248ac8ca889f114219dc0ec82dd24de3e3443781a7035222b4054815d02b131565198bc2959f2b3c5d64b03a42e48ac8ca86770cf200fc7bc4acfab062b3c59f8bc1067a2b5a567cacf0cf22d645cd82cd27952ba657487810ef6387a574cdc10ef2372a567cb05178128ce1d4858929ba42b215ac6470c922f1c3da85ef0c8e17b432482b514662b3ca9d8efd160633cc28e8ae896071e0465e9059087648e42868afda48a45ac18591c8959f2b3c3da85ef056a0c0422084d518a92ba6ac18ce8959f17bc32382b52b062f82519cacf0f6a17b4324864714662b5c7074acf8f6a17b45678ad7aa9e48c2567c2b50f6a17bc18086470bda17a4519814b242e48ac219844124462b3c82993c3095238a2519c5ef2b060ad63238b910c92191c15a8bc68697161457494a0856b1ed432485ef0c8e17a42f68211056a13bc1a58afd16062c2456b8a3305c2110440c902a94674644219844103a6486c8278d2300e6355c0218a3295af17bc2f686490c8e08445848cc90866110456b8acf1bd93326323821106720b846dd878106a12c2690b82e123352c0e2778b03067236ec3c08b09031e3bf2584c4ef0882063c7264b039a022abc90a8ded086611042bc921f20a2355c2434afd86961ed41a192310f6a17a432485ef0c8e17b41a5834309de485c91591950866110456781d32446414c56b8d5700e6010c6988a338146049c13643518bda17bc8cd962308824e3c816434b8c8e2d2215ac7b50c9217bc32385e90bda08441a582b506a233246748723146632f419b8afc94671e0428e8cf286a30d443238211146637d429384a51bfd28ce3da86470bd217b410886490bde0d2c15a8a3306a20d0c219844115ae2bf63da923095af414c8ca922305ca01cc8a080430952028a519ca331bea0d0c90b43518f6a19242f786470bd217b4108834b056a0d446fa8ce91c520d0c90b85e9086611049158acf88da414c9118d5721352abe914921508661104236921f20a2355c84c43518e4636641a84a338e46485428e8343067237ec3c08dba86a31c8c6648ce107e2485428e833719e61e0465e434b9da6285c4e587e30aee0d2c6ff8de50a4e37d21a5cbc716920d2c1a18aaf1b5d0d2e519834b06a22abe2938da49467464c8c584d517c10d466a28dae8697074c6a285271a710ad63238bfc84230ad41a587b50ba619242f786470bd217b41088aaf0376587c0df8b0906a228ca15ac34b0f6a19242f785e9056a084455781bb2c3e2b3c0df8b08959f149c2908afd1606560c3c08acf06722b5a1a5c1bf06953436219921f227613546864dd1a3aa10cc8e44d0d85ca36a21a5c64701121ed42e986490bde17a42f682b504222abc04581bb069628ce9159053242e465429384bf086600fc234922307f6355c24888b1213648b4480824b0cb21a121a5c7b50c9217bc2f685e92c3e084432382b503762abc0458089069634348168f411e7e588c29384bf0a1a4e3c51991550f0231148be830b1ba934363da86490bde17b42f4961f0422191c15a81bb155e022c044834b042e374468682e1097e419c51991dc9ba30e4c17e953b059a3bf4ac78433248a4172686c7b50bd2587c1088b9486970d2c825920f231247bc0c7852705c213bc6d44aafac3e2f2a3d1c5870b461e8c79d4aad88da092c686421183762abc3238211155a149c6e84d99a35648c4920851d042e0fc42198e2f23ba32349274aaf8f6a19242f786470bda0ad41088aad15720494557953b0e463662557c7b50c9217bc32385ed056a08445568ab92a7636640df8aaf0a36386491887810672371255ccefd09aa419c8d5822324612ab610882b50bda191c2f786490f6a2ab40dd8ab89dfb40f482c4ab995722f1c0df8efd01162a0a77ece4d098213a42bc84be9c9b3934816821720a53936ac790591ea210cc82e4e3ba0ae40ec2198f5120b52ae6707875b037e2abc2908e3b0f021de455c4dd1837e2aba680c55b0a9a) (ReplayFast.packedGroup 6 0x485a01bc0e5026202e4054803700920ad410885ed0c8e17bc2e987b50c2a1e74b11812705820b0c13a824702b210cc01f89f5025a493a0acd23924820b840ef885710b649fc23c8f89069a4724183955a81cb02e405482110c8e0392098c0b90152012410885ed0bd2191c0ea80e5824e039205cc0370bda17a42f787b50262223c89281592456469c91e80b924b5056605487b50bde17b402480370262223c89281592c4647dc219803f244650149274131809217b42f48131033e075691e84332495067e098803700920ad42f685ef0ba61ed43ce962323ee10cc01f9223249e5014096c12d09aa217433b8d6c82b346240f08d57212504c630a80a9271e1e04aad86490a1a00dc2f787b50f3a46ec8b191ef2312483c18582e1069904be39585af26ed0396160827d058502e601f9404815300dc02482b50bda17a42f786490ba61ed43ce80a901720394833902d20a604b601f84d505c258a4a0240e58f6a174c32485ef0bda0ad402480370bd202a482c80b9887611048cd9241242e1e7401882e103c6224442b885b060e49fc48c87270b5e48e4286924523924ddc8b540ada216078a054c0a920ca110491e40a98f3a02a421d8441242e48e4920919b0a1a00c48b58891060e0c2c92291c8815319e433b902d20ce416426a89f5007e336a01bc0490bda17bc3248615015a00dc77e8441086639348168781042e563c82e807f25d500de05680a9056a17b42f786490ba61ed430a80b90cf20394920919b1612085c8fb91c92676046c32092e32ab6442484e923f22d61e040308037271e079491c885709f21824863842081cb02a415a80b90cf219dc05680490bda17bc32485d30f6a185421980e50f02556c5588d3522fa14346ab84930922076483f90d722aa019c8d48039061609ec30583fb252e0812072c4330ba64e3c1a88cf5249d02e602485ed0bd217bc30a923d19ba10cc03892eb24961e049c740ad815201242f692170882414c02487b50bd217b490b843307be1f0c15a85ef0c92174c56b9223232a48ac91884930a1a4e3c6ab81c3007e19dc33586790fa61f44882916909221e0484d83fb00c202949169245115a201c8e0883108ba04bc096827b01ca21b40cf40a98152012410880b902b204c40569053011604a456f40ad8262056405c80a9009208442f685e90c8e17bc32485bd0b761ed40948adf05820b0c04581d51c02169405687811bfa14746fc95831b2240b410b82e11c7502b611d8adf011636f419c8d91060257641cc9583094a40b485282711bf237c410b80ad07e240cc14987d6826302a405c8131009208442f687b510320b746fc8d910a3a0ce46fe87811b79075629385211bf237f4ac187811b220ce46de4131842204c46f880490bda1ed40ea88191bf1075629384a51c0104c602482110bda17a42f787b5155e206416e8df91b2204c41f882e5031e44e20acd1ef017202a402482110bda17a42f787b503fe05646928ead1b220ce46de87811bfa14746fc8819204a0b8482441598bde17b40248211015202e40ff815905ba36440e98339230236f42198781271e460a0acc5ed0bde1ed4812815903a907fe1118441230102e605480490bde02e40ff822f23de0d0c19e8d131a3a560c3c08d3d0a3a3502117c1ff009217b42f485ef04da08bca7791e11aae0fe621991e2845f17a40ff87b50bde3ab405c80a9009217b42e9879d06860cf46c487811b5a462490791f70446135421982630a42412c117885a83ff1ed432485ef0c8e17b41088049015205740ff8ab9024e0b0413e8ad703b20d0c19e821707f2010c95f8dd087f3012467c8d890f0214746d642dd8bde1ed4a9d41ff8f6a17bc2f680490172174c3ce81ff0f6a19243238211009202a40ae8127058209f42f685ef2c460b7402192bf156237442198217242d0b762f785ed2c4633e42778da90686343490b427d847617a42f78d57092258841384263807e0792117d2f9123214cc2d584f5271e493a0ffcefd088240b48299067007e0d0c2d5910b03c902e602482110bda191c2f78247017207fc0ae81d580920ad42f685e90bde19242e987b50f3a07548fa91e704fa10cc10b904523f646d4646938e83ab07540e9867b049608bca778223208241241fd88b50b5508be11791e12116085c08e8041257e46ba117c43307f622cc48c85ab23fe355c84841ffa3120b0c8cd8441024e40b205cc5ed0bde1ed405c81d9a33613548d540b9842217b432385ef0f6a2b5c11181d90172483c26a91f68173091c05c41d99dfa13548334159a082135482440efa3d613548f040a980920ad410885ed0bd2191c2f787b51da6285c4e590470fc615dc05480ef03b2149c5c7834302b107665c5834313d503be0778d0f068647bc0aec129058503be07785271a5d03be07783430a4e3442077c3f1242d02a60548d1f0a4e3482054cbb1015219ec07740a981520fc4077c5271bd502a68cb85270cb501261088649175a012415a85ed0bd219243da80a919ae285c4e59047199a32240778cca81531ed432485ef0bd217b415a804901520d0c8ca879d0f6a174c32485ef0c8e17a42f682b5009202a40ae834303b217b43da879d24622a7490b415d868616849189217245646548f78ad7007e074c1fc88b11166240448c87250b621a14234846d2136048425f415983a6)))) (q (q (ReplayFast.packedGroup 6 0x3abc75092a9043a3a5a338c46d02023ed424b8ecc8c13255433b89508baf1f343e48fe31d564aa424b86e51eb63b6413a8611014a04049a8441d8f8e1f245258a6914aa19dc7d884d709aa3bfca0b8fe6852b1824359805f0d72107445d92c1052a1ed4189cfbf26523fda14ac4170aae157428785610aae1f1c87884ab26760a545298a5b0a36298a14ac027002a008c14a83130cee2904521851b147d0c4e7ad821d1f2d0a5633889e0822b18142f7841700da15842ab87c70f92072428c81150bae3e1c40387050d2a039432a8049052a170c250831319b2335c6698ccb0d7219c633b892d1eb50c4e06d84bf0e4e03ec3e484bf0e4e182402f841d1176105c1f085570aba06fc2878767179a19c46e28c5b1bca0cf418946718d6a1f1c3e48feb0ce2317a3b3c7cd0f960dd41bd90ee8ce319c433b8a2b1c12377c48d876714651c9e0df82c08baf17bc28c8f7b022a17bc28c860500be01b438280e50caa012425f879d1fe216849cf4115822a175a302c605024a181422c90290bad1816302869d900e39ca302ce8f0bde105c2b0855708b250dc28c8099205212822ebc557082e17bc28c958881330dfc1b68098823b13543d084f71c7901b621885d700da047495a87d08a33184ca1440e58ac2153c40380e5090d047603685d708620474a0787d0823b146408e804f029e21e228cc11d0862146432a846b281201b42eb87d088d715842a7846b1eaa1bfc243451980da175c27f85390fa113fe2a7855d1e2d11ae1bf836d0d3a1c14137411d823a01b42eb8e8108763f0a08ec06d0bae111421c8e7c80db175c022806d10f214e423587271f85026608e812704dd01b640c806d0aae00742eb87cd0ac21f2c0e4846b01323f0c2f789030ba1026640c806f0bae3c740388f5300da3b4404c82d90ac2155c1ba837b0c0a13fc0d9821f06160cac54a8c0d01c242dc64c84a10c621b5465e446b887211aa27fc5d70edd11ae40c809900da01bc03880570bae22e42358f571e3e13fc13a8f930c220c2c1028863060a063c9d38efa89ff3c7c7ab8ed506ea155c0d987cd0f920dec2ae89190dfa1b9430d83351fb614647c984ff061a312456a49198aae5622235c81900da175c21885610aae17bc23548b9903201b42ab85d70ac222e47ba89038c26128245cc819003a1f343e581c90d7e17442f784331f59206602284310c5b049405145d7886218b42eb911b024e10c448c862d0bae446c25492b51ed918be88d88b5117118b622288b51fbd18ae7d888071ed9183e1868cbe8baf246445a84311d0239ec7aa8539256a503c307862f0baa175c315862d1d0a3a2434e874519f9183e0e489191cf617ec4588e6f0aae0fa42a787cd0ac20e043888e8b0a720b6421888b51d02183c48184791cee1e9c10f830d0699183e35f861d1d0e4ad42348f55048e17ec45a8e8106fe0db4307849d04de3a1440c933e923310fc45a843108823a0488d88b9824e3dd245ac1c90bde0432458c7cd0f960fa470e441989ee1062447c7cb0f92188c3c843f38cda0fca446c7cb0f92404a436c7ab217118fe3d58fb6825b209441590c711f604b431f84f50f3a1e5242dc05d11723bea086c7cd0f960fa47b140d58096097c08680d4900f1c0c40348578f9a15841c085570a9e3ee47d483e90e211426284932c906317f437388071f2e1ba47cd861b1f421e94982930c87ef11b41fb48078f9a1f1c40348198f9a1f1c37386e91d0a201e13095b88fe3110c96647d391ea431c27244379f7e10dc74747d18fa239ec21d8fa88fa310cc2208e7c8edf10e47c7472b8f4a1ec47d04727887210fc7d44725831a3c7a035cf8f00d63d2a35fc7cd0f9607241f385fb0ba1181630186051ea51ade2ec85d71f6d1a1603891188cd717dcb0e465b8cee1122306c60d161a1a04578460d8cf619e457a45b189aa178c39545af89ee18343b745ad8f6a46f22d5cf510b4b122498c445d86ee376a226c6b9102d0ad607082b487f70e9c2c38ec486a30e4433c844885bb1f249f742b58b0e15b473a40498caa012430a865084fb0e6c2bb94a884f70cfc279422f877a2002108c45f262d079601d85e503c907fe9e484f90b5e14d439586bf11a907860f0822f20b904be170830b069a2234097927f0b5904be447888d0d7e49fc097419f80a2011c0c841318262067c02880470c2a10c47cc9511209610ec90041dfab1e087410b902c833f00dc30a84310ca21c140cf8c8f03fd067e098819f006e185421886510e0a011401581df03ff07fc90041df806e1854328870501721ed43ce850d241e46ec8c491630616077a0cfc0370c2a10c41088650826300dc30a84310ca204c40cf82118e0a084422091f6845f110491c4211806e1854328870520950786219843b20b104c601b8615033e078409881ff886647da0f0c0370c2a0784098920083c300dc30a84310ca212d49e141df842e22420ecc2172375067e2188037082218542538650817302e430a819e83ab0c1c93f9326833f3e648f740b9817247ba0acc4f90a69039612f93da817300dc30a87050ca2485c3da923102b2414c7b788b325f202e456b879d089a488c29a90531ede22b486380e482b300dc30a91ef026311649e8412d8c224432072c4f922d24b8c88791c0817300dc30a843127a247ba01bc5ed0092039401b92230866) (q (ReplayFast.packedGroup 6 0x3f8c2ff80e51d0a00cc0928fb100da05647f3941703fe3bfc3ce90f482b34c0c955886c824b201c0a880e5889e049c88d4039889e049488d400980720fda001c06d000605643018009282e07fc3ce80e5217243d447a90c709ca3b940c58f0725c6443c775418b8c061062072c0090bf21f2ca0b81590c06000c20b806d0f9a155c2ae81c91dea3e2c07285111e3601a427c84e52622279c45f8f4f0ba20c14311933d061e3ee2072c0090bf2505c0e4806d01ca000c77a818d082e116c73d805f26da20948638695122e3ee2004c1590c06000c072841700da1f2c2a787c70f9215740e484e90d6e002431f8fb70c7a23d447c90c708f2139478d81f309b23bd40c5845b1cf619c448b841f05b23ee427a8f8b0d2a0d342da92e483e73edc2ae854f09d201b41b6837b199a116c0c58ef503e63e2a004c15900062494301806d0012135426b8f9d1d123c143d8818b21721f4c793400982b21adc2ae854f09d2180c00180e5082e01b41b687c706f633344f18ced08b60114004818b05fe07d465685f504e63e748598f0484e7180c1f089130f561c6c47b88f521ea49e496083f31dfd002630184170aae15742888ce709f23c643d880091f89056600180e5082e01b42ab854f0aba3eb40ac84e91fb21354666845b04e6062c2888f1f09f2339a139cf931fb20db41bd8efb03e70bfc1718cac82b303947d68003082e01b4a0b81ff115e3bec26b8ccd04e6116a001c0e500da000c0f98fad1d02017c14a8159282e3bec26b819110263e4c7ed821d25c63d5a0acc29501ca07cc7d680031d0200cc0368fd909aa3dbc45688b3116e431c97c882d122e05647ed8f1f25c63d5c74d8f92852b03940f9879d03fe3f643d78f9283e7000c20b87cb0aae1f242ae81f30f3a1eac3d281ff1d123fd411089391eb907fe2fc841c83e7180c001806d03e639ec1108f4f1eda1a744038fb51f62315c47a90c7122e13947dc92e31e3507ce0f9860301ca105c001845b2b2639dc403822102a23d2c0ff8f9d1b7e1b9c37486051f3507fe03685610a9e17e4a0b92c9115e3bcc24382951d4107ce30180e5082e000c22d806d0ac2153c114821f0f62564c73d8e6f03fe201c0f985f9282e4b244578e67090e399414ac4d708da381a0f9ce7b082e116c2a7855d09d23a2426a93c91c2239a497187bc800703940368045000617e4a0b841d03e61e7413984f10bb20a54779821f1dd63bbc403864104be3bfc7818e9318ae00e4a0644f180da039400194170bf2107413986030f3a3e2c315821f1e9e3db43208fb518ae23d486384e51e364b8c20c8fb8852b01b407280450006505c2fc841d27d60b6413988ab115a431c45992c726be00149b842738f3a3eb477d84d7031a3c7c27c93c90b524aca0b4c4f7259e13c2001c0e500da000c7d68fd90e4a3e4c3d785e309f24acc0c78efa8007000c036860304e613947938f9d043e1ec47ae8f7d25c6201c3208fe702d23fb2139c06d118223ec7ce821f0f623d747be88070c823f9c62b8fec8007000c139806d0c061eac14a821f1f4d0a567a784d5279109ce001818d023b3c4410f8f1880071eac35b86030aba153c274806d0006047427288bf118a09cc26a8fb90e1216bc1878f8a84e701b49e4411d8aae105c2ae854f09d21adc001850f0f56039403687bd023a201c32082950bae230447d8c5704e5047608e8f7e852b03943de8557082e157428787ab0a9e13a440386410bae05a4139cff11f6a13dc14a41698d6e0114036836d06f6315c374932f0cb223dc47f816903160bfc0fa81ef0b6a091c12f82730d063a442368ecc82d30dd41bd832f1d7a0a449bd40038c0601b431192e30006139478a864104e63c949978ebc8007188caad83070aba105c2ab92e30a221d6c3d5860300da1f1c3e488bb117e2304960830525f223ec31c852f00d21c9c31584d52606000c0b447278f56180c37493c909aa3ed43208f6c8a5f4b8c3938f150dd21904792416989f239042978e3f02d215b43d147279e2a201c791469d8dfa181234ad0c70f9a1f2c4ee85d10c46443c7a7467199ae33343918ca88c130cb410e90c48c0b1f343e482932b7907fe34e8e8482a33e5c1148e84822b3f544038f7481cb045425781150bde03940ff8151083a04762ae854f09d2155c20b875b0a1e3db408e8f7c852b135471e41518aae105c2ae875b0a1e17bc3e687cb0a9e072432285d1130a008c00a887902a23db427b8a4f09ae135477794171ef907fe07281150c0a17bc03687cd0f96153c0e482950c8a17444c28023002a21e40a88f6d05b21e740418f7f0f6a07fc9718f7d1e8a27920ffcf7d1e2a178c26a81fe852b03947b6855d0a9e17bc20e84e901ca1f343e581c91efe18542e88f7d09aa29443d791ee81cb17bc403870501ca193c30a841d052a175e2ae854f09d2155c20b850f1fce3ec408e925c852b17bc20e8605100e1c14869864f0c2a0a542fe91e907c219642eb8fb71e9e3ee42ee81c5122e1c24a3d45d78bde1c1432785fd0bae3fda04bc21d012d175e5658f6e883b1f2c3e39417115e1d3a14ac06d1f6a3f8c7f880330bbe245c45d92c126063e547f694171e0503960728705100e045430285ef00da1f343e5854f0f8e072432285d1130a008c00a81f310f2097c0a889af083a0a542eb8609131e1f1c33b89ef0ce2) (ReplayFast.packedGroup 6 0xf2415345d78b361b4425688ed036628a22eac56b131d16c61d8888a8b5f0f0488845a98e8a45122c0c39d0d361f9229ac39d28c114be2bd84ff8d365342278c6d30549139634d8fe4893b4a1c4fd446b8e7e113e1cd82fe88930b341e1906c883f0e2ca48441d871e4a447bb44198b324252117c3e707da15ec27541d583aa260415a822f134d0d3637e80d8845f16ec00a834d05b207d41c781bb036e0454117894912b60d44224812d12ca19a4672896c845f06dc20c83bd045e55944e6422f883204741de834d0b363afcab2822f144627b452c875b283510660db81150ada0d341c783e907ce0fb44e1895b0b460ed447088e3102e49bc49586b314023ddc3ec80db132e1c64acb84e8869b06cc4c481d5130212b41a6829b135e06ec0db8949022a256c096835112da05044b2434d872625d20eac34d12ea0e2c0ea895f068613cc1e889fb12f60ea44ad95511385075645388cd03aa0ad44d3899f0ada0fde2c185a2869b075415a83e7134e267c2b6834d114224aca1287190a3645144cb434d92be0e2c1a683f3867a13ca08ac5810b0a161c2c18114869b25ec856838b138655448df895a86270f0cac341d5869a047414d81d513850a6e15a89a683ab16142b6838b03aa509438c831309e6227c934829a86270cf44af41d587d2582408e8929126a2084189834d067a27cc934858503a90d361f4960912f50c4e27983d10752289a0ead4a10eb6075215ac4ab0366262214ac7570f8109ce1398a470d02280a139c6770cf227f20d9c1b30862007400a862c83ff10ec2228441246907ce2cb856483c31cf41f383ed21cd07561f483ed278904762cd811c83670f9c1f481e0831706e429189a682d30fb42c283af0b4623849348f350fe6394c4cf41598b0e0eb4426415181c24422096c3b1056904961c98cfa823b0fa41f69520822b0fa41f689c72a422742056c70b042a0ca490c879a8133197433082a4812f16d42df86aa811f179401f80ad0b6101b602d80311dd90196052810100c9017e3a5961a80bb0e4433c856d0fb5014e275947f09d900e63d68890805f197496f86a6801318844784003800614e42fd87cb0f8e025ca0b80090f3a1d3c01792b5093a0484235808e805f3e9c0018453022a0026001805d088e00e40178009000614e404b94170d7e17ec029806d00be1b0a035c77d0a1d017e16c84cd0e8a2d2c114821f1cce39f473781690c463a2a02ec039005e002404b80030a7201b4a07874524be335201cc02f0012000c29c8f5500a601b42ab83750a9e0dec2ae84551ed6026481486852236028ca078edb00de3354a36832b023a06cc70d8dc702be311a017c0030a723d54029806d0aae153c2ae802f08aa3dac04c80390146503c76d806f28da386c7e884f91e5500be00480030a720b6435f85fb07ce01b43e685610702155c2a781c9005e017445a88b10e223a047ab88611fb5017673e8fc308a60172017c009000614e404b94170d7e01b43e5836d0f8e0dec017940f18f6114c02f8f570c461efa02fc05f1d0100be00480030a72025ca0b86bf05b201b42668745005e114c77d8e8102d23f6c3118f5700bf087442d402f8012000c35f806d19aa3f7c30c95988013000c35f806d005e39dc0048f93116a185430c845300ba3e84035940f099a204a017c0030d7e17f47aa805300da11547b580992236028ca078f8f00de13349e48f188013000c29c80970bf601b40e48e7700123e3c45884471e96503c110874519a9002604b941700063bcc73b802f0bf60f9c03687cd0f96017c0048fa1122e204c46188c1099a20b447d9413160e024c23d8f4b02a2440c62b8f9a8013017c04b941700063bcc35f806d0f92188c7a58b07044200244188f6882433e9c08ac7b11fbd025e001809701ab014c2fd86c2812f000c29c836d06f64fea047c4ff0ca900e6001844b0c5d002641281d50259000e00181150cd2025c004808f1f8600e4740408f8bde22d473e8459286e146404c81591f95002600480d480bb3e3c1ba837b0c2a18647e686091ea5002604b88b51f5a04840048f93043a3d5c45a952705223b5402c81c9116217e47ec8f93006601b47b784d50f5e22cc45b92f9105a14d404784f501fe04047a88ea7094607ca004c121012e22d47d681150066177c45a806d1f2604947ab805d1d36509c4138fd9258217e4a0b80091f2a4b248394125916a01b40e4952711620a442fc8ed51fb20164a134121916a3dd404bc09701ab000c7e84097812e12447f94097822a1754313806d0dd217fc0c58121012e3db47398f692b2600cc0ff863b258223ec4158dbf11563a6c0928f7c812f04840c585ff022a1ba474781ff258209cc08a85d5000601b40e48295045218ec47a88fb24fe20ac06a8fb70bf222c442b80971e9d03562ea806d001201b4019891d08d208a44558e9b0fe201640928eb101aa3b7a092c1c90bf2505c09242959f163e7445594171de509ce08a812103163a3c0ff806d0e324b0418941ff8bfe1ba432c85d500da23dc483863b1f9208a47a593412a4d04860c5811500063ea47b88e7d006617fc37485d500da3e3c114935511ee4b04004891d1d4611a409081f384be035a0c5c00300723f420acc0450d6615842ab938b094104964588eea822b000c08a8fc7100e3dc208ac8b5022a12447c388071f62))) (q (ReplayFast.packedGroup 6 0x1eec17087091b362864430808f08763d847df8fd10bda22c2046c01502363fec02b8e8f1f4e000c7a0822300621f343e585eb0242174408686191fa202347b0412182363fec02b8e8f1f4e00e403680031e82072c7b0830d10c2287c16f84411e16139c7df411b802a00e47d380031e821f343e5836d06f6185408d80370f6a04c42e88ff705fa0b84509406d9f4e1e74090811b0f523fea01cc3290242015c74783291fbe049c0e581a11fa222c40018f411f4e00c4111830700723fdc2fb8fbf08863d4427a83750f8e1f241bd817b1e560cbc036878110523894711847925f20d3c29b856d28050ca609381cb03423f444588fa700063d0402b8e8f044600c42f585ed1fee3efca02885d226a3dba0d0c015024e072c3e687cb06523f7c30c81a10ba10ca620b812700063d0402b8e8f0f96155c1ba87c906f61574194832f18b21e7449c432980063d0402b8e8f024e0ca43958c58824f0c1c7d380031e82015c747822306ea0dec7b0832d065614347e89327024e21920d0cfa700063d0402b8e8f04460db41bd85eb0bda51a47fb843705c232a2093c82b1179015e02b8f8682371f2c3e489fe80af0f9c7b0811b1f4e049c02b807300de3f44795861111d2219446084f90841049e08d81271f4e000c7a0836d06f6068405143e78236049c7d380031e820db41bd92bf0343010c78582fb05be2ce208dc1271f4e000c7a0837f0ac20db42a7837b07ce4abc10b8f0b05f63d8416f811b00e2068475a93cf1fd609c42438aad1f7d0f9e0018f411f4e088c10b8e8f1ec23e1c0218127257d0c9e75b927109b50c8e7c18382856b0ef4ae9429b88524dfa139c37706d20bea054c6550c2a02a432841e183a609420eac0150bea541a0e1c70b27ad06ce5b0867b17e505a61a483d4802b06cc4c482b502d2005425781c0807f070c2f3803f294505a614d816904e626dc0ea81e1137909ce1f483ed0a4610644cf41698372269c30283e907da10620a9c7612941047611d82ad054904562c987fc802b06ec4a481b7022a00541558152802b25b413982b5134e005408e86be802b00544db4027876e4fd2011c5851f81005600a875b0646045415585c304e616ec3ce864f09c500761d9844c802b009c00e801500460f9c9ca83e702d2045423a80db04760aac0db879d04e60e542e185bb003a193c97585c90b9a1f2419389af1ee6257a2e6d2e30b860fa42e683ed2bea1e422e4c5c30b761e7432789270b92175c4e6945b14cd175e31992048b9327cca2d89c487cf05a408a83e706471e7413985c90b8616ec2e681b7052e25b4327832301c2256a2eac3bd0c790fae87c956f24190f9e1dc82ab254109ce0dd8115072a33ec08a81b7056e17242e185bb0b9a1bf2117d3d307b9054e08a8395040205a42e183b904764fc208bc7610f45045611782b5134e0fac1f381bb036e054c08a82730ace15b42ea89b712b6257c4de9613256e26bc33486030c66045c37883b5129e24342ca926928e6267a139c1bb12921a7413982b5134e18242eb89ae8c130ad44d385870b462384937827309b625b430482b1135d18261dc926f1402036c0b485c3003a4a541518377219a4baa139c2730c0705a4a5e89c284e70ad44d381bb022a06dc373871102a60fac1f385850b46239440e895f136e2594a378669256e09ca08ac2b5134e04744e181b7022a256c15a89a72ae2180c2c285a311c249bc1f483b50f46069c3ad81550a2a182231dc229044a40b216bc8330c76085c8064115856a269c08e81b703760b5c35782b1036604540ea8955146e12dc35b46af856a269c08e82d7094e05a42e485bb0d5e1c1c0d981d50c9628da38dc64b0f7d0b5e4d389af1386161416b471192b626bc2c382d68dfb0a5c4ad89492ae625b2368c1950f8a0ed46a346bf935e256cacf89c28ce319ec7eb422f8f8e1f2415a86bf0366269c11784a313f228dc3388a3c845f1f1c35f85c90b761aa41178fea8d7f12b425381b30f8e28dc4fc85c90b761abc51686811fd519c62c28351146918ee8d6821b23c905a614d86b30ce205a42ea95c70c76260235bca0b149228147f089ce8c7705a433886b30c7505a62eb81688c7706dc31d469d836e256a34ac5850fdd175e2eb89c28d0b0ebc40b468383a641da338c4a702d110d682c843520b9044e0898f828c7f18fc3d587a124b118fe91892610f4e495a21ac43520c109ce4d7867b131d08be1398a65140a19ec524418b874a0f4a0b4c5c90b8606cc15a822f03161b944d389c3131212bc25181c10baa05a4a55897a83170ad44d3811d045e125c31f81c1079242c44db818b133d18fe0d984af131108be0d9822f09462622117c63f0ce20ad44d381b30b8616ec08e86831312265c117818f0c9e5412341c671132e0ad44d3811d136e17541f483ed0d061524291899f083214440bd895b02aa05644bd4683856a269c08e85bb0b9a0f9c1f684eb14be053c3a846718c7e0ad44d3811d0a5226da31fc6b3138606dc15a863b134d18f61cb83dc8c77175440b83b512b518e61c591cc8c5f0cdc1c3951d04910b5e4b283511379091612282d68c5b15b4315c38b07f518260f08605933e146c4cb411d8c0a07844cb811d0a36267a302c1d51379180e2b489968bfb232c47244f1878e13c22f1c39d2585175e2eb83cb0b423b1c25a81c08bbf) (q (ReplayFast.packedGroup 6 0x5764aee8399137e23d4ab289aa879f1d6c1d1838b0392560c462897113460cdc2b683cf113e49a4aee89bf0ef23b3c4cd441f827e0cac4bb89b90392107cac183cd118a268c2b68971066e12761c5931b0fb1107e09f83cd1372264c2b8832b12ee4f844dc413f865625dc1d189b3067e127409f8763137e107c48c449d865625dc4d9833f13720e8c2e285cf0f26107c6f08992883f26e44d9832b12ee0e2c0e4841f033a23a413d89a3114215b44959009119e1c64ac08970883f24b4195897713660cfc4dc838b0b7a173c4ab841f0ea225c448382c7093a268cb0e813b05d6220c450827a883f24b44d9832b12ee26e40e781c9029e0c0417d871906d61e444d184c10b2e1f244dc88f90ae608444c5413f925a0cac4bb89b3067e26e41d181c91f3e3e8448d82d9124a13340a78301227e1c6409f883f11aa14c42b6841e8a63130426684f50b7a004c4d185310b1e15d421884eb28421592492c9b3137216f42e789930e9e2492496c32b12ee26cc19f85c50b9e1e5c4cd87652465246e2de85cf0ea225c4483922e91f30cfc4dc83a3071609ec48c88a12c3a24aca7647918716402449a882104f50cae4dc832b136624b44ab8791133605ec47c8971093a268c0e581cf1f6646c44df8969064e246a47cc1cb039e0724ad3836511f112762b6838b068a1274467492d8396073c76b47918396073c3c88ed712ad1e462c584f513720cac1c5892d0f210cae4dc81cb10aa266c0e78ed712ae162c1c5832b125b05541d3945d034d0cae0e581cf06560cc41e1875b146626fa492c71d245d0db60cb836c923b2804af094c8923706f44a24919932637844dc49178b0a1fd21ddc56d1d910db63e483c925350c8e1c8865a862f0c8c1b6831706ca073c0e482fd05f606241dd81cb061a1ed43d6c2d712b90c5e1dd836d06460edc1de83650b8a173c0e781c90f26312c0e5830d922e0c5c186915c862f0c5c3d691ac922f47b43d6916087770c8c1db89d903b3072c0e4918903b247ba1b6c3230776255c19183b9076e0ef41b68a1b140e289450689f1039607240fc81d322e10db648b8323076e25c44bb81bb0f8a065419183a1058e246442784db06da252a48cc323074254c44b0491786460ee44b448ff8d660faa1b6c2c7032a1f14a98884f09b606ec4a2432386460db41ee48f985f6053c7154323839a073c47c8397064523e64b088ff11f2245c84981c90496462248bc0130042046406848ff91f2072c0e488ff2b8a274a47fc0130042257447f89130376034247fc1cb0392092c47f4913839607248408fff043241da483c9b90e3e26ca481c339232923fe812917f043a45c247dd17f207e08648d648f98b9616f490486a9094e489247bcedd268523d64dc867912c123c619b83d491d306e44ab48dd92c202fc4c548cb802600840688e7f21b923160de88b9895612c42e285bd0026006c05186511171230619c8343143921560bd8854917b1cf493b48bb9f4e4a6a45cc1cb039231744ae48b58b2e520a272c2af09c91e462e281cb0b9e073c195833107861e42458c7770ee20fa450b48ad866e4e6a446c54d0ccd1fc63c487f091171d2c9f1486d817e2da2306c60d15562acc33b8ab690c70a94225829e90c3041c12ac2550b45217e00b800d01a5216e2d492b52b05215e1d3945d26d52136121960c909315ac1fd48458ad60e9c419c681103120c60aa81a290570684400417f899205fc28948298f121e0c093482789221452412c58726d520661c5942e9027108cafa41d58ef21cbc3d887f0823b08ec08e82ad053e4a640ea8268900f0ff46e247f18b2e1ff23f7c5770b1e285c39e961d28ae51b402888dc8fa70e6c3f347d18b2615dc40081a125d11ec636e86d7024d1c4e30a8713024d1eb6187830b23710c368b0830d22ad1e9e04489528edf166c8554767813e026c014472b8fce15242a88801253611d2393c39d2a3e272c961868f024d068630d92c30cba0682392c77b1e651c4632e861d024d1bf650a8a1706ce0d9440f87ff0d960fa2363c37b0f8e0db400182fb0ead1afe3cb90270f211ade2fb87ea802b0054ad746af802a4e6234ec01528151a2e00a90ea8d130054422463d802a2822308c015144110f600a843c8c1f0054a3a417d802a05f2304c01519e1181600a94668c070054a9c45db802a3d9a2ebc0152a95174600a8e948b9b005436345c9802a39e22e1c0152b4516ee00a95ba81f3005407c4561802a521a16ec01505b9155e00a93b48a9f0054a314537802a39aa28bc0152959139e00a934e88f300547614475802a39b2225c0152a0d10de00a868a8843005480e43ed802a4b521f4c01529ed0f9e00a8688869f0054a22432d802a5262194c01528f10b8600a91168407005485341a1802a217a093c0150ba100a600a80288063016c0958849006104862cb87790ff9047e15982a28237011c039844b085e145c6228410811f011c207403180624cda046d5a1197d01b6a9888a080af047c06b403980063d047d380571d1e088c01c806d011a3f7c2ed808f02363f44446850d1e56111402d8203191e3d8208dc00318b23d02047c08d1ff61efc0468fdf007201b402b8e8f00063d0462c8fd1248a01b47d380031e823a3c111860f1ec1023601c806d1f4e000c7a080571d1e088c1b6837b02363fec0468ff705fa) (ReplayFast.packedGroup 6 0x4c3b3471180261c42357c0130f611aa600988288343004c0d0468b80261c9a0eac01303a91a2600987d08013004c004410d8026043200ac013002918f600986ae8c23004c345460f80261a22304c0130c79180e0098610887b004c21e45db8026183a0bec01302f9175e009860886ab004c1aa45d18026180a2e6c0130bb5172e00985d68b93004c2e845c3802617322dec0130b9116ee00985c28ac3004c2dd40f9802603e229bc0130ac1145e009853689cf004c28b44758026139a21bc01308e91086009843687db004c21043e980260fb21f3c01307d10f6e00983e6869f004c1a7432d80260cb2194c0130651080e0098202824f004c0934029802600a20ecc57d2309004e4ae801303b10aae27b9200812b136401d809484370e1cae442198ef24dca094d17b0252475c10c905e8253089c10d9038802704a400941df83be47048ca821920a50a5e10b91d88397489c8e0821b232907262b98818827f401c125906480270a5c00982b1027d004e45d83db0b4207044d58013052e172c2de81cb03920aac354895d11ea337245dc1b7027d22e62c283508f4f161c1a845cf8ada19e487245c59c2e07021edc8b90f4d0a5e4a289691176173c2de85cb0b8a0a5c09f83d907b624940708956924b3b84771929a9177065c0e5813f07b20f6c45d929b1ec2249410b895c827f25f4009813e92db161c42b48bb87b20f6c45d496582aa42ea4b0c6770ae60ea440c445d8ada2062205c3c50655004e009894480f301e415882b3096255321becf55009e13ba150c4df0816021203cc6d5118a1654150837d01da01e21bec4c105460df4922895f28d90df63c083bf25fa0a9422e836906fa0dfc4b648c58982165409bc42900d501e625894010daa165403c8781118a3be40e04079854212c4a0086d50982165497e850f026e257c03c896112ca4fc41bb836912db090c4348557087a191c3de496586ea0dfc9f848c58982491403593cc8543500436a81cb05420a8c1dc80ed118a07024b0c3b90381257e92295ee92b70e5c2ed49558afa1faa389d47d29b61ff2192c325063e0e0a071c061014a038a03fc07f0e25254e22c953692a3185c62295f2812b04ac04a432f8eea0b5419745e18af61cf450b86930d0e1f9c3db83670c861784093493189860842300c0371af904c63dd81310f8114261579298853f17ac2f487e280b7016c9568600840f00cc284411d877e08ec14f82070f8e0e7408e832d033224c208ec39d0f8e0efc11d8f830a0a04724a6c597129922c6147877b0d8a1b2c21e87ba8dfb22c439e86fc8aab0eaca84401b8aaa006a363c7cb0d8d054e2c28152929f065ca9f40ad8c4602b222ec36f08b925360bd942c9297000c957471380064f620e7c1cf0e2522f62bd88bc82ff16640bf4949872a050249cc3b71d9524d62ba945680bf0e6c02f45e78afa575a131c5e704c516b62f585ac83cb0b940f2454f86e2153a496c691264924960018f4086230eac18842c586ba0b1248dc595275524660a593a28c0b17cc63b40158b9a00521aac3c30c090b6e1aa82da92270e447f749078bd2433a47cc39d21c516ee1e185ba8a9f0dfc2a748d58b2e134442688289197165c41488009183165c41fc397077a20aa3f0c4c1102513962b58b4109ca2d143f080ff033a49ec3e385a1188a0dcc1b581c10b2a1f8493d80130ace55c44158b4f29e652ea415c82b11d91f862b48b4289cb15a45a184e50a462d2a272c0ff033a49ec2d09571038112661de82a686db0e74352945e86571f1ca864317878e0e0a116c7630459073693e94cc80430e742724013918a03fc3e38013073a008494d88f92a49008607f802107b2232c18b40218042004c1ce81cd039223541e2832b06da12641388669135626fc4b487ad8b0a3f5a24cc0ff11950db6009839d01fe07340e4869b119609c2068c0e11b7100961c38ec48043004c1ce87c700420ef4483402180260e741b688d48037156c24c850e802703fc009802101a2231407f87c70b8a16f40e581c9118215f448995251232167422f84a70aca246caa184a300361f8401282bf0f59009601285cf1e4250040c484ef0995006e07f85cb0b8a004c0e6801b039e0db41c183c503620afc37280a3107d246e460857d1232167407f88c5122654943e3845f0aca16f4009847b0d8613743f147ad8ca21eb248cc8d512271f1c1cb831707b2241e94d88f990a22572474cf091e7e0b7c7d248c18f8e172c2de88e911820e5c1ec929b0aa24c7ca6848d5918a4c02460c8c111d2231407f82c30576070478980ff058623540e581c90e0a317246ac9db11aa0ea44f848dd8b0e3f82460c8e901fe23744ae818f11f206343e388c1072e0f64428929a9183072c0e781c905860aec8d888c1210641e410d8705212d23064608a11067a283a474c8e9031e23e448388dd0396072483b9081042e4222483c1c913a6277c4eb80bf20ee41bc16f908891f3073c0e4935691d32374489895c91ab27a44ed89d313be27c41c4856b2bcd20fe0e581c907d657144ea4317839a07241cb8269062d1e4619f8d731e851d460708d068b270cf41e84531ab524dca20fc2710e0609a21e7c59329c904fe09f832b918a268a09fc9b9065625dc09f841f079e264c2b8875b07460e2c0e781c91d9220641e987190e46227c4b8926905fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ca40ac1511029202e0a8880a92472f444918b5e93af0e9c1d28c3493ab0e2c2b98677120a206435983a125d1274e1ca89788ae315c439187dc922708cc489483581c2041441a883724de231ca28936a8d9b0e9411986cd1e6127062b595ca93770b1c6bd46bfa75a1afa477c38f0cb51f6e0a88391076a15b42d1881711c2238c934892b1e76582c3ed87090c0e177433788ee92db0e2c4b6490383a6240a4dad26927c916f62cd85bc936715142a1889327820ba24d7c9cb0b7926b62be929308be1a942b2870d2a86084c2fb86c30997004426545bd90021dc42de49a58752499c7e048bb91763ada4cec3a51d89265e752868a932b07a417e43d1913e24a41e887af20110c561da87c5032a49bc9348315112507be0f7944306f926361c58987a88e499413d497f917642b24bcc2b7040125d626089b292e70c1c14e830c86d7165c1b2836b25d253f43e8496b8b2e13042bd87c70fc64b0c3a3836506d61f44a7d92e892c717dc206444f8e7e113a4acc59b107d251e32183e68edf1b5c3e847598af6080c3f1473183aa1cc435746cb877a166c3b785bd0c022002362c77b2196154c16a8759051e1b2c36283e71f56049a16ac2d52a2524eead88ed30e7e0f9c469c77d0f751ff63e394111da60e6c39f854b0a921a4c343872b086e0dbc38b87fd0d960f9a3cfc5e10d261a1c34cc77d0ee6049a298c4c10f3d14061d490fd1f8111361b4932087fb131ca2c43e58d421faa1efc17511690d6e20284070d5e271c2dd880926e50d663d087d8835715e44d7415182a20d644d2406b8b2a10a40358515035632ba1acc3590ad615a42b6898d132a26ec3e3835b0e7a0f7c4aa836b188a267429084a3130d0f7e1ac8569132a15b44dd835b0ad6263434c89ad2ae225fc39e896307be27041d483d3114a207444f92692bba1d6c1f043e38e7a285c1f0d5450f6d0f7e1ac856d13760d6c2b5860913190d6e4da83590ad2265429689870ad6263429183fd07be0f844cb923886b30f8c4ce858306b6256449d89b506b226b42d188e111ca49a4469881d07ca27040118f3512d652ac4bc43e58a3626542c180d90d661b7436b86ef087a189c24b83c907ca0f849d98155228614021f1c35b12b224ec4da8359135a50040db817512d625fc1d2844d13821de42988e6286b724ec4da835b07ca0f8c0ca85870b4623849378547104a1f143e1896b138226ec3718972927714b42948523130e26544ce842309821654a36841902aa05ec4ac815912f10d6e4a381bb12fe06d44ac8587032a24ec4ba835b07f527460af81589277161cafb435993a212b44c385210a4e26744ca859529d613044e0858506b2251c0da8e2712b10d664e884ad130e14844ce94eb1382149c4ca807912d60ecc2c287c5098224ec4ba8359032a25640db8ec512fd24ee1d985851276213c3f988250eb648dc4ac49d1936a14b4256898692e74e1c4ce851b132a15ecab8941112fe0364b07828f12e625643ad88ad12f1273e21595f4939b0f248584969858636024b1c387071225cc4b48962938f08442628536907f15ec41f49c58b3620fa4c7c0e1020905460a8898e80b7111402d49af88be4c64260819b0332269c0bc842b28d9269e1f48029080e13aa4b4c74b252505462528150919313ec79d415182a2263244ec411126905460a884b11359225e33486028967103c206800d2bc911be20685f30bee1f8a0a8c46f08d20542237c1b912b1054644e898d02a226ec44b89c10966237c4b98387074e0f7c1f189470c0648641e9866912d6228442b88c70a7611ba44bc4ab130e225c39e8130912f16444da8575079626bc260888b1e9225cc344c89f251d15be1b9836b0d1105462b7858d09560f7c1f089bb138212cc90c8969128e25ac0a892388adf065425583df07ca0f8c46489bb132a15bc4b48fbd112e213c0de89a6919326ec0ca83df07ca0f8c2bb8995138215bc3e28547119211bc334867b0bc6258a0a8c49302a1270e34786a893270f1c344489d93260e2c1ef83e3131a473433b889c937f1004a7c49bd859a29124dcc2cd1f6526de2a595f49367108c20c411d855a04724d7c1950f8a16344d7893b12ea15bc4ce897f136a2654ad08a6112f2017c4b949af933a56d44da49ab8cee20624d3c94726d625ac37194e293471c74764499fa4de49ac44f894113f61ea4a50499b89f628ca050c0a10321265e211899c932715cc4c6498f837e25fa4c5c3c30d1126262cc946c930b0e4c883491f87361cfc48f411b8c42046a4c0c59b25b925f616690bd07da4fd24bdd22720c208748ec444f859a113a4bbc5732b1925d61f183e5112d25c63468126926f1bbc49b94c887ff0ffc6d88e430e46396a4b4c57712ba1e647d5840c8f3315dc4ae92c30fc60d941cd85f70f3250aa4aec47b0be5256e1d4838b0ada0f443d487af289a57724abc5850b0e31ca4a2c5a30b0a161c643852918e524962b5958c90570ef41cb857d105523d6825821d2375235627d84f722c9232e0278878918308ec154411182224e2a45dc8a7119a16142b685a291630f1c15692a0839319dc0e4465da2ca13dc8b342ed8cba0bb20f1c2e5294e078a009c01312b5178600985e08dfb004c37e411d80260472415c013105520fe009883e9053004c46047d18026232a3d8c01311611d9e00988d48e4f) (q (ReplayFast.packedGroup 6 0xa22e2c72708b5133e40c80bd072e17144bc8cfb0b8a16cc33a8629099e29fa33ac819017a0adc2ea44cf97e22ca45bb89dd099d18a640c85c50b0202f415b869b072e02ac1ee837119ed171640c8e7f13d602f42d985c5243216cc53f88191cfe27ac4ed45c58b42278433e45b3836e02f2068c6b3195d02f606884b101a2129405e43118412155a05ec0bd17d5037e1ce8a14817b2f441888a7f01a22ecc05e887b07522fb44cc87ed0f8a09d40dc8b29032a19d444f88a524de49a440e8a011e5a3cec31480df01ba05543ad89dd0eba1d8c9f485c5171a53243af86b50b6622645a2884b28de059433d88108ceb0f541a48b44862320640688bb3017a15dc255827d0b8a21ec1d483d3113e22940dc881d16520c44961836506d20e7433a4311978619a43788635168902f65f58bd114fe034418880bd0d7a2dda05ec8d117e22ecc4eb8a7f103203442bb8bed106a0e74194899916ee2ca49618ba101c219a419f80bc862320640688bb30aee09f42e28311075220d41e9839d16ee229496186b912210c464068bf117662064068827d14fe15dc3928997057e035c4848e9d16522ddc2e28b8d16be0c445d048d1903203442bb883511f22fc241ac2bf13d11af6acf81b9165102f668383d50a76227c452883524de20e440e80b7017a068c0ab86bc902320441648892901b06e4068c0d117d11e9648584da8bfb272c21b44c38bfa11c2068c0d1094e2ecc26187a513d6572c5af47a581a22ecc261881914fe248c4f587a5101a16143f685a32b9223842e292692bba1d6c2d789dc89872ecc06884c310f748645f844c394fe130c40647f5886e583a3d2c0ab0b8a5722261cec717e1121e166894f26ba05cc1e093b91dad03460688be887c3166c1e481970f8e26b410880cf019213142eb85ba81a32fac06888191766121c5af87a517e216141d495cb21f615a44f5889f114a2f74934881d2bba1fd43ad86b310f620643e3873d09862ca41f0895506ca0da433ac2c325290f8639e83e08987065c07d859d1e421b243de958b21ee2542243c4c31cfe121a2e2c3871719121e4f58bf10b0a0ea4ae495c70b460e1c35988e111d62e3493488212bba0f543ad85c5165203ec9ae86c9090e27722e2d26f034e34dc0aa93e91741130e73f89e6890f08ec1ce873f2a2a525c18082ff06de0b3c07c82a9054a491413095972c29077633a81dd04a103465f5881914fe2ecc06884c30c1221ea068c5c517d62ecc06882bf090e29fc261887b97da14b42518bc289872d7c1298bd0890f206430489e881a32ecc53f881910f6130c40686a516ee2ca4068858701c215a46838bdd1c8e121a406c9eb01a32ddc0688b288987130c5f64007800e2032261c52d0a52130c5ee467381b64d72261c57b073a2f0c261848707aa2294451881d103619cc5a2863328de43543d9487b9032166c4d783c90381130e2bd814f2a56391c3a586a10d1e13bc2768401098614dc3578127195e18849b9477793961a2ca8f85c90eee583a3d2c38917e21e945bb44738ee21722129c3890ad602fc33d89ed1e86150423988d1104221ec12949ed8712238c47588751042094e129835f21f5094e05f867b04a527ae2b58bd093cf2f442b5867c92ef1a8434781268f4b16144d246738eb61e9499893728c5318a433986f09247482c0e04819879e2fba3cbc67b0dd91af608386f128de001c318880c8827209493788e10b0e3d0a1e7c413037e0f3a024c7bb026201243e044cb880e13ba1e7c41309960f3c5d984a504ea06e44cc8b2917e219b45e843cf83722ecc1e784a517d62ca45e886bb874e0722265c4cb0962104a265c41317662fac25281b913ae07245e8441388260f2c40c441397d207042098bb312fe2fc2243cb8d068a2fb2209cbb3082629fc24391591245121e70b8412862308cc07083a5066e0c44760441397d2206424381c1082615b45af8ec72b962fc2209c797048e0e2c1dd845d07a6229c466889f24d217743738b7713323b1c5f8858512ee1fcc3fa87090d7a1aec209933e890f206424384cb0f2f0e945bb44cb87160f4c450892b17d601745af448783822064243856d0cfa2ddc5f6859f1dce03641d284cb07761c743cb8bdc890f121c40c49d986b613ba243d5250ada19f45bb8beb0f920f242cf83a5077611740e487190cd22f4422f89d9171a1c8c5ee8579042213141ad848709de033c4f1435b8f92167c10884c512620f241ad49d992fa0a745d082c1168a2764a4a49e3831216ea3a7c6a30e9d206640c8bb313c6279c15884a713d329fc06b89092125279e4f189e5872a33ea4f1cbe9129206dc90c8c7913c5205640a85b293c72fac1a88b5e93c32ca47788bf093bf15b42d192bd11cd27765f68c7117e1276e594882316ed25f61cc8197059a05cc1e0935d27da18444be4229845250fa4eccb77174207e45a2467d97d619f45f847978c36065c2cf83c90f9224c49b7879693ab05cc224490997a202fc5af48238b0e208c412481994fe2ecc0db8be916ee04b4594467d97d200745bb466d8b1a0e9c0e485730716206476483d30cfa19b444f92692942532430387090d81240632c86070e1219f4360c6c112122262282c7cb0a09132e5e889d517d5104e480889882a3132c20940e382a2038a01fc151007d20360a8880c9133054444c45b382a2) (ReplayFast.packedGroup 6 0x504247cc9bd14491b3e2118599032e436c475882111c249a42d0857f143e571caee86b30eb623e436781ad11ed25d62d08975038128965d58a239e1a2d3a510cb2d104a2dea4bac5ad11d620840188975135a177c0558a212416287c8568b7e944302ac75b85271795287e5c08eb718092866602802316fd25d6475882112ea2f84055920b17ca3adc5ba497591c249a451085851f8250045ba45ad943216b425190da920b15f431e45ad8b5a128c50c45ad8b5a24142d185872c0124162d68a190b4616144ba8031079255942d0817513720c122d6c0310b5a45e44f390da8b5b16840e08031143216b42518a1e8b5b56344828a1d180a108c0ba84192a5e16b2510c5df17cd24164de8905095a2882482c38b039224141d183a50d662eac9c38b6c944328745ff4a1f8b4616145ed8a1d8ef205d43674a19806228648bc90db13ce280a50cca191407280c5e085291791286e600852d179528662d081c12b1a177c509cbcd0a4e2f9a508c5c90ecd27fe2b58b9c92eb300c2948be692232c9c2938b22917f15b45dd47559afe1df44884735871e2e12351d40f04d9102e1ce854b098e1f9c3aa92c282ff08ec20540318b4207040bf89750b42070450886a302fe00e40cb8c450062482c26088bf0e6a394c8c789ff0a5a2ee248dc19702ea246a508c197007205fc2ca8a110af605d47c84a118d4605fc01c8197188a00c490584c1117e463c91b875b141a27fc2968a0f8436300a39ac69b0af60e743f587470e6a0054214817513111a8e4e6817f09261a8a506cb930a5a2e1a0bfc031094e05fa505cf77179505fe2d081c1006212b445f8db300623b1c45f90db02fe2f3410d8b8694131a6c50b48bf917e231401884c1041a48dc503c7730c02005245fc5a1117e0702502c5950a6a272c2c0854b0e5e04dc00a48bf8062129c01888bf1762230e2568527175922fe01888bf02ea54bc2c290db0b46238493495dd0eb648dc3df84c70c8e005245fd4eb17ce12b42938bcc8b8b29ac29892f089db165401c81ab1359080e2bd846508ce080c1f484ec806300c42d085c512ea07022e2c5a1038200e42d08197188a12fa2d6c54b0d1511fe57f8af9003a2b0a034cabf15da007457340318b420704502859500d21444263855f0aba152c28a85c5006216b424d84a308fd16b62ca89cd2b163c3c94f447fa80228142ca80690a22131c28a875b0b8a00c473f917908121e242d6817f9b6614b42938da704363942034c5a10382108c21585c5006239fca0080690ba605fc3ad847f0f06280c2d6447f806210ac03485d302fe10a42e28493139a3c3c3c94069832e108c01c8429140a00c422f80690a06124c23f45ad979a230c6af89431b66208494583d288ff033c23f85ac8837033c214841a8b8b281401885a10b8a07042ca85110992157c2ae854b0a2a1de4aa4952f1cfe45e4a008409093616ec251958b07421acc8ce88170eae04c45e644098d22033c2d69543092e10222e2c5a1038216840188a050b8a108c01c842b08be16542e980b9090222fa461cbcd0b0a357c3f948bfaa5e10ac2e9817f0ee6106e34894010926106a407c0370f81174e29b890a8b8b54bc06780690ee61a4424981c10b5b500420dc41b216110264968409024d106e1b28371058209ba034c0cf0b2a144c03484c70812058e0938491125902e60cc910080d327b428994f1098e1a42018c5a1135a02e40e0842302f614543c7881309924d4c183843109ea0674a0083c11e1e16ec078809f101e0b0480d803123fa193c2f785e90ba609b4999816300d2458a0b1d14b22da4d1c91c406982c601a486f40b9935a168405c8a0503820c1640984c70abe15742a584230a2a10c40ce8161201e4a7c3c98caf0c2a126c078809f0061058606c83c9262502e62d081c1280228144d685a12a5e204c2a5868b01721b3c3bc84c908461654aa48a0681730674409855f0aba152c3678423086213d46578e83093603c4015809f006216b405c84530322013c0ef8a0902c24c448ee917d286647220b0d24f234250cc91c4031a03600ac2ca84f50b8a504c0288c5d141200c420d88bf11860c144168161012604ac80c4031a2964684018905c941345b48ad90ed2041281e8ce86e5005e1d5c11f82c10f824c4c22c836503224d141374a058b4252ca1f2c39d0e760f92501c52d0a4e2f8a4ffcbcd0b0a357c774490b9216032401449fd870e267218bc7c904760c5a4fdc3a7233d27e62568ae293eb161c73a49f3993a304c0968cec8b8b144425f84c90b8927c64f88d8f1c0a1c8c6fb49f1a39e364438e8d8a93df18a4afa48a98752238445488ea93db152c9f346a3835a2622348c6a30d22049a485c90b005127a643c853908b508a6114897a93cf1cfc94949e1898e4a7a4edc0032b21275e1d483b31aa5126e29b84c9093657d24d6c5a1097d26663228649024d1a5e34b85d10a26131c21087570c861eda4bcc4c70a2510d63b9897683ff07fc21a494f988a128c01c4923a9fa24b2488c4c1087a1a6420291da92170b8479b48f98aba143a468c4c70e2d226665795f490f705ec9f4483588561452408c8130c5305e431447558d421d52284c69b0a11203621196088ebf0b4c195475d8b2a57d4926850e8d7b15a42b58c62856b51f4a6d82b48cfb13042bc8eda8ceb1b4c9c3462982de))) (q (ReplayFast.packedGroup 6 0x1c5440b8ca4834324bc137416f80120e5403a83dd06ea0dc41b781b70b2a0954211816f098223140d58f01248e18042fa81a1090e0bb45728a9682df165412a84232a9200241ca807507ba0dc40db8201093252fc251816f08a611644cc84352b8609a448c80ef146910d6232839507ba0e8487886b3086903beafe84d509ae1464a0b80ef209208748db4519a02a44cc10e9128886b45e451c88170b46238493788f882df09542518009072a01d421183dd06e206dc24c816f01b6570c07e832f0d86116c0418a3a82df09542518009072a01d410094bf036e126448c816f044109562ca8009072a01d41ee83a106ea0dcc2d081b7097e311412a81c308321eec2a585eb0a321944a9788f701b645e44fa891084ab0e541ee83a1036e12643df93350efa1a4454b8255125a1acc8bc89570fe10686ae180fd28e106163f284350f7501d603a8e7f00120adc1ca85a10b2a12fc2119549147a002403a85a1056e39fc25f8595072a22343df81a10aa20f640c245f58d3210f43dd42558f7e17d43e0407580ea130400482b712f6288420c81c3274a54f401b8699047e1e04a5f8499072a246422c845303be13a4277855107b2276c46541c38efa00dc328407580ea128c0048a2112f601d432281c30c9216542119549024e189c15b8499123227bc12a41c3a97e532c3c083b7004e070a4f7c97b08b201d212aca39047e45e40ef82612642168c35988e111ca49bc40e825480eb45e4510897b00120adc24c85a1009217ac3da8a2f0ca2106421486130c32152c657807513ee12fc0ef82612afd25ee00487bf0f0252fc24c82b7144225ec4f781cb04c2095c3be93350f8217e409393210442125c0b749ef894624624bdc0090f7e1df43e08595056e16844bd843d0f9a06ac25f497b80121efc3c094bf0efa4cd451082b7093245e451f869112f627dc14b81cb145d0a5e12b825f2236503c02295431e6e27ba0e5c1cb052e087c112917c92f745e415b8229945e08864bd822920a608848e04a2f945e57e423f4a3f80120adc4d64185884655240c28a3d8c8a1a2c4bb854b0fca1ed420c418593961efc3e087810efa1a6439f93ed030a030c4094297852e4692446c9cb0f7e4cd43be869912ee1a2c11f888c9477463c51c8860944306dc00442558dde28820b7c09f0136020c21184a3231e28e40b795f509920954393416f82de18a412ac2e1298602cc12a8108947316142c38b32946b463c0b18b749463157c1824a2fa4f6286623f88232b5627d24ded3f70a29255e8bc88231221248e61981591aa924668c788ff88fe208c59b47f1902e2e02398d17925760074596471590463074353c3b311fe205a14ad335052917d62fc8698890f0cbc13782ed0d4d10663dd87bf0bd6106223fcc1d1812007460b4075a29201d441a441b8d321efa20cc5950f7e143c92384290ca110266508823182d070e3c081c2865f09bc2fa826883871eec3df85eb0eae17040e194cb065d0dee85f8c74860b157438a8382830b131c38a93ed024d06060c082e10649058e4ab85a311c249bc4128c73003a31ba09bc38f1775046e95187dc805f0a9c1b781210ef200ba018c6dd0fe100be4e58731132d002601780310b4200242d081c1006200bc09b8ec7030a00c408d802e826f00bc49189bd005f04dc017837b095a36ca09bc137005e0dec2518db2826f16840e0802f00620c144d6402f945e00bc5138030805f168424381c1005e39fc8bc80312b620dec901817502c6106ca978a192bea102449685bb0d660e8451a402f806256c40179411143a152c2a48136805f16840e080311462480c86d89ad0846106448c802f08fe32ba51bc72721fd2466211837b0062480c0ba8419058224642dd8537074232bc3598a35902e2ef2518c5a1090d28be2d0954c911715ec4454a2d8b2e5392515c9ed12ee5852514c14f2bbd289ea9a95b1144e1df400a4a278f761efc3a186430029287e1d183a5157528764bb8ed294331a64407c743101d174e2518ae2883710ac20d85d282c748dc26381750a2a1eec3df87430c2e058a4dec5a1137a0702302c40d0bee181223fc0f10e4e2872034c0690a4e11fa243c5df03810dee01885a1090e0dec004c579098200240e0437b8b420704018848714320dec7638185830a13041cc84ad029e05d491b89890c421e4c86082d12aad28662438a19124716840e080310af21304004c1970b32248c260814f02ea48dc96c93650012262250cc5a10382121c4dec5a1098205d44bac813097d0dee2d081c1090e00c408dc19709820e640a785a902ea3c0491b9523131206441bd811a8e9f0ea41d18c508c23149c62d41859e1e18441cc82cd0782061409c96030b750a0eaac82828d9f30042948be48b5b300419f8ba8890f16840e08487094e121c36785ad11d620844709269006250044ba89cd01e203dc1cc92030c2200a40f380cf2a2a0bec86182d10d4a1d3a4bace7f137a25d2243c5a1038228642568a190b421b3c0188305884605d420c83050aba121a50ec1ad0c22064250cca030d9f16b42d086cf143207024dec9bd143d286601889e711d6208447092692802177c50f89bd094e25d24dec97f143125d65fe8eb716f51b3e2d086cf038123e6599882517011b3e2d6897500622874a0088eb1042238493486cf11f257743ad92470a96) (q (ReplayFast.packedGroup 6 0x58c0e58261052d058e8bc88fe80ef007c0048e7f0b2a00e40d58139036e0adc03a8395030603f40b194cf00ee064ca9391df0301060e73f8595007206ac0db82b702c652fc0bd9527056e0e541ec841482c745e432a8228827300242ca83bd25d2125c03a801f1cfe002415b81b70b2a1f240d583bd25d245e409c88010f061b7434890af056a19541108297039504e6361852713e5034e8bc89f50e62034a077c179139d034e4a289f511c230ec61e95ff185d007e00481b701a6058c07795c3003e0e5434d822e803f03bc00481b7003e034c25687152b86058c06d8395040252fca628075231e04e40c183dd04420dc437f826e830714b459f413989d6209c41783af13ea30ea077c01f0b2a00240db80d3095a0e540b18201297e531403a813901de063444c83dd2236355c1b8841e827313fc2c0955d2b2e17ac0c140ef84560e54077813903ea08841ee890706de194c8d98617206907d68c7852d05da238c2d185850b0e318209cd18f09d61a9c5be40ef967e14b432440d3935a034c06d8009072a058c10081b7003e531410a8139031a1f8407741398272007c00494c502c606dc06989ad01b608541ca8201297e088407784530982053c27793a5248d04e600f8009298a058c0db80d3135a036c10a842301fa0e5410094bf13d25712069c009072a058c10081b7003e531403a85a11cb2156c2a684670b4207d40699333009a12fc40994f9027107d60fa822a830710a4329416382c6036c0c18083003e002438a81b7020e20e447294bd00ea06343f090db1289060e00482b700ea095c32a842302c64cec0db80fd01b6007ca5e8595042a0f640ef85ef10f2193ca588615084e060c2874257801206dc0b180db003e52f415b8395042a03f4110894b299e01dc0c99527053206060c0851484ab109c327421589ca28620b1c009003e52f42ca82b700ea0e542d08e590ab615340b186550846116422995f50a1e08549d2861509d21f9c32785b90bde1e4c78781df0ba1058e00482b7003e168472c855b02c6002415b85a103eb06344ba4163801206dc15b801f0b423964233855b297a01d425f84891026116c0aa817b0c5210040b140c38c76418200fc49701861be40048395003e0f741de80c30c2608040db8075233a4c3c326929f0846491c28a8183898204e60aa8162818700241ca801f0402165403a80c3027212440c6851513c2144209cd4bf018600240db801f072a0f7481783a109ca52fc35982548187002400f901080ab550428a4045877a1dba00fc009036e0adc3598075003e46749d4804504be217c9548009056e072c061404580aa01d400482b7003e06dc09c86b3072a030c00194c3233a4ea498783d9008a190412b8f38808b08840c6804503ea480ca588029253e20d2061c0cf2c0e11fc2d1882311c2060c652405580ea002415b801f233a4ea498781b702721acc1ca82710cd2112c00482b70396033cb0384092b5a168a00fc595001204e403a8395077a42bc40082b50dae1aa402a825f10be007c12c825b0186254c0ef425ba15e0ad40e580c284b342bc1de87c9072a20a4adb8551228d030e0db80cf0b2a0ef440087c9063617440c480c30e9a0c02061c0c30eba23a41c1405580120ef415b8075072a015412e85e904e10156a618009072a01540f581e90bf217ec314826500ea00240db90af056a0c6c110818f09de463c4468ad7187e161c41185a311c624ac1824055a98600241ca82710d4201d400482b7215e0ad402a840284af52fca938321063e1e3209cc009056e01d41ca823f04b6095c2ca87f1036e04e48ce86e5275210a430d825927124b0a12cc1cb123104e600482b706e208fc3f8825704b208f41bb8075072a1f4409c95b705f6512c0c4840383960c6a09cc7d10012165415b80750b42015409c831b107e102c4ba413983be072c0c7865502721c9a18dc1b70b2a174418d946c80ab06240c6862900aa100c4d647f1a97e42bcade44d5841213520b1d0db128a058c470852924de232a2e8caa10fe21742134c7c704d11e36a5f937f27ea4aa48ce941c882b165428a851111320c84311855f2aa509a62bd931883e71f240f940ef801206dc03a90db128a239441c80db020e020cae194bf01de1e3481740ef801206dcae190db072a05540c690b502c60cbc134841501dd058e0b18922919713ac4138f2d0d0a320c35c8c3a8d2b145444c875b0d661a52446d18f16ea208c593482f90462cba413cd5b104631323f8c52913e51e36213864f0bd220ba213c4270c2a1452272c56b09ca304232bc5b90cad1d7664b88231815033e2728b168193033c064890b0c5255b238ac1b713ed1b0e64d8823181d192693d85d19946208c60c45198ada2dfa275cc871046360a26ac78f066113262ca8fa30f1a56a2182c30516f9010e023804309d501be037807328d9121e2ca81aa886b16547d1878d104d0c165bf88cf16d503463ae80d12a8d0bb65e5892b28d62f220b7c4c905c20c1203ac009072a05040b78a0500120e5403a83dd06e205bc73f85a10b2a0bb425f84230c8a552450e897727fd0bb6004816f00ea0e541ee83710f7e1f0499a877d0e7e25dc67b416f80120e5403a816f05da190c32383dd06e20dbc51380150ee6234437f8cf685db002403a816f0f7e1f0499a85d10efa2a5c2fc801484ab) (ReplayFast.packedGroup 6 0x28547af836526b254ca170c145029600a2147ced30e7e1a3c2fe87ba82270f1c3bb854929c2200436c85fc82170ab411d83c7073a0474085811325320cbc28289770b920824458427b8982156a0c0d0cb0ef60a3c2a985490dbe1b6412e81270e76158c3f1402f976a06d40178b2b17e62fdc1d393bf135500be0178bb481d308f4074402f85c20c7c5fc8ba304f6527c0178b7917ea0cfc0c08d59168d09ee5f981b316c20e2413d8bf5054e1de409081d506ca1edc9ac87e484f71a5c13d431fa15e2fe2170c6a7176a06d418f42b593960e7475282b5132e0dbc36188d705c21f92361c54b0d1e25dc3ef85fd0e2d0c7e5958bf917d22e8c90c8b790c5e2e3c46f8bdf0a3e2fd475294111da6152c3618b61143a1a3c3b8831e8d870924937889f0712164c5a346a78d4e3afc5fc46a797f22fa45fa85610b7216d42db86a712ee1d64a4246a7836a2ed459581b317e62fd45b08dc90d2f229440e9031095e2f120f3c1e7005110861f8909c8343190c21081a08c93190c38345f98bf209222aac555113e164e1d285928c0f074c83f42358eda22b2068c3892c0901b61d28337058e01b406841c78ae61922060c729251d0186a37891503c100fe9348f3b2992181c9378f2d140201843b48157062a071c11a803f017e030234ac4890a051a46370862509260a8a329c23b077e1d7a324c3a5106517963bc811483c717940f143358786141c87083348c83159c4e24629a53a017230dc24100510c4e1478313080611222fdc39b0e7e3b4c166890e89cf139c50b45f9a4d625043fb44ed87120fea143c26b050e1faa1e0c3990f921cfc76989cb0d1e1caa195c24109d905f616683c1032e0cac11e839927da05f22fac37706d20bfa2e8c38703a641c41b082e685b70b6ca9845c591ce2a1a0bec73f27960a341f6817d27e9139e2f086930d0e0fb21acc4e707024a32117c38b0752256c1e888a124d224ac1ac95dc835708bc13d4035806a06aa2adc57b2a0225aa2a0c3a31d89143e1c48387154910f6462843c8a13131ca8944ff98521a046424143a4d249bc796891d02aa050a276c3bf220d13ae53a80bf16a9038e07380eb0051030606080e289cb161459944cf87162cc2265c8f1163d1206922832088ff03b408e44778cf6513a213c6811cc1107e5b488dd151110668c7957121b510568058c02828315ac0a0440b817e2c62204c4230641100e30f94ca880319dc33d8c2c87570e5c39f8ed3015654b41b7890e87071cfc3dd42e18e5e049a0f5c32d12ee09bc136823f05c207ac093435b8a965342190d26924de1654a7a8f2d1e76156c4b2431f869e516218dca71017e2d42182c86d151100fe128803f08e10bee2bd89be85e7130420541c383861952176c2f313b50b5e0cb835a85ab053426542b58b3626ba14cc3b713090a5e3e5893084e30e9c3a74261873a142212fc009099d09763ba82d480ff3d6403f425b871239c2116c3ab045909662ca8f9084af0e9ca94422fa4ca20f2114c38b17b108561a787e683ab1cec0ea41f58ad62dca0d5c12b01c504e61d28138830719dc22e416f82aa11220a0c9df11ce1a042a0944082731a0422e41378f3e285a069c34f0fc903461c489208173353433b8d4e813715ac9c84069ab621d0c093401fa24204dc684400980120e540a0801e808b1d8c53a401f803e00240db8045201657ec03495a50b8a2a2203bd2d100ee57d2034c045003e27e40348a27008902163ad939080d300241ca8045056e01a41ee8371280d01a600f804513f2002402282b7072a0804a5f8009056e0e541ee8371003e16542568a790262149c67b8a990d2e063402a4045808a16540349527297e05eca36406980d2011400f95a5010a026c27687e10306063411040858b2a007c00481b700d2011426095a5118a1064300809b0bea1f3411f8465035626b421187e1031a077c02a822104c2189c042409b80d2007cad280d280d3002424c801f008a165c1de87c9035629b44d687e1031a04e2022c045030200241ca94bf076e05eca5f9527082a477c28a405591ea47ba022c04500d2108c00f8009036e57ecad280550172168c06d88e124d2034454440858cce1accafd80550b46238447294f5103a1bbc5874069803e01a4022c009077a165c9748045215e126400f839515c629b409c809b031a063c04f8085102605bc0f48cf90395064e63f94be8307108c2ca87f90306204c287817b2b29060e2118009036e007c65780db0173015405c83b507622b1a034d5a500d106062cb90af0e25058e2b5801c81a72a7c549801d1545034606881550d2902e64fa805480ef4b4497f40758f9a575202aca8f15160074548401f803e2524004401f803e002405c805509461c5202ac01f0946007c2538009003e01dc05c80390b2a06ac03a8655072a08049bd81b71cfe06341ee83bd02c60b5c88d80552b1502e600f84a701710326107947d0c321c1a05cc01f0946288405c8595003e00e40d5807500120e5403b82011cfe165406d83cb0192412c24b808b298a034c6188bcc8193058c1de870e817301dc00f8009072a08ac7c38477090208042ca94bf0172032209cd0af056a088412e81de80ef01dc251801e80ef007c22f8595001201dc38a81390c82549c2504139801201dc38a8595003e00e40d58139036e0adc03a86551cfe)))) (q (q (ReplayFast.packedGroup 6 0x1c4e2b68b94815f0b5c0be80af04be1c3e2918b92815f0b5c1e5817d17261c3c06c83c9073e148c05e8175215e2734057849f146257d2387cb95172e1b7e2b6822e85af1b7c16b817d07962a142918529017a222c53e46df8dbe0b5c0be8e7f0e1e097c29187128e2b146c5f3471384be146c5f1470f84be017c291825f0b061bbc2d188eb174e208437ccf0d16951b7e16b817d0dbe1be438787131d8e14a45e78b5d04a62f82389c5290e23436c5f395cb16b91c3e37c83cb11161bf629180bc8df350d40c588a7119a2f5c4928b651806094c7638bfa8ddf15ac5eb46df82fa1b7c16b46e58a522f8236fc8df0d83128c50145fd9a76149c69543c18ad22f8a16bc17d05ae097c89e83bb874a3bda16bc3a502fa0b5c1dd8ef710310eee1d282d707761c642b6817512fe0f042fe89a302c22f9a2fec16118050f060ba814f09821f842779365256a560216bc2d7227a206216bc59d02ea0b5c0b08c0485af0e9489083d3114e233444f92690b0a57743ad92fd22f2168a133c01d151105f6133825f05ae17f45b589e702fa0f040fa8d5d16da1a5c5c045fd84be160c2fe86c10dbe0ad45cb46df873a00743d685690cd23ae45c546c193ce05f41e08603175619665ed8f4311d6208451145fd84be17f45c88a090db117f61d2825f0156279c0be83c117fe2f545d2856b0d2d099e16b865904ce29c45398a6f2b0a227c93480230d822a22133c65905ae17f45b5839b0e7e1b045a88b8104a6572c5b9856912aa099c5ba46c18e7e0e6c36f45fd8d8217f45cb8b5304a618245c446c187361cfc36086df81b2295c9fe8ed28d83180c5b482530bba2f6a34bc76d2721196616b865916d62dec5a887fd0bba2e040fa95ca8cb30b5c34b83cb0cb202f45c886c10dfa1b6628d8b8a8d832d4c5cb9585113e49a479a851b1706139c5c546599722177c09b83a516a62e5c32c8b8a8d2f0e941e586970ffa177ca088b63017a159c1c48ece8d2f0f2c34b80bd0d821b0e2b3941084cf16a4ac18e0d04cd1b062c183a50bf6168c76288e1071249a4353cb691e6a2d5234bc3a51276222c5b18bff17c219661c4858508bb15a476242d785ae117434b825f0cb22daa34bc2d708ba2dac1e58d09074a062c44f926900462e542b68ef7291602f42ef8d1488bb117412f8009073225f428b85831aba0b448bc86970d3f0e2c76246978b4623846028f4716fd117622e89d50dce0f2c15f869716fe1a7c40c85831dee0d441d18d048d3f26e40ba877912e62db234bc45d0d2e177c2c188188d2f065c890899d231e45e40a7874513b1117622e9121074a0f4c44f9269004630142b6948b16d10b5e16b8b7b1d8e11765bf897f17010b5e16b825f08ba1962344c77510e519661d28ef717290b463a28f012c361f043dd82d110e1145e77383c9101e16f222ec2d704be0e9422e85170cb111761d2845d0cb33bdc5fe445d874a3bdc2538c05231e0c243a2885b1c421d6c1a543098a362f9216bc30914e60c2463683a50cb22c341e9856d1d92117444f87190c1a49a434485df1032146c16b8af88d132c3c3fd95dc8a2f54d428b465994de2a1c09c863d894e29ea184c30917223b1c5ca897f172d0c261848ec72242062c450887516c62ff44898bd50bbe206428d8be105af0b5c2d44309879618f415f8f851f0247bc8908bff0316227c93483a52bba1d6c2d783091a9615b41e68ec8861308cc4498309174918f631e84a72242062c4508875180a2da44898bda8c7b18f440c85852242062c44f92691e6a57743ad85af133a15b45d4463d8b0a0e942cc81752242062c44f92692bba1d6c97e91791d890f061e483c08c0700743d685670cd210da2fec585003a3f5c4d285690cd20e141c48eb91a1d17762be94108ba316141d1838b0ada3cbc279849d277a177444f865924d25774384876b0d811736a8d90cc8ac715e44d34561a87240ba008c011001a061a23ccc2708f2310a1ffc3ff24610b4e3e382ad2519051e169814728ed00be25a802e8ab70b34a34864f23d2185449c431d82be0c74124402f837600ba23cc1d3182910de1cd92c287fb1d6c43d4367a08e285439e8a1706ce0d9440f868d086e049c3ff86130f6d0c5618a868d0d3e2844354873707f90c562be95e3260e24143a486df0ecd0b761e3904705ba17341b383150b92213409343158e5e207a16ec5bf0dbe1fd2017c4a9005d0a1e3f392c30be2158211bc69f120908c6441886f04620a1a0b3c16726c508b61b781fd86ee0b4443141cd866e0b1c1c3822d0d1100d60e98cba805f2f4c5da802f006a2fcc1d481c917ed06ce9228caf0b2a257c44c4035976a00bc0e681b516562d1c01a82ad08fe2e8cad08f0d17d2050e44f803f936a050a01acb47036a2cac2c689a104ea0ea407f886b03662d841e9889f114249bc934887511063cb40d48f3b02aa1d6c01f93e9171e0d0c2e8803503c107365f981b5165616341d48b4716f21ae44d294cd039a0d5c49f88810502087c49b403f87522cac43581b316c22e8c87d889f11420c5443a88c7046e00fa0fdc1fb03fa20520f4c39d047609ac94c83c70f92545c0f484790dbe1b6416e85510c7911d6166839d0f1611d41a78994847f08fcaba4553866e4f520c2c8d303090a1e1ce82868a0b14544f687112585100e1e18ecb27ea100c283431f8c06) (q (ReplayFast.packedGroup 6 0x174a3c8cbd70a522f3a3c7c52d1a4d174e30880690626174c3c78791231e222c86d479190462bc400e8af68f1f0c4c2ea8717a31e208c53d45d580120af42ea45d3862601a430887910ba61e3c8bc800910461c5c54445d380d2184418987910bba222c2e985692b4a2f9cacf8be08ba7208c2e9479186261f2424c85971056121c8bc877b8ef61e2e4118a7c8ef7208c3b4c52915091cae4118a868c2301a418980af0c2119f69fc81268c231cac59284a70cfa060c24c8b33094600743088c6e8e572c94253872b164a1e3c0c1801d190614a4637472b964a2ccc3e484a3090e280a191c32316591af602e8c1a80d301a405786bc8daf12bc50d46bd896a08322e7c4af2a05141e5dc852d17590d562b68b30830715a4593406980d22fac0348355062602bc2838b290762173c5d98bef03062f422e7c9eb1766173c147801d17e1173e4f584ed16bd141e03484a901790cb62b68bee80d302bc1aa80690e560834257885b04cf2f842938bc680d30d5418980af00d20cb4283820d04ce12bc42d85cf07164a2c2938be48b9f463c1fd42678e7e222c74f90db1046099c25790db003a284a283c507074a173a283c73f1d3e222c35e801d16650cb62d084a903810c8e58c805d166101a61aa8313015e2c84395877b1e9a1da47a6832324060ec42c387790b462384472926f103a069c0aa952f0a2a10ac034832d01d20b84014809d032101a63bc86ad0a0e1acc36b80692901141e3bc85952b62141c1b7836506e24c84034812728d21ef23bdc73f11163a7c6f48769803a2ef2191c58700121da47a68823154e2b641918ade8ed300241d8873f11163a7c6f48823154e2b6416b8ae08e5712a439540d38736235c069435586261cac1aa876917660ec42c3877b22ee0f4c45388cd1e8612a45e8477b86aa1da45d9858717da44c40be805f17a21e445d0476986260d5439587690eee1dec3c5478f94521e3601c84868f172fec29684af178d1dee1d884a90ef614b42578a1b03062efa3bdcbd7030630023bbcbb90a5a1dd62578bac8ed31da4395476f8ad22f823b4c88b095e280a1aac0af165202bc189872b06aa2c843948b2c8703253c1c084868e530e9425485cf964a060c5984355815e222cb00431396d601fe1aa80af00fe0c4c0dd8b1b0ed2097c1c9851b0b9e1ca23b5c2cd1e011da63b4876b1636161c3738b511702259c3ed476b8ed21dac3b48c1f187a22e461c476996362dfc5c087710ad21e8c3ad8382862701fc1aa80af03761da412f83130ede15b458d89d116d91dbe1aa8769051e2dfa3b4c07f06aa02bc1de81bb09321dbc1e795650b061da23b7c76f0ee32dfcab88b748edf2c6c24c876f16fe247c5b6476f8ad227445bb45cf859a3c045ba407f80fe02bc58d862d16dd01fe1aa80af0b9e01fc5bf4767874e3aea03fc8df13ce07d458d876700fe2dd428d8b7680ff01fc1d38587051e279c0fa8b8116e62db47a181590d0a1e8c47081550d661d6c937876e8ecf161c4f38d631ac23d0c470926f0ece35ac1da8f2d0f46205c0aa875b0d661dbc28d8d648edf56c40358a2a8ecf1cfc48f8e9f210d173e1aa85cf16fe1d661cd8a148b9f02bc2e78b1a8e532e04ad08b6c8b9f173c5b7407f8e7e0e6c16696090f02215414682fd00fe1ef22e7c75909da2d421aacb7d0ece06ec39480af0b9e2d441aa8b1b0b0e1f3c4ef8b730a46206451494c08ed7161c3b4cb5106a22dea3b3cb7d015e173c58d8b6f074e0e2c1e8852924de498c0aa8b750e5653040a780a08b9f2dfc2e787691af2146c3b347698a462dda2e7c5cf16f91d9e46f8d748eb315a45ba472b815e083229ec53d1b9118963c783310c4a1452332c56909d9108605585fa815f108405781b716dd187e5c08b7b16a222e45bf4421836e10840578b848a2f2e545a9835117210c960cb807b0e56187cade92e10cca0c92210c1b5036e02bc2108759017a148c28b8bb88ebf148c5dc4759939a05d43ac8989093e03623acc1b70e63177c270cbb90a522ec2242c4e10421100e3bd8402884306d405781b7084110de28d852317c510862108a77177210dc5d7873100121212398cb5729ae2eec29185291766222c5d84437884210dc314c0090c072ee4242c523176510de5de8b57090a2eec2be84a70e6210da242c629094e2eda210cbbd0eb217742108603176d10865d7873f073629dc055893b05a23b4ca08903716ae035c5d88485175a02fc21047318e622eda3accbbd14ee2eec3ac800907322ecc168875d8a362ec23accb570c52535c5db874f894e2eba3a4c761174d1cc633487ac8e571674ac584a32b991c5e5418a8714de18a631480228dbf2a0c543805d14dd1b661d9802328e62fea057c1b5015d1afe5c68521170d1ae636c8b8c85af161435c867b254905f6291852d226238345e140af815e2dac057817d0d7e0b5a352c57d0d4a10da35fcb7d07961bf42e7c88b06ab14a45ba42d7815e05f416b85cf0732065c36f83c91d8e036436e948d00121afc1bb825f0b061b5c2ce8b7f16f615b41c585290cb63b145ba8b7307460a5c0a78b6d217a0d522e7c6df1d8e0364359912116a22dfc2e78b7a8dbf2dfc36f8b8085af05f45be80af815e05f416b8b930e2e1ca6291825e8e2f0f2c5a99585114e23342948b8b0dfa1f1c0cb891b188a27345c48925172d) (ReplayFast.packedGroup 6 0x4c5400187c7011a01ec0a581c107720f7442885d305120bb404c80c311e61f9203dc1910656023400185a100ca4c540e083b9019e0f74428807b02f203ac2e981df044207b432a864f0c2a16fc251924701220d6a075c7c725d6186487980c305de1f9c3f2857d012d033e1dc87c7059a525c2ad90bd0e6e033c4288134819f40bc7c18310811b02340a78b4b0a522d0a046c00324320cac0c88065011a03ac445815501ea033c4a2815911c2330c9378f2c819f033cad240f5982614a460c40eb82aa168403293150516004416195cf0772237c16782f10d6603d2046c1910f8e168498a83bf059a525c9dd817b217a436439b8f550382156c18b808d0aae124c9428a9a811b082431089388007168403293152432000c04680eb029e052c0c485d305ea206407cce5518d6146c29195a11ba503ae04685a10656000c0329315032201ec07584c127e61d3407c81df04420be432793a50a92185c9c940f98982257c8f4854905f2030a075c0030b424864195808d0322019498a807b02aa0bfc1dc83dd22f2165407581df044217bc32a90d30c9e108c30a934d128a128447180db12560694191407b8022573c2e982cf00f6061a046c2ff07721684032931524320cac1ee800304e605140a7814b0312023407c82f52ada053c17080f30d82035a139d21900ca581c0c88155065e05249f9874d0e720d3c17880eb05260aa4139854f08520a32149c0db05250bc600881872b9e0ddc178432fac0e06440aa927b0b462384471926f12562d2c30d85291e5a33ba149d27b0b460694471892b0c3503ae14980ea811b206472a8c6b0a46023217ad2450a2a470c80785b927b90a4692285b725d50a2e00895cf06de0b3c17a40c38516030c829428b851615648ca428b844618ec8d240eb8b2a49141488caf12bd000e2d08065262a0b3417f800303120bdc9f491b10aba00e4409888e80070efc2d083dd059a525c9dd8191217a4364001817b01d631f463d8ecb24ea43cc7fc92851f4a1ea458040eb80060b341df8739069e0cbc14c85570ea60a2c075432f8abe154417c432b85fe1684032931519f50c5e0ff845b167d0bfe2d0806503810bde166817704de0b8217ac011030e573c722807b26950bc6722944884df066c1954065836a01920d7c2c3283d019690c806481d7188414640ad96760cfc59e4065a956019204cc2f705e101960db80651e421b240c680990f821eec2fa8c3705ea0b0a04cc1b704de3c840c686c92802168404c8065254e15fc8c787430e661b1c0d78465024e02b43228643097d02b605e85830f7e02b411080ea85eb0f1487f8191296e4b8c37d82a880cb09bc04c918f01ae06dc79094010d9203cc0c680bd0bae160c032830106fa0bfc19785a280cb06dca0080bd0b061e5479081710d9203ec13780d7078a09d418b834f05ea09cc154924525d6186417f852100c90bd60db9401062e0d3c39c874d017a160c790817101f609bc1e2819700060bd41778557051a1094922911304420bfa146ccaf2b2e0be2032c0650c76496427b9248826b43cc110409984de06dc04c8f2108be129c36494010b3a03ec1e28197254e0b0c61b837706d20dfc13985f5217a184409a86e10d22565a0b5c56d180102660db83c5013203ec79084a702d605c41618c3706d20a3204cc26f036e0f1407d8f2128021b24253816b02e20b0c04c85d5283e003c1bb836904e61cb47aa95430ac60c5a17fd27b01d703ac2d1409f813e0642137c7c7073609bc166817302ee408c8d8824104120b8417f426f88c61cfc1cd81b7078a03ec790816b02e20a3413782c288c706dca008317029e1d2c9f9432f91d62084470926921b60cbc79a8b9902d2572c68d432f980605a45de4317886e02f2137c7030fc903ae475882116762cf459a8b4f075e43ea066d16309f64842063c7c9078e545c1cc82ad018e3e0c18b40c7873208ec15680cd018e1714137832f01d600a2202d0ad0ba234dc44f43db8da615e42cb84d10f061e241ed93070d521d3420292ca83fb56845de40e797ce56845cf40c78482039c23180c725b503ae07581fc8c472fbc1248ba88b6f188c28a42378b6a16dc11b461b982e1af460346118e660bd43084065a0a64414911909b00ca48b2146d41f0baa0ddc1464611a5e6155a2eac61b283d174e11093df03bd0aae1559210869f1d3439c85ca835f065c0d742ff878a065c995834f05fd026604c95da8b8b0ab411d83992671107e2dc85b50f350fae3e4859b26c101a6057831300d2009c59483eb13d6107a1f5c3eb0376206220fc823037629fa1f5c5dd02fa2fb2013c0690ba617540dd80af0626184437680090ad6208c53780090ad61654411900b0762161c20f85c524de49a419081a9034e3cec48b80db02aa1d6c35992fd004e1e4c96883eb0e0a1efa2e2c9290b891bb630888df127615ac3bd461183761bb400486108ddb237c49d96008bab0c4c2ea80690ba61bb40dd856b10462a0c0b18a888ddb0c4c2e9856b0baa208c2c380690dda06ec004871711c63d0a38bc92b0dbd1bb62cb83bd11da06ec40086b30f122a0c7a188e5103a1bb433480d28bab01a42e98313015e06ec00482d70baa18465358b1929ae2cc216bcb1916662cb41d982d68ba701a40dd85d306261844253871711be24ec3c847938ed229f22e9c0690376))) (q (ReplayFast.packedGroup 6 0x2ef447383db175d028604280d1029e03e408783a70172017c09290fb113e49bc93181550142052c196816b0a4a4bb20a5c085017203440a7810f074e03e402f812521f6227c937926302aa0284450892b030e286a092cb650233148c5af40b9821e0e9c07c8123023243ec44f88a124de24ac31180b90ada522c1248bea8233043c07c81188247237c042411996ca2d545af833f0119043e07c80d10376180a07cc08501a2053c44580f9074e043c36b856d29162fec2968bc7108a577c5ea410f84e618ac5b3409da406053c16683bf02ee05ec43d84d527e606443c3874d02320274091810f0a9e049c01482a50cc64b6a07cc08501a206ec4458b5717760e445db81bb0b0e196c28384a3175d034604292a7000502e65d4805d1749027e05c8d32810b01940428b1901a2027c07c80d1013e0b3c39f8085024a24ec0a58131206e054c6944125813e02140688b5d0ad2146c0928b5e82a7146cad08d16829734fc28d8d42824b161c2d194110a92152c47088e51e92207416e8d4c813f0514042c09f00ca060c068960101f20b3c5998b1f07060ebc042409f81a20e6c092809f0e7e24ec2fd87fd03da1f9420f8687039d027e09281530712161c068839b0f8e0524516809f17c62f9c4cf81ab24c62e7c0aa82f70295027e0a48a0301a20e6c3e3852903fa2e9c16682f702f6027a0fec149145a14a4601856902a6161c17c415381a2054c11b893b0bf61ff45d981fd173108de0a984e0839f1f040e7890e8297052c0c841ed87361cfc3f3854b0fca1ee4a2c894682a70e6c67d41258b0e03441cd812503da0e241d381530e7e0b3c3328be7173e43ec45495a1113e3d0c5ee8321179e56c4214823712e225520a9c3a705ea2f9c5f190fb113e49a40a9883d1e762f741fe8b9e85eb0e242b485292b92300a167c39b0f8e0bdc227409f813e573a0f6c0d1059e2f845d881ed0d860bd2167c12501a20e6c2b482cf0e7e0c045db8bff1da650441dc83b50a921534487881713ea0ddc16686b3291d0c062b482f58b0e168c472881d05bb1cfc76986690de2189c3e042cf83da1382133c52917f505f64cc87bc824b161c06880f9024a0e9c3328be321f6229c4668f43179e0c540be412581a203e40f68125176107b60dd8002824b034407c812501fe07b2092c0d101f2138429481bb150903e61e3873f28220b74769854927fa4ba2068c06501a22c64133812501a203e45378b69037625fc5ab426781a2099c5ae852916ca19d4146c51b16bd099e092858701a203e45378b6303762d5c890865b044312a45ad412596ce034607c917900ca03445989601164e29ac28d852703762ca45918b21051a0884138948b09762cb2068c26701a22f9429384ad179503461678267024a48642c39179072203445f38bb105ea2f042908bdd051a0be45cf42f584ce03e406884bb14f903461c88267059e48642c380f922f2146c29382f501a212ec5e68bc3051a2e6c17cc8a90b45034628d852705ea2a2453f828d14ea034431e42f5824a12b45d6426781f2099c5438be50a4e12bc5e54267859e486407c917905ea06ec17c83a72916099c5ff8be10a362fac1468ba501a20bfe2518bd485f31e9c5db42f58b0e0d4454142cf8b0e03e4501879309761b3c1c88a03059e196c2518790859f1b945fd41a5849220620acc499038103e607f80f9034a161c8bc815916ba146c2938b5f16b208845b4842306424bc20acd219034a161c07f82cf024a056440c851b05df2f841a88be482b30694167812522f20a341778c0517ca2ea43d1852702b21d6c52e8bca85df161c13a835117fe26a43ed42cf8b0e03fc8bc8275059e0bb41a882ef17c20a34178c51b10310bbe2c38351176e2ffc4d4840517490b3e8bc82cf05db3014ae58bba859f161c4ef874f2b960a2e2538bda834b019458c80ff034a0194167812516620a2c59688b916650b3e07f82fe852709c41e9428d8f0221ea145cb270a36149c40c8b23044356c43bc938726461722037d2191665000e001806f03da053c723874b24260c020f6c00304420526898843717d905165ae852916c904d690c8b6880df01bc00181451032480c09a8b110a5a07b4575413581f2053c03793f30e32019409a8a6b0b0e56940ef414580de584209ac0f900de04d40018aa7156a0e4c296814903da2aa2037c0f9029e000c03781450b0e0bfc1c9814927e61c6414581ed14350a2e2b681dfa5ae582a0a2c0f900060194106839302922cbc29681ed164501be07c814f0006020c0ef82ff07260ee40a2814927e652941bb8379069e0a2440c84c1129e165406b806f01e600a4021854d0fae036c139858710c10a262918b6484e715b45b341df81f204d40018065184230ac1c9852d029207b461140f9800603e40ef8e4f0a36149c40c82731c45077e29185290a5a20641398e1281f3000c0d282ff028a077c2c3806506a203e4110d20303da280a07cc8190a36148c07c900b1c91077e0ef8819044209ce90181ec844317f4294878e83db1c9c07984a301ad077e28d85231a7505161c98145000506960329600830f030cb05414b859a0bdca524145859a320209ac3cb05fd03d63f08bbe81d714842918bc9019f128c5eb40c38e324fca04cc40b209a3092048d12104ad02362c1815f04ae148ca1a407b82be095a001c0650b42) (q (ReplayFast.packedGroup 6 0x2f4260859902ea144497e8621139e048ca008049180a2e04a6b8bda824713041018268823f00140da80cf032e253c2d940eb8af2065c2cc81750982144497e87550f9a1184281403d82e64d740a380f101ee0fa451b4005800a03ac5ad8b690ad606dc0018b5304362d5a002c1b7000a03ac001811f007a1d7c53086ef2b9500160db80eb000a160c0678003023e048c8c782ed13be2f6cae58bae82470e342c185e10eb6139c0918135175e2e642b59454826b02744ff95ca82472f6c5de8bab0ad6150208fcb89170a27045cb40eb894e001205cca61013a2e9a040c4b7179501260da8a88800b06dc0408005033a012405c8bd516c627045db40b9800a02040ce8049036e160c0da800301d63d0c0b188e111ca23ac9348839104202e49ae94ab01b60c6c08240eb96b62e245d7838d013a26945ce94ab16e502060da8003036e56945448a73043629da02aca89150629bc53d867114e1012695d8b6917fe094c5ed4005836e0014067800301d6020401e80550ebe000c02483a90b060e2487d89a5113e49a4a398b7d29562e9a087ca8914e629dc5308a8481d7160c0da8003003e03340758bb7174a2ff40b994ab13360afc8b140eb81d62d5c1a88bba81d703344d2897f0c3e039ea558ba8819b2da45ff8351180901565c88bfb14c22eda024cb5314c22d9201ec523180500160028003036e03ac2918c03013a2ee2002c30708d206d406784cd032e000c0db859d08be03ac02482bf01020e7c7c38521019a084c24291f7226e0fd401e88b3116e4b1c416813d000a056c8b181ad031a0c94825805526d903367c381970b3a0a5c27a82d5241e271c07380cd2ace1e6c310958a81cf06248f782e3226d02060cb859d052e1f1c39e821105aa271c08793b306ca0dc42f38eb901ce1a3424184ef024e3cdc0c783e9085a32bc2258080821f1f1c2ce81970e7a0b544e381890bae13bc073836908fa3cda073c47b1d7101260cb859d052e03ec79086c900921d0407385cb080e128cac58809115e25443df4049a1ee0122075c307172e2d4c0618b85075e43f2073c3c5036e06b40b885d7048206ba067c0cf0246043c06780eb01ce047c4e680db16ba02bc5f18b75068a1b3435980d8823f039c0da84370b65039e07585df021e033c07581b50b662d742c18a7d015e0e1c5ba83a51d8e2f841298ec5286218248bc40cf823e06dc0758731023e03ac2ef814501ce06d4075811f139a036c09a85df1d8e14a45fd8253019e280a09cc38711d620841ea818b068a2df209aca6f14e20e94ac2889f10fa472c35982190ed1047e0db81b50a3602f2087d21901d703ac0018b8b16ba2f9c1c68585023e06dc5d8871128022dd44d2810e823f03ac08f8123836e2ec208fc0eb17ba2f9c2c28b5d00062e2c38883a9013a43ec5cf889f24d252ac5ba8fc1021f129c5f040eb81d6039c2b481b716de2ef400e88c3176d03ae07380af070e03ac08f935d01b60f4c44f88a110fa043c2a185450b0a2da412d8b80823f039c057810f0a8615142c28b69175601b45c0410f81ce02bc075838708b903e61458bfe81d70e941d48b8081cf06d40db851b280202f205cc6a7018602e4068cbbd1e6a2e62061cb971e6a2e0a05cc8f12ac22eaa04ecf3524ca23c2046c337068a2e9a042c76d0e91019628d8b268007019495382d9000601a428d8085015e2c9a042c08500ca02348bc918f029e1d1487b813125d9023604282d9000601fc1d8806500d2023404e85210a364a9c5d88bc117ca522c7648be101431c6481b409d85b20194001806900fe06ec28d92a70f15023616c800300ca01a428d92a716b9021603286c300ca0b640018069010a237c3fe85fb0a36039a042c08d010a019416c800300d2160c03f851b013a017c48f8be717c214045d8409d85b2000c03480650a361d644e88b9e812f38a47e08e2c811b0b6400180690a3601943ac8b5c810b0b64032800300d213d4a0885510a921774769873f0f8e1eec3e0803726b223b404287010755021604b86ab0b8e198414c879a80cb019416c8003015e2cbc16c80030a4601a2032c2d9000601a4291808500ca01fc046913d177204e4075408d85b2000c1448068810b06ec03282d9000601a403f8523180204b4542406591be0b64001843700d1000e04292a7011a02140328003165e237c1aa8b31045e01ba001c08d00ca000c0dd8b2081332cc41a88b2c81232cc45358b2501320502046c085254e0214068814f01720e9c046809d012215b40618ec88123017c8b9408d817202440508bed174e2d2c19e808c81430344091809122e602e407c8389074e0284159858707a249bc296852303522e845e180db096e043a048c12301f202e4050808501a2053c26080910ada047c5d38b4b067a1274422871926ca2f5a08fc0d1010a028405c80f902461304048856d029e08bc296811f07b6577c5e6411f8b0e02e41d380f90712034404280a10246130404883d124de06a406d82b3021e21145ce410f8ada08bc042814f067e127479787190d0213bc5ed8f55060613c2048c3890b0e30045d485ad035602446028d0702aa1b4c2cb80db0a22491408f40f9810a02e45b288df04e62d9c11781348173021406881bb0172027430140b981a2028415980850376161c0a78b570c06222c45f8bbb0b462384471803f1256) (ReplayFast.packedGroup 6 0x140098b270b0e0bbc009802301f206040f68be30ace20a489841ed800a004c593805d104648645ba4181800a004c07c8b2703021b0486d418197ce25143d18be311c21d845ee8409140503e600981fd0046001407c8a7d164e06040e7d17917ca073c8058be6839f26440d541818b0e0bba07cc013004600143e7839700ba03e4b098cfb164e436c411877081f301740118013000a000c5938b8b01f212645f383970f9e2f84acf8771168652e44818b9f0f022154b04817b263a27b41048423053e194207cc0050046004c02e8b2701f2161c5ee818124de238432085a283031f3c41282490ee206045cf40f98046004c0028b2701f2161c5f38bdd027223842d184a3083103e65e0852117b9017600981fd14f9004e07c805d039e07b4011821900263ddc494822b0a52102420a422b800a5802009c01300ba14a460040f9802607f4178405d83da073c01190370026000c32582950be21c6438d875b0dce15a40fe800500ba0e443ec892924d2146c40c8499094e035c11582370b0e3cec4ef80f8846f4134a1e8b24845715a41c890370e321f6449492690e361d6c5358f3b151101760f681cf004640dc00980030c960a542f8871b0eb607f40028a870a362064598805d0daa216202ec023093215a402e42218cf602fc0f041cf802608842c381cf0d9e0d4413341cf802607f401181cf045615a411080130b0e03341da81fd03da094c00193910b461d6c47084090f76510c11b42538b0e000c28b422b802607f401181cf03fa07b4009822115121b7c494851b081229fa110c0052c02004c0fe8023000a05240e7c49905e1052651c809880bb208c02e401383da12b429481cf0442161c2b485a311c249bc41181ed00262df490c8c030f463cb47f48148844300140098866839f07f43b4801383da07f411081cf002608aa120c82316f5004e011839700260ef41ee9219057901763d18b808027161c2b485a311c20e5c00194b9046e017400980d720fe108c05f832117b5004e1cb8013208e1fa43468645083501762c385a311c2102402e42378a362d140e984a301ae242483f422b80062e440e781fd03da000c01182210ad2208c189822b09321ae2115c5870b46239440e8b970f461d6c3dd87bf0e5e189c4cc86f10cd21b6a0e7c003000a2c740f68023072e00140018b172972240c58f880d039d0886011800514d6146c53f84990b0e15a42d188e108122a220f6c1ed140508660018529172507b600285270a36008c0fe800303da086440c8499179a2c8c110822b24de49a47968f3b02aa1d6c3dd87bf0c8e1d5c386937c845724a4505422180062e1a10cc023000a07b42938569072e33ec10c8211164508660fe8a7883db149c10c8b2303da2f1a10cc5270a3615a45e1849916462f343d1875b0f761cec1da85870f46168c40b875b11c21acc3df926f00d61942108c82316e1081e5ca8a7312de2c740d58b96840713ac5ce41fd8376008a0f6c58706a22f2a0e7c065165106be1848bee835b02fc33d957b035a042408281dd00b2081a0d6c4c31e8506ae2c3835110461f6a0d4cdc912d2227a0c3c6791c7105b69c18f7682c30ed41d88d6a828f05b40a3415b9042132a011c0050b42008c0e0414b858e0d8c124405d80ba2e5a0a2d18f17b22f6c1178bd6804712d401140cf82960c4a02ec1d3169d008e0118bb7019e008c02e84a90b0e000c5c28b57175e19ec7a188ef11ca2eec40e86f10c4e3d7c5dc90310ee905062548bae80bb0504011c02300ba2d8c1c484a910922f5202ec05d0046033c2c3800302b62d4c0a28f430441056e2c383891b92227c453926f119a498c7a1815509522dcc4d28bdb02b62f4445a85ce82b7148c1248bd71d7e2e72037c531113d0176037805d0046161c5b18bd50a7a3d0a037c05d019e01bc5f584b90f1901be29084b9178d017601180cf0952161c001805d16b62d4c0a28f4280bb161c6e4889f1142229c937926912562334931805d1e862f645c4806f17a214c42578bdb29d2540a037c4fb00de57745ed406f8a4618bc5eb81811739008e067800500de2cb40118003000a2c741c3814f16322c9458d82d7133a150c2a2858300da2ca44a68b1e8047001458c8b1b2b0a227c45092691256008c1918b330f8e0d9c5978523090e2ca2037c4a9000a053c0018b1d043601ba024c52d0091054e2b58bd4829f15ac592414b96ee29845be4145870e1d9a0a0c0051641033e0678bb10a4e033c3ba4139a4de49a44648f2c80f70cdc03d40cf819e12a486d8139027b0e1c1fd4139800613b45a9412389462d6206cc4a31795033e0028b270a4e01262578b22800b06dc0028ec7000a012424b80d88093012409181b5000a486405789cd0b66160c29186ef0b4604e45dc4049800a55440da81230b42033c002921907be16cc2c182bf063e463c02480d7027a036c07b80f1035a21841f49578827b542c1154049809229da09ac8051509048e0678197129e033c002859f032e0a5c08f83c9291a036436e83d702c1047e1e4811f0e8216f208fc1970af20fac26283c913b20b544f140498006143c50f8ec4800b06dc08f8049000a06d40678197017a16640ba84c10a224bf431089cf2802048c057918f0eb616142d1834b2722238c1d989d7125635a43c094d9177101260db8b69023e065c0678005036a))))) (q (q (q (ReplayFast.packedGroup 6 0x31c2c38013015a2e542b6838b02862674189414392fe0582056c091018e02b41898027028605243169172829304c41d385870c5a168c470926f034e05bc3114143815a01a4009839902920b440a141498e2a22ec0d74145803a18b460240ad802602b4a4f814389520512056c013055a0d6405681318952463a056c013293e161c2d188eb10422894254822911522e72048c0c70b0e004c0988f4311d62084048831302c60f540568b97056a2e4c19f8b83023a14a45c5411d873a15ec14340ad818e161c0988f4311d6208404883130ad626741ab8163074e238493781a702aa21f40098069049204740a1859b015a0b340a48334815b0f545d381690159050e6018169169d04761478bab00be1c52048c0c70b0e04c47a188e124d215ac6dc80db002604740488b8302862e4c41e8161a93e2e5a0a1d26f002604745c18249171a044c5cb84af0a622e1c2938b8a8123004c2b58db901b6047415685871e8623ac41088e10196024446f84370b0e3d0c475882111c249a4937856b144a1e8c48e848113b9024600980cb1b72036c08e823b055a49a4937873f144a571c3d19295123a1acc3ad836f248a11ac0489597195e0b84af19459041625da098c01309522e24098806902862f6c147852317ad05262ed823f08e9050ead08b9d00be4eba098c013055a032c1698bdb173a56845e88b4102863c32063c1b5165a2c74063806900fe160c098835516620e2c4ce4131818e01fc0348583002612a459281631e862ccc475828f10422cbc071c169162d031e00980e316620e2c0638b250cb61614076d49f1665031e063897f1665038e009823b055a0db406582d3029e2ccc58f834b0d0a1db435980ed165206cc15140cb8f920ab41e380cb2a2e07a407186a1045a3e0c944412591c2238c934892b01a24dd423f8bba82470e941404119870e154a07cc3a702c1032e06585c4804f13d401340e98332194a066c19702fd03163b9850881330c4c6a84055848e0152034c2d900d101fe16c807e81230314074406b8efa01aa016c1970935001e016800680c30e74a03403b873a0612011c03b03c5004e02a800500c2008c58c85870122004c5b3800316a60e3c2d188e31256233c3ec8b650e3240dc0988b588047001402a801300062c642c3809900462d9a04cc05500c22d6a011cb5311de2d8a009c0550046004c2bd89c500c2001458c858716d255c404885a311c214c409240918ad62d6a030c05500c22d94296812280c3008c009805500c2001458c81fd0d962da4048881929e61e32048c0550a42048a030c0550046004c3e3957116ca121c08c4055812212b402a405d97b6104c5c040558132015407c81fd150e052435680d717b211dca694055819a004c048805d004601546008c050376148ca79881880ab0334048843100ba004c266800303fa05240d2805517f653cc2918bea80ab000c00984cd00ba024421880cd03fa05240d2805529e606ac2918b8d17a2242433d8061168906ae2c386ef17da045e2d180f38272238202ac0030026133402e8091086203340fe8149034a035c2c38a852b4a0154079811714fe1304408814d05f506962c38a8918062e5c5ff8bdb1e86238c4728875107220740d6414989460242066c091095a01742c38091019a277c1a882fe819b000c0fe8023002655c402e80cd0b0e145c0488b4d03de074c25186ad01ae2f6423b80bf20f903360fe8023002655c4048805d2b4a2a1c06690370e361c643ad960b125249bc9348f3b15121ec424c81a514e9033600980232ae207f45438a83000629cc048805d0b0e128c4778a7a812301742c38091019a05244ef84a7177d0526066856d0f9e02440fe805d0b0e008c00280030292168c471892b039e06ac80582068357233c4d881ab0829073e53988cf15090526066856d00ba161c098871903bd033604881fd00ba008c0668a791796584c06b8bbf0ad602fc10882b1212503360668a1b012207f40018a0d00460e5cb098003297214b406b8b4b026a181a066c0030046004c02e81fd0122161cab88a8702622e545a6944303a6022c8c485b105622dfa048c09101331f3c2b681fd00ba161c1a88a83135206ac1209219019902460118013000602445c38b3f178e2f2cab883970af619545e494af29a9024600980030122026432a81ef0a5a2fec5a5863503a6469204cc1fd0072008c00985a12ae212fc24385211031024602e85870046004c00185172ae2283202ec05d095a0014591852d0122017480580228123001459780051646001401180132ae20d540988719012224ccb058b30812300141aa88cd09ca168a02ec05d03fa004c0028b310292026404887c90b06121c1e7405d800a2cb4009857b004627140118013000a2ccc2c28003163a55c4597857b00ba07bc58b94d50c660d1c22981cf098213a438c87471fa609540bd8b1e839f148c594405d839e01740fe8023000a07b440c8499165e14b459141ed8b0602620e7c05d01f3008c4ac801280bb00140a48023000a004c59195710a5a2cba009c05d00262d7202ec05d0026008c0dd80f914de15a44118181a4322d4207cc01300ba2da42b485870b4623842938b5908120a3202ec0051632004e07c801300460014593805d0302073c805961321b60e5c5f18be7076a208c9c88b750ec60ac41008b9e8303) (q (ReplayFast.packedGroup 6 0x1a428d8a7c8093054c5bd810b01e6057c0a9804902ee11a428c80552b420ed43e283130b0e06542d1939113ea009440b88e101ba1ad49378f2d09fa151c44a823916fe2db45b7838f076e17320bbc17702a601242918013272e2df20bbc15302df146c5ba415f8292054e02480f3104a49ac4a081532b3e057c2b6876f02c3004c12f86d9272e2ff20afc82301e5056e0328bfe82a703cc0248823025a15a408581458a4605140328013180a4e5c601414580ca2f9a079ca71027a2a0cad2801c809301240a2814916e6050c5bb80f3124905260328b80828b050c096882524d6250407084130b0e0194092959f28b638d471787610a36004c71980df012d0496209806517b501262c38049024a0c4c56288ef1581049653d80490b0e05140b18124828b019457b8ad111de2c3a024ca710292050c53f815302b601240a29571027a04940b1851b15dd04f60328a888093161c032813d15ee2b240248af0827b161c2b5815f02c604f4566415f80ca27f4568415b80ca2c4c585816315e5054e0328b15161a058c57a41498286585a0a2c06515c22b6c56c8163157904c60988adc8227054c1fb406580ca05140018e170291031e1cc826f05ee0b349dd817703cd01960138013028a0194063815e80cb097c2c180c700ca1c4c0ad83a70d3e2e52032c027028a004c089806482bf385c58e4065818e01940a1870f0179056e063806502b631040a28e170025056e0138065033a08320a2c027018e02bc0a2411d964229dc2098bae818f0524763814902b6009c009825f02be385c1c38583018e26745bd40c7804e004c12f851b02be385c08e82b5070e160c0b0811f018d05864ce8b7482bf004c08e82b522f2047c8c7415b82920194013801304be056c28d8583023a2edc5d888ef023e2eba0adc0650026047415a8bba823b009c009814502c204740ad806502962ee40a180bd0dde057a0b0c06502962ee40328143017a052c1e0815f87ee23ac41083d506862d2a0adc00907c1052e013852302150526013814580ca08320a1c0090025047690c8143023a01940138013001202f429183bb16f9050e0328141804e18a400941319bde104c629411d80263004032802700121bf2032d219004e04c408e80648263042c03289c50af610da092cbd515062dec2098b2c823b0ad4009410b84be004a032c1b70026019401380091032148c28d8b7d0d962dd2032c10b0ada009c00980091032047409286cb10460192092c0270012206409681218a462cba08ec0270026002440c80270a46146c54286cb14f9042e5bf80270026002440c8b310e56463c2518521179503d630c833080c30adc065837100c1021604289dc818b09dc06240ed87da1efa067c1950295032e1ca82b707b9031616383ad063902b61c384f281230a9c1b780c506ca1de4090850513da1cec3f34085810a300c3b28baa80f7128c5e6406f819e2dba024c387134900fe8c790db14121bba013c4b5037601245db81b51642161c013806f007e012400982b50eed00fe0138049036a2c842c38bb7007e01be5dd88ef028100fe5de803f16de058c0a0403f80260e745de83b50b0e0ab411d836d175e15ac7a187a3102e27d4470875b0d66036c9378285252a04947968b9906de2ecc0aa876306420a6c5dc842b0121009e02481b51642161c5db8013170a0e6401f84a9175e3d0c47088e324de24ac0138bbb0cb619dc1a987d5034e1c640aa949f00d209245cc84492c361382013cb850026032c14780270c0500fe0098049170a0e640da8b210b0e2ef403782ad09522ebc7a188e124d20a14068803f176501be5c28069004e148c28d8bb905a22ec202fd3b702f9012602481b5165a017c09e856b09522f52024c05f009204f4098805f009204f42b5853f074e161c0ca838700260e7403780ad0952436c0fa8a150dde0f4c1a2889f114a047412b8d07103a2e740aa82c700f6224c4f58279139203d2056c56b0b0e12a4056406f80260e742b5853f0ace0e9c2c38195070e0ab411d836d21b601bc5ed8a1502161bbc0468b9d233e095c163807b114205544f582310b2e4bf435089c280df004c156823b06da436c2b58587070e11fc5ce807b11e201bc4f540c7933a2dfc4778b72815b2dcc4d28bda81233ebc06281ea809301240da84a9029d012602f8091009206d43948b1a8093004c05681b5056a012459740ad80be02441c380ad0b0a06d459940ad933a06d458d4091802606d40488b3112fe03b2048c0ed04760ab41b68b250b0a3d0c475847f02b5017e06380911722017c5fe838b028a01a401380ad0b36050c034858708062e940af8257067a2d220a2c091018e017c5fe856d002605145fd822f293e2ffa0a2c013293e024400982ad17220d645d280c700be2ff41c5856d0b0e0be45ff40ad97fa15b4009839917fe08bc5fd851b05a22f8202fcb9109522f54056806900be050e2918bfa80bf004c5ea80ad00d20a3c5ff95a1174a017c091c51b17c102b600982ad01960b4c5ff8ba52b422fac2b58587007e4bc2048c0c7074e161c04880ad0ad63d0c47088e324de21f449581a70c7205545ca81430626009c4ce81450c460d5c1e192f52a6607dc35981228287161c7a188e3125618e4470856b0026527c00982ad24d249bc6dc80db180a571c142891d0d6606cc31140ad8122) (ReplayFast.packedGroup 6 0x9621880928013000c00440138b16215a004c0351a31001643a82da8007012402e897f0092004c0018027001201541cc8065000a3cd44a088cd0a362494291802517ca0b4460040258026000c35288df179d0016024805d0026000c002823b004e002401283c5007e01545d480cd0d4a2e742b585232b8e2e9c35980fb1e42167439f87d702e25454233869c80bb01742b680490026000c002823b004e002401283c5007e0154ae0805f1731017602480130006001411d8027001200941e2803f00aa57045dd8b990d4a0ebc3b6809b175d0126024805d071615b40098003000a08ec0138009004a0f1401f80550b0601942a08baa80bb004c00180052b82025a024c0130006001411d8027001200941e2803f00aa160cae08065180a2ef45d586a50cb100fe1cc897d204605cc2d7888f2b4d0096009802700060014ae0820c803b1f1c07480c68027009c00e80490026001401281b7007e15b47788b1c8093009401f801d12fe2e1201fc03f003a2e54024957102962e4a024c01d170a01945cb803f002601540048e7f0d7e2e242b58925069623843b68139170600f458e403f804a00745c58005003a01942c285690b46238493480550186004c2d094ab163a3bc40e04025803a01945cb401d80aa1484009801d000a009401f80d90ada01240db84a31de22c8a024c0d90ada128c030403f80aa1484032807a804b015429085830026009400e8005231e00fc024805d072a33ec0db85a311c204e459288ef1659018610d8bac80bb0154290803f231e160c2d188e124d204e402e858300ca0184068405d800a52ac10d8b2080930154290803f000a2f6449288e124d204e479a80e7166100fe8c780550b0601945e68c05071e01bc2d188e3125602843ec4025807e007402a852302d6160c0328c030b46238409c8024807f050400e806500aa148c0b58a0e803b00741cb80050772566c0094025836e2cba00ec01d00ba01240098055017202741d48585007e4e5c4ff80248093017400e804880bf0ebc34b40498282019400980550a3603445d88941272e23344928bae803b009c08585210a36017400280130092017c1c383a901be0f4c00e94ab164d017e1ce8bb100be2eb2024c52300ba2ee473f804880bb01a40328bab177a0e8c032801300aa160c291851b18062f9c9cb805d004901a6032801300aa0e74291851b0a42300c5f38bcd00bf1cf475c86a10d1e0fb402f40498dde086a01fc09d173e15a410d401d8272227a002c069007e01fc024801d000a39fc057808116fe15b410d4081803a2dba03fc01d03ea161400e8049015e2dbc030c3a900490156013810a807f01945c0801d80d201fc0308585009202bc00e856d13fa01fc00e8061007e129c2b68080807f012405780ff0026097c00e8523177201842b6838f07662ebc492939111c61d6c49583cd0fb1007607f801304be01240308585015e00fc00e8387134a015444f92690a36129c05540dd82e60cc2055c06102c22f8200ec03f00c2129c0098e7f117e00747014081803a2eda01fc0ff0026097c0308585009202bc0408387134a015453088a7119a02ac01f821a8157004c089825e810303fc009825f00c202045db80ab177628243af40ab81fe004c3ae825e8103058c5d7407f80c2012405780272b4a086c0138a7680c3012405780610ada1f3c01381431032160c03489fd012d01be03280270f9e050c40c858317b623bc5ff406180c201940098e7f1809018602480af004e004c12f80610b0601744fe4069836e0122030c049036e025a02ec0650ad62f6a024c0270092017458d404980ba01240308069094e0ecc2b6801304be01bc4e98697163d01be4bf811c80c30124253801304be017402480610242282459840618092017400980690766097c037808111c249a479a806101562cc2030c01300fe274c0308c4e80ff01fc58e4081924a146c631407f91d62084ab58b2080df0174009812104bd01a6034805d80de161c009825f00ba05245bf856d022d017603f801304be01bc02484130a420174ad0808112da037425b8b9b13a62eb206ec4130026097c070945b0eb6148406e871b177d0376009825f104a49ac4a095b508262f5a040c08117b10176290806500f6017203fc01304be5864256804880df01fc02480dd021603cc037852f002503ce504801280df13d4037814881bb004c03f85870092097c2978a092b3a037407980e128b61d84290812310ae0e1c5c941238262128c6f340f384be14bc504959d00ca043a06ec58700ca04f404b8857070e2e5a04bc065177901fe03f816f021501fe04b807f22f2208a04bca7d0026146c12f407f8092168403f9613038101fe02485a100260374079807f012d0176032805c81e7050c209943081bb0124009825f0b425844055809780c20702024c09700922cb204bc10b01e6037404b804902460d5400e8b1a8247004c9cb812081e701940248b3281bb01240348b1b0306007204bc04900d22c6c0a7801c80d301945994055870e062a024c5870092000c1cc807f00d20ec402a80dd104a104c93589410a3614840ad95a128e6025c0918bfb1e0216a41668806812f000c1cc80651b9e025c3b58e3281bb2a0c02ac04900fe01a402a959f104604b42b481450249015603480030732015409e95a10a4629d43b58a8480ab))) (q (ReplayFast.packedGroup 6 0x2ef2032c02d175d014649a80512c3901760168a78809f10342f986b6807715d498c402d817e050200ac1b9036e04f4016804f0106036c0db81b5002a06b441d8124805b06dc0da8015007600b40d6940126ba42c41d0805d00fe026c055812d03320e1c0b3405d836e04f2027c04f02ea0642027c1b1036e005401d802d2802013c09e807f013602ac0cc81cd0259013e0db813d036e005401d81b5035a00b407880f707d204ec06d940102ea01fc04d80ab025a04c494783870e42227c450887d11060b14175403b836a0472016c03b02ea398ca0081b7079200540da802d0b3213d402e818f009e21042dd405d835a019402e834d058101967638654809f06dca0081b502ea398c26480150076049414e81ad21fe048c027809318ba022c32a8d77207d00ee0da8125095a0122016c01502ea067c01d8423102614542a5855d098e00b49ae89cd253e226201dc1b7002a06d40dc81ad02ea067c2cc803b26ba2734858836f06ca0dd403292fd090e195c2084065a506503c0f282fd00c900ee0ba819f0b32210429b401f82de046ca4d8184802b080c0dc8049002a3c3c2499608802b06e410181752a5e177ca0081b70b3200ec09b80eb25fa1d6c3b98601002a002c00f806f034e0f4c44f926902d605840c2814b023603cc3e287f30a8a01b201dc4a7095a06e4101800b02ea54bc2ef81b5280206dc0cb82070c8e12540c98133019a00ec2bf81830e321eec3b98699002a119415d850301d20fe48f0403ba80206e40db8203040e002c09981752a5e06d410487bb00761dcc06b943b05760f9cae88140841350040dc81b7036a064c32381752a5e1cbc3da801505760c340cc4207837205d4a9785df036e4cd43e0820707ce1cec09385c326420dc41b493b32586124c4db42078f821c640c1c13d0156060c0d24203837206d409241fd870e164ca7f89ba83eb1a6c4e585810e5e00542e1864883db18e404441eb91aa48820f4c3652ad1079e3dd80a90f810796a49840f250625520f1c7ef031222f20efc3a929bd03d634583e50b7e1dfc07a80ec83b715dc3e941cfab6217943bc87bf0f7617ac357417f8be61a8a0a0c17f163206e40a041c7867e06063b1845082ff05040bf84b116c505fe0bf8b57028206045b281bd14de12945ad83a70dce07245b3827d16a6071c5b4872524322d545a882bf0c5e55cc5af84970bc9071e0a0818116ca06f4537817f16ae0e9c2528b5b03922d9c13e8b53070e0f4c452881d113e49a42bb84ab16b2567ca648f3b16a21d6c1f18b5d07e2071c33486e925861f8c36d836506d21cec39790e9081a049c30c923a838f395c378418182fe2d5c0c081c716d2076c5ac81cf113e078a0e7c5310a562d720e3c14103be2d8c0bf8b57074e071c0a08181022a2d74255852b16b1071e5b381c9039d06060a08b5f03ca162c0bf8b57074e06045b49473128620840f14181830205fc5ab81c7028107960de8a6e83c705a459a41c790ae1d441c29121067e071a0efc4b10281076e2558140839f12945ad41c793162d520bfc1bf0281054e0bf833902a5000e04d82b1000506ce18d8b72830f0c145ed409f813e06cc33d81868367109c71b41af8802309433c8c6881f713fc63340f3821603cca6b80fa835b04f408e807f068a04b20c1d3bf280505ae0d281410136071c09e411d80160492074c16b01d20474a4d8182833b13640f2918d0339045626085770f8e163c2b7896b04f6159432f836b0d52183c08a861d2725000e00187848267000c09941ab800637720d3c003276106960018bf6833b000c299419980062e8a0cac0031b0d06160018dcc8307000c6e1417f800637620bec00317d105de0018b2a82e3000c632416f800637aa0b5c0031bc5058e0018d1082c3000c6d0415f800636aa0adc0031b19054e0018db0829f000c6da414b800634ba0a4c003193d05160018c908287000c663414180062d8209ec003176904e600189a08263000c5ef412d80062fd2092c0031501048e0018b468243000c66f411d8006334208dc0031ae1045e0018d668227000c5f9410b800638c207dc0031cb903ce0018d4881d3000c6b740d380ea49da046c003011a03cc5cc408d80062e8c0dc8b1f00060e9c5d183cb0982163c2ba84ab094a2e6c5ce81c917520234040889f114a2e9c7a4881d2062225c5d5408d973202345d38003174609f45c18387037246fc58f408d80062e8c2bb879d07aa02345c1839b03722c7c0748dc917562d5401880d30d1e0852079c1bf174503a60018ba30fda2c7c2bb84ab09622e6c5d280e90a6214ac5cf40e9913e24341499031070a539a073c01708ce0a8206cc4a5108503462f4938c819b1f2c3e68126817303fc10140af815e02e2061c5770d1502e61e3942a815f11cca7140ab80062fe2050c073085d026e0018b78812f1db41d880cf018a17e2049c003178902260018bd281031cf497d8a16805f000c017407f80062e3a03dc003037a00ba02dc6f103b6016a03ac075087901be0018d211c0237aca6b8d6680d311f4a0a406580061ac41ff4061800634848af8d8c80bb47948f0843f00b9017e001847880bb000c8f291e1226622ac26b92c480ab0154676871f1959015638e8721196501260018088807f0ea4a394035871e15cc3408f6506c2046a013c0bf0cf60942005c0030015) (q (ReplayFast.packedGroup 6 0x32637980d0818f09f4048401b9d3e075406482a706e61f243bc85e5003600ec06385970b4e016a065c1ed0349032600a802f02b1031e0e78090816f01ec16040b3817a534440c40ad835e03ea049c61326b20e744bb870d0fcd0246017811c810701cc244803b085d01de03f813d01562984096406b83fe001a030c3f1000d01763d290a880b71eec1bd87be802f545c0634009881a17cc06440058f9e1b9c00284b10011001600286870d2603b437f800580b6017400289cb002e14d42a692d3024e190c076405d897a00ba002c05d000a018439d80ec80c301743e0400580b601842a686670486001415d84ad00c215dc092805d000a1b1400187bf0f0206dc00380ab02fa048c0bb808b0b1216c2030c05b089a4b0a02ec7050009005e397825d0a961f8a002c42100b655dc38381f5287612c400b802f0009005e321864700b60764aaf872f06d219f2002c0d7024a045c83b801700c242241a18145000a048202dc05b0e5e1cec2e1405b8dea1f3c373961f274200bc004849726ba0702013c3270cd9001e04980cb1796001c5e4827d170e044459181bf037a2eb453c83a7004e2f343928b9b24320cdc056862f16e2227c5e180e124de20c40484027812606fc5d680cb1796001c5e4827d170e0e1c0888b23074e15dc2c683d3113e49bc9348f2d29920554359802716b2030c07a806b173608d45e140278126001c5e480cb179609f45c381bf175a0e1c0de8a7902062f1c0888b23074e0f4c44f92691e7649bc79684a5177e229440e8839114221d4074867b0442009c0ee805b0211001e04980cb179615dc0df81b9037a2eb45918a79000e0e6c02e8bcd1316076c4c988df25862e6c39b8b7117820cfc28f80e1178600c488e84a512ee033202ec093037e2eb402e8943104205a459f405d82062f1c04981b9164606f453c959f16e216340df8bad000e56d4a508bc30eb61d8c43d8b9a800f024c00384b1178d001e04981bf175a2e1c1a2838703722c8c1d381bd14f21e740658bcb13061b9c4fd889f1142229493788831072164408d8b9b01820b1c3178bcd17864864252811500622dc45df8bc110ae263c07087210166017405b81a3020e04641ce89b305e61a840ab8083000e074403b864d18b9046e04981bd0dce1e740658bcb167e1954319811b179a486419482bd240d046e04981bf175a06e459181bd170e27ec44f926f0b22228443a8a79068a0e1c3ce80cb1796163453081df1e5a12945e1875b02aa2efc110851305e62d62065c0cb175a06fc04941118372024a081c4b10125032e04984b1178e032c0dc8b2281970e9c0e484a5177d032639d93a0812f1044335840e809703f402480fd0096017e80580aa80971fb43738395056e080400487c3036e03fc005805f02ee066403f812d071e33ec065809b06de0dc426d8097109e05f4441892b020604c402580c8820701fc1c782b70e4615c43348a9703a24f5419c812281fb06ec09240c98f7e21a40d040998332017c092800b01320124373800901921c7c0a7815b131a162400a815e81931e7404c812500921b9c00481ad015604f44c6853b093902660db805f8f3a04940058177033202ac03f813b03560304163833b1e76516c09e893d01c2222404d800306320ee444d81f7071a49b40a0404b918a281a010cb910206397c3918e48803306640fc809a8013069408d81130286002434d8019056e2794064819902464e0404d40198236002c00c801f80fe0e1c09e40198236002c03f8113023606940a180090016048c00c8133055e026c09e819901fe0fcc0fe889f0eb649bc90e80ab09b61db404c81768033044c08d81a50286002c09980ff00121a6c00c826d04c2422429c957d23ce4784236801e803304cc34d839d10be0064010826b261208f497788fa80330e7402582648013002c07f80090246006400b80d7022e050434193c7287607c4a6340198282002c004811701fe035c1cb94b902461a0c03f4009824600240058141006a022200bc161006a058a004c00b0f8e0e5c1588003297221440db83d900124c241078017003217042df82448013045c07f80d7001241d40fc8198801303fc02f80e1001207e4841906b044608941a080fd1ffa42140a9864b0221002600481948287129c089413b833204b43b180aa822f03fc08b4137a4fa3cea08dc02f0249045e01680eb029503de1c881d70cfe093a02ac05501ee340a081c71f0e42392a07bc7cf00aa33ac3918cb081e703cc07b8c9519c503de33c8677191503ce5ea8c930d0233fa04cc015017900d603f80350246074c07986f701320692079c005027a048c0e9838d10ee21d40798885114204c426c80f705cd00d6002813d0246074c1c68035034a026443b8875110a228417480f786ba3cc2079c0ff000a048c0e98469048e035c05f81ef20f10266002813d0246074c1c680bf03c20934334835f06c255ac450888305ce3cf426c81310af61c643f14005800a002c07f94b502650016234824701fe002c06b8133017e0aec04c8e9d1d3203cc0ad83a5038219cc00240f381fe091c15d846901ae02fc07881430d064f1ca1d856081e30d0c0914099829202641a18116800b01fc11980bf000a20dc43f810304fe087409140eb824a02fc04440e9848e033602e8bbe80a3014444e406f8c164de2036cb990ec6) (ReplayFast.packedGroup 6 0x1a52033cad300c2017453d40558caa070c07f89bc808301bc00a402b8226485c089807b017601cc07380a3008200ac00a92452236063c0c6808309ea045402a917522a641ec0e2806702560c2c0b288471096202c43280a521a227dc24f82752332182c102405580f602240c7818d01e2039c00a80bb22364914089811509ea03bc02a811109b22d2c1128217238a471c30b934881df03c488d9245022a006c08b8225042e03bc8e2411780e6028c0158afd0f3a0b7c65c8ca7196a224466184d3018e330208ad11f224644b410b830b1675044e073818f0232044c8a780e70176063c08980f1002a01ec08a405580aa045c1a4833d1ba5045e65c833f19d5045626b92452236072c5a1411381ce02ec077c617003e195407f865081cf108c05dc06f031a145405a801f038502d605a80ed0232492205ad23901ea48ea028c0b50176130404d80ef10260fa401c80e700a103c626080f081ff17ac01b87ba80ab37dc6628df3068200546db400380aa000a07ec14f000503de655800280bf017c001405380a6000a078d39d0005025e04b800280a30144001403b8076000a004c009000503ae0f1800281bb045400140af815e000a061c0c30005036606c800281a315bc00140cd9316000a065c799000502ee49a8002816b587400140ad8652000a055c8030005027e46d80028137163c00140998b22000a048c575000502260df8002810706e4001407f8b4e000a03cc577000501de0748119208101ae22d806a80df12ac001405d894a000a01ad16909f2488a014d113001a4d6a010c80d009500560bd8015000601ec0df80290c4a1294258843500961954010803500ba02dc0379207023247da02ec0570d5a0afc904809f240e424c30680ad01d2368c0664035837e12c42d384a50b2a11bc01a8055873a522496189770e1625e201ac03900ae0afc08b84891f06140c2718135211a04648454021800612c40df807b006a0b0c00184a5006a169c01484b1004211bc1df804b0caa00e408b848925ce3e0c281836910f6508ca4440358042000c02580390b4e05ec3128595002e0e7417992c30a261e1c4bb4021800612c40258655094a01ec0df802100ae1ab41619093241204d490380d101e50086001804b096200e42528029002e1ac401a802101d204648339241031e053a01ac003005212c40258655037e00d424486b10072169c7ee92570a0601544f8863f17260d0c91340358d62012406b818f0069012e00184b102f618943c0931d0f76010e2f586508053000c0bd81470982273c01c80430052066c233803a8087000c2ba817b098205340218190804301540998020806b012c3d580f5244600d48a5404ba44e02ec8a74049a49e03d492b403d81ee03a4003923a806b136497b402fa2da13ec928401f8962000a00ccedd2be5002e00580fb000e48e2005d05d01da4162002c3890281000e0178003027a0494005807f01e2000c00c800500ee012c0bb801502fa069409e80ab14661d6c06e8125001601fc0018019000a069400f813d006a05040248077009605dc905809b031622844958f77026202ac00a817d14661d6c0b98015007a3d4402e407780060064002812500920694055800b003e01fc09e819901060264478817d025a227c00a926f02ee136c05a80790135001600c80ab00060494005801f027a012c0bb801502fa01dc2c48083000a044c4d294ab0135012e00193688033049402480192a32066200cc0192432026a00cc003027a0494005807f11e2227c43e804b024600640e0404b800604f4092800b00fe23c4450892b113e221c06d80e102ee0f2400a8e6302fa055446c912f0eb604b44c08113000604f419b83a3006a050415a81a50196107408f81308033000c09e812504ea0c1c005801f0aaa006414140358096024408982d9000601ec09280350111024601780eb0249012e048807e800703f4025804901fe000c0a040eb8dce0122044c4a70111000e253800301d6474206bc0d701f641740749248822f051408c8142804b23f4012410ba5c60a4207bd0610232416206bd06101ea417205dc4d90f5e4bda05ac13102da0662047d05d09ee41a2041c07f013a066202fc0470822023c2da808280bb197427c81ea80070ae400181bf0249000e0df800300ba08cc08e405d81ae042c09181b70006045c08e813902ee017c07083b1071e01743688a01017602d416582c9109e214c43a888101ee093c13f866f03f5047615b8140822f048c15b810b03a60502085c2b9023a01fa06bc0d72c26069206bc1bf022e0adc085802d0572035c83f82b1056e0ae406b810b005a048c08e943928764f1c256808b1ffa400410f9002822f045c0df8122822f06fc15b800b0282074c03f410b82b60adc0df800b029604840b081d3071a402c0858117036e01740b8415b837e000a00bc3bf002d056609986f082af033c3784153872205020a7c047012d052653b86bb150d014e2ba8052828b47cc07691f8828703d48f8409f8d5a027c0c3908e827749440769242800f110400341338c6a001a08dc443000d046621f80068117022c00341118a56001a083c525000d040e28e800681f710ec00340f58872001a076c433000d03a6222800681a318dc00340cf8c62001a064c3ad019d024e04980c8819b03fc0d9406fa82a05fa031c06300dd)))) (q (q (ReplayFast.packedGroup 6 0x2584599405b97fe072460240358cd201a200bc08900f629dc03d805b14fa01ec00f805f1506005c01a8a15070a03ac53f8589134a01d404e80df01060f2c0a08a6b14ea06a4538405f80f600d400b873d142a285c02e806f00be1f045448073015501d603d8035002e031c539404f80f601bc027800080b701ec26680350f8e01e41e5805d14f601bc00080f100c2013e7dd8103017a063476e800a802f01ec00b8a84806301bc0278001031a002c018803c806b020c00f807b1506017453d83cb01dd005e041801f00f602041e58085002e05040028a6b0b1a261c0d48a74802f007c03d80850f3a0f2c535807500b62a0c02e8a7b03922a1c3e3801714e6043c06080bd008229d200bc07b14d6020403a80170069021603d80751511020603d807514d6007c03d8a83151229c4a668943104205a45364075803e01ec541805d14f629ac1d3807503922a1c46f806f022229f203ac01f00f61e74541805d14f629cc03a8387114224ac8e68a8700f60f2c0378003020e29fa01ac07b14ea0cfc5448035026d00a601480d680eb01ec5358a8513f629ca028c38100a100b6223802c80e7152c049404f80f2013a038c01f01e501ae0448bae80d301e42f14067803e1952032c01f03cd017e03c808080b701ec02d83b5074e2b8202dc07b151a0ea4548405580f6019453b40499d66000401c818d00fe401c07480fb2146006484f404782b22cf2022c09f00f63afc5cc87cf0036206401d8b85071e007c5db86770ae61f0c12480c9109e214c495881d0fba1c6490c8b6f0f82189c3dd86eb0eb6031201dc045013e00ec59e404580f6027c0228b6f0f9e006c40c858b0b622cf4037808a808b027c59e803b124e203c057403b803e2edc33b87cf177251bc319890d23a649bc03d8353071e0e2c0a98b8500862ef43e4803b103209249858b99002e2dba01dc9b9007605540bc81a301b603845b786e304760f1c493810b0551010e7968155007701bc0004031803e02c2001c09900f21f1c00f80d101ba006c90c80310caa028c065803b00d63b740014037819e01ec048810701da028c26080d709123f740f9403580f60114544402f892a258c3e0402b8716004a014c18d0001003e75295f3000300bc0078001005200ac91392072476007c05a80e5031e46948a7812b05be4d7c043885d0112045a015c02f001e000405a8491005603f419983310f7e4e140428119248500be000810d003e01ec0078001005603b401b800f027613dc017400f80f6000400793cf00e200d408981ca806b017495a400f80ba00047b5807f014602cc023935b256a10442da85f70142012495f80290206041c27c803523aa04bc8d04001801e00a400080d7009600f401c805d00e6010c01692b51ea202ec62e805501d240b483380952031015692b91a5012a453a025ce8d01d23f72021c05d00e612ca000c00f007a01ec014804b09f603b404d92fd01aa25740348001008601744b14043809613ec01e863f01b2010a025d06901d24962021c04301d2419c8169019027e0672021d257234a428c8a7824b0339003e0078417001601ec01484f901da03dc0cf9464801f007c03d800f0086022405e80a9005d010e0e18514801f010c006848900ba142c00f8655092601ec01c8029009601fc02a805b033e3eec88485032486003c90b830f14e9003e03d800f020244ac84e405b80723a34052905880ab010c006850b003e195402e807f009601ec244809b0c2e003c01483ef000e02dc74687b500ea414c0c8912b20d20c3c170900700ce016c06180b88087017c02a800b003e185c02180b7800e02dc00f800b0caa00e4746848900fe140c3dd40b7803e00a405b84fb015241a2076c0890179017e02e935a80ab007c03d80290112015405e84fb0152490a02ac01f00a900a602e806f005245bc7948f2b023203d4074916b22da017c81040298052116422b916b01da04348b6402980de40847948f2b000e03ec8b5916d092a00a40488258807701ec01d40198c2e006208ed0bf0bee15941098150822f0b7c131824702b9008e0f48022822b0e2c5d440d38122034a012c0252aa9044e02e8456821b028c9c740fd80de3d42078c07908dd009e044801f176e2ff45ff8b2d1352009a077c14914d5039e00f8b48806f116430a80370ca102de044807780f602f2031c573064e558ca1295471202528201dc2bf00ed008e16188c1016d0006000906501f6492a000d065000e017401180011faa3ec42f6810c8003039c011800100f61224249923d005a018c01d80691086125403990a1229a445492a925d020213643d087b715f5018e000802d256a124c2488f51096600a409480bb2346445492991d724aa453403192811499039e011800120aa417c74285ed00ba10342088091001a16948894023800203a482a8e850046418c02e802d92c60264244821280473a14313800100464974247850d203e017495a902b091201cc7a884b30252137c04a901680471c2402e87ab1d0a189c00092b5205600b426680910b5604a401190170177026424484de805b4ad481587ab00f63a14313800100d2103c421840d200a003480b85b509b20b94011801f026604a45418bd51722506401640a58076125201bc0370ca901de03b91f3000e410a051c02b031e028c02e80fc81471154015407380fe) (q (ReplayFast.packedGroup 5 0xc2005c0090112003400780770b160074005802b0046004c01795b3070a0cfc02b80cd002100760048089001e01dc006921900ae56d44a1882102d2039a007c00f00820042007c009001e022400683a7067e486402b858d0301003e0048089001a0e9c00580230082004419f8dd71a0e0f5402b853b113e2284001926f125601540d18ea91d920554007871900a1006e1ce814080331e74004c08300ba002400c8bd6800701bc0014019808a008400e8009174e00646018043113e1be200cc04500420e9c00d81c9003a0024600801902820e745d383cb0062237c06e8b930c5e01da00ec009165e007c004801b008a0e9c01281c9003230040a080ad003a300c0138b7c804b00245eb401f80122f5c0228021074e002400d81c918020114010801f001202b45c98c03070e46fc021889e80430024597401f80122cbc0048bd7008a0e9c0a080198036011487d867b004222844528875118e20e440e825108e2007c00c87970de200cc2ec811b044e01642ff8024802f00ec00b403980f6061a009c013002d00be3a88016805b263c00b402980f613aa013d59f002d008e0708016804302fc00b401f8212005a00cc105002d004600f8ba4801f007c5f0400d803e2eda005c01f16f50026022801b00ba01bc000818d03120024006802f007a002c03e850a801b01bc000803900ba01fc006800f007a0064005400f8132005c03d801f00ba01bc0068045079602f4000803900fe4ad4007802901fe50249ad80110d12019408e873d09ba1ed42458465091a4d9c155808f024e029c0458619004601c2007c50d005a1eea006c55f1d1a014c07d804b001a142c7e7400980de00040c6818900ba01fc0048007005e4ad442d80d311d22e22003c06f000200e40058edd1d1a001c7dd4009879601bc000818d001e0084138803900ba01fc0e48027018e03ac017800900162e7c5c5950f1db9009e01082711662016c5d48043113e3c345a6401b803e01ec02283cb008e013c02e806f17aa00040aa818d001e018405e8027003e01745ea80eb0035018600b801f17aa0e9c1e5858b24e6213c937926b1256227c4a090fb13522ffc0a0806317fa037c00dc00917c1003e037800100ba006c75f800f002200a49ad800a8057007c00b8bfd00562dea013c027002d015e00f8bfe80ab007c5fe404f803e2cb2023c01f17f50116044801f176e02240228bb8808749bc0214045808a011c02e806f00ae015402440479cfe037c5d8806b00131f1c03c806f00120184027404597722c84022805d175d011600b8bbb008a19dc5de806f000205547968853103a011a02dc01f00b5017e00f8b2d1662) (ReplayFast.packedGroup 3 0x33c5de8bab067e019c913400d80de0024044800e800b0024002858d076a009c0448b6f00de00345b68015001f041c03b400d838e0022002c05d000a022407c8b81001a0024011806f019e00040aa81a310a620e440e802d0de200d401c400d977a016c02e8bda800b00240448005001a01bc004808900062eec067805d175e005c39a91d2800b002400c8089074e003c002833f07aa227c937824900ee000c037805d0022019c01b4011801204445f281c9179d003e00480890082003603b806f020d0016004808916da0014009818b00ee2284001808d12562ea4a298b9e800b00641c28005070e04545c18e7f11be))) (q (ReplayFast.packedGroup 2 0x22944519269103a206c01f807700de00540678b1f067e1ecc38c805d02ae2c94334867b00be006c3f240078002013a002cb330003002c002800d2432002404480a300ba01bc03f80150002001c0aa8189012e0134024800f00863cb444f926b12823cec3b1806d011a2e74014928f0c0a2e0a007c0090032) (q (ReplayFast.packedGroup 1 0x174592400381120014001800c800b00040448009000e01bc00287630ec201dc00a8b1e800f00040448b21000a002400080e3011200240008007113e) (ReplayFast.packedGroup 0 0x20c000808916420024000804f00062cc400284cf23a601bc06740058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39035 : (runProg 6 (evenMask 217) (s39035,get4 s39035 0) p39035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h64 h76 h78 h80 h84 h92 h103 h104 h108 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3260 u128 128),(R Z6720 u92 92),(R u1 Z3 1)⟩,⟨Z959,Z4352,(R (R (R Z7659 u24 24) u64 64) u128 128),Z959⟩,⟨Z1753,(R (R Z5190 u14 14) u78 78),Z1753,Z1753⟩,⟨(R u49 Z2577 49),Z5745,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z139,Z3540,(R Z6959 u24 24),Z139⟩,⟨(R Z1170 u24 24),(R (R Z4763 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u104 Z1965 104),Z5306,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2754,Z6008,Z2754,Z2754⟩⟩,⟨⟨Z354,Z3813,(R Z7123 u92 92),Z354⟩,⟨(R Z1357 u92 92),Z4891,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2215,(R Z5414 u84 84),Z2215,Z2215⟩,⟨Z2879,Z6218,Z2879,Z2879⟩⟩,⟨⟨Z554,(R (R Z4148 u14 14) u78 78),(R Z7502 u24 24),Z554⟩,⟨(R u93 Z1498 93),(R (R Z5114 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,Z5580,Z2382,Z2382⟩,⟨Z3035,(R (R (R Z6489 u24 24) u64 64) u128 128),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,(R (R Z6778 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z999,Z4496,(R Z7703 u92 92),Z999⟩,⟨(R Z1791 u39 39),Z5211,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2615 113),Z5782,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3615,Z7022,(R u76 Z185 76)⟩,⟨Z1196,(R Z4796 u84 84),Z1196,Z1196⟩,⟨(R u103 Z2029 103),(R Z5336 u84 84),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2778,(R Z6060 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R u104 Z395 104),Z3860,(R Z7204 u92 92),(R u104 Z395 104)⟩,⟨Z1401,(R (R Z5062 u14 14) u78 78),Z1401,Z1401⟩,⟨(R u44 Z2247 44),Z5459,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2962,Z6274,Z2962,Z2962⟩⟩,⟨⟨Z742,(R (R Z4169 u14 14) u78 78),(R (R Z7538 u64 64) u128 128),Z742⟩,⟨Z1553,(R (R Z5132 u14 14) u78 78),Z1553,Z1553⟩,⟨Z2435,Z5620,Z2435,Z2435⟩,⟨(R u44 Z3055 44),(R Z6528 u92 92),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R Z6819 u24 24),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z4600,(R (R Z7767 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨(R u44 Z1833 44),Z5236,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2654,Z5842,Z2654,Z2654⟩⟩,⟨⟨Z266,Z3649,Z7058,Z266⟩,⟨(R Z1252 u84 84),Z4817,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u109 Z2110 109),(R Z5361 u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2810 u39 39),Z6120,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z483 u12 12),Z3885,(R (R (R Z7247 u64 64) u92 92) u128 128),(R Z483 u12 12)⟩,⟨Z1422,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1422,Z1422⟩,⟨(R u45 Z2303 45),Z5497,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2986,(R (R Z6400 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4187 u14 14) u78 78),(R (R (R Z7587 u64 64) u92 92) u128 128),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z5666,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z6578,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3498,(R (R Z6873 u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1134,Z4702,(R (R Z7852 u64 64) u128 128),Z1134⟩,⟨(R u109 Z1905 109),Z5276,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z5871,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,Z3758,Z7101,Z308⟩,⟨Z1322,Z4858,Z1322,Z1322⟩,⟨Z2172,(R Z5386 u84 84),Z2172,Z2172⟩,⟨(R u103 Z2832 103),(R (R Z6166 u64 64) u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4130 u14 14) u78 78),(R Z7341 u24 24),(R Z534 u12 12)⟩,⟨(R u29 Z1477 29),(R (R Z5097 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z5533,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3005,(R (R Z6448 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨Z906,(R Z4280 u84 84),(R (R Z7633 u24 24) u92 92),Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5174 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z5710,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3202,Z6674,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3318,Z6734,(R u1 Z11 1)⟩,⟨Z980,Z4404,(R (R (R Z7681 u24 24) u64 64) u128 128),Z980⟩,⟨Z1757,(R Z5194 u84 84),Z1757,Z1757⟩,⟨(R u49 Z2587 49),Z5755,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z154,Z3575,(R (R Z6971 u24 24) u92 92),Z154⟩,⟨Z1175,(R (R Z4767 u14 14) u78 78),Z1175,Z1175⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5317 u84 84),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2763,Z6020,Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3821,(R (R Z7136 u64 64) u128 128),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1364,Z4896,Z1364,Z1364⟩,⟨Z2232,Z5432,Z2232,Z2232⟩,⟨(R u49 Z2895 49),(R (R Z6230 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4152 u14 14) u78 78),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5118 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2394 45),Z5596,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3042,(R Z6494 u92 92),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3355,Z6800,(R u65 Z34 65)⟩,⟨Z1009,Z4516,(R Z7724 u92 92),Z1009⟩,⟨(R u103 Z1808 103),Z5218,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2639,Z5798,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z206 1),Z3619,Z7040,(R u1 Z206 1)⟩,⟨Z1200,Z4803,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z5342 u84 84),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2782,Z6082,Z2782,Z2782⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z3873,(R Z7215 u24 24),(R u104 (R u80 Z399 80) 104)⟩,⟨Z1406,(R (R Z5067 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u44 Z2254 44),Z5467,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2969,(R (R Z6290 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4173 u14 14) u78 78),(R (R Z7563 u64 64) u128 128),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5136 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),Z5636,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u44 Z3062 44),Z6536,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R Z6826 u24 24),(R u65 Z66 65)⟩,⟨Z1101,Z4616,(R (R Z7786 u64 64) u128 128),Z1101⟩,⟨Z1847,Z5252,Z1847,Z1847⟩,⟨Z2668,Z5847,Z2668,Z2668⟩⟩,⟨⟨Z283,Z3671,Z7065,Z283⟩,⟨(R u29 Z1260 29),Z4829,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2122 109),(R Z5369 u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2817,(R Z6128 u92 92),Z2817,Z2817⟩⟩,⟨⟨Z495,(R (R Z3980 u14 14) u78 78),Z7263,Z495⟩,⟨Z1431,(R (R (R Z5084 u14 14) u78 78) u84 84),Z1431,Z1431⟩,⟨(R u109 Z2313 109),Z5502,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,(R Z6406 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4234,(R (R Z7596 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),(R (R Z5154 u14 14) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2516 113),Z5670,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6586,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3510,(R (R Z6883 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1142,Z4732,Z1142,Z1142⟩,⟨Z1924,Z5283,Z1924,Z1924⟩,⟨Z2734,Z5968,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z330 103),Z3763,(R (R Z7106 u64 64) u128 128),(R u103 Z330 103)⟩,⟨Z1329,Z4865,Z1329,Z1329⟩,⟨(R Z2183 u108 108),(R Z5399 u84 84),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2841,Z6182,Z2841,Z2841⟩⟩,⟨⟨Z538,(R (R Z4134 u14 14) u78 78),(R (R (R Z7352 u64 64) u92 92) u128 128),Z538⟩,⟨(R u93 Z1486 93),(R (R Z5101 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z5540,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3012,(R (R Z6452 u24 24) u92 92),Z3012,Z3012⟩⟩,⟨⟨Z927,(R Z4294 u84 84),(R (R Z7639 u24 24) u92 92),Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5178 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z5718,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3208 u128 128),Z6682,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,Z6742,(R u65 Z21 65)⟩,⟨(R Z985 u84 84),Z4426,(R (R (R Z7687 u24 24) u64 64) u128 128),(R Z985 u84 84)⟩,⟨Z1761,(R Z5199 u84 84),Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z5771,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z164,Z3585,(R Z6979 u24 24),Z164⟩,⟨Z1180,Z4783,Z1180,Z1180⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5322 u84 84),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2770,Z6032,Z2770,Z2770⟩⟩,⟨⟨Z385,Z3829,Z7142,Z385⟩,⟨Z1374,Z4901,Z1374,Z1374⟩,⟨(R Z2237 u108 108),Z5438,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2933 113),Z6244,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4161 u14 14) u78 78),(R Z7517 u92 92),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1509 29),(R (R Z5123 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5606,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3046,(R Z6510 u92 92),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R Z6807 u92 92),(R u1 Z38 1)⟩,⟨Z1042,Z4567,(R (R (R Z7731 u64 64) u92 92) u128 128),Z1042⟩,⟨Z1818,Z5225,Z1818,Z1818⟩,⟨Z2645,Z5810,Z2645,Z2645⟩⟩,⟨⟨Z244,Z3635,Z7048,Z244⟩,⟨Z1236,Z4808,Z1236,Z1236⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z5349 u84 84),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2786,Z6092,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z441 65),Z3877,(R (R Z7226 u64 64) u128 128),(R u65 Z441 65)⟩,⟨(R Z1410 u92 92),(R (R Z5071 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5477,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2975,(R Z6358 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4177 u14 14) u78 78),(R Z7569 u24 24),(R u80 Z758 80)⟩,⟨(R u29 Z1567 29),(R (R Z5141 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2499 49),Z5644,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u44 Z3072 44),Z6552,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,(R Z6836 u92 92),(R u65 Z70 65)⟩,⟨(R Z1118 u24 24),Z4664,(R (R Z7796 u64 64) u128 128),(R Z1118 u24 24)⟩,⟨Z1854,Z5257,Z1854,Z1854⟩,⟨(R Z2677 u84 84),Z5851,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z294 u78 78),Z3679,Z7085,(R Z294 u78 78)⟩,⟨(R u93 Z1287 93),Z4837,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2147 44),(R Z5377 u84 84),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u103 Z2821 103),Z6136,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z505,Z4016,(R (R Z7291 u64 64) u128 128),Z505⟩,⟨(R Z1439 u12 12),(R (R Z5088 u14 14) u78 78),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2317 109),Z5516,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,Z6414,Z2994,Z2994⟩⟩,⟨⟨Z883,Z4252,Z7602,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5159 u14 14) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z5689,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3175,(R (R Z6600 u64 64) u128 128),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,(R Z6906 u92 92),(R u65 Z117 65)⟩,⟨Z1146,(R (R Z4754 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z1947 u40 40),Z5295,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2745,(R Z5982 u24 24),Z2745,Z2745⟩⟩,⟨⟨(R u103 Z341 103),Z3769,(R Z7112 u24 24),(R u103 Z341 103)⟩,⟨Z1343,Z4872,Z1343,Z1343⟩,⟨Z2187,(R Z5403 u84 84),Z2187,Z2187⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z6190 u92 92),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4138 u14 14) u78 78),(R Z7489 u24 24),(R u76 Z543 76)⟩,⟨(R u93 Z1490 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z5554,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3026,(R Z6460 u24 24),Z3026,Z3026⟩⟩,⟨⟨(R Z931 u84 84),(R Z4310 u84 84),(R Z7643 u24 24),(R Z931 u84 84)⟩,⟨Z1723,(R (R Z5182 u14 14) u78 78),Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z5723,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3233 u64 64),Z6696,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R (R Z6763 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z992,Z4458,(R Z7699 u92 92),Z992⟩,⟨(R Z1786 u39 39),(R Z5205 u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2605 113),Z5775,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3595,(R Z6989 u92 92),(R u76 Z172 76)⟩,⟨Z1186,(R Z4792 u84 84),Z1186,Z1186⟩,⟨(R u103 Z2015 103),(R Z5328 u84 84),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2774,(R Z6053 u24 24),Z2774,Z2774⟩⟩,⟨⟨(R u80 Z390 80),Z3847,(R (R Z7162 u64 64) u128 128),(R u80 Z390 80)⟩,⟨Z1382,(R (R Z5058 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2241,Z5449,Z2241,Z2241⟩,⟨Z2946,(R Z6252 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4165 u14 14) u78 78),Z7527,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5127 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z5613,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3050,(R Z6518 u92 92),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,Z6813,(R u1 Z42 1)⟩,⟨Z1065,Z4585,(R (R Z7740 u64 64) u128 128),Z1065⟩,⟨(R u44 Z1826 44),Z5231,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2649,Z5816,Z2649,Z2649⟩⟩,⟨⟨Z257,Z3642,Z7054,Z257⟩,⟨Z1247,Z4813,Z1247,Z1247⟩,⟨(R u104 Z2069 104),(R Z5356 u84 84),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2796,Z6104,Z2796,Z2796⟩⟩,⟨⟨Z455,Z3881,(R Z7238 u92 92),Z455⟩,⟨Z1415,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1415,Z1415⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5490,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2982,Z6378,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4182 u14 14) u78 78),(R Z7576 u24 24),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1581 93),(R (R Z5145 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z5658,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6564,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R (R Z6847 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1124,Z4680,(R (R Z7842 u64 64) u128 128),Z1124⟩,⟨(R u104 Z1863 104),Z5272,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2682 49),Z5865,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3733,(R Z7095 u24 24),(R Z299 u78 78)⟩,⟨Z1307,Z4850,Z1307,Z1307⟩,⟨(R u44 Z2152 44),(R Z5381 u84 84),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2828,Z6152,Z2828,Z2828⟩⟩,⟨⟨Z525,(R (R Z4123 u14 14) u78 78),Z7323,Z525⟩,⟨(R u29 Z1471 29),(R (R Z5092 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),Z5527,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2998,Z6430,Z2998,Z2998⟩⟩,⟨⟨Z897,(R Z4266 u84 84),(R (R Z7622 u64 64) u128 128),Z897⟩,⟨(R u80 Z1640 80),(R (R Z5163 u14 14) u78 78),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2525 49),Z5699,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3181 u64 64),Z6664,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3531,(R Z6948 u92 92),(R u65 Z127 65)⟩,⟨Z1164,(R (R Z4758 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u104 Z1961 104),Z5302,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2749,Z5990,Z2749,Z2749⟩⟩,⟨⟨(R u103 Z345 103),Z3797,(R (R (R Z7117 u24 24) u64 64) u128 128),(R u103 Z345 103)⟩,⟨Z1353,Z4885,Z1353,Z1353⟩,⟨(R u44 Z2198 44),(R Z5410 u84 84),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u104 Z2872 104),Z6210,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4143 u14 14) u78 78),Z7495,(R u76 Z547 76)⟩,⟨(R u93 Z1494 93),(R (R Z5110 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),Z5574,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3031,(R Z6478 u24 24),Z3031,Z3031⟩⟩,⟨⟨Z941,Z4332,(R Z7654 u24 24),Z941⟩,⟨Z1736,(R (R Z5186 u14 14) u78 78),Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z5736,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3254,(R (R Z6710 u64 64) u128 128),Z3254,Z3254⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3261 u128 128),Z6725,(R u1 Z5 1)⟩,⟨Z960,Z4356,(R Z7674 u24 24),Z960⟩,⟨Z1754,(R (R Z5191 u14 14) u78 78),Z1754,Z1754⟩,⟨(R u49 Z2578 49),Z5748,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z141,Z3564,(R Z6960 u92 92),Z141⟩,⟨(R Z1171 u24 24),(R (R Z4764 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u104 Z1966 104),Z5307,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2757,Z6010,Z2757,Z2757⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3814,(R Z7126 u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨Z1358,Z4892,Z1358,Z1358⟩,⟨Z2229,(R Z5415 u84 84),Z2229,Z2229⟩,⟨(R u104 Z2882 104),Z6220,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z555,(R (R Z4149 u14 14) u78 78),(R Z7503 u24 24),Z555⟩,⟨(R u93 Z1499 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),Z5585,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3037,(R (R (R Z6490 u24 24) u64 64) u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,Z6793,(R u65 Z30 65)⟩,⟨Z1003,Z4500,(R (R (R Z7704 u64 64) u92 92) u128 128),Z1003⟩,⟨(R u103 Z1796 103),Z5212,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),Z5786,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3616,(R (R Z7026 u64 64) u128 128),(R Z190 u84 84)⟩,⟨Z1197,(R Z4798 u84 84),Z1197,Z1197⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z5337 u84 84),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2779,Z6068,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z396 80),Z3861,Z7205,(R u80 Z396 80)⟩,⟨Z1402,(R (R Z5063 u14 14) u78 78),Z1402,Z1402⟩,⟨(R u44 Z2248 44),Z5460,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2965,Z6276,Z2965,Z2965⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4170 u14 14) u78 78),Z7552,(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5133 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5633,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3056,(R (R (R Z6529 u64 64) u92 92) u128 128),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3418,(R Z6823 u24 24),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z4602,(R (R Z7768 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1834,Z5242,Z1834,Z1834⟩,⟨Z2659,Z5844,Z2659,Z2659⟩⟩,⟨⟨(R Z272 u14 14),Z3651,Z7059,(R Z272 u14 14)⟩,⟨(R Z1253 u84 84),Z4819,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u109 Z2115 109),(R Z5362 u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2813 u39 39),(R Z6122 u24 24),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3886,Z7248,(R (R Z485 u12 12) u14 14)⟩,⟨Z1424,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1424,Z1424⟩,⟨(R u45 Z2304 45),Z5498,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2987,(R Z6402 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4188 u14 14) u78 78),Z7588,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z5667,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6580,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,Z6875,(R u1 Z100 1)⟩,⟨Z1135,Z4704,Z1135,Z1135⟩,⟨(R u109 Z1906 109),Z5278,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z5935,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3759,Z7102,(R Z323 u39 39)⟩,⟨Z1323,Z4861,Z1323,Z1323⟩,⟨Z2179,(R Z5388 u84 84),Z2179,Z2179⟩,⟨(R u103 Z2833 103),(R (R Z6168 u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4131 u14 14) u78 78),(R (R (R Z7342 u24 24) u64 64) u128 128),(R Z535 u12 12)⟩,⟨(R u29 Z1483 29),(R (R Z5098 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),Z5535,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3006,(R (R Z6449 u24 24) u92 92),Z3006,Z3006⟩⟩,⟨⟨Z907,(R Z4285 u84 84),(R (R Z7634 u24 24) u92 92),Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5175 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z5712,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3205 u128 128),Z6676,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,Z6735,(R u1 Z18 1)⟩,⟨Z981,Z4416,(R Z7683 u24 24),Z981⟩,⟨Z1758,(R Z5195 u84 84),Z1758,Z1758⟩,⟨(R u49 Z2588 49),Z5760,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z160,Z3577,(R Z6972 u24 24),Z160⟩,⟨Z1177,Z4770,Z1177,Z1177⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z5318 u84 84),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2764,Z6024,Z2764,Z2764⟩⟩,⟨⟨(R u80 Z381 80),Z3823,Z7139,(R u80 Z381 80)⟩,⟨Z1368,Z4898,Z1368,Z1368⟩,⟨Z2233,Z5433,Z2233,Z2233⟩,⟨(R u113 Z2921 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4154 u14 14) u78 78),(R Z7512 u92 92),(R u76 Z593 76)⟩,⟨(R u29 Z1504 29),(R (R Z5120 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z5601,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3043,(R Z6496 u92 92),Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z35,Z3357,Z6801,Z35⟩,⟨(R Z1010 u24 24),Z4553,(R (R (R Z7726 u64 64) u92 92) u128 128),(R Z1010 u24 24)⟩,⟨(R u103 Z1809 103),Z5219,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2640,Z5800,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R Z7041 u24 24),(R u65 Z221 65)⟩,⟨Z1229,Z4804,Z1229,Z1229⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5343 u84 84),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2783,Z6084,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R Z7216 u92 92),(R u1 Z408 1)⟩,⟨(R Z1407 u92 92),(R (R Z5068 u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 Z2256 44),Z5470,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2970,(R (R Z6292 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z750,(R (R Z4174 u14 14) u78 78),(R (R Z7565 u64 64) u128 128),Z750⟩,⟨(R u29 Z1564 29),(R (R Z5137 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),Z5638,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u44 Z3066 44),Z6546,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3428,(R (R (R Z6828 u24 24) u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1114,Z4620,(R (R Z7790 u64 64) u128 128),Z1114⟩,⟨Z1848,Z5253,Z1848,Z1848⟩,⟨Z2671,Z5848,Z2671,Z2671⟩⟩,⟨⟨Z285,Z3672,Z7082,Z285⟩,⟨(R u29 Z1261 29),Z4831,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2133,(R Z5373 u84 84),Z2133,Z2133⟩,⟨Z2818,Z6130,Z2818,Z2818⟩⟩,⟨⟨(R u76 Z499 76),Z3990,(R (R Z7264 u64 64) u128 128),(R u76 Z499 76)⟩,⟨(R Z1436 u12 12),(R (R (R Z5085 u14 14) u78 78) u84 84),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u109 Z2314 109),Z5504,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,(R Z6408 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4236,Z7599,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R (R Z5155 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z5671,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6588,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3512,Z6888,(R u1 Z104 1)⟩,⟨Z1143,(R (R Z4751 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1931,Z5292,Z1931,Z1931⟩,⟨Z2736,Z5974,Z2736,Z2736⟩⟩,⟨⟨Z332,Z3764,(R (R Z7107 u24 24) u92 92),Z332⟩,⟨Z1330,Z4866,Z1330,Z1330⟩,⟨(R Z2184 u108 108),(R Z5400 u84 84),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z2863 u24 24) u40 40),Z6184,(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4135 u14 14) u78 78),(R (R Z7361 u64 64) u128 128),(R u76 Z539 76)⟩,⟨(R u93 Z1487 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z5541,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3017,(R Z6454 u24 24),Z3017,Z3017⟩⟩,⟨⟨Z928,(R Z4296 u84 84),(R (R Z7640 u24 24) u92 92),Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5179 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z5720,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3209,(R (R Z6688 u64 64) u128 128),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R (R Z6747 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z986 u84 84),Z4430,(R Z7691 u92 92),(R Z986 u84 84)⟩,⟨Z1762,(R Z5201 u84 84),Z1762,Z1762⟩,⟨(R u113 Z2602 113),Z5772,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3589,(R (R (R Z6981 u24 24) u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1181,(R Z4785 u84 84),Z1181,Z1181⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5323 u84 84),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2771,Z6036,Z2771,Z2771⟩⟩,⟨⟨(R u80 Z387 80),Z3830,Z7143,(R u80 Z387 80)⟩,⟨Z1375,Z4902,Z1375,Z1375⟩,⟨(R Z2238 u108 108),Z5441,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2934 113),(R Z6246 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R (R Z4162 u14 14) u78 78),(R Z7519 u92 92),Z618⟩,⟨(R u93 Z1527 93),(R (R Z5124 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),Z5608,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3047,(R Z6512 u92 92),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3385,Z6808,(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),Z4568,(R (R (R Z7732 u64 64) u92 92) u128 128),(R u29 Z1044 29)⟩,⟨(R u44 Z1820 44),Z5228,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2646,Z5811,Z2646,Z2646⟩⟩,⟨⟨Z247,Z3637,Z7049,Z247⟩,⟨Z1237,Z4809,Z1237,Z1237⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z5350 u84 84),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2787,(R (R Z6098 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R (R Z7227 u24 24) u92 92),(R u65 Z446 65)⟩,⟨(R Z1411 u92 92),(R (R Z5072 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5480,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2976,Z6362,Z2976,Z2976⟩⟩,⟨⟨Z776,(R (R Z4178 u14 14) u78 78),(R Z7572 u24 24),Z776⟩,⟨(R u29 Z1568 29),(R (R Z5142 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z5645,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3074 u64 64),Z6554,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,(R (R (R Z6838 u64 64) u92 92) u128 128),(R u65 Z71 65)⟩,⟨(R Z1119 u24 24),Z4668,Z7833,(R Z1119 u24 24)⟩,⟨(R u104 Z1856 104),Z5265,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2678 u84 84),Z5855,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z295 u78 78),Z3716,Z7086,(R Z295 u78 78)⟩,⟨(R u93 Z1292 93),Z4842,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2149 44),(R Z5378 u84 84),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2822,Z6146,Z2822,Z2822⟩⟩,⟨⟨(R Z510 u78 78),Z4030,Z7310,(R Z510 u78 78)⟩,⟨(R u29 Z1468 29),(R (R Z5089 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z5521,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2995,Z6416,Z2995,Z2995⟩⟩,⟨⟨Z894,(R Z4254 u84 84),Z7603,Z894⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5160 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2522,Z5690,Z2522,Z2522⟩,⟨Z3176,Z6654,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3527,Z6911,(R u65 Z118 65)⟩,⟨Z1147,(R (R Z4755 u14 14) u78 78),Z1147,Z1147⟩,⟨(R Z1948 u40 40),Z5297,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2746,(R Z5984 u24 24),Z2746,Z2746⟩⟩,⟨⟨(R u103 Z342 103),Z3773,(R Z7113 u24 24),(R u103 Z342 103)⟩,⟨Z1350,Z4873,Z1350,Z1350⟩,⟨(R Z2188 u108 108),(R Z5404 u84 84),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2867,(R Z6192 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4139 u14 14) u78 78),(R Z7490 u92 92),(R u76 Z544 76)⟩,⟨(R u93 Z1491 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z5567,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3028,(R Z6470 u24 24),Z3028,Z3028⟩⟩,⟨⟨(R Z932 u84 84),(R Z4312 u84 84),(R Z7646 u24 24),(R Z932 u84 84)⟩,⟨Z1733,(R (R Z5183 u14 14) u78 78),Z1733,Z1733⟩,⟨(R u113 Z2554 113),Z5732,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3234 u64 64),(R (R Z6700 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,Z6766,(R u65 Z26 65)⟩,⟨Z993,Z4466,(R Z7700 u92 92),Z993⟩,⟨(R Z1787 u39 39),(R Z5206 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2612 113),Z5776,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3596,(R (R (R Z6991 u64 64) u92 92) u128 128),(R u76 Z176 76)⟩,⟨Z1190,(R Z4793 u84 84),Z1190,Z1190⟩,⟨(R u103 Z2016 103),(R Z5330 u84 84),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2775,(R Z6054 u24 24),Z2775,Z2775⟩⟩,⟨⟨Z391,Z3848,(R (R Z7166 u64 64) u128 128),Z391⟩,⟨Z1383,(R (R Z5059 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u44 Z2243 44),Z5451,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2953,Z6256,Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4166 u14 14) u78 78),(R (R Z7530 u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5128 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5614,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3051,(R Z6520 u92 92),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,Z6815,(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z4587,(R (R Z7758 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨(R u44 Z1827 44),Z5232,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2651,Z5839,Z2651,Z2651⟩⟩,⟨⟨Z259,Z3644,Z7055,Z259⟩,⟨(R Z1248 u84 84),Z4814,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u104 Z2075 104),(R Z5358 u84 84),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2802,Z6106,Z2802,Z2802⟩⟩,⟨⟨Z459,Z3882,(R Z7239 u92 92),Z459⟩,⟨Z1417,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1417,Z1417⟩,⟨(R u45 Z2297 45),Z5491,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2983,Z6382,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4183 u14 14) u78 78),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1582 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z5659,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R Z6566 u64 64) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,Z6853,(R u1 Z90 1)⟩,⟨Z1125,Z4688,(R (R Z7847 u64 64) u128 128),Z1125⟩,⟨(R Z1868 u108 108),Z5273,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2688 49),Z5866,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z300,Z3735,(R Z7096 u92 92),Z300⟩,⟨Z1309,Z4855,Z1309,Z1309⟩,⟨Z2156,(R Z5383 u84 84),Z2156,Z2156⟩,⟨(R u103 Z2829 103),Z6154,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z528,(R (R Z4124 u14 14) u78 78),(R (R Z7331 u64 64) u128 128),Z528⟩,⟨(R u29 Z1472 29),(R (R Z5093 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),Z5529,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,Z6432,Z2999,Z2999⟩⟩,⟨⟨Z900,(R Z4270 u84 84),(R (R Z7626 u64 64) u128 128),Z900⟩,⟨(R u80 Z1646 80),(R (R Z5164 u14 14) u78 78),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2526 49),Z5700,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3182 u64 64),Z6668,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3534,Z6949,(R u65 Z128 65)⟩,⟨Z1167,(R (R Z4759 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u104 Z1962 104),Z5303,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2750,Z5992,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z346 103),Z3799,(R Z7118 u92 92),(R u103 Z346 103)⟩,⟨(R Z1354 u92 92),Z4886,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2199 44),(R Z5411 u84 84),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2873,Z6212,Z2873,Z2873⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4144 u14 14) u78 78),Z7496,(R u76 Z548 76)⟩,⟨(R u93 Z1495 93),(R (R Z5111 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),Z5577,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3032,(R Z6480 u24 24),Z3032,Z3032⟩⟩,⟨⟨Z942,Z4334,(R Z7655 u24 24),Z942⟩,⟨Z1737,(R (R Z5187 u14 14) u78 78),Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z5739,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3255,(R (R Z6712 u64 64) u128 128),Z3255,Z3255⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3263,Z6726,(R u1 Z9 1)⟩,⟨Z962,Z4364,(R Z7676 u24 24),Z962⟩,⟨Z1755,(R (R Z5192 u14 14) u78 78),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z5750,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z147,Z3566,Z6965,Z147⟩,⟨(R Z1172 u24 24),(R (R Z4765 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1967,Z5308,Z1967,Z1967⟩,⟨Z2759,Z6012,Z2759,Z2759⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3818,(R (R (R Z7127 u64 64) u92 92) u128 128),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1359 u92 92),Z4894,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2230,Z5419,Z2230,Z2230⟩,⟨(R u104 Z2885 104),Z6224,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z557,(R (R Z4150 u14 14) u78 78),(R Z7506 u24 24),Z557⟩,⟨Z1500,(R (R Z5116 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z5588,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3038,(R (R (R Z6491 u24 24) u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R Z6794 u24 24),(R u65 Z31 65)⟩,⟨Z1004,Z4510,(R Z7719 u92 92),Z1004⟩,⟨(R u103 Z1797 103),Z5213,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2617 113),Z5787,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,(R (R Z7030 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1198,Z4800,Z1198,Z1198⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5339 u84 84),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2780,Z6078,Z2780,Z2780⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3866,Z7206,(R u104 (R u80 Z397 80) 104)⟩,⟨Z1403,(R (R Z5064 u14 14) u78 78),Z1403,Z1403⟩,⟨(R u44 Z2250 44),Z5462,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2967,Z6280,Z2967,Z2967⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4171 u14 14) u78 78),(R (R Z7556 u64 64) u128 128),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5134 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5634,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R u44 Z3060 44),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3422,(R Z6824 u24 24),(R u65 Z64 65)⟩,⟨Z1091,Z4604,Z7783,Z1091⟩,⟨(R u44 Z1838 44),Z5244,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2662,Z5845,Z2662,Z2662⟩⟩,⟨⟨Z276,Z3661,Z7062,Z276⟩,⟨Z1254,Z4822,Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R Z5366 u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2815,(R Z6124 u24 24),Z2815,Z2815⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z3978 u14 14) u78 78),Z7261,(R u76 Z488 76)⟩,⟨Z1426,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1426,Z1426⟩,⟨(R u45 Z2305 45),Z5499,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2988,(R Z6404 u24 24),Z2988,Z2988⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4192 u84 84),Z7591,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z5668,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6582,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,(R (R Z6877 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1136,Z4716,Z1136,Z1136⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5280,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2720 113),Z5956,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3761,Z7103,(R Z326 u39 39)⟩,⟨Z1327,Z4862,Z1327,Z1327⟩,⟨Z2180,(R Z5389 u84 84),Z2180,Z2180⟩,⟨Z2835,Z6172,Z2835,Z2835⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4132 u14 14) u78 78),(R Z7344 u92 92),(R Z536 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5099 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z5536,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3009,(R (R Z6450 u24 24) u92 92),Z3009,Z3009⟩⟩,⟨⟨Z908,(R Z4288 u84 84),(R (R Z7637 u24 24) u92 92),Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5176 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z5713,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3206 u128 128),Z6678,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,(R Z6736 u24 24),(R u65 Z19 65)⟩,⟨(R Z983 u84 84),Z4418,(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z983 u84 84)⟩,⟨Z1759,(R Z5196 u84 84),Z1759,Z1759⟩,⟨(R u49 Z2589 49),Z5768,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3581,(R Z6976 u24 24),(R Z162 u12 12)⟩,⟨Z1178,Z4773,Z1178,Z1178⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5320 u84 84),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2768,(R (R Z6026 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z382,Z3826,Z7140,Z382⟩,⟨Z1369,Z4899,Z1369,Z1369⟩,⟨Z2235,Z5434,Z2235,Z2235⟩,⟨(R u113 Z2927 113),Z6238,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4155 u14 14) u78 78),(R Z7513 u92 92),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),Z5603,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3044,(R Z6498 u92 92),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,(R (R Z6805 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R Z1011 u24 24),Z4556,(R (R (R Z7729 u64 64) u92 92) u128 128),(R Z1011 u24 24)⟩,⟨(R u103 Z1810 103),Z5220,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2642,Z5801,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R Z7042 u92 92),(R u65 Z227 65)⟩,⟨Z1230,Z4806,Z1230,Z1230⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5345 u84 84),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2784,Z6086,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z420 1),Z3875,Z7217,(R u1 Z420 1)⟩,⟨(R Z1408 u92 92),(R (R Z5069 u14 14) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 Z2259 44),Z5472,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2972,Z6350,Z2972,Z2972⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4175 u14 14) u78 78),(R (R Z7567 u24 24) u92 92),(R u80 Z755 80)⟩,⟨(R u29 Z1565 29),(R (R Z5138 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2494 49),Z5641,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3067,Z6548,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3460,(R Z6833 u92 92),(R u65 Z68 65)⟩,⟨(R Z1116 u24 24),Z4650,Z7792,(R Z1116 u24 24)⟩,⟨(R u104 Z1850 104),Z5255,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2675,Z5849,Z2675,Z2675⟩⟩,⟨⟨Z289,Z3675,(R Z7083 u24 24),Z289⟩,⟨(R u93 Z1281 93),Z4834,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R Z5375 u84 84),Z2136,Z2136⟩,⟨(R u103 Z2819 103),Z6132,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u76 Z500 76),Z4010,Z7278,(R u76 Z500 76)⟩,⟨(R Z1437 u12 12),(R (R (R Z5086 u14 14) u78 78) u84 84),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2315 109),Z5505,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,Z6410,Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4240,Z7600,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5156 u14 14) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2518 113),Z5675,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6596,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,(R Z6890 u92 92),(R u65 Z115 65)⟩,⟨Z1144,(R (R (R Z4752 u14 14) u78 78) u84 84),Z1144,Z1144⟩,⟨Z1943,Z5293,Z1943,Z1943⟩,⟨Z2742,Z5978,Z2742,Z2742⟩⟩,⟨⟨(R u103 Z336 103),Z3765,(R Z7108 u24 24),(R u103 Z336 103)⟩,⟨Z1341,Z4867,Z1341,Z1341⟩,⟨(R Z2185 u108 108),(R Z5401 u84 84),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z6186 u24 24),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4136 u14 14) u78 78),(R (R Z7369 u64 64) u128 128),(R u76 Z541 76)⟩,⟨(R u93 Z1488 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z5544,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3018,(R Z6456 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z929,(R Z4300 u84 84),(R (R Z7641 u24 24) u92 92),Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5180 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z5721,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3211,Z6692,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R Z6752 u24 24),(R u65 Z23 65)⟩,⟨Z988,Z4444,(R Z7694 u92 92),Z988⟩,⟨Z1763,(R Z5203 u84 84),Z1763,Z1763⟩,⟨(R u113 Z2603 113),Z5773,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3591,(R Z6982 u92 92),(R Z166 u12 12)⟩,⟨Z1182,(R Z4787 u84 84),Z1182,Z1182⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5325 u84 84),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2772,Z6046,Z2772,Z2772⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3832,Z7158,(R u104 (R u80 Z388 80) 104)⟩,⟨Z1376,Z4903,Z1376,Z1376⟩,⟨(R Z2239 u108 108),Z5442,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2939 113),(R Z6248 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4163 u14 14) u78 78),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5610,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3048,(R Z6514 u92 92),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,Z6809,(R u1 Z40 1)⟩,⟨(R u29 Z1050 29),Z4576,Z7735,(R u29 Z1050 29)⟩,⟨Z1821,Z5229,Z1821,Z1821⟩,⟨Z2647,Z5812,Z2647,Z2647⟩⟩,⟨⟨Z250,Z3639,Z7050,Z250⟩,⟨Z1241,Z4810,Z1241,Z1241⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z5352 u84 84),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2789,(R (R Z6100 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R Z7229 u24 24),(R u65 Z447 65)⟩,⟨Z1412,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1412,Z1412⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5488,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2978,Z6366,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4179 u14 14) u78 78),(R Z7573 u24 24),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1569 29),(R (R Z5143 u14 14) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z5646,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3080,Z6556,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z87,Z3465,Z6843,Z87⟩,⟨(R Z1121 u24 24),Z4672,Z7834,(R Z1121 u24 24)⟩,⟨(R u104 Z1857 104),Z5270,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2679 u84 84),Z5861,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z296,Z3726,Z7089,Z296⟩,⟨(R u93 Z1293 93),Z4843,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2150 44),(R Z5379 u84 84),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u103 Z2823 103),Z6148,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z512,Z4044,(R (R Z7319 u64 64) u128 128),Z512⟩,⟨(R u29 Z1469 29),(R (R Z5090 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z5525,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2996,Z6426,Z2996,Z2996⟩⟩,⟨⟨Z895,(R Z4258 u84 84),(R (R Z7604 u64 64) u128 128),Z895⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5161 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z5691,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3179 u64 64),Z6656,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,Z6946,(R u65 Z125 65)⟩,⟨Z1148,(R (R Z4756 u14 14) u78 78),Z1148,Z1148⟩,⟨(R Z1950 u40 40),Z5298,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2747,(R Z5986 u92 92),Z2747,Z2747⟩⟩,⟨⟨Z343,Z3793,(R Z7114 u24 24),Z343⟩,⟨Z1351,Z4874,Z1351,Z1351⟩,⟨Z2189,(R Z5408 u84 84),Z2189,Z2189⟩,⟨(R u104 Z2869 104),Z6196,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4140 u14 14) u78 78),Z7491,(R u76 Z545 76)⟩,⟨(R u93 Z1492 93),(R (R Z5108 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),Z5569,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3029,(R Z6472 u24 24),Z3029,Z3029⟩⟩,⟨⟨(R Z933 u84 84),Z4314,(R Z7647 u24 24),(R Z933 u84 84)⟩,⟨Z1734,(R (R Z5184 u14 14) u78 78),Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z5734,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3235 u64 64),Z6704,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,Z6770,(R u65 Z27 65)⟩,⟨Z997,Z4470,(R Z7701 u92 92),Z997⟩,⟨(R Z1788 u39 39),(R Z5207 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2613 113),Z5777,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3613,(R (R Z7000 u64 64) u128 128),(R u76 Z178 76)⟩,⟨Z1193,(R Z4794 u84 84),Z1193,Z1193⟩,⟨(R u103 Z2021 103),(R Z5333 u84 84),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2776,(R Z6055 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R u104 Z392 104),Z3854,Z7168,(R u104 Z392 104)⟩,⟨Z1386,(R (R Z5060 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u44 Z2244 44),Z5452,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2958,Z6260,Z2958,Z2958⟩⟩,⟨⟨Z724,(R (R Z4167 u14 14) u78 78),Z7535,Z724⟩,⟨(R u93 Z1535 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5615,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3052,(R Z6524 u92 92),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R (R Z6817 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z4588,(R (R Z7762 u64 64) u128 128),(R u93 Z1076 93)⟩,⟨Z1828,Z5234,Z1828,Z1828⟩,⟨Z2652,Z5840,Z2652,Z2652⟩⟩,⟨⟨Z260,Z3645,(R Z7056 u24 24),Z260⟩,⟨(R Z1250 u84 84),Z4815,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u104 Z2076 104),(R Z5359 u84 84),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2805,Z6108,Z2805,Z2805⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3883,(R Z7242 u92 92),(R (R Z481 u12 12) u14 14)⟩,⟨Z1418,(R (R (R Z5077 u14 14) u78 78) u84 84),Z1418,Z1418⟩,⟨(R u45 Z2299 45),Z5492,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2984,Z6386,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4184 u14 14) u78 78),(R Z7579 u92 92),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1583 93),(R (R Z5147 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),Z5661,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z6567 u64 64) u128 128),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R (R Z6855 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1132,Z4694,(R (R Z7848 u64 64) u128 128),Z1132⟩,⟨(R Z1894 u39 39),Z5274,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2708 113),Z5868,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z302,Z3739,Z7097,Z302⟩,⟨Z1316,Z4856,Z1316,Z1316⟩,⟨Z2170,(R Z5384 u84 84),Z2170,Z2170⟩,⟨(R u103 Z2830 103),Z6156,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z530,(R (R (R Z4126 u14 14) u78 78) u84 84),(R (R Z7332 u24 24) u92 92),Z530⟩,⟨(R u29 Z1473 29),(R (R Z5095 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z5531,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3000,Z6440,Z3000,Z3000⟩⟩,⟨⟨Z901,(R Z4276 u84 84),(R (R Z7631 u64 64) u128 128),Z901⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5172 u14 14) u78 78),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u49 Z2527 49),Z5701,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3183,(R (R Z6670 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,Z6954,(R u65 Z129 65)⟩,⟨Z1168,(R (R Z4761 u14 14) u78 78),Z1168,Z1168⟩,⟨(R u104 Z1963 104),Z5304,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2751,Z5996,Z2751,Z2751⟩⟩,⟨⟨Z347,Z3800,(R Z7119 u92 92),Z347⟩,⟨(R Z1355 u92 92),Z4887,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2205,(R Z5412 u84 84),Z2205,Z2205⟩,⟨(R u104 Z2876 104),Z6214,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z550,(R (R Z4146 u14 14) u78 78),(R (R Z7500 u64 64) u128 128),Z550⟩,⟨(R u93 Z1496 93),(R (R Z5112 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z5578,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3033,(R Z6484 u24 24),Z3033,Z3033⟩⟩,⟨⟨Z943,Z4336,(R Z7656 u24 24),Z943⟩,⟨Z1749,(R (R Z5188 u14 14) u78 78),Z1749,Z1749⟩,⟨Z2575,Z5741,Z2575,Z2575⟩,⟨(R Z3258 u128 128),Z6718,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R (R Z6730 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z979,Z4366,(R (R (R Z7677 u24 24) u64 64) u128 128),Z979⟩,⟨Z1756,(R Z5193 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2586 49),Z5754,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z148,Z3572,(R (R Z6970 u64 64) u128 128),Z148⟩,⟨(R Z1173 u24 24),(R (R Z4766 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1975,Z5311,Z1975,Z1975⟩,⟨Z2762,Z6016,Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3820,Z7128,(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1360,Z4895,Z1360,Z1360⟩,⟨Z2231,Z5426,Z2231,Z2231⟩,⟨(R Z2888 u128 128),Z6228,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z564,(R (R Z4151 u14 14) u78 78),(R Z7507 u24 24),Z564⟩,⟨(R u29 Z1501 29),(R (R Z5117 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z5593,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3041,(R (R (R Z6492 u24 24) u64 64) u128 128),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R Z6795 u92 92),(R u65 Z32 65)⟩,⟨Z1005,Z4512,(R (R (R Z7722 u64 64) u92 92) u128 128),Z1005⟩,⟨Z1799,Z5217,Z1799,Z1799⟩,⟨Z2628,Z5788,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z200 1),Z3618,Z7039,(R u1 Z200 1)⟩,⟨Z1199,Z4802,Z1199,Z1199⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z5340 u84 84),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2781,Z6080,Z2781,Z2781⟩⟩,⟨⟨(R u104 Z398 104),Z3868,(R (R Z7214 u64 64) u128 128),(R u104 Z398 104)⟩,⟨Z1404,(R (R Z5066 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u44 Z2253 44),Z5466,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2968,Z6284,Z2968,Z2968⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4172 u14 14) u78 78),(R (R Z7560 u64 64) u128 128),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5135 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5635,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3061,(R (R (R Z6532 u64 64) u92 92) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3424,(R Z6825 u24 24),(R u65 Z65 65)⟩,⟨Z1095,Z4608,Z7785,Z1095⟩,⟨(R u104 Z1845 104),Z5248,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2665,Z5846,Z2665,Z2665⟩⟩,⟨⟨Z277,Z3668,Z7064,Z277⟩,⟨(R u29 Z1255 29),Z4825,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R Z5368 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2816 103),(R Z6126 u92 92),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z3979 u14 14) u78 78),Z7262,(R u76 Z489 76)⟩,⟨Z1428,(R (R (R Z5083 u14 14) u78 78) u84 84),Z1428,Z1428⟩,⟨(R u45 Z2312 45),Z5500,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2989,(R Z6405 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4232,Z7594,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5153 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z5669,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6584,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R (R Z6882 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1137,Z4720,Z1137,Z1137⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5281,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,Z5964,Z2731,Z2731⟩⟩,⟨⟨Z329,Z3762,Z7105,Z329⟩,⟨Z1328,Z4864,Z1328,Z1328⟩,⟨Z2182,(R Z5397 u84 84),Z2182,Z2182⟩,⟨Z2840,Z6178,Z2840,Z2840⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4133 u14 14) u78 78),(R Z7351 u92 92),(R Z537 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z5537,Z2329,Z2329⟩,⟨Z3011,(R (R Z6451 u24 24) u92 92),Z3011,Z3011⟩⟩,⟨⟨Z926,(R Z4292 u84 84),(R (R Z7638 u24 24) u92 92),Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5177 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z5714,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3207 u128 128),Z6680,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,(R Z6737 u92 92),(R u65 Z20 65)⟩,⟨(R Z984 u84 84),Z4422,(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z984 u84 84)⟩,⟨Z1760,(R Z5198 u84 84),Z1760,Z1760⟩,⟨(R u49 Z2590 49),Z5770,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3582,(R Z6977 u24 24),(R Z163 u12 12)⟩,⟨Z1179,Z4780,Z1179,Z1179⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5321 u84 84),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2769,(R (R Z6028 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z384 80),Z3827,Z7141,(R u80 Z384 80)⟩,⟨Z1370,Z4900,Z1370,Z1370⟩,⟨(R Z2236 u108 108),Z5436,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2928 113),Z6242,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4156 u14 14) u78 78),(R Z7516 u92 92),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5122 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),Z5605,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3045,(R Z6500 u92 92),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3378,(R Z6806 u24 24),(R u1 Z37 1)⟩,⟨(R Z1012 u24 24),Z4565,(R Z7730 u92 92),(R Z1012 u24 24)⟩,⟨Z1815,Z5223,Z1815,Z1815⟩,⟨Z2644,Z5803,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z232 65),Z3633,Z7044,(R u65 Z232 65)⟩,⟨Z1231,Z4807,Z1231,Z1231⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5347 u84 84),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2785,Z6088,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z421 1),Z3876,Z7218,(R u1 Z421 1)⟩,⟨(R Z1409 u92 92),(R (R Z5070 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u44 Z2263 44),Z5476,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2973,(R Z6354 u24 24),Z2973,Z2973⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4176 u14 14) u78 78),(R Z7568 u24 24),(R u80 Z757 80)⟩,⟨(R u29 Z1566 29),(R (R Z5139 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2496 49),Z5643,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u44 Z3068 44),Z6550,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,(R Z6834 u92 92),(R u65 Z69 65)⟩,⟨(R Z1117 u24 24),Z4652,(R (R Z7795 u64 64) u128 128),(R Z1117 u24 24)⟩,⟨(R u104 Z1851 104),Z5256,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2676 u84 84),Z5850,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z292,Z3677,(R Z7084 u92 92),Z292⟩,⟨(R u93 Z1286 93),Z4836,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2138 44),(R Z5376 u84 84),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2820,Z6134,Z2820,Z2820⟩⟩,⟨⟨(R u76 Z501 76),Z4012,(R (R Z7282 u64 64) u128 128),(R u76 Z501 76)⟩,⟨(R Z1438 u12 12),(R (R (R Z5087 u14 14) u78 78) u84 84),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2316 109),Z5508,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,Z6412,Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4248,Z7601,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5158 u14 14) u78 78),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z5676,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3158,(R (R Z6598 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,(R Z6905 u24 24),(R u65 Z116 65)⟩,⟨Z1145,(R (R Z4753 u14 14) u78 78),Z1145,Z1145⟩,⟨(R Z1945 u40 40),Z5294,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2743,Z5980,Z2743,Z2743⟩⟩,⟨⟨Z340,Z3767,(R Z7109 u24 24),Z340⟩,⟨Z1342,Z4869,Z1342,Z1342⟩,⟨(R Z2186 u108 108),(R Z5402 u84 84),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z6188 u24 24),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4137 u14 14) u78 78),(R (R Z7387 u64 64) u128 128),(R u76 Z542 76)⟩,⟨(R u93 Z1489 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z5546,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3023,(R Z6458 u24 24),Z3023,Z3023⟩⟩,⟨⟨(R Z930 u84 84),(R Z4308 u84 84),(R (R (R (R Z7642 u24 24) u64 64) u92 92) u128 128),(R Z930 u84 84)⟩,⟨Z1712,(R (R Z5181 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z5722,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3232 u64 64),Z6694,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,Z6759,(R u65 Z24 65)⟩,⟨Z991,Z4452,(R (R (R Z7696 u64 64) u92 92) u128 128),Z991⟩,⟨Z1765,(R Z5204 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z5774,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3594,(R Z6986 u92 92),(R Z167 u12 12)⟩,⟨Z1184,(R Z4789 u84 84),Z1184,Z1184⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5327 u84 84),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2773,Z6052,Z2773,Z2773⟩⟩,⟨⟨(R u104 Z389 104),Z3843,Z7161,(R u104 Z389 104)⟩,⟨Z1380,(R (R (R Z5057 u14 14) u78 78) u84 84),Z1380,Z1380⟩,⟨(R Z2240 u108 108),Z5447,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2942,(R Z6250 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4164 u14 14) u78 78),Z7526,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),(R (R Z5126 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2420 109),Z5611,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3049,(R Z6516 u92 92),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3393,Z6812,(R u1 Z41 1)⟩,⟨(R u29 Z1051 29),Z4584,Z7739,(R u29 Z1051 29)⟩,⟨Z1822,Z5230,Z1822,Z1822⟩,⟨Z2648,Z5813,Z2648,Z2648⟩⟩,⟨⟨Z251,Z3641,Z7051,Z251⟩,⟨Z1242,Z4811,Z1242,Z1242⟩,⟨(R u104 Z2068 104),(R Z5353 u84 84),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2792,Z6102,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R (R (R Z7237 u24 24) u64 64) u128 128),(R u65 Z452 65)⟩,⟨Z1414,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1414,Z1414⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5489,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2979,Z6368,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4180 u14 14) u78 78),(R Z7575 u24 24),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z5656,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6560,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z6845,Z88⟩,⟨Z1122,Z4676,(R (R Z7841 u64 64) u128 128),Z1122⟩,⟨Z1860,Z5271,Z1860,Z1860⟩,⟨(R Z2680 u84 84),Z5864,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z297 u78 78),Z3729,(R (R Z7094 u64 64) u128 128),(R Z297 u78 78)⟩,⟨Z1304,Z4847,Z1304,Z1304⟩,⟨(R u44 Z2151 44),(R Z5380 u84 84),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u103 Z2827 103),Z6150,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z524,(R (R Z4122 u14 14) u78 78),(R Z7320 u24 24),Z524⟩,⟨(R u29 Z1470 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z5526,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2997,Z6428,Z2997,Z2997⟩⟩,⟨⟨Z896,(R Z4262 u84 84),Z7618,Z896⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5162 u14 14) u78 78),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),Z5698,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3180 u64 64),Z6658,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3530,(R Z6947 u24 24),(R u65 Z126 65)⟩,⟨Z1161,(R (R Z4757 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u104 Z1954 104),Z5300,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2748,(R Z5988 u92 92),Z2748,Z2748⟩⟩,⟨⟨(R u103 Z344 103),Z3794,(R Z7116 u24 24),(R u103 Z344 103)⟩,⟨Z1352,Z4875,Z1352,Z1352⟩,⟨(R u44 Z2197 44),(R Z5409 u84 84),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2870,Z6200,Z2870,Z2870⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4142 u14 14) u78 78),Z7492,(R u76 Z546 76)⟩,⟨(R u93 Z1493 93),(R (R Z5109 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z5572,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3030,(R Z6474 u24 24),Z3030,Z3030⟩⟩,⟨⟨Z936,Z4316,(R (R (R Z7651 u24 24) u64 64) u128 128),Z936⟩,⟨Z1735,(R (R Z5185 u14 14) u78 78),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z5735,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3237,(R (R Z6708 u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3337,Z6774,(R u65 Z28 65)⟩,⟨Z998,Z4474,(R Z7702 u92 92),Z998⟩,⟨Z1789,Z5208,Z1789,Z1789⟩,⟨(R u113 Z2614 113),Z5778,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3614,(R (R Z7008 u64 64) u128 128),(R u76 Z182 76)⟩,⟨Z1195,(R Z4795 u84 84),Z1195,Z1195⟩,⟨(R u103 Z2022 103),(R Z5335 u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2777,(R Z6058 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3855,Z7178,(R u104 (R u80 Z394 80) 104)⟩,⟨Z1400,(R (R Z5061 u14 14) u78 78),Z1400,Z1400⟩,⟨(R u44 Z2245 44),Z5457,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2959,Z6272,Z2959,Z2959⟩⟩,⟨⟨Z741,(R (R Z4168 u14 14) u78 78),Z7537,Z741⟩,⟨(R Z1552 u78 78),(R (R Z5131 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2424 109),Z5616,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3054,(R Z6526 u92 92),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3413,(R (R Z6818 u24 24) u92 92),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z4596,(R (R Z7765 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨(R u44 Z1832 44),Z5235,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2653,Z5841,Z2653,Z2653⟩⟩,⟨⟨Z263,Z3647,(R Z7057 u92 92),Z263⟩,⟨Z1251,Z4816,Z1251,Z1251⟩,⟨(R u104 Z2082 104),(R Z5360 u84 84),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2809,Z6118,Z2809,Z2809⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3884,(R Z7246 u92 92),(R (R Z482 u12 12) u14 14)⟩,⟨Z1420,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1420,Z1420⟩,⟨(R u45 Z2300 45),Z5493,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2985,(R (R Z6398 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4186 u14 14) u78 78),(R Z7582 u92 92),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z5665,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R Z6568 u64 64) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,Z6869,(R u1 Z92 1)⟩,⟨Z1133,Z4696,(R (R Z7851 u64 64) u128 128),Z1133⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5275,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2713 113),Z5869,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z305,Z3756,Z7098,Z305⟩,⟨Z1321,Z4857,Z1321,Z1321⟩,⟨Z2171,(R Z5385 u84 84),Z2171,Z2171⟩,⟨Z2831,Z6160,Z2831,Z2831⟩⟩,⟨⟨Z531,(R (R (R Z4128 u14 14) u78 78) u84 84),(R Z7334 u24 24),Z531⟩,⟨(R u29 Z1474 29),(R (R Z5096 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),Z5532,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3004,(R (R Z6446 u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨Z905,(R Z4278 u84 84),(R (R Z7632 u64 64) u128 128),Z905⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5173 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z5708,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3201,(R (R Z6672 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3538,(R (R Z6958 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R Z1169 u24 24),(R (R Z4762 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 Z1964 104),Z5305,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2752,Z6006,Z2752,Z2752⟩⟩,⟨⟨Z353,Z3811,(R Z7122 u92 92),Z353⟩,⟨(R Z1356 u92 92),Z4888,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2209,(R Z5413 u84 84),Z2209,Z2209⟩,⟨(R u104 Z2878 104),Z6216,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z551,(R (R Z4147 u14 14) u78 78),(R (R Z7501 u24 24) u92 92),Z551⟩,⟨(R u93 Z1497 93),(R (R Z5113 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2381 u78 78),Z5579,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3034,(R Z6488 u24 24),Z3034,Z3034⟩⟩,⟨⟨Z945,Z4350,(R Z7657 u24 24),Z945⟩,⟨Z1750,(R (R Z5189 u14 14) u78 78),Z1750,Z1750⟩,⟨(R u49 Z2576 49),Z5743,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3259 u128 128),(R Z6719 u24 24),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39035 ok39035)
