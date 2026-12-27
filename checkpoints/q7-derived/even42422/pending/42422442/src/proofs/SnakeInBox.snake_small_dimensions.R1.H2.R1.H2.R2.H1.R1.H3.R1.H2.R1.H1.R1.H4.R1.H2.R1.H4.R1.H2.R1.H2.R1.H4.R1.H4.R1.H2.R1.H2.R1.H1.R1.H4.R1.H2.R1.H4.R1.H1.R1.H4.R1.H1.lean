import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s39385 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162391) (lf 7674584201973245181964) (lf 155653)) (node (lf 31337759301653) (lf 116561118134339) (lf 8781478931584518651940) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 7822230222052832739358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101255833) (lf 1130531059885998102) (lf 15101255833) (lf 15101255833))) (node (node (lf 7305658333200028598407) (lf 3227973) (lf 8707800029585975410702) (lf 7305658333200028598407)) (node (lf 10625473221738958618640) (lf 7526983229984559317008) (lf 8781695110963702595632) (lf 10625473221738958618640)) (node (lf 4094074909) (lf 7896017207143898185774) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 882802294390292528) (lf 1925349) (lf 1925349))) (node (node (lf 81604190059559036492267526) (lf 3342711) (lf 9003074038853966594068) (lf 81604190059559036492267526)) (node (lf 11745468587) (lf 7526983234382605828120) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 116561118134344) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 1130537662458789992) (lf 7315497005) (lf 7315497005))) (node (node (lf 29138736029715) (lf 918841536836894748) (lf 882796790993436704) (lf 29138736029715)) (node (lf 1450033) (lf 6715389547731715719196) (lf 1450033) (lf 1450033)) (node (lf 663625) (lf 1130500272888872972) (lf 663625) (lf 663625)) (node (lf 17114783987) (lf 7674593206973476683784) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1335435) (lf 3440927) (lf 6051198666989325418510) (lf 1335435)) (node (lf 101715094462601) (lf 17046241347) (lf 8781695104366632828964) (lf 101715094462601)) (node (lf 135802505322647) (lf 954849988058873886) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827037) (lf 114359611818016) (lf 1827037) (lf 1827037))) (node (node (lf 1138699) (lf 3490125) (lf 8781325800401094754324) (lf 1138699)) (node (lf 810742502000967812) (lf 1008901983706660880) (lf 8707800052675719594040) (lf 810742502000967812)) (node (lf 12953575599) (lf 954858784151896110) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 882806692436803640) (lf 7852597349) (lf 7852597349))) (node (node (lf 18143082831885) (lf 878288798419763216) (lf 7674584207470803320854) (lf 18143082831885)) (node (lf 97318390292645) (lf 864786796167675928) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 123159530078280) (lf 1679437) (lf 1679437)) (node (lf 139654017663206) (lf 6493893499862860808200) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117108525670547) (lf 107215269904414) (lf 891813885987192864) (lf 117108525670547)) (node (lf 105564995961004) (lf 864790094971043868) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309215443) (lf 738668406630473742) (lf 16309215443) (lf 16309215443)) (node (lf 2007273) (lf 8560117987306438590472) (lf 2007273) (lf 2007273)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 1062927584633028622) (lf 9463472261)) (node (lf 33537050976269) (lf 139652338729027) (lf 8560181054193896308774) (lf 33537050976269)) (node (lf 106115288719513) (lf 7895990184446622285868) (lf 106115288719513) (lf 106115288719513)) (node (lf 761941) (lf 882795697320525860) (lf 761941) (lf 761941))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 8781388850795878055956) (lf 80999653353768227677749252)) (node (lf 1035927981061849222) (lf 963875883037933584) (lf 9076734940747651481668) (lf 1035927981061849222)) (node (lf 106115490054320) (lf 954868686199095348) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369543845) (lf 1130512371275055172) (lf 15369543845) (lf 15369543845))) (node (node (lf 82209907429036952849072136) (lf 139647640952848) (lf 8781478923887937257494) (lf 82209907429036952849072136)) (node (lf 8707709976289488486540) (lf 7896026202248525037592) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301381) (lf 698140414741495816) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315726417) (lf 675614713043927048) (lf 7315726417) (lf 7315726417))) (node (node (lf 1237015) (lf 123156846370860) (lf 1071965570347876384) (lf 1237015)) (node (lf 31339638579221) (lf 918820090991411228) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443416773) (lf 1062934733740933134) (lf 16443416773) (lf 16443416773)) (node (lf 9408965512754617893054) (lf 9076689871766028861448) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543626759) (lf 3522869) (lf 7674593210272011567118) (lf 1543626759)) (node (lf 86440483642843358226989070) (lf 1143997877899690000) (lf 7674728336952530599984) (lf 86440483642843358226989070)) (node (lf 1548459) (lf 918828887084433452) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 1130511269750145062) (lf 17114603743) (lf 17114603743))) (node (node (lf 95118293049477) (lf 3285391) (lf 7674728321559367811092) (lf 95118293049477)) (node (lf 7046897701) (lf 6346382606463792283672) (lf 8707908152260916215888) (lf 7046897701)) (node (lf 1026937276964839618) (lf 139653010587700) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781959) (lf 1130537660177088582) (lf 16577781959) (lf 16577781959))) (node (node (lf 936845489248256136) (lf 123156242300952) (lf 8781695096670051434518) (lf 936845489248256136)) (node (lf 97318524510375) (lf 1144026465739309080) (lf 97318524510375) (lf 97318524510375)) (node (lf 7449747527) (lf 1130517864806744072) (lf 7449747527) (lf 7449747527)) (node (lf 16309182643) (lf 1044909887320227848) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834823) (lf 963869282075697204) (lf 7674593222366639472676) (lf 100615582834823)) (node (lf 134702591025301) (lf 774706002158518302) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577650899) (lf 1130531059751780372) (lf 16577650899) (lf 16577650899)) (node (lf 3211529) (lf 8707529812508821061644) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3375385) (lf 6789194529629104635916) (lf 548883)) (node (lf 18143619751945) (lf 117660831973462) (lf 8707745998485074772004) (lf 18143619751945)) (node (lf 101717107957927) (lf 7527091324072197799966) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745049) (lf 1130534358420930582) (lf 1745049) (lf 1745049))) (node (node (lf 40133852274697) (lf 3162439) (lf 8781695092272004923406) (lf 40133852274697)) (node (lf 319523) (lf 6420241635954756255760) (lf 9003074054247129382960) (lf 319523)) (node (lf 499741) (lf 819750794525327406) (lf 499741) (lf 499741)) (node (lf 1925351) (lf 936845489918836784) (lf 1925351) (lf 1925351))) (node (node (lf 96216999387271) (lf 3375485) (lf 792716001010778134) (lf 96216999387271)) (node (lf 15772016811) (lf 1144001176971493400) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 963882483328925772) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307833233612) (lf 1130534364192292972) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 29138736029701) (lf 963877533110681628) (lf 1071947978161569824) (lf 29138736029701)) (node (lf 3288719377) (lf 7822194192156302082076) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 1130512367516958732) (lf 5436448785) (lf 5436448785)) (node (lf 17114783927) (lf 9002758780282980319240) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 7158066364012550996100) (lf 3178785) (lf 7305586271203111387150) (lf 7158066364012550996100)) (node (lf 10268876937) (lf 963882483530252364) (lf 9076861023945032040484) (lf 10268876937)) (node (lf 9076653869361651925142) (lf 7896125284738862252062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 129749620097051) (lf 1827027) (lf 1827027))) (node (node (lf 13624254603) (lf 3440975) (lf 828743699054985236) (lf 13624254603)) (node (lf 8412526040113556504708) (lf 7527082309176361648144) (lf 8781695115361749106744) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 7822338317239982850094) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 936849887965347896) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898505) (lf 810737552788455440) (lf 6789194535126662774806) (lf 44531361898505)) (node (lf 103915728511141) (lf 1008901984243531800) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162573) (lf 17047486536) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654017630382) (lf 666607513789169672) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117108525703317) (lf 123155906060318) (lf 1071957873766367264) (lf 117108525703317)) (node (lf 105564995944592) (lf 1144013271868014620) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 792718756098211854) (lf 1744981) (lf 1744981)) (node (lf 135256306679992) (lf 7305793433487435923464) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 10000375941) (lf 3522861) (lf 6125057700878335901710) (lf 10000375941)) (node (lf 85837127663780156267462668) (lf 5756068777307456864272) (lf 9003056034351061729318) (lf 85837127663780156267462668)) (node (lf 12953526453) (lf 7527082324569524437036) (lf 12953526453) (lf 12953526453)) (node (lf 761885) (lf 936838892849070116) (lf 761885) (lf 761885))) (node (node (lf 86321394720907) (lf 3391835) (lf 6789194534027151147028) (lf 86321394720907)) (node (lf 2617548809) (lf 123154966577168) (lf 8781713136357328388164) (lf 2617548809)) (node (lf 680003) (lf 918833285130944564) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 1130531062973005892) (lf 7986864231) (lf 7986864231))) (node (node (lf 114908697059469) (lf 774708756306296856) (lf 8707745990788493377558) (lf 114908697059469)) (node (lf 26941189316623) (lf 918839887301017624) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 738675560167014408) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315529777) (lf 7305586267904576503816) (lf 7315529777) (lf 7315529777))) (node (node (lf 47832447000599) (lf 105564794544174) (lf 1071971067906097184) (lf 47832447000599)) (node (lf 64325255864341) (lf 139648446300188) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1130538755930636302) (lf 134704470204565) (lf 134704470204565)) (node (lf 3219847) (lf 9002947931467330224136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3473719) (lf 7674638246268285353998) (lf 4764917767)) (node (lf 86441664369572064459407374) (lf 6641530507245635469328) (lf 9076680886557006659632) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 7822338316140471222316) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 1130517866820010022) (lf 17114587295) (lf 17114587295))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 7674737328758622568468) (lf 6346382602072256233604)) (node (lf 7046832137) (lf 864776900562878488) (lf 9003074071839315427408) (lf 7046832137)) (node (lf 8412670172895966150788) (lf 123158188703798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 860233) (lf 1062963871671484496) (lf 860233) (lf 860233))) (node (node (lf 3422724115) (lf 139648177823768) (lf 792723697592205344) (lf 3422724115)) (node (lf 97318524477583) (lf 1144031963297529880) (lf 97318524477583) (lf 97318524477583)) (node (lf 5033746447) (lf 1130533257969762312) (lf 5033746447) (lf 5033746447)) (node (lf 7852564533) (lf 1107960283042938888) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985488007) (lf 139650057658420) (lf 6789194542823244169252) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 1008900885134540830) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650887) (lf 137998775877654) (lf 16577650887) (lf 16577650887)) (node (lf 3244301) (lf 792710503452639244) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 8707691942095406694412) (lf 1204357)) (node (lf 84626873552489231146975240) (lf 15033983168) (lf 8781541981979301953572) (lf 84626873552489231146975240)) (node (lf 105015777091735) (lf 1144014371513876510) (lf 105015777091735) (lf 105015777091735)) (node (lf 761931) (lf 96767425511456) (lf 761931) (lf 761931))) (node (node (lf 84122371432583) (lf 3293511) (lf 675621310113693716) (lf 84122371432583)) (node (lf 1400995) (lf 7895981161854204739600) (lf 8560172056890246201400) (lf 1400995)) (node (lf 12685058221) (lf 1144014372587618350) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 1062946279485440048) (lf 1990891) (lf 1990891))) (node (node (lf 6420178585566483398790) (lf 3473789) (lf 936831191234117654) (lf 6420178585566483398790)) (node (lf 26941055082509) (lf 864785696656031768) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101424440460528091144) (lf 123159530963028) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1067481769849749676) (lf 5460866824533992112136) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980732527781374738436) (lf 123158389817372) (lf 882802288551657504) (lf 83418980732527781374738436)) (node (lf 401453) (lf 6641611578635998052380) (lf 401453) (lf 401453)) (node (lf 14027423888) (lf 1130531059214909452) (lf 14027423888) (lf 14027423888)) (node (lf 140204310192311) (lf 7674638242969750470664) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 738668406630514702) (lf 2483101701)) (node (lf 237595) (lf 139651668533324) (lf 8707655927592038826022) (lf 237595)) (node (lf 1515577) (lf 1144030864188538910) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 138004682096672) (lf 1728715) (lf 1728715))) (node (node (lf 7453250302387237781643) (lf 3375445) (lf 1044916484389994516) (lf 7453250302387237781643)) (node (lf 6912598055) (lf 864791193677381648) (lf 8707755023276515573828) (lf 6912598055)) (node (lf 17114325151) (lf 1008922876441165870) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 1062950677531951160) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175837705) (lf 89619861930000) (lf 8707655918795945803798) (lf 26939175837705)) (node (lf 130304812916909) (lf 810731500642664472) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 1144031967324061780) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976881) (lf 7231790284410349322248) (lf 7449976881) (lf 7449976881))) (node (node (lf 117108525670533) (lf 139651064250398) (lf 936856480001851424) (lf 117108525670533)) (node (lf 12148170899) (lf 1008906382558543900) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 882790748645785614) (lf 64327135043605) (lf 64327135043605)) (node (lf 958573) (lf 8781532959386884407304) (lf 958573) (lf 958573)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 7305649321597894688782) (lf 13221666949)) (node (lf 990878240020267148) (lf 6641512492847125954576) (lf 7231952435987167510576) (lf 990878240020267148)) (node (lf 499763) (lf 7896026213243641315372) (lf 499763) (lf 499763)) (node (lf 14832804045) (lf 1071946881670430756) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479093899) (lf 3539291) (lf 8781442893991406600212) (lf 112710479093899)) (node (lf 7046832167) (lf 1008918476381323280) (lf 8781587036667273412678) (lf 7046832167)) (node (lf 1728707) (lf 139650056912948) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1130534361507938372) (lf 6912794663) (lf 6912794663))) (node (node (lf 97316510998665) (lf 107215269855256) (lf 8707754997987748134934) (lf 97316510998665)) (node (lf 61026049810447) (lf 139650862874648) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132676) (lf 1130500272620437512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 663601) (lf 8781325793804024987656) (lf 663601) (lf 663601))) (node (node (lf 84023517546404981246148614) (lf 123158389964846) (lf 1108013059601661984) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 1144026466007744540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 792718756500865044) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 9003056017858387312648) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 8707691943194918322190) (lf 11208302727)) (node (lf 999903581552459926) (lf 7526974222785304559632) (lf 8781541988576371720240) (lf 999903581552459926)) (node (lf 1466523) (lf 7896161321232462676012) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 1130533259983028262) (lf 843877) (lf 843877))) (node (node (lf 7527046286980775231620) (lf 3277173) (lf 9076689878363098628116) (lf 7527046286980775231620)) (node (lf 10920940896786848186376) (lf 7895909108658213191704) (lf 9076870070726705397868) (lf 10920940896786848186376)) (node (lf 98531217821732469624815622) (lf 123157516714038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 1098992668690514000) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 878297595318222876) (lf 936838887815544864) (lf 12013707411)) (node (lf 131403384971407) (lf 864778000342958108) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920481182422974478) (lf 1130538755527983112) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16443547829) (lf 7305649318299359805448) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 123158390030390) (lf 8560081973902582349860) (lf 7895918115861830975622)) (node (lf 1499191) (lf 783713201413275678) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 792718756635082774) (lf 135804116164759) (lf 135804116164759)) (node (lf 3244303) (lf 1044912086343483404) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 8707908114877520871436) (lf 1204359)) (node (lf 10330428900450345582600) (lf 116559171977288) (lf 8781587017975575740452) (lf 10330428900450345582600)) (node (lf 135802102669463) (lf 963875883977457694) (lf 135802102669463) (lf 135802102669463)) (node (lf 778267) (lf 107762541953056) (lf 778267) (lf 778267))) (node (node (lf 79174032212100) (lf 3375437) (lf 7305586274501646270484) (lf 79174032212100)) (node (lf 88255274414894044026257412) (lf 864786795630805008) (lf 8560181064089500958776) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 963875885051199534) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1098975076504469552) (lf 1990819) (lf 1990819))) (node (node (lf 783713206245908614) (lf 734170311808974864) (lf 1107967979624333334) (lf 783713206245908614)) (node (lf 90673421238059478307651620) (lf 1008900884731887640) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 17047486656) (lf 15772262603) (lf 15772262603)) (node (lf 7449960495) (lf 8707493781512778776584) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321931657363) (lf 878296495940796446) (lf 1062946276330831904) (lf 86321931657363)) (node (lf 97318524526737) (lf 7822203199355556839452) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 698140415144149006) (lf 1728595) (lf 1728595)) (node (lf 16577896633) (lf 9002803816279254106120) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630618117) (lf 3424553) (lf 882783596853854222) (lf 4630618117)) (node (lf 1269907) (lf 139652205142100) (lf 8560118003799113007142) (lf 1269907)) (node (lf 3825639449) (lf 864786797509853228) (lf 3825639449) (lf 3825639449)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131))) (node (node (lf 24740957921293) (lf 3490133) (lf 1107966880112705556) (lf 24740957921293)) (node (lf 127005875364007) (lf 1008906381753237520) (lf 8560226106682844512324) (lf 127005875364007)) (node (lf 869299194305118384) (lf 139653010538542) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 1130537659237564472) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398541) (lf 123156242235408) (lf 7305739397988488773654) (lf 44533509398541)) (node (lf 130304812884109) (lf 1144013271599579160) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 698136016694919176) (lf 114912724082829) (lf 114912724082829)) (node (lf 909393) (lf 8707529810309797806088) (lf 909393) (lf 909393))) (node (node (lf 7822230220957885309074) (lf 105564659540012) (lf 1107993268392067104) (lf 7822230220957885309074)) (node (lf 16308920467) (lf 954868684588482588) (lf 16308920467) (lf 16308920467)) (node (lf 14295916741) (lf 936833944174329870) (lf 14295916741) (lf 14295916741)) (node (lf 1148555360443678942) (lf 8560181037701221892104) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 8781388847497343172622) (lf 1006706695)) (node (lf 1302559) (lf 7526956208386795044880) (lf 8707691961886615994416) (lf 1302559)) (node (lf 417835) (lf 954868685662224428) (lf 417835) (lf 417835)) (node (lf 778327) (lf 1130500274633703462) (lf 778327) (lf 778327))) (node (node (lf 112709673787525) (lf 3195235) (lf 7674674278363839266836) (lf 112709673787525)) (node (lf 3825606693) (lf 1008923973939544080) (lf 8781695123058330501190) (lf 3825606693)) (node (lf 97926681115941660810297348) (lf 7896161325630509187124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 1062958374113345606) (lf 15638257831) (lf 15638257831))) (node (node (lf 792713258540826760) (lf 918841536568459288) (lf 8707800033984021921814) (lf 792713258540826760)) (node (lf 91277957943850287122169894) (lf 139648177864728) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 1130511267736879112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 828737101985218568) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879251) (lf 105565196410932) (lf 1108019656671526944) (lf 118207768879251)) (node (lf 103916265447589) (lf 1144031963565965340) (lf 103916265447589) (lf 103916265447589)) (node (lf 12617996332616565440534) (lf 1130512368053829652) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3482023) (lf 9076861008551869251592) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 8781532962685419290638) (lf 13355835527)) (node (lf 18144022470673) (lf 6420178585559972954128) (lf 8707800048277673082928) (lf 18144022470673)) (node (lf 2056347) (lf 6715425586424339398702) (lf 2056347) (lf 2056347)) (node (lf 843811) (lf 1130537658029604902) (lf 843811) (lf 843811))) (node (node (lf 2080514063) (lf 3211639) (lf 9076734914359372414996) (lf 2080514063)) (node (lf 7181017131) (lf 6420178589958019465240) (lf 7181017131) (lf 7181017131)) (node (lf 1035945575395639430) (lf 1008923976489680950) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 1130533264412213352) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161436819) (lf 107215269888028) (lf 1098968476816801824) (lf 14161436819)) (node (lf 8781442908838841073806) (lf 7895918118056491204636) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 738675560435449868) (lf 1712209) (lf 1712209)) (node (lf 1684411689229664342) (lf 9002749773083725561864) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 7896026205551422750854) (lf 13087801416) (lf 7305739405685070168100) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 1144009973467299870) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101255893) (lf 1130511268676403222) (lf 15101255893) (lf 15101255893)) (node (lf 3457297) (lf 6493992581253686394892) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90119) (lf 3211543) (lf 8560027917512914272268) (lf 90119)) (node (lf 18143619768329) (lf 116561320345684) (lf 7305793448880598712356) (lf 18143619768329)) (node (lf 93696104703966975552176150) (lf 1008905283181117470) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761433) (lf 1062934734277804054) (lf 1761433) (lf 1761433))) (node (node (lf 1122313) (lf 3260741) (lf 8781587005880947834894) (lf 1122313)) (node (lf 1297054836638023696) (lf 7822131135164449013776) (lf 9003056039848619868208) (lf 1297054836638023696)) (node (lf 499765) (lf 1008905284254859310) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 1130511270421233712) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 3449251) (lf 9076861015148939018260) (lf 87420906365067)) (node (lf 11611234443) (lf 7822131139562495524888) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 117660629778504) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315497005) (lf 1108013062084804712) (lf 7315497005) (lf 7315497005))) (node (node (lf 15944596496389) (lf 954848888547205148) (lf 936839987327189024) (lf 15944596496389)) (node (lf 3288719405) (lf 864785696924467228) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 828747552983023628) (lf 5436416017) (lf 5436416017)) (node (lf 16577880247) (lf 8560036922513145774088) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597579) (lf 3473695) (lf 675618011578810382) (lf 1597579)) (node (lf 10268893321) (lf 17047248968) (lf 9003056033251550101540) (lf 10268893321)) (node (lf 135801968320663) (lf 963857187447832606) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 138002668584992) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 3539277) (lf 9002686729286012026900) (lf 1006739467)) (node (lf 1026919682631049378) (lf 1144009972527775760) (lf 8781587028970692018232) (lf 1026919682631049378)) (node (lf 12953575583) (lf 963865983540854830) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 1130511270958104632) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175854093) (lf 878296495001272336) (lf 8707601875600417259542) (lf 26939175854093)) (node (lf 97318390292621) (lf 783709902878392344) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 139652204494920) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696983726) (lf 8559928836122088685576) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283283) (lf 918821190502998046) (lf 936849882931986464) (lf 117110136283283)) (node (lf 97318457409680) (lf 810733699665920028) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134419) (lf 738675560569667598) (lf 14430134419) (lf 14430134419)) (node (lf 16443580601) (lf 8707691939896383438856) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10000343173) (lf 3440941) (lf 1071934784021987342) (lf 10000343173)) (node (lf 51129237020685) (lf 17047486627) (lf 8707755006783841157158) (lf 51129237020685)) (node (lf 12953526455) (lf 1008901985585709100) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 891802890870751259) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000833945388945089052676) (lf 3473751) (lf 9002749779680795328532) (lf 81000833945388945089052676)) (node (lf 8486322024707295297670) (lf 123158188392464) (lf 8707908145663846449220) (lf 8486322024707295297670)) (node (lf 565315) (lf 963875885453852724) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 936856485035114564) (lf 1892455) (lf 1892455))) (node (node (lf 82209907429036952849055752) (lf 139651064135696) (lf 7305793441184017317910) (lf 82209907429036952849055752)) (node (lf 8707709974640019669132) (lf 1008906382290108440) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 1130485978969063432) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315726385) (lf 6051207670890045292552) (lf 7315726385) (lf 7315726385))) (node (node (lf 17044108140563) (lf 123156845584428) (lf 1107994367903711264) (lf 17044108140563)) (node (lf 64324987412517) (lf 954848888547246108) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295802005) (lf 1130533258372415502) (lf 14295802005) (lf 14295802005)) (node (lf 3162371) (lf 8560226073697495678984) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 6789194530728616263694) (lf 2617368583)) (node (lf 86441664234464075638292494) (lf 5829873768000938803216) (lf 8560172052492199690288) (lf 86441664234464075638292494)) (node (lf 1548443) (lf 963864884029227052) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 891803996086911014) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093893) (lf 3375473) (lf 8560172037099036901396) (lf 112710479093893)) (node (lf 7046733833) (lf 6420169582758764707864) (lf 8781695128555888640080) (lf 7046733833)) (node (lf 954875284410613892) (lf 105565330669622) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781927) (lf 1130538759688732742) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489248239752) (lf 123155503407128) (lf 9076843001849941131286) (lf 936845489248239752)) (node (lf 97318524510351) (lf 7896161310237346398232) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436399631) (lf 1044920334828765192) (lf 5436399631) (lf 5436399631)) (node (lf 9224480056519836713138) (lf 1062924286098145288) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 123157383241780) (lf 8560036937906308562980) (lf 118209782161559)) (node (lf 134702322458773) (lf 7527046288075924013086) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134423) (lf 1062934734143586324) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 8707538819708075819020) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 8560081960708442816524) (lf 77978150488493595035746308)) (node (lf 31338296188949) (lf 15033958435) (lf 7674737337554715590692) (lf 31338296188949)) (node (lf 101717107957911) (lf 7822239229252087496734) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843353) (lf 90170355646496) (lf 1843353) (lf 1843353))) (node (node (lf 4899086345) (lf 3211591) (lf 9076842997451894620174) (lf 4899086345)) (node (lf 352291) (lf 864785696119160848) (lf 9076861030542101807152) (lf 352291)) (node (lf 12953559221) (lf 7822239238048180518958) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 1130517867491098672) (lf 1990887) (lf 1990887))) (node (node (lf 96217938927759) (lf 3391869) (lf 828744798566613014) (lf 96217938927759)) (node (lf 8633859947400709554314) (lf 6420241640352802766872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 123158994092108) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307833233580) (lf 1099008061853302892) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801155093) (lf 123155771580444) (lf 1098969576328445984) (lf 46732801155093)) (node (lf 401455) (lf 7895981168451274506268) (lf 401455) (lf 401455)) (node (lf 5436416017) (lf 936833944040112140) (lf 5436416017) (lf 5436416017)) (node (lf 16577781943) (lf 6789194527430081380360) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1089541) (lf 3244321) (lf 7674521152677973508110) (lf 1089541)) (node (lf 12416393365) (lf 123158993141827) (lf 6789194543922755797030) (lf 12416393365)) (node (lf 9076626847213796245654) (lf 1144026466141962270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 129752774836256) (lf 1827019) (lf 1827019))) (node (node (lf 11476787339) (lf 3457359) (lf 882786895388737556) (lf 11476787339)) (node (lf 1368103) (lf 7822230214356251344912) (lf 8781713129760258621496) (lf 1368103)) (node (lf 17114325175) (lf 7896125293534955274286) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 1130517868027969592) (lf 7852564517) (lf 7852564517))) (node (node (lf 26940249612303) (lf 819744752043212816) (lf 7305703369191469744150) (lf 26940249612303)) (node (lf 97318390243469) (lf 1144009973064646680) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 7896161338824648720460) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976937) (lf 6051198663690790535176) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516071190661) (lf 123158389833758) (lf 1098979471933243424) (lf 99516071190661)) (node (lf 1466419) (lf 864791194482688028) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1130500273023090702) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089211) (lf 7674728314962298044424) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 6493992582353198022670) (lf 11074117765)) (node (lf 103914386137229) (lf 5829855753602429288464) (lf 8781713119864653971494) (lf 103914386137229)) (node (lf 12416622745) (lf 7822230229749414133804) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 1130517866685792292) (lf 15101305045) (lf 15101305045))) (node (node (lf 95117487743115) (lf 3440987) (lf 7674638249566820237332) (lf 95117487743115)) (node (lf 7046750245) (lf 139647640993808) (lf 9076861041537218084932) (lf 7046750245)) (node (lf 1614019) (lf 954862082686779444) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1062957274601717828) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316511015049) (lf 810737553325326360) (lf 8781532967083465801750) (lf 97316511015049)) (node (lf 61026184060967) (lf 954868684320047128) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 747682759421771784) (lf 130306960629957) (lf 130306960629957)) (node (lf 860241) (lf 7674521149379438624776) (lf 860241) (lf 860241))) (node (node (lf 47832447049751) (lf 95668450951214) (lf 1107999865461932064) (lf 47832447049751)) (node (lf 64324987297813) (lf 7822338307344378200092) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 698140415546802196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 9076734907762302648328) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 8560081961807954444302) (lf 4765048839)) (node (lf 105014031999119) (lf 6715317483540607893520) (lf 7674737344151785357360) (lf 105014031999119)) (node (lf 1564827) (lf 7896125292435443646508) (lf 1564827) (lf 1564827)) (node (lf 15101321425) (lf 1044926383417786406) (lf 15101321425) (lf 15101321425))) (node (node (lf 7526974222789667537028) (lf 3539313) (lf 8560181044298291658772) (lf 7526974222789667537028)) (node (lf 7046897673) (lf 702645109585575960) (lf 9076861048134287851600) (lf 7046897673)) (node (lf 1630279) (lf 139650863120438) (lf 1630279) (lf 1630279)) (node (lf 15638249700) (lf 1130533262801600592) (lf 15638249700) (lf 15638249700))) (node (node (lf 5570207763) (lf 139651064201240) (lf 828752495148040224) (lf 5570207763)) (node (lf 131403519221927) (lf 139653010358296) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449665551) (lf 1071941932593037320) (lf 7449665551) (lf 7449665551)) (node (lf 7852433461) (lf 6125057697579801018376) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532423) (lf 105565331415094) (lf 7231916400593078714404) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 6641611579735509680158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430036119) (lf 738675561106538518) (lf 14430036119) (lf 14430036119)) (node (lf 3260685) (lf 828739301008474124) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 8707745985290935238668) (lf 1335429)) (node (lf 10330320810210796666888) (lf 17047224483) (lf 9002902910864219226148) (lf 10330320810210796666888)) (node (lf 135802505339063) (lf 105563720056862) (lf 135802505339063) (lf 135802505339063)) (node (lf 761883) (lf 138000520839200) (lf 761883) (lf 761883))) (node (node (lf 84122371432581) (lf 3342663) (lf 6051207677487115059220) (lf 84122371432581)) (node (lf 1466531) (lf 1008900884195016720) (lf 8707746009480191049784) (lf 1466531)) (node (lf 12685058205) (lf 105564793798702) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 1130533260654116912) (lf 1925315) (lf 1925315))) (node (node (lf 711647915559436422) (lf 3506557) (lf 1044917583901622294) (lf 711647915559436422)) (node (lf 59926672416805) (lf 774702703623634968) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101532530700077023240) (lf 139652205379668) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 130307430383788) (lf 630578716770140168) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 83418980840616371656237074) (lf 139648916750364) (lf 891809487940616224) (lf 83418980840616371656237074)) (node (lf 3288702993) (lf 864786796436111388) (lf 3288702993) (lf 3288702993)) (node (lf 123159329734800) (lf 1062934733606715404) (lf 123159329734800) (lf 123159329734800)) (node (lf 9372058511608756486326) (lf 8560081958509419560968) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630585349) (lf 3260711) (lf 747675606019473422) (lf 4630585349)) (node (lf 253979) (lf 963886874261880899) (lf 9002803832771928522790) (lf 253979)) (node (lf 3825655861) (lf 1008923974879068190) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 134150821412896) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 3391829) (lf 1062930883167911956) (lf 1155085)) (node (lf 3691307015) (lf 819734301850910736) (lf 8781541999571487998020) (lf 3691307015)) (node (lf 106115691389105) (lf 1144030865262280750) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241477) (lf 1130533261190987832) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361882121) (lf 107212047974416) (lf 8781442895090918227990) (lf 44531361882121)) (node (lf 130304007577741) (lf 7527082313574408159256) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 139653010849876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909417) (lf 7305577260705321746440) (lf 909417) (lf 909417))) (node (node (lf 117110136348821) (lf 783720904101576748) (lf 1044942872669356064) (lf 117110136348821)) (node (lf 16308936883) (lf 1144014371379658780) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879364) (lf 1130511268139532302) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958557) (lf 9002893888271801679880) (lf 958557) (lf 958557)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 7674584203072756809742) (lf 13221798021)) (node (lf 990895282651873428) (lf 6715299469142098378768) (lf 7305739412282139934768) (lf 990895282651873428)) (node (lf 499755) (lf 1008906383632285740) (lf 499755) (lf 499755)) (node (lf 14832803997) (lf 1107975678689460260) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552835723) (lf 3318163) (lf 9002803822876323872788) (lf 112711552835723)) (node (lf 3825524745) (lf 1144026465202438160) (lf 9002947965552190685254) (lf 3825524745)) (node (lf 1613893) (lf 7822338320538517733428) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1130517868967493702) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697043081) (lf 89620398800920) (lf 8781541974282720559126) (lf 114908697043081)) (node (lf 34637770711055) (lf 954846689523990552) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 828747552714588168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577299093589848621104) (lf 738665108095631368) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 84023517546408279848181766) (lf 139649655005230) (lf 1071986461069115424) (lf 84023517546408279848181766)) (node (lf 93091568025196665124454420) (lf 7896161312436369653788) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 828747553519894548) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 9076842994153359736840) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3473723) (lf 8781478919489890746382) (lf 13355786375)) (node (lf 999903581552459918) (lf 7822122127965194256400) (lf 9002902917461288992816) (lf 999903581552459918)) (node (lf 2056371) (lf 1008923975818592300) (lf 2056371) (lf 2056371)) (node (lf 942181) (lf 1071947981182058534) (lf 942181) (lf 942181))) (node (node (lf 7527046286980976582788) (lf 3309941) (lf 8560226080294565445652) (lf 7527046286980976582788)) (node (lf 1400875) (lf 1008892088638734360) (lf 9076897092324469669996) (lf 1400875)) (node (lf 126458200121538) (lf 139650191130678) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906726091) (lf 1130537660848177232) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 1044925280483049504) (lf 14161191059)) (node (lf 131403384938639) (lf 711654507863588892) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407054862) (lf 698136016963354636) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443416757) (lf 7674584199774221926408) (lf 16443416757) (lf 16443416757))) (node (node (lf 7896026205551489900690) (lf 139650191876150) (lf 8707655926492527198244) (lf 7896026205551489900690)) (node (lf 31339772698647) (lf 7822203200455068467230) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 1130500273559961622) (lf 135804653068487) (lf 135804653068487)) (node (lf 3375377) (lf 1062926485121400844) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 8781695091172493295628) (lf 1335431)) (node (lf 84122774184073) (lf 116561319460936) (lf 9002947946860493013028) (lf 84122774184073)) (node (lf 100617327796375) (lf 123158188507166) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 138001863180320) (lf 680011) (lf 680011))) (node (node (lf 83572078723204) (lf 3391821) (lf 7674521155976508391444) (lf 83572078723204)) (node (lf 99517413499013) (lf 783705504831881232) (lf 8707755016679445807160) (lf 99517413499013)) (node (lf 4228309023) (lf 123158188638254) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 1130537658700693552) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783713206178758790) (lf 734172510832263184) (lf 6493992586751244533782) (lf 783713206178758790)) (node (lf 90673421184014633310388236) (lf 1144008873553002520) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 123158993141832) (lf 13758980235) (lf 13758980235)) (node (lf 909359) (lf 5460875831733246869512) (lf 909359) (lf 909359))) (node (node (lf 99516071190675) (lf 810737553727979550) (lf 1071953475719790624) (lf 99516071190675)) (node (lf 106114751783057) (lf 7895990175650529263644) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 1130485979371716622) (lf 5839167571) (lf 5839167571)) (node (lf 2023657) (lf 7231952413996934955016) (lf 2023657) (lf 2023657)))) (node (node (node (lf 2483200005) (lf 3457321) (lf 891790796242812942) (lf 2483200005)) (node (lf 1269899) (lf 139652204494915) (lf 8707691956389057855526) (lf 1269899)) (node (lf 106115288719541) (lf 783720897994670124) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 792723704772952100) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42333143965709) (lf 3539285) (lf 6493992585651732906004) (lf 42333143965709)) (node (lf 819750800901554310) (lf 105562780532752) (lf 8707800059272789360708) (lf 819750800901554310)) (node (lf 106115624304824) (lf 864791196093300788) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 1107986673805738040) (lf 15906676901) (lf 15906676901))) (node (node (lf 26940249612297) (lf 123154966536208) (lf 7674674279463350894614) (lf 26940249612297)) (node (lf 6936768500368374268044) (lf 864791194214252568) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 1130481580922486792) (lf 130305886871749) (lf 130305886871749)) (node (lf 909361) (lf 8781316786604770230280) (lf 909361) (lf 909361))) (node (node (lf 7822230218758660702340) (lf 107215270019116) (lf 936857579513495584) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 963875883843239964) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916693) (lf 1130517865209397262) (lf 14295916693) (lf 14295916693)) (node (lf 1148555360443678910) (lf 8707754990291166740488) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 9002749776382260445198) (lf 1543577607)) (node (lf 18144022421519) (lf 7822104113566684741648) (lf 8781478938181588418608) (lf 18144022421519)) (node (lf 11584834534455200006170) (lf 963875884916981804) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6376054815) (lf 828753601303609382) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293082253) (lf 3260771) (lf 8707691946493453205524) (lf 95118293082253)) (node (lf 3288637449) (lf 1144031962760658960) (lf 9076843028238220197958) (lf 3288637449)) (node (lf 97926681115943859833552900) (lf 1144030865664933940) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 1130533262130511942) (lf 16577847527) (lf 16577847527))) (node (node (lf 936828446616682632) (lf 954852741401444376) (lf 8781587010278994346006) (lf 936828446616682632)) (node (lf 91277957880799342247591950) (lf 7822338305145354944536) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898083468) (lf 891797947497889800) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 882780298318970888) (lf 16443662515) (lf 16443662515))) (node (node (lf 87421443301511) (lf 98966985834548) (lf 6494001601647080685604) (lf 87421443301511)) (node (lf 103916265447573) (lf 139653010391068) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672278) (lf 936833944576983060) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3514795) (lf 639588115048153100) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 8560181040999756775438) (lf 11208417415)) (node (lf 18144022437905) (lf 6715326490739862650896) (lf 8781587024572645507120) (lf 18144022437905)) (node (lf 9224227824150015983770) (lf 810743595270570030) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942115) (lf 1130538757541249062) (lf 942115) (lf 942115))) (node (node (lf 3154255887) (lf 3252619) (lf 8707908119275567382548) (lf 3154255887)) (node (lf 3154468875) (lf 6641539518842936737816) (lf 3154468875) (lf 3154468875)) (node (lf 1035945575395639430) (lf 1144031965310795830) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 1071984265065775208) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 89620667236380) (lf 1107975676205760544) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 1008893188418813980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448841) (lf 747682759690207244) (lf 5436448841) (lf 5436448841)) (node (lf 1684411689229664310) (lf 6494001586253917896712) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 1253401) (lf 112163071557699) (lf 7674674287159932289060) (lf 1253401)) (node (lf 65424633159703) (lf 6715425577628246376478) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761493) (lf 891797948437413910) (lf 1761493) (lf 1761493)) (node (lf 3490065) (lf 6789140486433576091660) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155659) (lf 3277079) (lf 8707601870102859120652) (lf 155659)) (node (lf 31338296188951) (lf 117660630409302) (lf 7674728330355460833316) (lf 31338296188951)) (node (lf 93696104730989123407757334) (lf 864791194616905758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843413) (lf 1130533258909286422) (lf 1843413) (lf 1843413))) (node (node (lf 4899020805) (lf 3293509) (lf 9002947934765865107470) (lf 4899020805)) (node (lf 1297054836503805968) (lf 7895918111459421437968) (lf 9076843016143592292400) (lf 1297054836503805968)) (node (lf 4094009373) (lf 1144013273075974190) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 891809493645049904) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387275) (lf 3187075) (lf 738672804677025814) (lf 96216999387275)) (node (lf 15772000427) (lf 7895918115857467949080) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 15033958472) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900154029) (lf 1130538761970434152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004497941) (lf 954870333855924252) (lf 1044926379994693664) (lf 29139004497941)) (node (lf 26941189365777) (lf 774704902646890524) (lf 26941189365777) (lf 26941189365777)) (node (lf 663569) (lf 882790748511567884) (lf 663569) (lf 663569)) (node (lf 17114783975) (lf 8707610875103090622472) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335443) (lf 3490079) (lf 6051207674188580175886) (lf 1335443)) (node (lf 12416393367) (lf 954875284275494988) (lf 8781713118765142343716) (lf 12416393367)) (node (lf 7010591510958326464662) (lf 123155906101278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 127553751547936) (lf 2056413) (lf 2056413))) (node (node (lf 2885787659) (lf 3359055) (lf 738671705165398036) (lf 2885787659)) (node (lf 1026915284114751620) (lf 864790094165737488) (lf 9076734934150581715000) (lf 1026915284114751620)) (node (lf 17114341567) (lf 123156979843118) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 891813891691561016) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361898509) (lf 783715955024183312) (lf 6494001593950499291158) (lf 44531361898509)) (node (lf 130304007577771) (lf 7527055291976643887128) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 123159664312392) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344877742) (lf 8781289765007005958152) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86321931657349) (lf 918841536971112478) (lf 1044936275599491104) (lf 86321931657349)) (node (lf 864788446912544912) (lf 7896017197248293535772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16309182611) (lf 747682759824424974) (lf 16309182611) (lf 16309182611)) (node (lf 2007225) (lf 8781478916191355863048) (lf 2007225) (lf 2007225)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 1098956382188863502) (lf 11074084997)) (node (lf 85837127663781805736280084) (lf 17047486531) (lf 8560226090190170095654) (lf 85837127663781805736280084)) (node (lf 12416639129) (lf 1144009974406823980) (lf 12416639129) (lf 12416639129)) (node (lf 761933) (lf 891802896575283236) (lf 761933) (lf 761933))) (node (node (lf 81000834017446539126980612) (lf 3539287) (lf 6494001592850987663380) (lf 81000834017446539126980612)) (node (lf 3288653861) (lf 139650862809104) (lf 8781695121958818873412) (lf 3288653861)) (node (lf 581699) (lf 123158188687412) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1130517868833275972) (lf 7047274567) (lf 7047274567))) (node (node (lf 79724190736521) (lf 734172511369134104) (lf 7674728322658879438870) (lf 79724190736521)) (node (lf 8707709976289488437388) (lf 1144014371111223320) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 85221278220296) (lf 114912724033677) (lf 114912724033677)) (node (lf 893009) (lf 6789077433839769534472) (lf 893009) (lf 893009))) (node (node (lf 30238650343447) (lf 123158389948460) (lf 1044949469739221024) (lf 30238650343447)) (node (lf 31339638464533) (lf 963856087936204828) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443416725) (lf 1071941932995690510) (lf 16443416725) (lf 16443416725)) (node (lf 3187075) (lf 8707800026287440527368) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 7231916388498450808846) (lf 4764852231)) (node (lf 86441664369572614550798358) (lf 6346382602065745772560) (lf 8707746005082144538672) (lf 86441664369572614550798358)) (node (lf 2056381) (lf 123156845625388) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 1130512369261789222) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552835717) (lf 3408241) (lf 8707745989688981749780) (lf 112711552835717)) (node (lf 3825606665) (lf 6641530511643681980440) (lf 9076843033735778336848) (lf 3825606665)) (node (lf 1026932878448541828) (lf 954868686333313078) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 1044949473161969744) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 123158389784600) (lf 9076861016248450646038) (lf 1204243)) (node (lf 131403519221931) (lf 1144030863785885720) (lf 131403519221931) (lf 131403519221931)) (node (lf 6376005647) (lf 1130531058946473992) (lf 6376005647) (lf 6376005647)) (node (lf 2007157) (lf 1071931485487104008) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 123157382455348) (lf 8707610890496253411364) (lf 100615985488019)) (node (lf 6936804533563976614036) (lf 7822194193255813709854) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967038151) (lf 1130534358286712852) (lf 14967038151) (lf 14967038151)) (node (lf 3178765) (lf 738667307118886924) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 8707655913298387664908) (lf 1106053)) (node (lf 31337759285257) (lf 15033958563) (lf 8560181053094384680996) (lf 31337759285257)) (node (lf 135802102669491) (lf 7896026205547059920926) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159665344664) (lf 91269867290656) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 4899151881) (lf 3227975) (lf 8781713106670514438158) (lf 4899151881)) (node (lf 1351843) (lf 774698305577123856) (lf 7305793459875714990136) (lf 1351843)) (node (lf 12953559213) (lf 7896026214343152943150) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 1044931880975925296) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911371) (lf 3416479) (lf 882787994900365334) (lf 96217938911371)) (node (lf 1417261) (lf 6641602569237720039448) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 139651668508748) (lf 57729259970569) (lf 57729259970569)) (node (lf 1067481769849749676) (lf 1108015261108060268) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801187861) (lf 123156242333724) (lf 1107976775717404704) (lf 46732801187861)) (node (lf 3288719377) (lf 1008900885000323100) (lf 3288719377) (lf 3288719377)) (node (lf 123709085556881) (lf 1130517865075179532) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577650871) (lf 7231916385199915925512) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 872488965) (lf 3277089) (lf 8559964868217642598414) (lf 872488965)) (node (lf 12416393353) (lf 123158994116684) (lf 7674638259462424887334) (lf 12416393353)) (node (lf 9076653869361651826838) (lf 7896161313535881281566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 138004547862560) (lf 2056415) (lf 2056415))) (node (node (lf 13624270987) (lf 3490127) (lf 891794094777696276) (lf 13624270987)) (node (lf 3691372583) (lf 7896017190651223769104) (lf 9076861034940148318264) (lf 3691372583)) (node (lf 12819226783) (lf 1144026467215704110) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1044936279022436408) (lf 6778560549) (lf 6778560549))) (node (node (lf 44532435656719) (lf 105564056190992) (lf 7674638250666331865110) (lf 44532435656719)) (node (lf 130304007577765) (lf 6715425574329711493144) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 1144031966787190860) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909421) (lf 6493920521460625080328) (lf 909421) (lf 909421))) (node (node (lf 117110136316053) (lf 139648916766750) (lf 1107986671322202144) (lf 117110136316053)) (node (lf 3691421747) (lf 819740898920677404) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158293) (lf 828747553117241358) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056435) (lf 8560172030501967134728) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 6789140487533087719438) (lf 13221601413)) (node (lf 121506572181645) (lf 6346364587667236257808) (lf 9003074048749571244070) (lf 121506572181645)) (node (lf 12953526425) (lf 1008905284120641580) (lf 12953526425) (lf 12953526425)) (node (lf 15101305037) (lf 1044925283906158628) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787531) (lf 3473755) (lf 8560081965106489327636) (lf 112709673787531)) (node (lf 3825606695) (lf 7822338300747308433424) (lf 8560226107782356140102) (lf 3825606695)) (node (lf 1630403) (lf 963869282075738164) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 1130533261996294212) (lf 7986798663) (lf 7986798663))) (node (node (lf 114908697059465) (lf 105564056256536) (lf 7674737329858134196246) (lf 114908697059465)) (node (lf 61026184060943) (lf 963875883574804504) (lf 61026184060943) (lf 61026184060943)) (node (lf 121509793800333) (lf 1130494775062216712) (lf 121509793800333) (lf 121509793800333)) (node (lf 860209) (lf 8559964864919107715080) (lf 860209) (lf 860209))) (node (node (lf 84022336846697872777953286) (lf 954870335063883822) (lf 1062977062656868384) (lf 84022336846697872777953286)) (node (lf 93089501971846011145191444) (lf 7896125283639350624284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 85222083526676) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 8707908112678497615880) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 8707655914397899292686) (lf 9597689991)) (node (lf 855771350710796430) (lf 864776900026007568) (lf 8560181059691454447664) (lf 855771350710796430)) (node (lf 2056383) (lf 1008918478260371500) (lf 2056383) (lf 2056383)) (node (lf 15101305041) (lf 1130531060959739942) (lf 15101305041) (lf 15101305041))) (node (node (lf 7527046280383705464964) (lf 3178869) (lf 8707754996888236507156) (lf 7527046280383705464964)) (node (lf 10920724719606016802824) (lf 7526974227183351070744) (lf 8781713156148537688168) (lf 10920724719606016802824)) (node (lf 5839069255) (lf 918834384642572342) (lf 5839069255) (lf 5839069255)) (node (lf 1925227) (lf 1071971070926241872) (lf 1925227) (lf 1925227))) (node (node (lf 5570224147) (lf 878296495806578716) (lf 882795691481792544) (lf 5570224147)) (node (lf 105015240155279) (lf 6346391615862070296604) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920488879407054918) (lf 1130534357481406472) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13724904574675183108148) (lf 6493992579054663139336) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782210711) (lf 954863182198366262) (lf 7305703376888051138596) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 6715398556030482104350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650839) (lf 747680004065943574) (lf 16577650839) (lf 16577650839)) (node (lf 3293453) (lf 882782497342226444) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 8560226075896518934540) (lf 1597573)) (node (lf 10330428900450345598996) (lf 17047224387) (lf 8560226089090658467876) (lf 10330428900450345598996)) (node (lf 101717107859607) (lf 918839887703670814) (lf 101717107859607) (lf 101717107859607)) (node (lf 778323) (lf 101165472088096) (lf 778323) (lf 778323))) (node (node (lf 684626317392527492) (lf 3408201) (lf 6493929535256949604372) (lf 684626317392527492)) (node (lf 1351717) (lf 1144008873016131600) (lf 8781532985775163473976) (lf 1351717)) (node (lf 12684992669) (lf 918839888777412654) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 1071953478740197424) (lf 1925283) (lf 1925283))) (node (node (lf 783705509597364358) (lf 3539325) (lf 1062931982679539734) (lf 783705509597364358)) (node (lf 59926672416781) (lf 7527046284777389129752) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 123159665180758) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 6493884492663606050824) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 139648446259228) (lf 936845484885409824) (lf 83418980840614172431630340)) (node (lf 401425) (lf 783712101901647900) (lf 401425) (lf 401425)) (node (lf 15034097808) (lf 1071941932861472780) (lf 15034097808) (lf 15034097808)) (node (lf 16577896681) (lf 8707655911099364409352) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 792711602964267022) (lf 1409392645)) (node (lf 1286299) (lf 123159530078275) (lf 9076590809066900946982) (lf 1286299)) (node (lf 31339772813337) (lf 1144031963700183070) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 135250333057056) (lf 1728667) (lf 1728667))) (node (node (lf 15944059559947) (lf 3424597) (lf 1071938082556870676) (lf 15944059559947)) (node (lf 88859811120685952352403462) (lf 7527091316375616405520) (lf 9002902928456405270596) (lf 88859811120685952352403462)) (node (lf 106115557171377) (lf 1008923975952810030) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241445) (lf 1071957876786708536) (lf 15638241445) (lf 15638241445))) (node (node (lf 26940249612301) (lf 918841536031588368) (lf 9002803823975835500566) (lf 26940249612301)) (node (lf 130304812884133) (lf 7896017195049270280216) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 139653010866262) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944145) (lf 7674512142180183867400) (lf 7449944145) (lf 7449944145))) (node (node (lf 6641530511650192507012) (lf 878297596391964716) (lf 1062957271447273504) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 105563585839132) (lf 12282388627) (lf 12282388627)) (node (lf 12544200348022960848916) (lf 891797947900542990) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1711431637323710524) (lf 9076680864566774104072) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 7231862348606289805445) (lf 3522863) (lf 8560027918612425900046) (lf 7231862348606289805445)) (node (lf 990895282651873420) (lf 864774701002719248) (lf 7674674293757002055728) (lf 990895282651873420)) (node (lf 516147) (lf 105564659580972) (lf 516147) (lf 516147)) (node (lf 14832738461) (lf 792724797103849499) (lf 14832738461) (lf 14832738461))) (node (node (lf 86321394720901) (lf 3514795) (lf 7231952420594004721684) (lf 86321394720901)) (node (lf 7046897703) (lf 7896161305839299887120) (lf 9076734941847163109446) (lf 7046897703)) (node (lf 46734412161093) (lf 7896125296833490157620) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 1044943975603830854) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844559501) (lf 107212584845336) (lf 9076689879462610255894) (lf 114910844559501)) (node (lf 61026049777679) (lf 963853888912949272) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 1130504670667014152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986913395) (lf 747672307484590088) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301523) (lf 139651064381486) (lf 1108015258624950304) (lf 87421443301523)) (node (lf 101716973740197) (lf 1144030864054321180) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 882790749048438804) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 8781713103371979554824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 8560172033800502018062) (lf 10134610055)) (node (lf 8191210140077751713934) (lf 7895909104260166680592) (lf 9076689893756261417008) (lf 8191210140077751713934)) (node (lf 1400987) (lf 1144031964639707180) (lf 1400987) (lf 1400987)) (node (lf 827459) (lf 1130534359494672422) (lf 827459) (lf 827459))) (node (node (lf 1171471) (lf 3342709) (lf 8707800032884510294036) (lf 1171471)) (node (lf 3154485291) (lf 1144000077459849240) (lf 3154485291) (lf 3154485291)) (node (lf 117661100425350) (lf 7896125297933001785398) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040943819) (lf 1130538760359821392) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 105564056289308) (lf 1062939679260966944) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 7526983236581629083676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879407022094) (lf 1130484879725854732) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1103514964915290292) (lf 8560027915313891016712) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026202252887867526) (lf 139650191089718) (lf 9002803831672416895012) (lf 7896026202252887867526)) (node (lf 65424767508519) (lf 7895990176750040891422) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 828747553654112278) (lf 135804116066455) (lf 135804116066455)) (node (lf 3408145) (lf 1071933684510359564) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 8781713105571002810380) (lf 1597575)) (node (lf 101715094462613) (lf 117653516124227) (lf 9076734923155465437220) (lf 101715094462613)) (node (lf 135801968418967) (lf 139650862923806) (lf 135801968418967) (lf 135801968418967)) (node (lf 614427) (lf 108862053597216) (lf 614427) (lf 614427))) (node (node (lf 83572548509830) (lf 3440973) (lf 8559964871516177481748) (lf 83572548509830)) (node (lf 125906229502117) (lf 7527055287578597376016) (lf 8781541992974418231352) (lf 125906229502117)) (node (lf 4228243487) (lf 139650863054894) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 1107982275759226928) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 878287698908119056) (lf 7231862349700968775702) (lf 1187857)) (node (lf 90673421238059478307651596) (lf 6641611576436974796824) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772246155) (lf 139651667558472) (lf 15772246155) (lf 15772246155)) (node (lf 140203773485231) (lf 5534662808028219293704) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235091) (lf 105564056305694) (lf 1107982273275625504) (lf 117108257235091)) (node (lf 106114751766673) (lf 1008901984511967260) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 85221680873486) (lf 14430150867) (lf 14430150867)) (node (lf 16577798329) (lf 7305739390291907379208) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 936826793187606542) (lf 4630683653)) (node (lf 1286173) (lf 123159664312387) (lf 8560172046994641551398) (lf 1286173)) (node (lf 101717107974297) (lf 7527055302971760164908) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 1130500274499485732) (lf 1810525) (lf 1810525))) (node (node (lf 42334217707533) (lf 3359063) (lf 7305649324896429572116) (lf 42334217707533)) (node (lf 1035927981531652258) (lf 918839886764146704) (lf 8781587035567761784900) (lf 1035927981531652258)) (node (lf 106115624304816) (lf 1008906384169156660) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443547845) (lf 1130538758749208632) (lf 16443547845) (lf 16443547845))) (node (node (lf 82208726765350394861289480) (lf 123158389719056) (lf 8560117995003019984918) (lf 82208726765350394861289480)) (node (lf 8707709976289488486564) (lf 819738699897421848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 698139315229851656) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449747505) (lf 9002677715489687502856) (lf 7449747505) (lf 7449747505))) (node (node (lf 7822230220957683957892) (lf 918828892922937388) (lf 1044943972181000224) (lf 7822230220957683957892)) (node (lf 1482805) (lf 123158188490780) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 1044920335231418382) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148555360443547838) (lf 8781541966586139164680) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617319431) (lf 3473717) (lf 6494001589552452780046) (lf 2617319431)) (node (lf 34636831121431) (lf 7895891089861657165840) (lf 9076626843361478115376) (lf 34636831121431)) (node (lf 1564861) (lf 123158188621868) (lf 1564861) (lf 1564861)) (node (lf 778271) (lf 1130504672680280102) (lf 778271) (lf 778271))) (node (node (lf 112710479126669) (lf 3309923) (lf 9002839851673342902292) (lf 112710479126669)) (node (lf 7046832165) (lf 139653010292752) (lf 8781713137456840015942) (lf 7046832165)) (node (lf 125908377247941) (lf 1008923976355463220) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 1071965573368102982) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638247921714299016) (lf 954846689523949592) (lf 9076734915458884042774) (lf 7674638247921714299016)) (node (lf 91277957943850287122169870) (lf 7896125281440327368728) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436432455) (lf 1130512367248523272) (lf 5436432455) (lf 5436432455)) (node (lf 16577880275) (lf 891787497707929608) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985504407) (lf 918833290969448500) (lf 6789149506826970382372) (lf 100615985504407)) (node (lf 101716973625493) (lf 6420241643651337650206) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248573974) (lf 1130517865612050452) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3547567) (lf 6051171644292049518604) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 8707754993589701623822) (lf 13355901063)) (node (lf 18143888220177) (lf 864777999537651728) (lf 9076734929752535203888) (lf 18143888220177)) (node (lf 1548349) (lf 7527082325669036064814) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 828759098861748272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2080497675) (lf 3277175) (lf 8781695095570539806740) (lf 2080497675)) (node (lf 7181033515) (lf 864778000074522648) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453701) (lf 139653010604086) (lf 44535120453701) (lf 44535120453701)) (node (lf 893005) (lf 1130534363923857512) (lf 893005) (lf 893005))) (node (node (lf 1220629) (lf 85766739353628) (lf 792724797103849504) (lf 1220629)) (node (lf 8781505959783715618958) (lf 1144001177239928860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 663629) (lf 1130494775330652172) (lf 663629) (lf 663629)) (node (lf 13798700558169410289718) (lf 6789149491433807593480) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 18143619768341) (lf 112163273834572) (lf 8560118002699601379364) (lf 18143619768341)) (node (lf 93694038668630720082395158) (lf 864790095105261598) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430150809) (lf 1130512368188047382) (lf 14430150809) (lf 14430150809)) (node (lf 3277077) (lf 7231862344203410636812) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548875) (lf 3326231) (lf 6494001588452941152268) (lf 548875)) (node (lf 31337759301641) (lf 117660629778499) (lf 8560172045895129923620) (lf 31337759301641)) (node (lf 93696104730988573316399126) (lf 819741998432305182) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101239449) (lf 1071941933532561430) (lf 15101239449) (lf 15101239449))) (node (node (lf 1677860873) (lf 3342661) (lf 8707908115977032499214) (lf 1677860873)) (node (lf 303139) (lf 1008893187613507600) (lf 8781713125362212110384) (lf 303139)) (node (lf 499757) (lf 864791195690647598) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 1130512369932877872) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365063) (lf 3219847) (lf 747680004065984534) (lf 87420906365063)) (node (lf 11745452171) (lf 1008893188150378520) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 17047224392) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307497500845) (lf 1071986464089030764) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46731190542357) (lf 963856087936163868) (lf 1062940778772611104) (lf 46731190542357)) (node (lf 3288719405) (lf 7527046286976412385308) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 891797947766325260) (lf 5436448841) (lf 5436448841)) (node (lf 17114783959) (lf 8781397851398063046664) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597587) (lf 3522847) (lf 6789077437138304417806) (lf 1597587)) (node (lf 101715094446217) (lf 963882476215304227) (lf 9003074047650059616292) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 139648580517918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 138004279394336) (lf 1810587) (lf 1810587))) (node (node (lf 9597722763) (lf 3408207) (lf 792714901499150356) (lf 9597722763)) (node (lf 1026919682161262724) (lf 810727102596153360) (lf 8707908139066776682552) (lf 1026919682161262724)) (node (lf 12819292335) (lf 139649654259758) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 1130512370469748792) (lf 7315693637) (lf 7315693637))) (node (node (lf 18143082831881) (lf 878297594512916496) (lf 8707610882799672016918) (lf 18143082831881)) (node (lf 130303739125925) (lf 7895990173451506008088) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 139652338729032) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017663150) (lf 5534689829625983565832) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 99516339658901) (lf 963857187447791646) (lf 1062950674377408544) (lf 99516339658901)) (node (lf 105564995960976) (lf 1008905283046899740) (lf 105564995960976) (lf 105564995960976)) (node (lf 8929188018558074372242) (lf 1130494775464869902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1908921) (lf 9002839845076273135624) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 1107963581577822222) (lf 13221568645)) (node (lf 85837127663781805736280076) (lf 17047486659) (lf 8707908129171172032550) (lf 85837127663781805736280076)) (node (lf 106115288703129) (lf 864790096044785708) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241755165) (lf 1130512369127571492) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017453136398098436) (lf 3359067) (lf 9002758786880050085908) (lf 81000834017453136398098436)) (node (lf 3825524773) (lf 954842291477479440) (lf 9076843027138708570180) (lf 3825524773)) (node (lf 614467) (lf 139650863104052) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1044942876092203076) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316511015053) (lf 878287699444989976) (lf 8560172038198548529174) (lf 97316511015053)) (node (lf 1433647) (lf 105563317403672) (lf 1433647) (lf 1433647)) (node (lf 130306960662733) (lf 137997836353544) (lf 130306960662733) (lf 130306960662733)) (node (lf 892977) (lf 7231799291609604079624) (lf 892977) (lf 892977))) (node (node (lf 47830836387863) (lf 810743601377476654) (lf 1062963868517138464) (lf 47830836387863)) (node (lf 64325255864357) (lf 123155771883548) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 1130534357884059662) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 8781587002582412951560) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 7305703364793423233038) (lf 2617434119)) (node (lf 86441664369572614550798350) (lf 6420169578360718196752) (lf 8781532981377116962864) (lf 86441664369572614550798350)) (node (lf 1564851) (lf 139649520042028) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 936839992360697894) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552966797) (lf 3457393) (lf 8781532965983954173972) (lf 112711552966797)) (node (lf 7046897713) (lf 6715317487938654404632) (lf 8781713142954398154832) (lf 7046897713)) (node (lf 1026937276495052932) (lf 963875885588070454) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 1130531063778312272) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 139648916717592) (lf 747687700647411744) (lf 1543675923)) (node (lf 105015240155303) (lf 1008923974476415000) (lf 105015240155303) (lf 105015240155303)) (node (lf 7449747471) (lf 1062934733338279944) (lf 7449747471) (lf 7449747471)) (node (lf 7852679221) (lf 1098953083653980168) (lf 7852679221) (lf 7852679221))) (node (node (lf 118208171532435) (lf 123158390014004) (lf 9002758795676143108132) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 7895981169550786134046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 85222217744406) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 747674506507845644) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3473689) (lf 8781442889593360089100) (lf 1138821)) (node (lf 31338296188937) (lf 15033958467) (lf 8707755005684329529380) (lf 31338296188937)) (node (lf 105015777091751) (lf 1008906382692761630) (lf 105015777091751) (lf 105015777091751)) (node (lf 778333) (lf 137999849668640) (lf 778333) (lf 778333))) (node (node (lf 79791760533807327459983364) (lf 3260743) (lf 9076861011850404134926) (lf 79791760533807327459983364)) (node (lf 1368227) (lf 7527046280379342618640) (lf 7674728341350577111096) (lf 1368227)) (node (lf 12953559197) (lf 1008906383766503470) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 1130531061630828592) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911367) (lf 3441021) (lf 891795194289324054) (lf 96217938911367)) (node (lf 24741897609229) (lf 6715389545532692463640) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 963886881375436884) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307833036972) (lf 1130538762238869612) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 83417800140907063963435012) (lf 123155771842588) (lf 828759092217905184) (lf 83417800140907063963435012)) (node (lf 3288702993) (lf 1144008873821437980) (lf 3288702993) (lf 3288702993)) (node (lf 15034097868) (lf 1044920335097200652) (lf 15034097868) (lf 15034097868)) (node (lf 140204310421687) (lf 7305703361494888349704) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 8781325797102559870990) (lf 1409359877)) (node (lf 828746454143238280) (lf 139651667558467) (lf 8560081975002093977638) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 1008922875367424030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 130852286480416) (lf 1826971) (lf 1826971))) (node (node (lf 13624500363) (lf 3539279) (lf 936830091722489876) (lf 13624500363)) (node (lf 3154436103) (lf 1008905282241593360) (lf 7674737355146901635140) (lf 3154436103)) (node (lf 17114325167) (lf 7896161322331974303790) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 1130531062167699512) (lf 15906709733) (lf 15906709733))) (node (node (lf 18143082815497) (lf 107215269789712) (lf 8560081966206000955414) (lf 18143082815497)) (node (lf 103915728511117) (lf 864790094702608408) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344237589254090412032012) (lf 139653010784332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976913) (lf 6789068426640514777096) (lf 7449976913) (lf 7449976913))) (node (node (lf 99516339626117) (lf 139648580476958) (lf 891820483057057824) (lf 99516339626117)) (node (lf 12282405043) (lf 7896026204447548293148) (lf 12282405043) (lf 12282405043)) (node (lf 51132995510293) (lf 1130504671069667342) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056427) (lf 8707745983091911983112) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3440943) (lf 7231862345302922264590) (lf 11074183301)) (node (lf 846763051944411276) (lf 6420151563962208682000) (lf 9076861025044543668262) (lf 846763051944411276)) (node (lf 864792845495992472) (lf 819749695013699628) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101304989) (lf 1062939682415673380) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293049483) (lf 3490139) (lf 8707655917696434176020) (lf 95118293049483)) (node (lf 3288653833) (lf 7896125277042280857616) (lf 8707800060372300988486) (lf 3288653833)) (node (lf 1663171) (lf 123157382496308) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 1071964473856475204) (lf 7986798631) (lf 7986798631))) (node (node (lf 114910844559503) (lf 105563317362712) (lf 8560181045397803286550) (lf 114910844559503)) (node (lf 25841409253391) (lf 123158188458008) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 792718755695558664) (lf 130305886822541) (lf 130305886822541)) (node (lf 7047094321) (lf 8707538817509052563464) (lf 7047094321) (lf 7047094321))) (node (node (lf 84023517438318590189256710) (lf 123156979802158) (lf 1071984262045827104) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 1008918477186629660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003847) (lf 747682760227078164) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293443) (lf 8781695088973470040072) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 8781442890692871716878) (lf 10134560903)) (node (lf 999886538786652302) (lf 702640711539064848) (lf 8707755012281399296048) (lf 999886538786652302)) (node (lf 1466539) (lf 1144026467081486380) (lf 1466539) (lf 1466539)) (node (lf 123709958095056) (lf 1062940781927301158) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7527046286980976582794) (lf 3228021) (lf 8781541973183208931348) (lf 7527046286980976582794)) (node (lf 10920940896786848202760) (lf 7822122132363240767512) (lf 9076861061328427384936) (lf 10920940896786848202760)) (node (lf 47833655336967) (lf 963870381587365942) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449976939) (lf 1130534362313244752) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 783715955829489692) (lf 891802890870751264) (lf 10134659219)) (node (lf 131403519221903) (lf 6420178592157042720796) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322848423588385046542) (lf 1130537656016338952) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443662517) (lf 6789140484234552836104) (lf 16443662517) (lf 16443662517))) (node (node (lf 6715326495144419672198) (lf 123157516673078) (lf 7674638258362913259556) (lf 6715326495144419672198)) (node (lf 9002857885867424645268) (lf 864786796570329118) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 747682760361295894) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162383) (lf 936825693675978764) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 8707800028486463782924) (lf 1138823)) (node (lf 10330428900450345598984) (lf 112163272884296) (lf 8707800041680603316260) (lf 10330428900450345598984)) (node (lf 135802102669479) (lf 954868684722700318) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 138001057775648) (lf 778315) (lf 778315))) (node (node (lf 684626317392527492) (lf 3457353) (lf 6789077440436839301140) (lf 684626317392527492)) (node (lf 3557138469) (lf 6715398548333900709904) (lf 7674737348549831868472) (lf 3557138469)) (node (lf 864795044384964764) (lf 954868685796442158) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990851) (lf 1130534360165761072) (lf 1990851) (lf 1990851))) (node (node (lf 783713206245908618) (lf 3383707) (lf 1071939182068498454) (lf 783713206245908618)) (node (lf 59926403915789) (lf 7895981166252251250712) (lf 59926403915789) (lf 59926403915789)) (node (lf 630859) (lf 139652339597398) (lf 630859) (lf 630859)) (node (lf 909419) (lf 7305541231908302716936) (lf 909419) (lf 909419))) (node (node (lf 83418980840616371656237060) (lf 774706001822973982) (lf 1044931877552914464) (lf 83418980840616371656237060)) (node (lf 106114751783085) (lf 7527055294175667142684) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329734800) (lf 1130534357749841932) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023669) (lf 8781442887394336833544) (lf 2023669) (lf 2023669)))) (node (node (node (lf 2483134469) (lf 3375401) (lf 828740400520101902) (lf 2483134469)) (node (lf 1302683) (lf 123159530987604) (lf 7674674288259443916838) (lf 1302683)) (node (lf 3825655833) (lf 139653010407454) (lf 3825655833) (lf 3825655833)) (node (lf 2056395) (lf 138005219033120) (lf 2056395) (lf 2056395))) (node (node (lf 15944059559941) (lf 3473749) (lf 1098959680723746836) (lf 15944059559941)) (node (lf 100617059360903) (lf 7896026197850478526480) (lf 9076689904751377694788) (lf 100617059360903)) (node (lf 869299194305118384) (lf 1144031964773924910) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 1130534360702631992) (lf 16443613413) (lf 16443613413))) (node (node (lf 44532435656717) (lf 963859940119330832) (lf 9076590800270807924758) (lf 44532435656717)) (node (lf 130303739076749) (lf 1008905282778464280) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 698134917183275016) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944113) (lf 8559955857719852957704) (lf 7449944113) (lf 7449944113))) (node (node (lf 7822122132367603810436) (lf 105564660326444) (lf 1071964470836232224) (lf 7822122132367603810436)) (node (lf 16308953267) (lf 918839887569453084) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509879316) (lf 1130512367651176462) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310388927) (lf 7674737322161552801800) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1105927) (lf 3375413) (lf 8707601871202370748430) (lf 1105927)) (node (lf 8117414155484147122316) (lf 684626313029550096) (lf 8560118009296671146032) (lf 8117414155484147122316)) (node (lf 516139) (lf 918839888643194924) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 792724804284579878) (lf 1826911) (lf 1826911))) (node (node (lf 95117487743109) (lf 3162467) (lf 7305739396888977145876) (lf 95117487743109)) (node (lf 7046750217) (lf 1008922874427899920) (lf 8707908146763358076998) (lf 7046750217)) (node (lf 97926681079912863791333380) (lf 1008918478797242420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 1130531063107223622) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559497) (lf 918823944382414872) (lf 8560226081394077073430) (lf 114910844559497)) (node (lf 91276186993368266130636814) (lf 123155503448088) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 882790748243132424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679251) (lf 792708304429383688) (lf 7852679251) (lf 7852679251))) (node (node (lf 100615582834835) (lf 105565197197364) (lf 1108016358136594464) (lf 100615582834835)) (node (lf 101716973740181) (lf 1008923974744850460) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672326) (lf 891797948303196180) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 9003074032256896827400) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 8707745986390446866446) (lf 11208351879)) (node (lf 18144022470681) (lf 1008892088101863440) (lf 8560226095687728234544) (lf 18144022470681)) (node (lf 2056363) (lf 139653010522156) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 1098969578946330662) (lf 827427) (lf 827427))) (node (node (lf 25840603766799) (lf 3162487) (lf 8781587009179482718228) (lf 25840603766799)) (node (lf 3020251147) (lf 6346391613663047041048) (lf 3020251147) (lf 3020251147)) (node (lf 126457193447558) (lf 7896161326730020814902) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943787) (lf 1062977065811017832) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 105563585798172) (lf 1071946878649925664) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 7822131141761518780444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879004368910) (lf 85221546655756) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 2023543) (lf 8707601867903835865096) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 12885491747) (lf 9076590807967389319204) (lf 7896026205551489900678)) (node (lf 65424767508503) (lf 1008901984646184990) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 882790749182656534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440913) (lf 1107962482066194444) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 9076861010750892507148) (lf 1204363)) (node (lf 10268893333) (lf 15033983048) (lf 8707908128071660404772) (lf 10268893333)) (node (lf 105015642742935) (lf 918821190503039006) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955020955674) (lf 138001997414432) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 83572548509828) (lf 3457357) (lf 8707538824106122330132) (lf 83572548509828)) (node (lf 125905692565637) (lf 7895990169053459496976) (lf 8560226100085774745656) (lf 125905692565637)) (node (lf 12953575607) (lf 918829986596061230) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 1130538758212337712) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 734173610343907344) (lf 7305649325995941199894) (lf 9346855575561)) (node (lf 90673421238059478307602444) (lf 6715398552731947221016) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1053954476615417994) (lf 963886874261880904) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773452463) (lf 639585916024897544) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 105563720015902) (lf 882806686598234144) (lf 99516339626131)) (node (lf 864788446912544912) (lf 1144009973333082140) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 137998239006734) (lf 14295916691) (lf 14295916691)) (node (lf 2023609) (lf 7674674271766769500168) (lf 2023609) (lf 2023609)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 1044913185855111182) (lf 4630814725)) (node (lf 18143888187405) (lf 123159665205334) (lf 8707745999584586399782) (lf 18143888187405)) (node (lf 12416639157) (lf 7822203208151649861676) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 828752501791981604) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217805837) (lf 3408215) (lf 7674584206371291693076) (lf 42334217805837)) (node (lf 1035923583015338118) (lf 954868683783176208) (lf 9002947964452679057476) (lf 1035923583015338118)) (node (lf 106115624272048) (lf 105565196451892) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547813) (lf 891820488761327684) (lf 16443547813) (lf 16443547813))) (node (node (lf 82209907429036952849072140) (lf 139648916652048) (lf 8707691947592964833302) (lf 82209907429036952849072140)) (node (lf 8707655931444491223180) (lf 7527091320773662916632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 1130484879457419272) (lf 130305886871693) (lf 130305886871693)) (node (lf 893033) (lf 9076464691784659927048) (lf 893033) (lf 893033))) (node (node (lf 7822230220957885309060) (lf 918841537910636588) (lf 1062958370958917664) (lf 7822230220957885309060)) (node (lf 31339638579237) (lf 139650862907420) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832803989) (lf 1130531059349127182) (lf 14832803989) (lf 14832803989)) (node (lf 1148555359906676926) (lf 9002902895471056437256) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4764803079) (lf 3506485) (lf 6789149494732342476814) (lf 4764803079)) (node (lf 34636696838159) (lf 1008889889078575120) (lf 7305793455477668479024) (lf 34636696838159)) (node (lf 1548467) (lf 139650863038508) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 882796796832153638) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552868493) (lf 3342691) (lf 7305793440084505690132) (lf 112711552868493)) (node (lf 3825508361) (lf 5829873772398985314328) (lf 9076861042636729712710) (lf 3825508361)) (node (lf 125907840311429) (lf 1144031965176578100) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 1130534361642156102) (lf 16040911015) (lf 16040911015))) (node (node (lf 936845489248256140) (lf 963853888912908312) (lf 8707908120375079010326) (lf 936845489248256140)) (node (lf 91277957943850287122137102) (lf 1008918476918194200) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436432399) (lf 936833943771676680) (lf 5436432399) (lf 5436432399)) (node (lf 16577880243) (lf 936823494652723208) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171548823) (lf 954862087988478004) (lf 7305658340891777351716) (lf 118208171548823)) (node (lf 134702591025317) (lf 864785697058684958) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134471) (lf 1044920335634071572) (lf 14430134471) (lf 14430134471)) (node (lf 3178761) (lf 666609712812425228) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 8560226076996030562318) (lf 13356032135)) (node (lf 10625473221738958618640) (lf 711647910793822224) (lf 8707908134668730171440) (lf 10625473221738958618640)) (node (lf 4094074925) (lf 7822230230848925761582) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1130504673351368752) (lf 1892581) (lf 1892581))) (node (node (lf 3154370575) (lf 3309943) (lf 9076843000750429503508) (lf 3154370575)) (node (lf 90068884478223274941366282) (lf 711652308840333336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 112163071557704) (lf 57729259987013) (lf 57729259987013)) (node (lf 892973) (lf 1099005862830047336) (lf 892973) (lf 892973))) (node (node (lf 15944596496403) (lf 107212853280796) (lf 828753594659684384) (lf 15944596496403)) (node (lf 8781505959233624260750) (lf 6641602571436743295004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 792718755963994124) (lf 5436448785) (lf 5436448785)) (node (lf 13798700558169410289718) (lf 7305658325498614562824) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13745439023113) (lf 116561118781524) (lf 8707691955289546227748) (lf 13745439023113)) (node (lf 93696104730989123407855654) (lf 810734799177547806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843415) (lf 1044920335768289302) (lf 1843415) (lf 1843415)) (node (lf 3326229) (lf 7305649320498383061004) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p39385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8c23d545da6aa222aa2dc73f242d5166315855089af0ccc07685210a9e481401984d68d3f003400b869f242e1a8c19992050a9e03b22f3c5e70bc618eaa2bc56b2431515614486c70cf94f4e26693d2a8a701fc9b5544ba892512c0e85451840a45c2a27c6bd0b824f52393c4cb0e4d51361019170a89750f444754498d9a17542785447844613e6037809a885b1b8403984f8885710ac233842ca88b018412d81cea8870184051800a8fe323ec3f85441802200340f7543f801a07c2279c4cd09e550f6470880491f301e427b43ef8f0e1e240f943eb87de117c1f548bd80fe22f246cc5e909e51de633e877911b2241c47c543b8c4a188425587bc83ef010404a801701d907ce0fb801903e54e663c49398a87350e4a1d917305be4692a1dc2e305d645aaa1ccf611eb20b847a954379e523d9c1e58f52a86b0a3402582a0a86710e42198b3aa86305bc0da4713803e034446b470f8e261a04387542f922221164748844a85b09440b788d6909321ec424542b85ea0d72a14c6c10551509e2de863a84e7118c22e866304e55096209840d08f50b0e25484ad0585508e4a6827b133950862538424a83f05bc0f8541d8cfe1a04391541b913624344535419894612eaa0bc6b9269150560b781baa827029c0765411a66611ec3af83baa81f2c6413d8be8a81b49e493d872b24ed4c9e11b93270c75500e11b86212805502e37182c2a813045418180a7068521de22d887b10ed219e4818866a80f501c5798279160d501e13d827d16f550165a7827b1835500e08a827284ab08d412a5401a8022ba413c8afca80309ec13e8b70a7ff029c07553fd847608d407553fb814e044a9fcc291060600a29fbc4a1096d4fd600d869aa7e71b7c39248f191c223c29f8c22327594fbe231847506754fb602881b6a7d70a3c36f869aa7d305dc2f185a6a7cf1b7c03882bea7cb026c04e93e380da057a9e0c06d27814f8644489050fbd4f7e00c93dd803e044a9edc50f0a0635729ecc30106e94f5e48788b5920622d29eac4cb27a7011c27353d18d361eb43ae863aa69f0a1c9a78298a79f130c26b53cd920a22229e5d3cb279a46141629172a79b0b741689166a79745a48cb82cb22f9425e1048203041e425a9e4ca5d14a6072c52553c79c4a377c10481fd1ac601bc6ff4dcb9b9635040fe8d3c9b9708241018dcaa7871eb49e153c589861a8c28484d6a7871d6431d53c1860202ac08853bf82de06da9dec271096212b408c40f38cd212c43df40ef81de003c079472989521ca23c8c7ab0cca1e443de53bb8466126c0e28264a77308cc24e80ff04cd4ede25287ab0f021ef2138c23704e14ed633093b38f5612943df53b18bb64ebe3eb8820837f2d3c13e8bbc837306e400881be898300140008527018512fe14680450d7e0f7c153409f8982117425f409d813e003404e53ad80de02729d5c05109c51f2600587c90f8d4ea637a851ea67302a429c80ec89f701f427d480d872e4ce22fac903101913ee26685f50dc213ea9d3c4af0f814e9635984e0a7471ad437553a1851e0afa9cdc28f27354df6266937ca73f0da49cec28f0dca0afa9cdc41505814e6625587baa72f0a3c36c82bea72b19442ab5393875e109a9c8c05103754e3e00f81f0a71b05bc0fa47c18f561f029c5c28f05754e2626684f4a70f132c146805300514e1635c854b09c14e0e2a185908fa31f444794dc59b8e371431d53818d82014c27244f58bd613d29bfc6d726ed4df62f584f88fff05c423d47d58faa1ffa058c23b01610d9e1b3836108f54dee0568112a6f3133427a5377899a13da9bac6dd0dca0dda9b5c4cd26d54dce2b793718fb2208a9b7c6f10e414db63d582c30dbe1b8c3e0536b8dca13da9b4c6e305814d9e14782c2a6cb05bc0f753018c9e4c029b1c49504a54d860d881a10051094e3298252a6bf133427d535d899a1b9427d535b8caa09529a9c23526a54d6624784bc8fd323ec3f45351846a4d42452c91711494d5e0ca88830ffb23843fe48618c9a154a3eec7dd10c14d56483887e917b1b9416048ab922e22f23ecc7d91155210648688408faf1f5c46053538caa4d462478254a69f2214469882ea6071954981534d90b6240c40a53058cfa4c1443e47bb8f561eea9a5c2370476044a9a4c6f10e154d1e42d8903121d4d163eb886708014d0e1808376a6831a2c3488720a67f19fc3408720a67b4bfc489533b810e3d5a473c7d911cd4ce624684b6a66f111c983533581c60952999c291052611ea998c30106814cbe28d863aa65b0b2c8bd532b80ea044a409c7d90ff204fa3fdc90d10251f6e3ed87faa653043c139532782ee09c242cc90d10b14c9626784d10c7524c6499893100514c8e2cd85b6a643121c32492fca63f166c2ed531d8dfe0c7298dc3af26330c04248847aa62f08c43248244a62b124c989c1a725ed4c4624883a70681235e12a8251092606ea394c23703ba09c2393c6bd09cd046639386890e51045e08b8017023121563ee88548f8b1f1446b867c90a323a4428530f91c6212e48b884aa61b05bc014530b846e09ca485c90d1215207648b881c904b2354412530988be109a983c48b096d4c1648288d6a60708d40739301892a095297fc7db10314bf611880b9048e4bee09f92f9902624343fa4253846a06a412952f7846a094a97ac5190aa1) (ReplayFast.packedGroup 6 0x1a7a403c75507ee17543bec1d10efa24044035445a3f6073c98281cf00b6482c27f9205008e4da6038809a81fb47ec0e780fd260b0b548f048c18cb2145c30f88c10bb503f602d80fd2242088c037920b10fe4c14161c2c320a54c1602d806f02960da47b9c095001e045243fd1fb039e0b9c8f744d7851e108c9b442c3851e51c42b582bf0dbe486207ed1fb217e482c02d816709ae48743e391e100e20b0c07e47c785aa073a161d20b0dc60b0a26bc4c528950b0e14794a08577238440281cc83a70a3c161826c81fb23f48f7405b839e3dcc17591fb01fa017c02d920a81fb23f48f781cf1ee60b5c8f0828f01fa01fc37282bf06d651f207ec1cf24163dcc16b91e1051e0bac8fd88fd23de03f4a54912081fb3dcca2681cf24161b142628f730a0e03f42e684f1111e23844028889120a1f7c445890710fe0b5c8f081d300ee135c829808f000251120e9c1cf24161b142628f730a0e03f42e684f1111e238440282d723c20a3c47e91ef03a60004a5141d39ee6073c90586c5098a141c07e85cd09e2223c4708805111224143ef82d723c223f48f7808f023a521c2e6828f06d20aec1f887c703a5135e0e78f7305ae4784006807709ae4c12a22d44522e103f60e78f7324160b5c8f0828f05d647ec47e91ef29523dcc890944d01f952d614784170dc60af207ecf73039e0bac8fd912101fa42fc115920b0a0e2d54a5a85d5243952ce14782c1057e10241b347138caa1c4a07ed20b296603f4a5a921c81fb073c7b982d723c201dc829800d03fe141c26294490baa222c07e8907023e21fc26b9000a96b073c7b982d723c20a3c17591fb11fa47bc20b86e328e20af2a59cf7303fe059c0e7920b0a0e131416b91e1051e0bac8fd88fd23de485490e94490baa223c4708805294707441f894a2a42b0a3c90a48d98dc22362a2dc6b928b522ce48688b2a9634f0c31d81770b4d509e03f935c8b8f171ca1354af8b6252b626184d8a9571e7c90e54a9882a01eca51d47105755286a3882bea92f1b7ca3ec7332431502e03d828f0846502aa38c3690d3f0daca3844d7823a23f48f78f73039e005c34f84d728b522f614788bca8f31cdc90c405b80ba016c14791e09183230448188ca80b7017402d91e1224222f620a88bca8e702a431d545780f24d7a90ac6e328f923f63a681cf839e1e9c90a48f7844e525a2f7c5f30bdd20062dd863a89ef133427b41cf839e485436b84cd100213de03984f6900323dc40091e091ef48540e786cd8dae133403f84f6839f48540e7947889cf1b4c37541cfa4161b340e78f7300da414c90a88f70d9a073c7b9807123c201bc89083f324161b44144806d20a6015c90a879b0f42487490d85d50eaa1df447e88e110660ad42b58347243219d437541cf8d9a003400e920b039e485428092050f4e1e6c3d086b328fe139c8fd921d243642fc1f586090bf608341e482d3166a47842ea807b22411b3690a87a70d9923de36994568d9b47ec905921529423dcca5191ef292642fca5392050f42486c1e4920b0f364874366947323c20fd43cd921d0f42486c3aa94a511da241447b877aa8e751cc90554a3a42a0b348f086d9242a1e6c90e87a124361d5414782c129260fc485f83c92946529490294a7808e1acc9ea86090135529635485b10ed9528e90a87a12436073c3cd921d0eaa1b34476890511ee13b43be54a1a3f6073c90a8501240a1acc16991e10db21bac90a47ef920a1fbaa49c229292d51fe3599450a8df19843374005800a0732a28c5c328dd21b648b886d08b5073e90a947f039e1e9c03f91e100e620067b982d323f51dfe1fd877e8cf32bfc33c8b22839f4854a3f87a7039d1f1e12c81168cf312b413640fd805e059c07e808e839f482c0e7806f00e219e48f091fb22420fcc3cd94508cf301bca499120839f482c7b991fb294247ec262805722421e6c3d0921d24361b342ea83f728921d543bf40fd8fbe241440087e310f2224c3f089070f8e131427881cf0cf203f400554a180f60b4c8f0549f8d221c92a25c5d507ee512aa4ec2290086025aa3fd21526fe51faa4dc28f117952663c6842aa92b086c04d54518856514459e547fa8fe3dcc90a87a72416525411191fb098a1e6c3d0921d24361d5404d802b008e010c90290bf0d520f242d884d90fa21db2a4ad12123f652540fd8201217e525e021809aa92b525404d80430f4242fc8fd921b07d60f245985495a242482ca49d1fb0f361e843018229243a486c1f590bf0baa0f2466654918996139aa47c65304a119d634087248ce72414400454f899601342a746718cea19cc33885d528920fdc3bf548d87b60f5c23d5305a0a6047c80044138dde4c12206c40d0826517aa45c369272d5226346868f0051521e829812722e1153e2a784e48a9b153429e863a8bdf17bc31d54858de21c84a41c7810d3551fe90a947f28f21abc16991e129031b64375490190f22402448c6cd098a51242ea877f91221dfc46988fe8fa31f44442547fa42e1e843d8921aa8fb105c160547b8de21c929c6c21d271951e63d391faa8e751cc9cb546f899651baa3bc7fb103d51d6184847aa8e751a41b49471a43215ac829546f80a2139aa36c6d9273551ae14782c0a8d30dac9cb5467845a0272a32c4b10cd209c2a31c00d003a1af42e084e6a8c3170c0db545f865e)) (q (ReplayFast.packedGroup 6 0x4db6037936ca74b01bc9bc536da6f24db4906850924054e6e36e935ea7134154284904ea70b1d3c39e9220a7034c2425c537d8a4e4f129b6c50309fa481a9adc5210a4e14a4901920f266b1ae42725329a3da0b9c90648fb88620fac85e8fff11f6484a98ec0c900514c062c0805aa5fb12a490ec6632615486e369936e850b028c11f803501860a1441687eaa433193c2498254a42f01bc1118096a417193c128490da0b2243209bc12d026e3f7282cc5630ac2416248bc6610c9a19ba486d0510ace4842483c90723e20b348f1490785aa0b9c8ed490586d6240e36f93a091f708fc1e48ba291d347b43a7920c91c309e45e348df8dae4d7a46ed3252961236e11a942c91af08d446b48d5890a4bf20e9c23703a5224603488908ce301a433848d3851e4db2468c4872639028626580a08f8f01dc3e3477f80821dfa3bec06d0ef9233e2629448848b08c4122426184660982133c23304cd22e632a933485330a1c14c42478462091a124c2310491136e26184da84d308cc134426584660992131c23304c50ad614482b489e31314278487b895a4ca2413c87b104d206e43d881a90e3235443848ad91aa22e2450c8d5115921e646a88a08fa721e43e947e390f21f8a3e7c8d30f9d1fb646987ec913f23a444f489791d2225a41dc8e910751fe647487f890b7240c42d4839920620e2437c90d10dd1f3648687cc9137243444d4873922e21ca431c91710c520b6470882c85ff23ec17f482b91f620aa3f3c9070fcd1f0e48287c28cfb237c33e48cd91ba19f2465c8db0cf9187e468861e9193232c30f48c7919a187a439c8c70c3d21c6467861e90df232430f445b90e2116a41ec87308b51f36437845a85ff20f417f400b8f9a002a3e5c7cb00151f0e3e1800a8f9f1f3c00547d38fa6002a902c6910e1547ee11a948ea3df1b74279442d899a10b247cc4cd11f147861469428a2e313449f45121899e4ea285fc65d2771414e26593aa901b1284406500180fa4e22725c4cb2709392626593a491fb01ec9cd48f380fa4df2444c6d92745221611a930082f708e40bd47638f5a1d8a185c29106151ee63d587b88f7b1eac3de47bf8f561efa15ec28f0579147e267851e849f08d41274251846a094212bc23504ad0aa614682a8854f0a3415342a3851a0a8a152c28d0549138e26584e289d3132c27443bb85260eea2d3c4d10b4d0a8614682a084df08dc1374275846e09d2136c23704d9139626584e489c3132c27044d780f6135a3c8c07b28d913d603b948a858312ac3c840f38f5603ca0e7c4cb270102862a284e480cf11bc234842680b713d490580a100ca414c02d888500ce01ac8f081cf029647bc17391fb082a01bc14782c10dbe51e2442c05b00ce22149d642bf80521a3415f488580b6088c033487583aa00a23e3c14b01311dfe0a8809489eb133402d806700de13d21a2c10300510cfe32981ba85770cfc230834480cf0aec02d806700e24484034936b24151df60a580948ef7187c22d8875119d1bb60a5946680cf44848f0806705751a8600f80e88577448415d86a08a9f01cc1edc6dd26ed0aee02d822d01420f6c90e8073039e153c14483fb05a2524c04d809d23de42fc01580470082052c0b39205200245c482984c3288607f412d82bb0f99153e02d80a100e6153a350c1cf00b6028403991fb05aa153e9b591e087b713342f4842c81fb1bc438440a181fa07ec905805b039e39243e380a109fe4814265804711fa47bca3388ff01360544890801922e207f485f85c32722138c0db83db26b5136635c854e81431f1c35093e7051203f40fd81cf24161b14262805b1c9639243be90bf0efe448403788fd23de23fc902803d0f3e1e9490e921b0ef616c43aa83f109b2221443e88d3120a237447987c311125154a5284f10dda1c5c39f83bd0302173490c9217089e002c0fa84b3096a0284012817508f60c941b2830a8efb016c021877d0eff1f1c9f3877f24154c6e253931a8f8f4f9c3e391fa9033206422d887591aa21d2a22c6df0e414f9e8f0828f00b6073c3a6873323de48641b593e68d43016c0e786a10d46486ca279204906b01c490a42c390f220d207ec0fd2416073c16184ff240a170c02d945b27a9240628d8556900b102423d42c380b6010c16191e10f8e47ec3bf877da88e4482161c05b00e208a402188fd23de02540a582c281fb016c0e7920b120213fc902944f243603f440291e1217e1b1447f912102ce52ac3aa85d507f61df2982c14b0225240607e880523c2482c48091210eff073c36284c50f3e1e9490e921b0eaa17543bf94489203482c85f80fd00b6073c36284c51202486c35088ff240a00f42d884d910fa241444484f100b623fc90281cf0f3e4c1490e83f10ef523fe02394468ef71d5435086c5098a00f42d884d9110a234c47f877aa60b173402d806f045a07d4008944692031e9407e488f83ea007c08a480580b603f4038920b039e08b440284ff0136011c902480581fa42fc905805b00e2485490e828f039e1314982912102ce1754a24888f11c220140e883f112014c1602d8071051e073c20a8901a92e0b0243fc665274d201e05681148d3f1b6c378869a81fb47ec85f81cf24161b1402d80fd09fe4814a27921b288a088c8908167100e4874982805b008e482c14780710dc6026415f887f0296) (q (ReplayFast.packedGroup 6 0x4cc282dc0df0aa907660ec817a9fff05140a98fff211d41560eb93f8a0a301bc110809a8fdf011403890208ce71ad415242818ace415201bc25b01460c4401b823f05020302002c0610fde19cc0028100a09f15e496582952516407c15d85550622149c58a479185ba0b1416c92ef249e1e4495650218db21ad4664d46b27420a9c98d82a497831b04153428588d20d020f1c25b1501002e142924f1c8e4bc45e0908f001641420e8c6c10549002e142924f00e2002c80f804102a20262005c285249e526c1f880712042440c5e0908f014600d4664815726ba026404e85cd008e01140fd81e3259648a48b284c3050e01840b3800b03a133265e0908f25d60a146644a6b86560a92401c06f04420252142c8032042440c535815702a24bac8ea904f255a08b414292ef20b607f48b29447008a0b2c914505ba206475480f823f15d60b2c1279229092a124c82bc0450541413e535815725d60a1416a92ee94d7200c1558bc1211e519c956809d044647548b2842b04b60fcc6038ab304da12b407d8c889007200c82b9228900740848818a6b259600f4261904f25d6055ca3392ad1782423c0318289008a0264a23807322ca475496f816707e6096c27f81cd25de200c35a87c9054a028c195901e94d7413c975815728ce4ab4155902122062f0484790572452073c360854511fe4f5480f9165085647ec8ea83f3024208fc5355057a09e4bac0ab9467058e4ab282ac3db25e141462b592dea09f0aac5e0908f209e4bbc1429467013a4ab411191d522ca10ac096825b07e62ac42d78a7a850b40848818bc1211e04740a891d5203e1e9c956820b050a148429381912595413e281850925be4b2c0398047013608b416a92aca043010c114902125be4126039809aa0432f04847902104520272810c1571fff158c9754fdd80e64dfa6d0c56325bd33269278e470ace4bc25e0c06d029602640229229013a332497784f5249e0b1c5e04cc985c22f0611692ac921b011c04c4907834e124c32a92f68ab70dbc08a45558aaa188c2ad490386e61b7c9b3434582de0d14a0f480186e6240a2dfc5bf100107360b38201039923ee290870891d305bc9c848838d121c2243bc4a3097920b6369947a9057118412a440b881607d2362c4a109751576258834f8cd24c2a0b4c64d0aa102962ae816900e20294362809d013601049ae834f00b51b160b4807126ba029402d809b0056011c02080430ac6027408e920d24063ffc33c8527014622043f48bc10185068e0d1817a8cf300e49be416982d215762ae856520a2016c82c84e70d5e1d1482b43c18d5252b20b4c55d0aca4c04052816900b6158c1e046778ba6308c0e28cee8ba707240e38c068783447c72291df22de096c1e082050f4e47e22aec55d20aa1d2c02d455d8c1a016c2b1874b24190f0657f867904da0ab42548b3c869f057ca3488e8848311742174191808e1acc272416b8c5619ba052c05b014a4c04114822d02d64084826819102a2090482a87a107d6416c1e4809f197d06460b5860d26020294020825d2092016c8288229204208b482682d520aa416427387a10d660fac82d8191209d05ae11682290c1a4c04052804102d2016c2ae83c102a2158c88f90bd22de47e412d834f02d61e841f5921307922ffa1e0c22d00b609742b1911f22de47e48ef812d04b60fcc53f83c115651576116805b0ac615722e8c48f25ed157688f920d22de47e4096825b05aa477c038855d02a24ca22d7c4a304d9157653f81d30dbe24321e0c4a904d909fe1d8817a84bb01c404c416b80e21b640e94137920e47f48ee82d123d102960fd816900b623ec114822d026e05ac30686771b423f748279025204240c48269051014a41543d0905b07d606461e485b10c12332a0c7c65504a10296034823f02ce149c01c84f126fa17442e9888111061fa441587fd0186031c0c8818f0aba029423f85af0782187c43b825d04fd19de02d860d0cee158c7ff467780b605a447d822903f605ac09b860d0d8a130c6648061014600e42938563217a2f040b380c30fca1fa43e188810cee4f3a362c563240505ae09b86c5271215940b546c58c1a1b142b192031ffe45bc5e080390a4e028c12d80c305031fac41682808d8b447c27e911c89e300e4362937d28ba13c2723c071120933262b1911e91f7011c98088fb1fba08a4116944f204240c4826905b07d608fc1e48ba323f6094432a84e291f74c04023805b0c1a08a4116944f0ac60fac7ff916f23f242f4909935b11f60f2412886551991390e331826e97833ffc8b7823f217923a62b38563242117262e487268c1b01cc9bc456580e6237a2afc66904e9130628d80b086a73914723863a801750f400542438d5e1baa0b4c06f02d2511c02180470022088c0f881f50952090c985434fa3be47e416691ec848718a431086630c1a1e842e5416ba0a213f48274169a88e011c008806f00b64db49d2822303e207d404e84a902d205ac82a905120b22414120c74f209505ae2b18567242224144744169823a09640218041008e00ac02d81691fba413c8108527261640c4310862b047e09442a98bc082d3158c2af8565241a390c7ff9203217a477c05184c326fa0a24031887d11021f0c3f787e902d605a42608101048609041a783530ef54ca699491f8826f04dc81881251fc9) (ReplayFast.packedGroup 6 0x21c4489550f87a254363ee88baaa17070421554cf8fc2023a1ebc3d7299e2d1ca84c60b1a09541e3028d00aa0b145c296550384d21004a80c867104153fe36f82bca9fb193c97b54f3892a53caa7dc59f02f553e6164922ea9ef0adc0848374a9eb206c45d54f38c9e51c2a77c0db29dd53c61fe825b06ad53be127834106760694a7654dd8cba5372a76c6bb054d53ae25294e682e31234a5e823528aa193c0b892f687af0f5c3058d29094a53a624694e7889a12ea470c8e1159153960d383e8a95f12341cb94aea9c7243c42d83d287ff0ab41ff54e18a2e15ca0d6c1ad07d1537e1fe825b06bd536e03b8028a8db1a0ca36440d889a027a1ebc48d299e536c1ce8a5704f22bac5ab823528aa193c97b8b5902e312343d584a50cc2517c3de84bb0ebe05c41eb840d0775536ea67848d297a2d62a6ac06d023553461af886990a221a2a67c1fb04ee533ca6a94db29a1537607f8268a9a35334a68864f1a09536e1ce94db297a34a2a6dc39d297a2f2406d9454a9ab09ec13b8a6f1592193c98194d529b3164433754d7a6e215caa6ac6611595534e24f8443096d5346a6794cd28e22d1c609827b1575533e2468495299b2ed45a382771825532e3318728a9930eb4156883d10a20d62a63c49f088612eaa51c4ad2945531637084f2a6e719740e584ed26e609a2a4fd49f0ae5530e0c28244a9834d1c1e854bfa882511aa5ec4a50979185e30b8530a97706cc97b54b98892027aa5bc8b50b6552c61cd94af894212f2a56c64f0ba1440e2cd91030a5952ae23f863f017e52a60c68248a947042c90e451389da144aa50d33f09cd527e9b88268a92f1b6415e548f90aa22baa45c80b0421521e022809aa8fb147c31d54799222227c298547181b60952405c7fb101551b63488708a60f127c21d9306a8d3013c150545d8886027aa2dc6b5054551563279350a89b0a8c150867f001a4e82a25c64f04a9512603e9378a887127c22084baa85b1fe44115429894e20141bf53e98436507a9f3ca4f01fe292a9f2c6b527c3011415253c58d661baa126c049037a08d4126863aa61b01d498653b982e20eea481c07712054eb61ae885110794eae25886690f794ea624c82f50f9a21341c3835ca74b19843de52ef80f20f6a956c6d327450f062d883c0a49f1f64463508f8d820282400c07710011dee187877a9fb3123c25d40598d16527a005c059249e002c7ec908f05a64ab2945c04b0549484e35f82a2a11f1e9c9778059249e002c16b8fd88bcb1b042f24da1809e423a02cd21325de36840058fd900b20b94945539f8cce4c2a9c4c00d054d4df63ad83ba800b096c0024cc98d82014c664536da7424c6ca3543e3809e1afc1f182a6a6b722fc2eb5229809a138a909c059242513a6360805309d13c3e054912086db1bdc185405980b20dac36f867500b20dac36f93a1001a0af40058fd91e1e3c349ad92ef05d60b8c9569229081e10241b6535b80163f6402c8f0f1e1a1e9c95682df24520a94153832906420ebc23d84ab02314bce31d92f182e6169a09cc36902714bae1ef82a68bcb014ca4845df8bca177c31d52df8b86414a965c6b30141172602885c88143013405051658a62440e44f88c6a11f1ad480fc3dd054d3ffe03e937e917b1b5c47c4791875e10a209cc14f07450166978813900b24bbc0058fd90f224a2c1728da08f230164977800d00163f647ff84f5211e15ac9bf92de80b300ac006800f00163f6416b82e905c6493c945922900a6013c02592cb2206407c02c92df0ac215ac975908f06d2053c08a40598d46002c7ec850d05c648a4174928b05d64ab416b924f1e1e3c343c888bd0dca423c8b294b300b2047c0ff832907b2023c15187e10d7e4d54a5792f2827304e497851d58dae1baa827d11f296619fc15382a507aa0c841b3847b081e4e2a09cc00b1fb23c3c786813925be413c97782d705d60ba4171924f255a4a2c914807f0dca52cc88fc32907b20a82827c00b1fb2408491482c90d9a493a810c6d727453ffe92782d31b431e9c956479180f2002c7ec82d705d2493c9cf928a8273002c7ec8f0f1e1a1584975856b211e04e497782d705d60ba4171924f255a4a2c914807706d24e2c9d08409081e19fc1b6c2a7054a0f64140c32108f504e60058fd91e1e3c3409c928b029e13d492782c905a648a495686b5054e0a94194832107aa11ec1b684b3074d04e60058fd91e1e3c3416782db249e48a403b902080c34f84047400b8016010488f92ad045a018496f8073012e054c0a292eb0502423a030c00b223e4ab47ff94668017447c956800b25160184038924f05a21e9c977406180c24bac88f92ad045a02748ea814d211e04743c89165203e002c94588f70136440c02281fd006e48a2030c00b0af2447c956822d00c2011c9f2406180164a2c80f81390f22459496584c30072149c827908f014601849ad80731b414d6e3c89165203e447c956822d00164a2c47b809b220601140b39229050e0c443e193298fca0312827d11f255a08b43c89165001601b447b809b23aa440c02281fd209e48a23c8c00b2516511c02287912451447e005928b223e0b349275301808a511a909c74d251547e62db88b51191447e005928b223e0b9c97751df808a45be35f82a6a23f002c9458f0f1e1a1fbc16c9228a23b19fc9bb50bd8922)))) (q (q (ReplayFast.packedGroup 6 0xd0431c82390c4e08ecac18e911afe563c71d95910ab2132c014828f1cae1a3c34382cb0dd63a32ac8ce3b062e08e411d89bd0a563a0426580290d0e1392ac7c46308ea0d04ac64d7b9af635cc6bc8349062626d2ac6c23904760a941468685005126f611c823b137a26fc0144999846e26fc4cc80ff1b6214ac6b9558bab160b1416d8d4aab1738e41678d48ab13562416e82d11c71562672682c51cd5560e3a39582ab0f05349a5558388c611d41a09583047208ec737958700520a34ac4558788c611d41a095831cde561cac4c2c51c9d561e34282a4ab0b05340885583847208ec14780290d0a1d1cac182a51c9d560e34286df05ba1bac77b49b5847208ec4da89b3005156061898d78aaff071c1314cc98dca01fc66443df87be0a8aabec0bf048d55ee3d786f50c7555e632980ad014e18ec232825483d7079c0f58028aaef0c1c1bd55758996133c2a85573871e021c0a155718952199c0f68270aadf12a40ee826caadb15bcab5c7d91185077e33381df04e1559625481e904d90c7e071825686370c7c229831aa99b121405c824696e74ae47e185012599114627e850b1f3905c62289565299a2dcc682864f168e09ec55d817119fe163406e920b2ad319bc31586050aae154c0289510aacf19043b587b527ae4c8a0b8c4511a0e2dcc22895651a0a1984290817118aa53343278235046619bc2bc865d0e021c3c24386452ace512c22e84930f7a32fc5a387890f0e0fbc3cf8ce30cee10d489f55678e02145c3d58521016614c444c88a310e621242cc95290c76324c7879556a8f31914a3c9526aacb1144a8455639eee487c16b91e4aac31a443ba555f895e0df63c386650f790de61be846906f106a60d491faaa7f124ca9f555d8466197428b88730b5614ca489c5171225556e2cd8872aab31984aabc4af0f7d55563279314aaa70374128553b894a5532a92c6e3057923863b583d088a311445b981712a4a54ec470553389420e8a470cac9089a23842478c652aa654cc3628ca4aa670e4c24386ff093a0bd407b9529107e212ca995553816602f49a98d1aaaa31284aa7c48f29cd553624584470975552e03b938aaa930bd407f835caa8f457c12d9086a19b402c11f90ccaa8b216c1e75543894a12eaaa0c665276554962288b7302e254ec2268233013e0e041cd8d29094a12ec22f847d09163194652849d05ea333c37f8297151a0c641d6883f19e2212c3c4842705565492a9fc1a7049d54f635d82a4aa77182c228549f893a1c6c32e851701fe527aa9cc0ff2a630d74a478572922b1214a55876b10362454a9354f182e64d963ae85a69877105403d9364970b122c25d4a8d90da20fc18c497baa5a0d72228c17116e625ec5c2827b151a0e442284a8d891e531c6278c65151a126c0e294550bfe52c406e8c63187654c4630445196e62e1413d897b091e531c0b894f104aa11445598cf1296203742ff8c8919da19dc677849d2a63196c07f871b0a2e15f4a4f4451891e095437f92f702fa02cca638437038a295c2289531296203746528c7b193e17fc22481f3013e15f40aa913aaa632a6c55384a12a5f112425d445189360bd415684512a4b03fc1ab4451909a213c42088672a5211441fe54f184f6123ca6386550c9e346c3878ac919e21c04a588437038a121c65282f5055a20f41d68ccf089244fc91d90d380f64e2a5c2c97b02e22e145ab4a5788fe295a5c2c48f0c9e515497b80b302fa2c4c37f94c7167a0e442438a571662112425d84a516b1295e1d68433052e0f34a92831e92f72dcc0b8953b14ae027c22494f112f62c4c1c88b8516b12e5635d82a2970b2bac04f8449094a19843de86050f322d4c0dc876b031a434a4bdcb732a7605c452b809f088654c422494f104ee07145c2897f12f611fc14b83912a5e128437f8bc9276a19843de93b70e3e1c741f7869b22361aec8984a5794ae0e6c5ca94c72a7254c422494f12a7e09dca9e8b84aa7f54e422494f1172a531ca988a5707362c4ca9ec47f2a5d54ee5ab8277178d54e65ca84bb094a2d6413b8bc8972b295c1cd838108ba11f424594f12a5e54c45ca8b5716b21984a9bc7890f792e56a788277170a2e54a9ac297093a0bd437f8319107e212c07f95338e360d72537c18b21b5295e52b827b04ee29ba52bcaeb04f2295aa97c4332a5d54c659e8277175954be1d6953104ee2c4ca978b22aa632e145ca952f85ea0e0c156883ca9e32cc413b8ba2907b126c119845b107a219c42894f0aa5b20944294ded891e531a5f0d347079d2dce0b88c1316e62f842508deca9c70e4414b831908b20f3a6f6cc27184a19843cf87bc97c32f842438bf105ea0e1c61384a5184a110c224844d0cc24ed46038bff15fe1ef438a8499055a52d43c383ef299219dc6f64b7382e22f8437f84871826309c252952d09763094247848b0cc22dcc5ff87bd0c0a0a5c3c48c21180e1dac0c683ad29c61ed2a96c4a50c923f645b9552b81ba4d4aa94c2f5070e0c72a93c7030c8a1ed2a92c85b1085548e28b8530aa43197c337551f856e508253fc7cf11990f5e2c6947c82e30f5c61383d702e22dcc609848d094a52f41ce84bb14fe09f42268afeaa3b0e7425e417187ae304c1eb8c2502e2309aa8dc58f02c554660a580b0aa2f035c0658028aa2b18ac2ab55138aa6544635c94909227) (q (ReplayFast.packedGroup 6 0x2f2aac9c47508d6564aadac74f1b1d1c3623184751bae0cec00186390c4e132c34286930e193bc62b18db09cbf158c6b94dd79b2a08ec11c93870c72189c2a9828d038601140148dd7005608dc72f8d8509fa05c46bb4e9992ca264413b89aa9cbf08ec11c828d008a00a49c38e991cbe3bc416887a71d8d3bc61668ea09baf13340e18463046a11ac11b8d871d7e149c4c089a51c3a08fc13b8dd712b227f411384b69d870a3402280289b2b399c6c581c3005608e411a86270c6a08ec16882c5059a3b9402d8ea9051a4e1c0228da1097e00a47618ddb1de2172c2d88985047e3882019cd951b0d00c611c823b00624e1c01955b18d5e4d226cac5611b293b3e2b08eceab5b1e9c6a947a38d5e11c431a86f10d361e8c3ce876292470c4463041c38186248c01581c30e763bea544c239046a013c1ee822b0369248e0e1802b1116118c23a89230676000c35781c300562a2444486eb0dae0b3c7398e630ad63692acbcea50a023a82ac9c3772b253c0e35788830dd500ce01680331b092a26231847512460cec0e1823b08ea11ac11b811b11120dda491c02b1e06248c0e180030d5e11d42358a8929020ddaac1ce190a023872544c1c30056560cac98a89272e5652544c3911511522616d82e51c7d3c0e0e18d6b0e7600aa449c46308e2516cac6804f07d1222e39d8d6a8387000c37881c31796222a018c031005a35e2448d5370e41222e00181c3018600ac4458d62911b14041ed8ed491171bc416782db05ca39ac7268ead051e1b7c35d958d2b2e19ee00a869a8387000c061802b08ea118c19d86bb291256b4ad88d8f047608e49c38ec703861b7c1678e6a83870f6c76a805f098604c401695b51e060b3c1728e6b1d5a20049d0946b11fa36f41a383f11bfe028c467888b111a224c3f887e30202023c0e188910cf61f22adac79f2b670b9475655b18f36000c378862f08d61ef4ad7c6d30e4156b6061800308c611d419d8d630da61aec3755489847608e49c383db1d3a139c6b14e9d9d3a14042738ed49d3b139c7634d579ab613fc6ab4e818b821382491c13b026235da061c74d0055030637893ea80c30b2c71d402b92463a346bf94892b5a3a140158d4f008e0304740402b80560b8c175850705ae017c71d8e7d1cae013c90a8dd11d3a030c0fd82251c2237c40978061119d030e02f802b046e030cac88df1119e07fc03055ad92463a34ad695af1a9d56b6a4489231d1a011471d82cb2b5956be16b95ada6d6395aad5c25b15bd56a611c82370bd607c2ad0c29b06755226a4489231d1a000cacf8e81047608e4ad08029099a3a14060c4ff018156864918e8d051a38ec14782cb1cad030611b80c0ab3f1ae4ac7c54309c9522674489230e963a3274cc52709fa285a669c24300051c362a9870c97971abc3854999847208eca4449238006090c23a846b047608dc36986d90dae3a541bb8e850ad6563a060c1711c21000e49180c100063a0402980471c76353c17182df1d1a1f963d38e7c800703046bf8e911246118c23a83410c72189c26986a70a5615644cc83171c76013c6e880451a9e134c01582350c4e18d43f2959f279e220444387e90fc60a8c35f8e990b9616c46698bcb01720614001559f8a1a1404ad08e8c8fcb01146a7804f08c611c43f2850d1d1a1e9caccc7a107d11f960278dd1008a353c01593cf1102221c3f487e32b32000c061c12f1c21000e04780030fca030aaccc04f1ba201146a782091c212666313863909a615640608d7f1d2214ac491846308ea0d044cc8045009e353cacc959f1cfa0bac3d08e8cab3f566435f83deab33374426986270c6a3a642e595989333189c31c84d30ab203046bf8e910a56248c2318475068226646a780552b3e353c71d82df1cf956869bf8e84ab3f08ac2958b15011a31824ccc235170e010c6e887e5847e3842060c92308c611d41a086390c4e1d1c6c9959f0ab23b2cad08d67008a56044cc8ed901823704ac38ee90a4e13f463040c19db2011472786ad050e010c6f184c3005608d4051812300ca38ac11f8a650182024c3f287ed15c21f0c4178181053126661ed87471e0e4dfc4cc55a7826a00de0fe8036ab4b08dcad1c1711c5556863a3846308ea0d04ad0874d1ded568616d8e4f0d6a0b3c17282a31cde3ac436c843f28d5567e0298047136a393aacec0a302460312acdc2d905ba354c3d38d62ab3316c4634559788e218d490a83df0ec5564620a9440ab0b39042808e44ab07564c0ac4d7b847608dcac249bd8bd210a2491c46308ea0d04ac6892293331cdc77b4923ab06118c23a8341047211ac11d95911af656044de899906f60ddc14780291246565c3988d94ab2f14acacb4923ab0208d44b684cb1b26393c76580bb0a4e248c774814d136b0b6c6b34999ab0208e411d89b513323c1c1a58e6f057f0a3c15f4999936a08ec11b811b047208ecaca828f0052132c4cc559789961cc47675581ab2e56046c94d7bab22560c2318475068218e411c846b0c4e08ec2ac84cb00520a3c1bb95932b2a26d4acb8d7b1b25565e18883151c9d5656aca834d069239caacac6390c5e189c31a8da506963712ac9c23b046e046aac8d58308c611d41a08639047211ac313823b046e3a446bf8e951c76564418b8559099600a414783771cae26d41aa958f823636a2ac1c46308ea) (ReplayFast.packedGroup 6 0x15ac6e0814f02253c2e11b8f0aa8c31b3477489b51ace4dfc9658ecb046e3c2c76c4f0d8592393a785c5012b4526d631c86270fbe000c0ab890d0ab216423efc15300820262366c9b51b82563478587df1b260134366807328c11b366b386cd136a3c32982c23904760a3c03f80289e1726d46e0958d260a15e431386390aa21f7c6c98f0b2b2a1b346b3559588ea118c11a823b00820544ac5c33d01e11b3698286cd1c9d3c2e2bc86270c7215449828e4f0fbe364c9fe80411ace1b3616482e31cde1b3477b49b5a60a393c3ef8d930af218e4313823b046e26d474881471e1601e4ac581110aa20da49fe8e6f00820b246b34f0b936a3a443ef8d93028e08dc785958f86de045a785cf0b1db1562e3ef8d93009a26d47488147047608dc03c811113320dbc78393c50e6a3bda4dad3051c9e1f7c6c9857908ea118c1c0833d2b1605144da558b8c7208d4313823b01de03a40268550a6ab012c11a823b065605440745305ab4a1f7c6c9804b260a4d546b3850f0a163bdc765947f28c61ad4ac3c46308e21e9c1f482a6a6ab4c143ef8d930096118c23880731db2140c27e8ef71d961ad4339819128fe518c15380df28ce0fa2982c7df1b26012c146823904764e1c01484cd1d9613f476c4f0dab1a3702785c5611e0d1f7e05995871b823c2c3ef958f1cdd3c2eac593051ace15e431c86270166155c28581cf1d951f7e9828d6700ba0aacac5802d0266561c6e082d3270a3ac46d08de31e1601e403a8ed91c0607fc04787df279a233c3ce8f0c9e17562c6d08de30d6a4c146b3802d026608e411d93871d96149c715823f0412023c3f093550fce0f040638f0b061a0f7aac5d3051ace393cac582e31ded563e03b80031de30da4778558b9c9e4c146b395871b820b6c74884f5059239ba982d5871b8202cc11d823700da4c140014ec3847208ec7615587ab0e359c2b385631e0e153c76c539d851a4e72ac3c0b32b16561c015807f2b19561eac5958f2b0d564e03d84152715563e1b58e512b1b158c76c558b9cde0b4c9c287a71d61561e2b38f06a8c326649bb539d8596393a9c2ce6f05ae3bda983c00d02353bc611d823700ee046a776ca8704ee29da76ece8d0a0e3a126d8c02b1b5236f46d882e9026136c601980731b6213fc6da4ecf9cd60d5477d4d879b7a140c6da4d579b0e355a75fcdbd0a1236c272fc975129a09dc4ce4e5180fe4e726c3c5670ac63b726c2ce5105c63bea6abc6390c5e189c31a8db91b8a15846da4d419b7a0b446d24d3d9c2238941688e0c99a708e411a9460951311ac238844f0f3e10ba4e6c9cd1cae0ba473549cd859e0b5c746488b855a33ca09dc2e51cb504c6015800d1a9e04c469c80770276118c23a888b068219ccac5488b9a9e222c09d802b026234e403b8d4b1a9e0b346a987a38036007436987a28277353c3a68d62826300ac0988d5b00fa35046a7807f1a960d2423580f508ea0dd409d49718dba51ea098c02b026201ec6a080f51a6e353c0918463046a11ac11b81591a8a096c531959b047e352469e8a89096e29f2275cd571ac504ee07a8123046e05646a2825b14f104c627580f51a9e00ac23a846b1a960dd404083491a6e048c11a823702b235145338a79047e09dc69e821f149d048e0988122826b303407b8c8c826300ac0988d7f025e04846a7806d1b5104c609d8135025634dc0368d72824700ac7088d77024604c46ce806d1a8925b63058594838736146c784ff1b0d030e3428687005100ce35c80472b1d00ae06181c30056272c019402b99a600ac146828f2b1100ce6698d8f0066070c015800308ea08e4231823504762734ac38dbd1c4a397c4b8833b1c9a3afc1888ddf12da010c014497188ea08e411a846b04761aec02282a7133200a41c5897112f20dd4983946a9d7f048cac48e4d0dbe0b6401b8ead11fa37fa72fc23f2926377a6bdc2290135273666981c30056000c4e68e5f08ea11ac1bd8d7a9cbf00ccac381c29af7334c77d8033038635ec9ce8dbd0ad63b524e6cefb1d8e11d411c846b0c4e18d411d8e6b06ee0d2cac482cd0d7601141538ead005212fc1ee8eff0b96377c2d889cc99a700cc0e1802b000611d4231862f08d61abc37586d30db21b544cc83770f8201146bd833b2b2a11d4235837707223112448c5030a123afa386c5631da900ce38680330dbe000c378862f08d62244a35403399a600ac0198eed0e6e3b92019c1c30e1a0a3c4e58003047208ec72f86bb008a0a9c4cc802928d613349838ef11d9e149c0194ecf899a3b3a778c6390c4e154c4fe4e5f8056070c3868cd31cbe0a3c4e5847508c60cec9b586390c4e154c0198ecf0a4e318427e85091da93b3e7678ebe9cbf0c3482c8ef11cbd4166022958c9de356d418893849cbf362c188805a9baf1b641214cd38e1a1b646694d958316559a491c1871b991c36015870d1bae562431c862f0c4e18d49bf8922939708e411d84cb008e00a2491ce63058a0d4a386cd952b26397c23584752b260dd431c870d08c6375c19d8d95038600ac31390591396154c7788527124656da4e5c46b08ea0dd482c82390476011c4cc80290d2a272c3929594ab6f158c6d15059847208ec27e8ef1008e266401486950e4a56544d9831120b1564e6eb802b2b2656dcac455b989fa3b1aadbc0030de2118c23a8dd70676))) (q (ReplayFast.packedGroup 6 0x3704276825b040a2c12030c46b06a601b423a807106ea01cc006806b013a057c2788061133220b46ab49999cce3aa41668e8889e31aec19b82a486a700ac020809b00560104061899909e208e411d835300520a3c375806086a735e4235806b08c612dc11b84cd02e20d4c2768a090c0228421a9c06b06a63a923d1c235046e1e8a6c5c06f00560104111809a9af3362c6eb8e0d00d6385416682c71af10d4e31c862f0c4e18d4742802b05b213c41a94dc19bde0b341638df1151237aa6dcce63059a3a126d8ce4d058e39aa6cccd9905c20b5471c4d999c7e0b2c72d4d9385ce0b4472d4d8b80d6385471282e105ce35e67058a891c2101ae116806a8f47268413c89788eff15249fe41c3828a052c015406b838601ac3bf806d00e201cc0378def1be236646fd82d10f451dfe035802b0082026a278c33720b101ae0e18239046e2a246c58deb00de07c40f784150efe38e46bc87a71c9a361c02d95a90b9a18e431786270c6a0d4c281806b11fe13c47204d8b9b16070c036807100e601bc6cc8def1bf60b2c3d1cdff0f4615ac7034d8b9b16070c3d38db11b72373c20a8dd511fe08dc04e817102ae364c6e08ddbab723b526eac1c31b161e9c6d895a91b9f18bc31a8dff059637bc90a936b0bed36e611c862f0c6a08dc0f78dff059637bc90a949b0bed36c611c823703e237fc1658def26ba0a3c4e58df7046e37ec27f81709b172a240e18239046e379c03781ef082a382c3d38db0951301142e249b5a80229520e1c1c3136a070c006804100562a243788d871c421ce47174a8983862a2431c80470c4e0104006802b1b0e298e2a9870e936b0034020802b136a298c6c3c1570139298e31786270cdd26d600680410056010c023809d02ae052c31c86270aa608dc0b88a6303fa26d47818d86936b07f411a82371b1626d46dc4d87846e3afc12d8b069a7b1abc8ea4a639baa376c2848a62951302740e1800d008200ac02386390c4e055c1ce83990aa62a2433f87089513070c0218045001a0704231847127421c2435b83ed1511070e0e1809a8e1b06dc1f640c3847208ec06146cd847208ec34986950051070e03980711a7a1df436681c30c7218bc3138635046e1e9c386805b06a6382c726850302e11c3611b8d931b6205c46c3870d1b830b2c2818e629b6338341658e249b27399c1658ee49a7b1b3404d80710f4e0186ac48e8d00c2395a366c1c308ea11ac11b86bb054e171415283dd066e048c015806d00e20dd43d38d411b264f9c69e86cd03fa37426c9d3e3005535066a08da89acf1b6c39246cd9a7a4f1c0fe82d11b9d070e019809d02a6055c015807100e61b3435d82a707ba070a366d3ef0d9a2f7635786eb13671a2438546cd846e34f4ac481711d1a395c36684ff1365070e04e815302ae00ac0398071029a00cc0e18dcf1ba20b44531c7a71bbd070e11a82370f4e34f40b881fd038636c44dac23f2b5526ce76a82cb1c891b3672082cb1d8d1716196953c806f1afc97540038006003401b8ecb2b4a171473786cd1b8201e403689b28d9b171473795a5006e3b2c001800d0d9a380c037807d1367359c76c85071dee518c786947f0d66561a4b7c7a707d11b3607a85c51cde00dc7658003001a1b34774847508c611ac11b896f1ace26cc4da815302ae3a441ba83411c560d240e8825b2b022f724dac1c10b8a39bc01b8ecb0d9a3ba411a846b08e208dca30809d1b2638ac12d8a63047e378c1138eb1084a0fcc53d49b3806e3b2c3668ee9023a51846c981211c5525be2e281c1000603d40418081006e3b2c9c289318dae4f122e2d5a5006e3b2c001807f00e23b646b385071dee1acca404037846e568c001800d003a00dc6b3850d0a023bdc76c93051cde4084786403789a6000c00686cd1dd218e423a84630c4e01b4038807300de37047378ed909fe3bdc01b86730b8a15641a081570b2117163668ee902a64d54a338e91059a3ac201bce030d9a3ba47378e4f006e364c0a99467058e3ac201bce4f1c5608e4231823508e200dc6f18229036e06d42e287a707cd00de090825b0d9a3ba411a8237006e08fc748815714c5000e231823508e226d477b939d1b26000c4988ecb12de4d2c6e095a50a1a359c021804528ce378c7278e2b1d620f9411f8121078a29a24b7c003269624c47658003273a364c4da8ef708ea08e4231823b2b4a13fc2868ed91ace13341ed80291d860d0c6e0828f1cde11d411a846b1e0e0dfc1aa892512de02e44d949319262359c001958b013124c6001893126963702498c23b0472132cac58029051e39bc001939d1b2626d477b847508d603d408f89310a0e3b641ed8f0706fe0d54492558b847608e49c38e4f136a3bdc02382e31acd000e9ce8003136a3bdc3668ee9047208ec11b81571ace38ac0b8850d1d964e1c1718e4e9d031af4740539d936a3bdc3668ee908ea08e42318235047608dc9ce815302aa359c71581710a1a3b2c9c3804d0a8a562a9cec9b51dee1b34774823728c23b2c9ce80411ace1434ad1539d936a3bdcac68ed9099a08e411d930500524e74737558d936a3bdc11b958d2b4551860269460ab1b1b34774850709fe359c765804128c315149fe4f0b88ea118c11a823b01d603bc025833c936b1b3477489b51ace4dfc76c823b046e51840018f0b1d961acc37586d31e0e) (q (ReplayFast.packedGroup 6 0x1dbc34d455f8f0a520a2a5cc93071a2aea29dc4b10abd101629d854b0c75100e2028455080525b62578116924f19642cd956d0bb1248603894a691f701bc0b7821b03e923ce36e8720912322446bb811f1b39224e2a18708911b01d40fc47e780ea046a3d1c7a3125d1f9606f87088fc300749fa477f88d61efa09dc13b14a2061c534413b831a062c52441318d464f3a030c543039d00c60018031027601844e6813109e200ac03f813b00c204c435d84f100560034152830d0efe0a9c1ee89cd00ee01ec02b81230fc20ba46ef8d8f1bfe36f401781ff01463b5435d856b0ac63bec77286f10e1214842a180c51d3a1f9ca6747e1827601844e6813109e200ac03b86bb001a0a94186877f054e0f7403d805702463b747428da91ba235fc6f880a30ad600bc0ff8e95011e1bc43f087e711f60312098c1311d1a0b8c71d413185d20b6c7264061827601840988d4f1ac613c416e8d488eff1dfc17582e91cf91dfead98e8c8c7310fc22581f28277090c31c84f100c204c436c87a70efe04ec72b477f859e0b4c73e44f1809613c231cc0610c72353c6a4806105b256b231cc6391c761e9ca44463985be0b6c3f243c780a61712018c0310005070e03b8920825734dc0908d4480d704ac03589268257354c0958d62806318e40188627078e070c030877f111a354c0958dd71ac5223603081c30efe22346eb8926911b01840e1877f1bae01aa3bfc9991a92352c1638d52838700c4030877f0f4e070a3bfc6390c4e0f1e2e2832d0096014c53141c383863bc44468905078e36146ab85670efd22360e1807f111a357c6ad85631a7122366ab8d3d0ac61dfe02d82e31dc913ae08d815a87bf014466943c79abe34e42b38d6a838713ac4798d62806335cc1e381c3029e05544b686bb0b8a0cb402780310f4e1e84449403185460ef411d8239270e00c43bf8e191c4a373416b82eb0a1a383470a921507be38d4719875507821f463e894a48eff08dc0b886e9046e05c411d8239270e11d411a846b0c4e18d47638d8f1bbe36f44468501047e3b543bf8ead07be514c2e58eff1d9e0dfc2d88b9892db35cc1e381c3029e299c275896d120a36146758dbd28a615ac69e4a6794ce0f1a6b9c3c7001a1714acf8a67046e13ac4b6807f02e234f428085071d8d355e6de82e31b45350636f836b28f534f676a82e31c890f1e03083c71ac63514675c23714f31ba40b843c780c2351411b86af0f4e1bac6a981711a7a1a241e3832d0e15070e03081c31a8a070c53c86bb0b8a0cb402782a307521124231847107d21e8470a82eb1c4929e60e1896d14cf1e9c6eb899993320b7c1698e389333396c1648e3e92db382c1718e24924f3ab41718e3e80d70bac0354891824e04bc6b944eb89d639ac1648e4c89d70b5c1718e388387070c275889091e7352c1658d48912308dc0b88d3d00c21ba46b144eb83864e0c275477f88d611c421882eb05a639ac372949b00fe23cc4de935e89d708dc0b886e9046e05c469e847508d63b1ca298e6b059239342e2832d001a0e8c446934b06fd070e11b817100c21dfc44884eb2706070cacb82e30f4e3b542808ec689d708dc0b8877f00c2354c3d3938309d5224603086bb0b8a0cb402982a307522244ad684ea91231124acb477f88c611ac21883c7065a1dfa1e3c061025601ac6eb8f030a86070c16382df1a95070eac28d4882570b841758d4880d7358c16f8e4c80c308dc6bc8061151204ac0b883c7051e01c44e58dd700d61b94448406b80c22a2403583c700e235e411b81711bae0a3c4e5812b28d6070c448c89102ae24964b6809c91232494170889100b524966ed8ee4838701c4235847103850f1e0958061151201ac317846b1b3236c435784e704861b543e089251c72118c23584710f4212ec1f38e77078e331a492c46b0c5e0184544812b00d636646d886af09ce090c36a87c108e2109c23182c71ca60fd425d8cea924308ec11b8369022104ae6bc806b046e04ac6eb817100e20a3c4e5846b08e2355ca4d81c3a6ba17ac4de412b80d608ec11b812b1b5a01b40e1811286a7086c04a412b80d601845448d991d5a396c6bc8475047208d4235823b01ea04ac037835312420ccc6c18121025a0dfc75a8355124e299c492823f0052010c6e9492188c611ac3bfc4bb07510d4e0ab8ea9025a0d4a095c06b00c22a246cc8ead0d5e04ac0ab84e71d520d4e2b38eb4825b1abc273412b9af201ac6fa825b08e211ac21280f500c208d411d812b0242360c020833301d104ae030806b1512366475686af1cb611d4235823714f6247c49082ad07f629e475d837f0daa5212030cd7900d611d423582371b160d4c036807106ea0184048812d1bea39f46d68e5b0256096c1a48a78825b0d4c030809100d611ac6c5807100da00346bc8463096e37046d2823704b629f4091812d02561dfc744406186a601cc038806d00d601844cc8d411b2636e42b58e7305aa3bea6c9cead1b2639f24ccc35300e601b4030806b133236b4752856b1d6926663178d8b06a601cc31a82430daa17dc6bc823702e201b403889991b4b36941668da880c31bc46bc846b046e0d4c036847500e20dd40398d8b0c5e18d43928d670da617dc0b8835300e201b46a08061006601cc03589991aaf3ab475284ff1d4126661a9807300e2362c6bc82371b72) (ReplayFast.packedGroup 6 0xcea140c1c30502124425b8c9b142204741c48e13231e384471f83af08f640b421486e3274201dcab2903501ee306a816d18f1c7e0ebc03d93a10db2465c17082eb22d23d5c14d9055294938fe15582bd1c7e1b6417591968503124425b82811935409e02080968503124425b8a11023a0e247338e13231e38448be8ce905a60ebc2128f5700de52940eb93048387409c8168449087e326c155811d2716552c03d826d183603dc6cf81c305024fba816d027087e40b26b5c49105020cac1ee8d6aa05b409c2248c9b19d20ab408e844b169e021c7aa902d1836563407b9032a05b3dcc401806f001e004481681f4ab1b01b4088800f0ef91e2e329878a901f1fe44074f1d9e3a3c1c1fb9046ab1733ac97c813cab13561c190847b1a8e0b4c7075587ab0e0b7c1699166ab0f3d541638f52ab0b561416a82d31ec156168c282eb1ea9522e244948b262d409e8138491097556064318810a81351eca04502d8cce393a7b9c26d00da3dca813c11d074d3c7678e902705d640b2a52c49100de529404a557f85c2459aa52c29b2949070e0e18d9caafb34649d5878911a5416682c8ce8aaf30ebc3c48426aadb1c543df552780de07d2a68d4d107fd3c2e08e931b23aa08ec018812300521bec0728f0aa60b124423d930503564fe2a8ad4ff2a4a1eeaa72c37b06ea1b7ca6dc07128d5533e9c5954b00f609b277bc0cf1ded3a562578e94a99b1e249d554c389223a1407383dd067552ee2569318a94f02747ab5385838a10020d9c65303650ae61d7938526361eb415c435790c6212c985827101ea07041ab845907f9529602183e4a913021c0458b56a90b12bc334887b04e24c2c0fa836f10fd520e1b5842691a719a425888d2a0430ec41f342b9875e4c6c25387af05711dbe975876f07d53a267448816832712bc8ea844b29061dc48108192a90712bc11b80f31d2b1c7c38e8e94a8e31b4c34d5463913637c2533c5890c7e299aa30c29507cd4ff6257871f06ee1b8c6ff471985fa1c641ae53f58b0a04fa9f7c195292e40ca9f4c4690685065e112827083273afc1a74001832e00040c953e385263a729e2c58523294ec61b7930aa73b1884a8a53878f5e0c1423d538589220a743b883e687f308cc40e884b07f221b243ac1db10e94e0e0368098a6e71bfc17a83189d0b039c742536b810608ba9aec4ed23754d5625880f5069d4c16248847b07ca0a6c9fc52eb853a1dc41f548139026208a77dcefb18a548560ea94faa3c3127413351d584720ec498c506388b2101a82cc0f7071a126c38d90bf10462144156835e9d7f043c75f5021853606ac1f5431f835e0c7a786d0632a9648aa6f7c0f7093a37ba783d0372a9645fa77fc845102d3bee3c18bb09def038401447d18eaa1f42778c07b27413ba633487289dcb4c2c0558e4e9dbb067c0d780289db319749dd4ed5902e02ec7444df58c8a1c0c6fa4ecf8a36393a469c8d300ee0d3a765c67f0ce93b1e2c281409d872d9c0e58b069d7f04340144ebb833600a275ac271264e07d267ccb4319f2071c6074eb18c821ed2756c0f917d13aa61b9834e8fa31f441e04ea587ce0fa402782a49d431bfc6364bcf8c8a19245e7487f8f0e21fa74ec3b100513a56248931926660ecc34d497ba17e12744bd4e91870a0bd424386450e0602f46ef884710f237c21fcc35707f20982744c89f1be13a1632a82569cfb067c0144e7786ee39dc1bd4e73a5ee39cc12a4673809619ca73bc07728d539ce02480ec9cdf095497b8049282539ae64d8389206a326c674954b1ccf0ab41c4917c9cc703e481e4e5b855a40ca0cad031207e0b8c1658f1f1c7240ca004c0090329395e08b8e569c0f12447034e57a06a394e07d80f917ed393e138930b00ea0452140c49107aa0a02726c66909624eac138930b0f0e01d44474e45803e07d2720c06d0a7538fe7ab917d1c7301c49c54e3381f219741334e2ba756359c0794e07867a380e1ea847a9bff19a425887c0836706cc12b4dfb8e3e1a6a6fbc3d50685360e3298d829beb02f46f8c57f2a45377e3818dde9bdf196c1334deb81ee07141304a6b809629aa46cc49311b1378e0e5865b04c91e2e24881b301ce095a3c1c64929990ae634d87830572109a3c1c7830f161a6a6efc0bd0639376e24992f69bab126c9b94dd3846a55e2389c00f0e253746251951c9b2b120c6ca4dcf8cb655fa6e0c49329c936f624094c28ab7053c2ad440b82ea102a17fc28b05fd36e62428d8499d712246754db180e61f7a6d6c14f2b1d36a603e95a8878300f41e04c3b843a30ea6d2c06f27d1368e24395269b331254a3848d98ca652ea467c4cd11b101a603488ce9b27128c90e48b9846a22e243dc23710f5363e247825283a3014c0e84d8b80a6478234fc4a527661a7c3de4d858c8e55f26c1d2f704aa029c9b04d7f8cc212ac3de49998c8e26626bcc0db2a7d35ce06e81a89ad7189412b41dd89520ebc0ee843d1ac71e242144d5fa76209926adc171096234f26abc267285a05026a9c49304a5353e32d81c704c923561c988d49a97077425484249a93128ca734d3da61605c269bc37706f6029ca6d4ceb8c92091a669c4a50962304c2578c9302e2045c55d80f70a960e9c81a4a698b1204fa533c13f0fe61fd440e889b0c2e099a531c0510b8e54424e6c65504a9266605d82468edf))))) (q (q (q (ReplayFast.packedGroup 6 0x35a2afecd6f0f6235a2af7d5ef2b8957ee18380d1098157e60438b6aabef0e3c62e4c338392071461955f5827a50b6a168260abe717d4410551f83d2547aaf8c59509da49aaaf7c6b70e1557b603d8378abd70a441478376abd319943e05009a4b247a418b9008abcf54041fe55e587ca529415255e38d761c2aa3ac7af28e923ae42488ea902703e42c288132bb957860f481e50051577eae7807b06e9577624d8e32abb7012402583eaab9f0dec1ba8f078dbe51aa735cf07087e573c7354f559ec23d541658f52abb3003408a436d801e0252055c0ab06d9575e8138041002e03a2aeac0871631574e0438b429ee73dcc03790269cd7048c08e839f1cd5573e2248f069c83390404b431f8caa124c18f55bd855a4312ad9c2ab084955f641082158bea085273ec8d9092608d432a890711721c4c73e8ddaaa6f08d4992865514594a2ea52928b07c951863b294609caf047472b54f9895654daa52c3e50d7e0fa2783d5b302465294ade94f9023a31741d286ff2b9e574c1d28c9b2afa533478355d3920e57463879198ab9f52940918c5d19360bd4ade8c1b01ee25eaae6c4a9084d50be03e81f4863b121c18e942f0f69572e3c687a8ab7b56f464d4ddf9bbe34baae4c2f512f5571e32286fd0f6957161f386bb1d49570e0599352ab8320842fa82109b833704233954c9bd737ac67e55bf808606daadec38518b9299e07b8a66ab133bfc18e54f9a9f256245de55bb8d764d22a7cc12329f2562609195b90916550cac455b98916550c65c55b7886e021c10854f9993653e462e55b58aba306aad9d4a51a3156b6251930aab5719442a855a98b16050aad2c8150bea084aa7cc0b905ea0e34a7c4ddf890e368ca178ddeaadb126467e497b8e3625ea133c49d103a212c133835d0cae55b2ac4cc77071a2f6c17a80b929f31e0ca67c817108a2342a61c2e1245d529608e81230746027aa42c49d186d4ff65ed80b918ed4f067be8f6b05c23e0a9d3cbe901722dea9a1c0b92637205c422831aa62f56147ac917f05ae4692982c6692649202e36993048aff15fc4054d5f8b36196c6af480b81f604fa10cc80b0431416632190589cd7326c07d8e6a9d533aa48f894f91f253aa675482d705c6476a82cc18704894156165917ea05b0cac1f24f1d80da01c41ba4f0b8c063452783cce9205a2d3a754cf6d05963dea74ac1872645398e34686930e41396e00a8027036d381e08f8fea9b5b1b7c3914193855a3c1a091c123032612842578d1890ff12244cc434f85ca0ba416792388327048c0c984a5193612c460d84ab20b1064e0c98d1885ff122498b41938892064a0e1c2ff0f95064e04f81230946127c67e819305560af4a92954b271638e436c807b1e3a30dc07b8cb88327048c24f84a319fa064c0e18cfd1b5a32e415691830b1634a20c9c1230946064c0e1cc37197203dc72d41938246127c2338491023a03d465c82ad1e0e462421b872d16d6461c196958707ca01b40d58098824704740e193c10246064c70395ab069e10fc43f8ce8869f341408e858b06e616541a78e63183521fe21882ab06020dec079887f00ee306c68a849b01ea1eac32d81cb04ce208443383fd07564d2c98c4e078326048c9e08a0d1422070cad587ab1c0e0adc7854e07a782070c09195ab1c0e306c3d58a1119d2126c754871506e603e432e85851c66207c41187fb0fb215cc28b8d0b26062ef424493171b3a05f49758e949d53070c09181932b560c043dd86e31ced381e75480f283274f040e1812306d6064c60d95ab0f56521443f8d151c0e4c6c3178789274d381e674849b0702196c0e594a504c9048e9e08a1103860c0408e812320aa4d0c1ba871501ea381c60d8d190f56533c21f8d050b2a33a42c5865d093638cc41187d90ae6145c68594c32b4a388474a4e0783860c0482a83752686048c9e08a0d1422124408e8237021e161468c87ab27fa3a548ea8e0726ee34142ca829d0d5e1ae475f833b00824ec63748b72a0ab048c9e083810326306ca42843f19d20a0624d94a51c65064e0e195ab0cd24ec40794123a78228440e18301023a064c9a183750e2a03d482a8c1b1a321eaca6780750cba16141408ce9093638cc40f88230ff61f642b985171a164c0c5de95a519d63a540598122a0ab070c180819306ea4d0c9e08a0d1422124411b810f021a56ac3d58e9523aa0a7475f833d0676012435b905483274f040c98ce92af234620c9d3c10326306c1c0849b2b51529641187f91d8d064e0e18491023a08dc0c983af05024c6c6a594a52b12385a0c9c1c32782064cad5d3c11a3156a671988230ff25214763c0f91d8d52160458d0483271eac8ea8a0d14221eac0c99484ab1703e4ac54fb789fe3eda9e0c44927815696006801709220a7419e833b0e0e03aaa67c30109221eac089934b27f6008c19d829d1d294f0640681c285030ebc21241c383860a0422493c10502569421f94cea783326c1c48c1b01ee124408e8e131cd6384481a83af087a11ec5a793c126755696ad28c9b0502070c21f8e6719d139060378e409f333e643d88f94ab4b112414055a384e201d4985559b812a409c021824eab2f56546aa82e71ac956566a88e7f05d63a3aac6c06f03dd4fbe73f8e5905a63542982c6d50f81415624883eb07d20a6c74e502d855a10dc9154e3f88de) (q (ReplayFast.packedGroup 6 0x2d0a1f1c4a32a9d0bb608e870f1d421614108c5931f8904f609e8d1883271254742413d87f2064c2478809186e0e540918ce1090604f46c79303295e510c6998d2f197233f4b30876b0dfa299c1d684332b8e02cc487824f10b6597209ec12319c22dac21c808707f2064c2478809186e0e543ed8295027a32e418083970942534c67e83ad038a58943f9883705e20bb43a582ab2c42050209ec12319c210e4043848f186e521407b813d0fee02cca698443065a084474282571a5e194c37e8a6f1a650846670843902fa0f8c0278211054e071c35a95cb1a691f6e0918ce116d610e4043848f186e0e543ed8301072e1284a69833b19fa02cc07383ad038a34bcb1285892c751f6e5b58c371972521409e80b30fee110c3ed47f78246338421c8cfd1bd60eb40e282ad2bcd1f6e65c80f716d6021c0918ce10906123c1ca811d093e1f6c69785890282355c3fa865b121634d4ae3876b0bf634ca3edcce116d610e4742817d042207040e38d350f1a5264214846f076e0d0c2fd87071a6634a404e8dd70eea1dac3748fd084230844af98260827b03dc0918ce10872021c1ca813d2bea1fcc3fb81c1038e071442588391a6a33f4221949905560bbc399835a87f3064c1fc84a12a9e048c6708c7716d61f6c63b8193016602f49a98d2e87f3048c6708c77052e11fc0c9848f101230dc1ca811d19720e8c17a948526e603dca69883f07f233f20c9cbdb101230dc0918ce128c631dcab9844d091a048c67094af288632e467e80f70866064aab9c12319c22f6ca318c77091a202461b8b6b08720d7c0e294c719f9518e1ca82972685202668c9573091a584ca0c9303295e34bc37e86450b1232e421884a3072a11342218b6b2bf233f4b1382ad28c602cc12a824f0c4205f413883571011518e0a194630fe9584e2519573091a12ec2188bdb02463384251844d08862dac67e964306bd55ce68c811d2c2621dc1d1848f2832048c6708c77052e1bfc22695f903ba55cc5ca8f62ac27048c6708c77052e0e549a18bda8fb70a5c1ca808708721f6aae0c25707c60ceaadbc0f71aad20260e088092b6d54cea9984baaae7123c0ee8f52aadf217417988450631210eae082648fb755bc18d8843108e20e43ed82f10e9655caab7c73f0e8a0bc4b0995729a97352c1b4956eaccf038c12854c1a982597a9e8c6e127a13b3e3158eceaccb062c99156639042219c9c25661893633f23e6c2f508fe1f3243bc48f10ed4e161d684352709597e24187b4acbb05f41e8565b886a0f42b2cc00f003e06ea1e1c8410f9a0f0c18c43bf85ea121c42087cd077e4dca750c6fd1d414f1608e859327895936091964cacaf0a9c15d56558a32359ab29c733232d594619d86f12c9f1aec384564d9c66300ab25c5850b2640f2b24c02100360442b23c01f00320452b22c435080118661ae9531109a18643e655d589020614aea8dbca69b1204122934d2c19590e0e081c904e2199c69a5641876e109a1e7c3ad079d16962d28762ac7f007c00880eaac7b10d41e64a69871a29a2b1dc7f3028558e638d8cb8ac6f19fc3915635876a10a2aa2c48d0979116eaa2845aac67048c4098c02ac6303e460d562f81e60dbc2ae562d8dae1a6ab15c45f085158a608e83a29b0b54a477f8d84ac4f55b465c5381893e1e249c056258936218c40e83fd04c2588e155962181ea0dd210ac2151029587e1b783a4ac3b18246884371846e1eac25886690aba03cc1be82712b4607d40ba847b01570dc4055561b86ea0aac1fe5619867a585e02596158d6a0a9ab09c8390fed58463c4939906e6109a9a1c6ff26850d7e043818529150d6e1af845706b5583e35a82baac1b0634470560b8c92582a122c4810c860634122560b9b7a1e0c58c5607808606d26f1c49b1bc557bea9294ff0f814d0e05c931b0f053bee0918cbd1762314c77d86ff052e4d0a5e0c0531781575640a885b079954060e5865b08025404132551f99d210cc66254a78022006404a516f86820cf4025916ea0ab41548d2535d838a33a26fdc71d1bf539ae00681b69c234efcaf24df5802e003407645478046005407441239cd6151c25681230cd209c4708935d1be94c862ae84ad2baa12f2091c12308923462708c4490245077625694a682475844af785471cd612b4b06855d01ea581c0ee81232bee0ebca8f811d26420ea470855ef8a8e39ac256960d023a048cb0395f70cd209c49ae960aabab0dbc0795321977a1614990535d9cd6151c256811d03be34546828595289216149ae45978926165aa53d59b021e01bc1365475abca01141f24e119c2239ac091811d0926566ca3a95ef1eae529c8cc45478a8e048cafb811d1a0a162c2ca83a92329151e7358547094e122c21d84baa94f1bfcaea4597834e4a2ca9f45478b2e151c6fac1232bee04741d49489294d151e22585468b2f11242a3d60719d2581c60d960f0926584409196072bee165c735960d095e0df40f995dd103e226c5a781c5102616146fa86ff0166444468591150a8e0952b07d6112c0e583c60d5611ac0e048c62e560fabba207c3fd87831779165eb038123023a31746748c1b1a0a57dc37f858b2c1e2ef4483870f0b2e471ab07c0b910255836b038d18ac1758241d4918eac1333a421b8b4eac0f39acb02c48b0d89580e03d837eac0310dc88555ff8e7e) (ReplayFast.packedGroup 6 0x395a1b6cd2f072a065408e8ddf05da04f41be8deb1c9a46743dd8e5706021c7c1b68ce91caa45f41ba83fb2212399e03a93dd03f139561ca8e0686db04741ca8e57024611145a780871eae39541ba806d06da044a72ac415056e44249af80952326010c2ea90a719ba06145eb4e4d8f3e37ae1ca8123027a04748c7951f0f124e649e28deb1c9a45a435a82a7001e0034072804502263fa47ab811f206939361ca82c722fa381e4009631206937ae8c787a9232e0bac1708f5723be45a26efc13d1a5e4eaca6681232a3e0e540ca879f231d370600795d89aaf08841384d2f832a0bb409e88e1894a55123f0c00f001a044a3add4a72a4d19ee02280948ceb1b4c33a41118fc2008c0884657ac5e0e9a0cac2ed027a1eac08e8195074e0c0425788e12c5e195c3de87bb0c5e0dbc38e871f1aae0ca4196847b1a5e0a343ad867a9aaf04f408e8195074e2384b178657095e1eec1b581231aae113c1b78ce92c6240cc823903107f60b2481182211e3d355e4708d4b888a352a33dc0370d7e19ea6a5c11d013a52242ca85851ebd34beb1890410f624112470c13d023a06541d384af02460bb432b93ab0f760dac1b7871d0e3e20e4a8f9631206d20e609e93ab06fa048c213842b05260edc1da883911c20cac69795850d6a1a6c00a82a69a5f40dc7038f5891c3561c8bf916b05923d6441cc06f044607c232bc13d023a06541d384af06fa048c3bb87892a3e58bc6748cc51a2a20e460d419587020bb409e811d094a0e5c1be8d2f11c2110c226951503e60654196879f0f7a195c729811720464104819904707f6303c64795d30e8a12746ab41959a5e238422182ed072e047472981170f4e0652699c3bb08f534be09e82ed072e0474a6688e1089a3932470c13d05da1234aa1435f9d7e359a1abc17506bd0bb61ab8c5d06ae04741d495f711c252645de82ed1a5e33a405c9343052e58ca697d499088a463c5de81230f064d0c40b829705be1fe47638c0291c304f41768357275603cc33484b12b46077c36d811d075257dc9af811d1a2a1614af88d048ebf28445068ebe86bf1d7c1dd435785da04f425283572a9a0d7c4708dea91a358bc206435f86ae04f4176811d06be2344ae5435f872a04f425282ed06ae553408e88e10dfe0a5c226837d013e12ec1d1845f06be2dec5eb80f91a5e1eec1b5836f084e3a14219904d172a41c2697c65b0eee1e2474283ad0866126c0e5950286bf09e405c831b108e4bfca54835e91c304f4176811d11a31f34206435f8c1230ba1abc2ed027a0474091839506ae31345d387830172204440b881d108a1134468809f08ae1f34b26435785da11341768357081a04f425284bb08be047409e87cd07463ab45f4839506fa31cc1af813d023a0e8c3e68395206e563cb0887bb1df61ddc41cc3ad0fef126ca8047cdac5e0e8a1abc395024604f4252811d06ae12ec04f87cd08be0e8c1afc4331df64e643c4948286af1134176c2ed037e2ef462e812328c63312176c2ed280e048c1ca8357189a2e9c6018b370172021cac54357827a501c1ca84a506ae021c1af87f7171a2fa4b0592f91d8d1fde1ca946316f6110c1408efa86bf501c1ab80870872048c08e8f592bae3fac9d3837d0f9a2e3463981c706bd1f3637f829707c7469c5ca916a85db04f4252811d275603cc334855d2b4609c417687f7072620041f193212c5e122c04f841906fa1e740fa80110542025475443e38fee04f4252866904e207042ae80f5023a1f6c1d183e3097a122c40443e38726121c079871527561ddc17a94cd07f20eb424c93ad06ba08c44278af310ce5912176c13d094a19a413895a30aba03cc9d5812310020bb4b17809f08320df43ce81f52796004415042ed827a15740798801072a048c252866904e24eac3bb811d0746027c218841905da3bec7338c8286af2bcca318b1885db0e5477d83ad05da126415683ff1caa21943fd87cd2c162e32176cb9d28c6310a108c73f0f624a0a09ecd191a960bb4a578cb9071a04f41f18c3701ee52bc65c848f288633f4b138dc1260634bc37e8645089a553c2068467205a33841568483075a597c2198909121e212c431883910b60d6c1fe83d10e6607040be936b05dd04f609e8d4b05da4c0c6978589295e32e41c6848f023a2dac13d8c3710ee5064043843109464c0c69786fd1972123c221844919fa589c67082ad09060eb41088255049e1884329817d06ae34cc42b88e084230ccc7b9821085db352c63b83930dfe0bb46c78d330c8237046ef82f52aa232e26e0c44d1b81377e6ef95c3063937066c78d330eca1dac6e08ce085db31dc37f83931a96123c09e811d16d609ec61b941927fa077404382ed26a6195405992f702fa110c2248cfd14ae33829fecd4b2c5221da6a5c13d17b609e413e8c3716d6128ca74813d17b609f45b58279186e128caa68ce118ee4ff41c986ff2c26113404f84bb08be352c67e8a57031a57e2b09cc770dfe192465c82f5063a1dacafcc6091a6552a624094a8abeb152402d54a98c8652a2af9c23104662deaae5cb8d04f22fa2ab9c655034a599aa4ccbbd04f2306a816c1a7205a54fa742cbb104f2303a6f5cc0304f22e9a537cc0304f62cda533cbf704f62ca241fcc0f04f62d0a404cb3704fa2e9a3fbcb1904fa2e323edcb9d04fa2ca21fccbb104fa))) (q (ReplayFast.packedGroup 6 0x48ac91782eb1ef539167228f9305aa3e2a722c2d705a6495a703c68b0b4d352e249823518734ccc74e847a9533352c61c838f15310e2653e838917dd273606e89cc87ff12641ff4d85802e39126b5c703090e51e26a5c38907062a2a67cc6531b3130ce32d81cb04d1299e05f8701263636e24b6c45d0f79241e05f87011b09240e252848d2a39195e1c18656911b0e749ac476f8682013ca76465785ea0d622c9c297072242ea20ec84b10c6537a1b8d4350aa90bb6052815a853f2fa413b8b18832b0a7c43b413d85da1d7c1b88123280a112c20e811d06e20bb43af8123280a065448385930b0a0e5409e8657111a58c41be896d20d1195e08e837105da1d7c0919405032a124c9898621034e54fc508813d074e0ea4816832b2aae0a4c38e871f0edd10761b8819509260bb43af8123280a4c4c31094f902790dc6176813d06e212bc729811d022e1d7c1ca83a70956326c32b841d29fe1c6c8374657823a0e9c1ca8e56883b06541b8845d05da1d7ca028253198a047409e84af074e12ac2348657260610748b788398d6e558438446578ebe331408e813d06e212bc1d384ab08ba0e540ca8c5d1d860a5c3ad91da86e31d7c1ca82ed032a04f408e8657260620e41b885850b260df4446c11d19d2345460d9631039641a4733912c883b0e543ad8d110ed648ca1b8c75f05da0dc441c8657032a125411a813d0f5604741d383011d5a11ec1be811d2606164c2c28495280a094c6628ce91a2a306cb188cf903964df420e902a9073240c176875f06e22844a02813d0f56065411a8657092a4ccc3c4943b111a4bdc0cc88389207047432b819506e21254176875f280a284409e87ab046a4ccc1d3830108f60ed441cc4950f121114a1d81e11dee09521b8c39506e20654481865686e30bb441c81950cae125411a813d023a3ab43af82ed032a58c41b84839832a195c1ca883912074c0c9e2488d872a0bb408e81171ca6240a41ccd4b0ebe04741d3813d27321c7c38e836b05da563c3c488390caf1d7c1ca82ed032a04f408e83a91ad6117c2308a67280a331462e8297186633a41be951f1a2a195cab982a123d23dcc3cf87bb23ee1c7c703837523b64f7c1fd888d2235381ea4d88fd23da175488d4c338f124e642228e85084e58c4400904a94cf06543af811d07520e54619951f1dca195cab98c5d0542299c8b44deb852e446a619cdeb0ebe0e5408e83a9088a2d3c0438c331eae415c8b44deb827a0bb43af8395023a0ea46b5845f0f124e6470384269ad71d7c1ca81951ad63b0c08e83a905da331462e82971bd6547c8f49405027a3bec3af8395023a0ea40ca879d0cae47c432a873f0e960954afa91f29ee71d7c1ca82ed027a047408b8e532a2a1d6c82e4deb85da1d7c6b58195280a284409e87ab046a4ccc0ca875f023a0ea41ca82ed027a1e24222943b2c62095497b804903323dcc0f093fb005203446f541e183c20adc2154f73872a0bb408e811712053bee3de862104564bda772c44f231d3a16909945b0f5135ae0ca875f023a0ea41ca8ec322d230ce3af8a6f98ba299e14b8cc48ebf065409e848f094a54bc09e84a5032a123c3af84bc907f44c45ca911a8ebf30cc742813d094a065424782ed046a04747568a6f072e4c0c3af8e532a2a16142c99061089a20fc1568a6694df047409e8195046a0bb424784a51d0a3ab46198ec3089a04741be81f306be35ac537940f052e4094093809d1e8535ae8118d6b22093b0ea1a9469049d3ab63d581172b1e0d8c9ef94110f753a162218c329ad735ac14b8eac9cab1bfc6ca4e4d8d5e1adc3d44cf9ac6234443b5908486bf0d7c67c4deb8b0a164c8344ddf8936598a6b5c0f9180534be3298254986704f40ca848f2a850446b2481110d35240e08e85950b0a41a2427c35708f51d7e08e81171ca60dc608e93032c950d7e6198ec285db04f43d581950cd20bb443b8a11096209c42ae93ab046a0dc41af84932a7e112c99980a710ea1e5caed435f832a04f43d593ab01e612c42ae86690e2a0bb443b839514220dc413881d506ae0d7c24a94cd038203d43bb884f0cae55cc3af484f99d20e543ad8c9b06b6213c433951f08051d6e67482ad19350d7e11a933308f61bdc1af80aa86e304f4258837d299a1eac0ca866905da21dc1ca82712b4608d408e87cd0eb605d40b7890309260dc423d93191dc9240eb04844f1f16463c8648209169d195e08e870f1d42164c2c2927885db04f408e82ed0cad0d7e1af80e1034a093a3e6c4b1299a0df40fa441d892a08d40ba816f28be093a1b6c6fd1b290d5e20e835685db04f49d580f30db612c43348195046a047424794190aba568cb17829f0f9a35aca04429fa756123ca0c84b10cd209c420c95a30aba03cc11a87ab06ae11ec055945f049e0df49c64195827a0474176819506da06fca4c8a11141a34bc1ca86690e5203cc2ae8903275612c413895a30f02377c0078e4f053e37ea6efc1d50db621d475f835f27f2029ca3d86812622595a14fc29f04461e6c7544d2f86da04740ca94990cae04f2404c6690962088c138436d832a0bb409e84a5091a12eca5784bd07020db23edc2ad06b621a420143f98ed6063479e436d8862110c226844910120fe43ed9407075a126415693ab01e615743bb871501ea53420cac395032a377c09e836d095e) (q (ReplayFast.packedGroup 6 0x184a5386dd2b8653ba352d44f0bd1018674e958b08ee119476481d1294e073c36e80df1dfa018474783410066565a030c1570011001e161958b0dd23b240e785e5005a0f1c0048ef9000e1a942e08f00805b562ca7181d0801318dc31283c727c2155a003c6e92b160b0c76486c10142364401694a70dba3bf40308ef90dde074414690711cda0a2431684cd0c4a1ebc31b847927a23c142f285a9039e14843618bc1077a0c34a2885c11bc23c043aa876d11da23d400387c50faa0224004400791da23bc3e287e9000e0312648c2c31ab2529c36e8d6d2b16359439a8d61294e1b746b681d10d82562c6b2847708ca0184050955d06810b0e26687af08ee18dc3d684790c5a11b431287ab08e60a34a4d850d058641c49e8869b0dba447403e807900e6350c217837f1a7635346b88d6d07f6324288ed49b0a1a0a3416190710a1244743d687af099a1a6c36e8d6d2aba35341688d50a23b0a34266907108ee18dc2398633008a3a741529447292605ec01495170162052c0a688f99d160b4473445e9a92608b41f442c3a936143435f86bb0cfe1a8c261846d08e623e488e805700fa01fc0398d431a9a35a46b78d3b0d8e55846b686ef06aa0b0c6b8879f084a17a2161c2890eaa0fec33e82c30569078e09081e2a937562ca4d8d6500e64474ac5949b1aca01cc022809b1d3a13343d784770c6e1eb423c862d08da18942398633051a41c49e8869b054a3c1436e9447292608b4700842902f63abc1fb80292a2e5464a744e6788ee18dc2398633029a054c05880291cce511c0bd558b851a1ad4ac5549b8a163b9caec879f1e0a400470095db293639b41fd95612be201e49bc95f5059e3a3aafac14f0bfe1652af8cdbf1cda11dc23687ab1dfa0dfc648c3551921576e3cf846d08e6514c21755d9a0023abc2368473137a0b4c73645e98f5a1eac2f449bda93626f4a1355d3a81e389aae5c74f1d0d41c63d787ad099a41c2ae4c7ab0e411b8e2f686e2a3c317942e191e0ab871d3c39a8e968dc71eb43d586e308461e4a449c7af0e9e1d0c6b088931ad156ae029847708ca423cacf8340a9c7529c74786dd1dfa56ac6c8833729c556aea5386dd1dfa3a3c23b846501660d0403095978e7a3b9aacac72d1df9562e3d787ad099a58b2ac2c04b0656051ca094d7586de0462017c02d005e35d2abcc52b279d1b863d786e0aac31ebc479c7ab11e555763d7872b1ad21b8619695e28bd31b842f48792aaaf141c2868ec0aa8b0fec2ea9544aaa3353473285011cc155161a58c8ca8a31b04a28551d8e9e384aa81cb4f2a03306c13b8bbca9df3a2c39b8eeea9db53b428185091d8153b676984ff1d8953a67478e6d08ee11b41bb8efd0696119423684b7190d538e3988ef8a9bf503c70754d19a7a383aa64c7471df1529e3d787ad051a132c360869aa9331cdc76f54959dae3b242808d64a913005c28f4e8580e23a12a41c26f02e151e633685dea8c7361472741bd836e55340de545f891e093a8b3cf5505c60b5c8b35419830e085482c541181fe5722a07c27102e11aae25287bc89b7198c251827085331ab426d403b80761aac14c540980de010ca4a53fd88e211ac21245f38be653129fbc06d012d4f8619581d0a7bf0cac339516ba2d645fc1648f5899df12c4138478d99de1e343c48d2699df33bc3c38cf29f030b1c7c053dd8736027a9e5c7b11ef14d3e25d94c7094a1e4a568cad11eee3e8c1638f8495a32b4416f82d323c92b468ff82c92475136e9a784da8ebf1d7c5684e6b803239aa9e2c1cb22a137de248846f1bed353e17f947704c910f66de94771a9d06b61d7843d03594f0625787baa74f1b5c279538981fe535a4bdc0ff12f54df603b9396a0bb4174286850724bd4dae15e938b0cfe4e229a9c2a10546003433f946aa42b10fcabc4713846a1c4a619c49b186537462479418833b067490a45a5891a37421dcc3b90b494d0e23a80310df6118c1a0531b8c7e557298cc499299134deaf58d36a62711fca715311892a53ba1a2c07506894be616e82c5248948ce242824680ab0a6c02a52138c064d7a8fbc017001a03c20ecc19b03b1478e2e195aaa3c317041f451df80f6507a8b7c0f723c1429e00b800d01d141c6372869aa0d33e6c27f8f9ca0bb498c280926ca0ab4a442809298a09b3e4c7c684ff1f1d412e233845d07cd411600f801101d941062958feea06f05cc0db502b851a40aa81acea91c063a3c6a882d71cb140c681895948b3f122c9fb41b3892606ca0d1c59f034540c6acb82e505d23aba816cedd25ed39161a78e44a0570a4419e41d98b46076235ec1cf09c2414c35e83eaa04b1ac435a83e69efb3df42714fe98d6652427bec493035e0134127434f869e3fa416882e71ef93fa61a78f83059a3e827edc49327c60fa41f3828d1db93dce06c802883470ec40d14efb8d764f820ecc3b103b13bde82a916a9dcb37fc25884fb04e13aee35c84e09d5b119c22e83ec9ccf010c75d809a8f1f0ec41f6412989561e3cb2040558356015208fce6702523fbc08f8f5e825304940948f129d3b01cc742c0450131399e81e8fdb02663c7a72bc0452705380e1ec8e029ca7394c7338e5705960b8c9e04e679ca60bac16a93c09caf3dbc16b91dc9ca7394c72b82c705be4f0272bd23905923e82729d1fd23c60b4c7ba4e459c8a) (ReplayFast.packedGroup 6 0x1840a786b509ce11b49d186d906ee00bc00387ab03c61c6c0ec41e39c264df41678e0e83b305c40858ca680c318b435a84e708da001c0ec402f8d6a001c316846d005e139c030814d03b334f4718856b1b3d0186492802f805e1b843d787ab2b5e078a017c02f27ca249402bc47708ca0762017c7a12bf9001e02b802f0d6a018427380071ada0b943968d6885cb1ebc384400780c2073c003802f0d6a139c3d785011da21c243968ecc800f00bc35a948100ae01840e78007005e1ad46ae84e71dbe554417286e10e5a3b6a172c2cf1d0d018601782e517821794a3f806085cb00bc35a8007069a139c1728edf0e763a1a172c02f0d6a139c1a680570f4e078c2808e8305ca3a8a1c4ce1f1a8e140470d434d8c6e189437093df0ab1078e6b6873b1aa1031e31b86250aa613c42a8406188ca11cc3b9896e805f018402b8007292a359476b81d11782073c2f28505061a0ef429085a91dce423c2e18d911bc200bc000ce27025e08fc10480c700021ff43f5406180ae001c09a85e50c12001c02b81350bca18140304135aaae357427f8d5880c3018400380570b2a04d20e6d4071dda297a0dfc4650c5a11b4312828d037e4bdc98182551172034476182a5033e1a1401495a3280a2b0a0dfc1bf158504d69ed8d610a0e3b4a030c00700ae4f6c316846d00c2141c27f8d591ac207445e081cf0bca0e242c6878b029e0e746a3930b2a050186003805727b618b42368d5d1da6143476081d11782073c2f283890b1a1e2c0a7839d2616540c70f4057800e11dc232804500c2015cb0a82a117820a9c35d81cd1dae53b409a809d03b3054c0ab8340839b015c5e080452c2a0184038800703b207343ea8153013a078c2f48ec883c713fc747822d0d490736003805717820114b0a81d9054e1aec150846d00c201b4316806f04ea01c431b862502ae0cac2ac81cd09fe3be46df8e011b2214ac0f18e26839b3b24730946705aa3a8a02bc06100da001c02b81cd069a00240ec86b509ce17dc27e8dbb0ad63bba2fbcdb30ad63b42004c009039d0766a7681d8869b015c003834d0d6a1b04a768ed6869b001c0e68a891db6015c76980450c6e1894152832b0aae073ca768ed709ce1cbc76f41cd800e018402b846d08ee01b403883750f5604640e68ed31b6e159c76f41cd88da11dc1ba87ab023207346dd85611b8d07363d581190ad6158c777405780c201b40378071000e11dc2328057013a054c0ab81cd069a13fc2f481d100660d022f4ce6105a23a0a1c4d5ab03a10d36003806100da01c40378057013a054c0ab81cd08da11dc1ba801d0f5e1eb43168633051a0e247008df30d6a1a6c36a86d30bee1e9c1a64389839a1ebc3d6828d071239b46d386b50d361b4c2b58e7487130734236847706ea1ebc3d6862d08e618cc14683891b7e36ac35a869b0daa1b4c21785f71b9255146e34389839a1ebc3d6828d0bd2096c1c4834906aa3a3c74b86b528e117a63d787ad051a389c35a869b0da615ac718438988da11dc1ba87ab08da18b413a8bf8839b1894232825508da11dc1ba862d04ea36dc7328dfd1b123a1c70f834904b62dbc57c823f040a0b446ec8ea71b423b5a02bc46d00c201b4316806f04ea01c400e80070f5e11dc3d68473051a024402b8db71cca37f40e68ed70d6a17a434d83751d0e1b541a4842f1dc60fec54b80f917d907360308007026b01c473282d5045a3a9a02bc06100e2015c27f81cd08620b5423284731cc208a409a41cd88ca11cc11682291d4604d6a2783e880af0184048806d00de01c402b8007071217a46df8e6d1c0204d41a381cd08963aba0e6c6d107e60ad4419943d1c4e096c0e682291bc104d67008e6d1b7e11b431682750f5e1eac23986330fbe1c8c1d386db088e10bc78285f71d5e17541fa8135156d1f7e6df856b1df917a6030809100e201b423b846508da1ad4273837f29ce0e9a1c4c061012211b4036862d00de01c400384770c660dd42f483890daa1b4c2fb844b069a3a5c2b58daa869b11b4239842f069a38242b58d9a869b0d346d382cd1b5d0d363ef8e5d1cf639d42ea83f7069a32323efc56b059a3ada1c4c46d08ee0dd431682751b7e3a3c70086a5088e389c12d83888d4b39b41668eae8bd311b423b806100da01c41ba8091003a1ebc3d6828d0d361ad414e8e8f266e2a62030c045000e026c04c80610d0a0a941538d79013611b404c84cb0d4a055c99b814d0fbe11942399447292608b42f487a111da23bc27f8ea705ce3a1a477c62d08da4c2c2658db31c3637e412d89a091db18b4236930b1bc2389c7008d911b7e096c11f8b708d4b119423994ed0bd21e8476b81d99d9213f47734061808a026c232847300c21a945e04061808a0264030801f01361194239828d292608b40ec951725160a820ecc045013618dc23b809900c2076411694930f5e119431284730162154c0a587d528ea5294161c709068107663ef814d0161018602284730c660a340ec400788ee18dc2398633051a13340038c91008a3a74039806102a2052c05881d9858600a2030c00719220114039809b1d3a133423b8637051a01846d8814d016200a43ea81d90c191f5623b846505420a9c35d83408587511ca49817a80c30b0c0038c9100c20114039809b08da11cc3ea9447045a26f475182d51cc11f5616180071922)))) (q (q (ReplayFast.packedGroup 6 0x12c02f802f05ca3b5c1a987a50f623b821a9c02f27463a9c36c82d31cc90b96025805f2b1604ccab0959484eb01bc1a941d9800e18b42368e9d0a9e053469e8e308267012c39f805e80ff011438a800708ee18b42368e85270602647328db706fe01bc1aa8a9b04ea03e45f84061800e18b42368e9d00d2018202fc02f00be3b0476d86e11d0e01fc76b94990266357477d830d09e2362401c807f1dae1b8474380070ce2148409888810fd256746db880105a23992099c07f1dae1b8474387af0f561cdc76f9445024b0b3c732407f8dc21aec03f408fab5e3b7a03fce8709ce1cec76f405f851a1334ac5805f1df21aec37090711d1e39b41678d65008a01cc74e8e67054d017e02f86e100d235a400381d905ae39c437288fd0c5a11b4a078e2c80d3055c74e405fa8a6001c316846d00be396416b85f71d3a01860a68d3d1c25017e003862d08da0b441748d4d1d3a0534a68404b8f5e031c391802f1da6562c773812500be3aac0178ed32b16012c773405f805e3b4cac58ee700be39a403f872b1dde24143c5405f805e3b4c02f8ef31d8a0184ac58ee70f561cac25f4061ab163b9c36382890d46130c26680070f5e18dc3d684790c5a189414693d1069a1a6c77a8ddd0dba1d541e084131ddd017e0178ed32b163b9c26687af0f5a0a3435f869b0dba0492025c2e705d60b547458d611c8e39a2017c02f018e1f7c02f80611dce01a477981331dd6023c1728d8d00960a943c587ab2b0a36ec2b584bfa67e3bba172c02f018e1f7c02f80611dce01a47798133011e3bac3d787ab05ca51a41ee8eab05aa0b9c7348e8b0e561a9477742e58a563bcc31286331bba172c2d886ff18d104ce00384f10d7620cc74582e905ce0b446b08eab1cd2011441a834d0faa3bd43e88ddc811f00bc02f80611dce3bac04781258e563bba047c05f005e3bac0308ee7011e3634195878a811f017c0178eeb061a1f7c0308ee70d46001c3d7847708ca1eac05980390a561b8c1a088810d4a1fa473482d705aa358475587fd1b76028c06281211c4501a63d787ab011e3a2c4198eeb0e563bbc3528e6905ae0b54034408f85d20b9c034cd61097e3aaa030c02f018e1ad417286b500be1f7c01780c7000e1ebc3d6828d1dd6018477786cb0dde01a434d86d50db23bd473481251b1a19ccb0b832b1d160b3c6b0808f0ad636ea092c2890d4e1314371887d0f8a1d543d08ef280d3017c0178eeb0fbe1ad406387ab00d229ac6c6852b146101a602f802f1dd6018477787311d1501863d786d32b91017e3d787ab00be56bc02f802f018e19c40308ef900d21d2474740698f5635d4092406180be0184368802f018e19c43a08e7105ae0b546b48eb30ffa01a2030c02f018e19c402f847708ca1eac3f1813301660d040308045267e0a92030c74100c11f8e3d7847708da1eac39081190dbe0dd2099c80102661fac72c82e905ce35343f18e5c8fd70b5c16882d51aa239fc3f1c06d028a08b433d41339b020b446be41258ac636fa047c06d008a18940a293ff262a19ea02fc561005e1f7c06386711e121fac77e805f0e923a5a02fc6b50ce23c2429286a7000e29ac6cb80390dc6220444387e90fc604946b6805f0266023c2b18dc709ea39d41698eb71b4237941048e30824b1ad45358d970c6e18b4312863327ca0c344458dc5024a028c062488b8296395a3f5c561005e031c33887411e111f461de87d08fbf00bc06387af0fd63b2435a87df0fd63b240178ec50f5e1eac39795af1da120ce3d786bb065a1c423fec045045a1df23f5c02f1d8a18b423685610ac63b446d988011cc20b5416b82d11d46356474180450efa052c6ab958e8fbf1c24766478b8e863a2a391d64f1dd51b8e01c95788ce31ebcb2740698ac6370a030cd6905d23a4a017c0690ce21d943918061005e1f7c3d480070c5a11b417582d505ce1e2ca0786e3260235323c5cd470f16383a3efc46d000e18b475e8e17281e1b8c9808e5d05ae3552338c0690e4600bc33886e10f623be22f4c0070c5a11b42f4406980c200bc0348f010f2e3c12034c72300d21c8c03087df0f2e3af23efc0070c5a11b417582d505ce1f7c6a6930129bd1f7e3c587971ae11e2e003862d08da4c04742940f02ae384a034ceb905d60b541738d6f1cf201a474d472380c200bc3cf8f050e7e1d3400586e11d3d19c6003862d08da40c42f4d3012ba501a60ab8e8480c3018401785e91d923bf403486711d1e3be400386370c4a1eac37f86fd18ce347419585588ce300bc76494c900d3001c3d784f10d761b8438495e31b223a3c290830d007219c49e7888100d21fa4736959d100236fa338c0070d523c043d28eaf0ce23804980903080d31b84747800710fa4f3403482cf1c024c046b245e980c217a439f8f090dc21d3474b46d18f5e1eac352c36b1b5917a63d787ab02321c8436f85e908ee11b43a682d50e7e0b5c2fb86a506ea053472b46a58dc2055ca338eb28bef35a43708d508bd31d3472c86e10e7e39c22a8c22d1b0d01863998060869b013c80f41d99d660bac6b44061805e0184370872d1df1018639d8e8e805f00bc03081d90d6a139c003847708da1eac4448377194e020c3d58acb072a021c9f78e5916b2111444541d9869a1642030c6b509ce00bc030814f27461b640ec81e39d2e0b3c73a41d988ee) (q (ReplayFast.packedGroup 6 0x1b42353c31d13ce08f40638027002a06d474c829721491a961cd86d0863b122c18e46a389161a9218ec4492a86291a063c01d002a0c7404d8a11063a25940638991030a279c35186e3099a132c3b98449143e1b2c39140c7863a25940be86930d0a132c06382090f8a28dc0c589e70926376c12786210c4a1954a9b87eb01b61eb43e887110d4e3ebc2d88fd68fd705f4063831d12ca1f1451b818b13ce376c32a86250926093c11a86e30dce1a34342801d002a008c49e80ed04f628444d58449094612dc04a936d14d6394a3e8c17d018e0c744b287c5146e062c4f38ddb0c4a1884a9b86550926093c10582090d261a1406d87110d4e1eb43d28fa28f5b1f143e840c7863a25943d68653146e062c4f38493018e189431095370caa05f434986851422112412780db0d4e1c448d3820d0fa23d8a3f1c17d0ba11f7e00a80948dc71b8c18e83c68fa305f418e8965146e062c4f384930faa28b434280151bb6093c31080b301b605144e282a50d4e121c3e887651b4624244888845113e54a498d89d1044a26aa3e8c7d107d51f5632a80dd04ad1f1632987ac8f5f1e843d28fa08f5b05f497b848f14211b8e3e2831d12ca1ebc3d086cb0f5a1b8a365c31d12ca05f436546e38f4e1e842658fa70dc63e6a3d7c7c509961ebc7d687d51f421e947e886e38b6228dc2fd86e28fab0c744b2820b1ec11f462248a108f8b0c744b284cd0f8a1eb47dc47c5863a25940be84cd0f421e9c3d78f9d0d9710e421b8a1113ce1b2c4f847af863a25943d6c08d143d1b2e24586ca83bf12c40ef478b8caa554a395c3af0956358a391d0690a0e1434946431d863a2842372c5011ec11b8e50f84ed147d1b867ac919f0a02468218ec6d1063a26440be80150c1228dc0c689e7088f122c223954d013e119c1ce95e4863b1a14346869302fa00742658d8f091e517c51b92f7016618f432a87090696510c09e89f1127a036ca5889c528d627441c882f5055a0c742d8923e8b5716ac29646d589465532368c13d12791b2e1d7843b07d11b1e1d7843b093e1092353c703138917de2fb89a08d4b128ca9746a3946e061c4b24673944a061c4ac4671ab0e45aa31bc4ab242917de4a8827712f117a63428015057642f415345c1942e1a4c34287090dfa000c03f8a228b5303e4821412ba69622440958d388aa308d4327807e8a974b9c96e8563211914a6981870a897f26c407b89d4882703e44d2440f8dfa1bfc4df43c7803a005404d43c189464e7a1bfc4a127b10dce1b9811486a727f426a8a02853300fc14c434b8dfa28b2199d04b27250b962a4833301d90896256930a83c715848eb41d98c9a55d20dfc23512fd04ce2868fb6824b12b41384123891612f2063c93d0246279a047c529236901fe3d5866126490186207880480af01c447b404b8b620f041e49356806b4174826402f8ac6411a016c2dd00120b8492a4009a53e0b6493b40078de258dc3844001805e2f04232847323c2001c01786c109961ebc3d6800927d600040168eef0e563bac39b83c71d1500b6000802f00121ebc26587ad0d824fac029959f005a1cfc784402d8e66000601794a700121b6400381d1000256ac7734009800e00bc0e880092b5600b43d38ee6805b001c01781d1001256ac47c4009805e0f1c3d38001001200b42a895fe805b00bc3d38001078e012c3d3873f00010026004802e800300bc5e081d127c21b041a683bd061a37846c885e9006a073c2f28d650a4216a40004007805e2f040e8805308ca11cc2bc8007005a513c2e181cf00120fa4116809b013a01b406f815e805b00bc36093d5000f001c017805700fe0184047958b005a0f1c77c408f805e529c76d8ed7078e1b640928e8680c300bc02b800700c23b6c1e395ca80c315e4017800900c101fe0178057000e529c6b48d5d078e562c36e95c31ac9018601794a70dba570a02bc579005e00243d7802f09961eb4360805727d6529c36c95c300c1015e01794a70d82015c6a888930e7a35943698d6c80af01fc3a7873d03c600bca5386d300ad01fe01794a71782023c03f8e8e811f1b4c047407f810611dc23c846d20620ba481a40618ac23bf2003c579005e002400387410059001e232802f0bca17045e084730c6e1bec2bc81cf23c60fa40e886250aae037c00494a700a6132c003862d08da01fca0781a3018e1b4c03040c788ee11b469b80c70892152a063c62d08da503c709407f805e15e4004807f0e923a1c047c5611d2d01fe232802f0bca17045e084730c6e1bec2bc81cf23c60fa41128605005e529c36984650bca17045e084730c6e1bec2bc81cf23c60fa40e886250aae037c0048449037e0186a8e8e2680af0b3c736404b85ae39c2017c02f00ae562c0308e87009615e406387490ce23b6a030c057005e562c0258579018e1ebc3d588331db61cbc0474057809600bc02b8ed702661d0476d405780ae018403f81330f5e23cc7844133809615e4063867080ff1cd4025406180ae13340258579018e001c3d784770f5a11b41468ef91d9213c435d88331b2241c434d8e8f0a4e39b436e8efd06ee0d2c64f4057800e015c0308efd0c5a11b49778d3d1c4d01863a0804a80bf08b404d40578e5e012e017804b00be1bec09982e500ae3b5c6b280610e62076202bc6b52b1635749f284e700ae01fc76f42e58266) (ReplayFast.packedGroup 6 0x14a49928dcb12d514a626684cb08da119409a87a70975134626684cb07121fac99244cf8c160f1c07593b50d1a1a1451186eb0b0204ca25fc0df0aa503b607681d9804e00543058605036d03b6349868501da14a438440ed8fa2123c97b9455046a03ac9da84cd003a00542658023097e1284a578fd901da07643d38d7b0cd64c9409a8a22897f23b43e88023003a04546c980eb276a250c4ea84bf0e3603ac26784d11b8a19ac3a2908291db08d424792f70fa2515407593b5003a0054011894311da1284a578fd901da08ac3d281d91af625ac33580872bfa4c92476c9d5128603ac00e8023022a1c6c07d908c8fa3123ca2a87d102aa19bc31694c7091e52c400e8027002a008c15f868528aa29ac0a8868d11da1bac2598e528fa3123ca5892f7046a007400a802310ee4d6404f811b08da08ac992866b01360582339c7a7013d17a600e80150132394a2e0c6050375154625482708a8f0b6c16282dd1f05149626684cb0bfe18144bf8989130a1354276857b255d104e72d84cd130228a450b867309da42b2207d1dd23d20b3c7b74353a4560b2c92b42c382960292112c35313f106f608582248243149c2928ff281d7031c07585791cc6154409081bd0afa2602090c12103b106f673180eb037a182c2a884cd09960b0c2c386050ce6396c85584fd21590b0e075857d142d06f60758e63004e00740638661037a12c447c8270837b15e409081d90aa2182c16181bd13010b0e2bc81d9058606f44d242c38af2076413b8959037b161c0b841218d261a1437d87090c9a00c403f40eb9cc6048416180eb018e154420940eb837a03ac7318015099e132c01180c70aa2247407480f10b1a05a2161ce63096219a4013801d04e223e406341bd81d606f2090c121018d06f634986850e15048609082c30fa2170473184a501d61a4c3428027002a132c01181bd0e16151c326866d01e2103c80b90f52576247411f8981130a13540b845478d26398c33087ab0bd104863e885c101d6398c2a38121018e247634986850e161eac330891d0c9a19b420791c6923b1a4c342870b099e132c48e41218d261a143858547094a1eac0138015099e132c0de80c70cc224d4090891da64a1564207800282431a4c342870b0a8e0074011864d0cda103c80b90f5022608fc8408121123924d6013801d09b623e630587cc8fa3181406345e98d1a4c943928463296117062e08e6281d7398c07585c18aa2031a161ce630d261a3447c40eb818e03ac73186930d1a133400e84cb12061c9425783010732528c161866d0b1a01fc231802b0062054c0a486fb06ea0cf42e088890e8e00d2161c6930d0a104c71082c300fe193438444138c1617da161d1950e8e471a095c92f04fa2542075c0eb123a398c349868d0e4a12bc2668027003a0054063866129f20df430589731312251c0fa897f012e02240e484ed1e9103ae063812b0fa21a4c34287091cc61a343928023002a03ac161892f00fe19b42f4836f2c5e104c13c89a08827132c4998413207904ae3e886930d1a1c94011801501d60b0c497801d013204aa161c3010d261a14246839705851f46349868d0e4a398c3e88935125d1f46349868d0e4a398c3e88935891a0e5ca5e47d1895e007406386610c9a01fc3e8934b0f7a13344d080f90f0e21f46da4933a36241048e34925803a00543058097124a288c2c58132924b24cc49a858702651fae26684cb0fd504d609a9494920f1214483437f872e0dfa25bc48f096d23e639288f582161572479c187212123be3498023097a11ec1ce830a91db1a4c0138697004608d42479359296212ec1ce844911270c2c6994891838a03dc811487d90fa2822445c49b0396357a443c4a52a9d21f627689f882671334265813316e613fc2838faa906b1e6c9d54833899a132c8dd91b10a023d7a099c4cd09964abc09992cc843341640c38218900b1f3467747fd89da15b23e8c2370fa11faeac18d448f5b1c542b6402d89620df2004c02d00111b4640e8de28d4b0b2402d434b8956110c3c4962b29a50c7624e843c85531274adb40c78da200743468a11018e264424794b10552510c9b389f1063a1032154ca11018e2644247868d003a0aa4a6386a513e24d9c18eca110d4a27440638991091e1a4c3468685027a1c9449e871b139a1c241a582ad24950aa650880c71322123c15494d313e20c744b2868d004e007443b84bd135607bc250946b04f607144e882ad127a44943d6838313890c7618e8a108fa31eac98245cb836a172a122c24529ea16da391c72320aa3e823e2c76b216d1eb60138015092a036c67c81bb049d1b8e3b59178855304f449e82a913221a4c3428027003a00540118a11091e54ac384834b298e52c415f89f113a21b2e15691868d4f15f4a9142a99422031e11e80c70d1a009c00e8015063a1a9c4e882a90d96113422181b5274227c41c595bc8d970aa425a83810d4e274418e89e7090208f411880c70d261a343428027002a04f4392893d0e360e7415389c5052e0bd48609319036a510c4f842a9813e0aa41ce86d085531a9c18e86930d1a1a1400e80150996271415486cb016602e405f893d145a4e8438586ff0aaa055c56846cb8d4e274417a83810c920c744f38481018e533c12446a7948e0c7434280150d4a52bc04f89c505521134353855d0216))) (q (ReplayFast.packedGroup 6 0x182c4028605129a275c3438013004a1a643ba81bb0f8a27fa4bac28f0036009414981f12b9a07d2402c8051432025449689d729e626dc37f86050bfe27fc6ca8a04900b2864305897504ee26744028a129433182c4a649df88ca4bda4edc28d1eb63ca4a1b8f670b62277a4a9c013004a06ec34386990eea254c4ed8a190f8b062c3e24a2584e212b408a4095812a047451286611425289632785ff046a182c00980250d32181433781bb11ae169c97b8465092a4ce431d47bd8d2a1a3c3de4095823a182c147801300360a3404a8a1312b2201422794010ce1201600d80250cc620123dec7bd144a1ee250fc11d143e2672518c6e91f9d28b68b38f55230a0b248b94937936e0474009802112ea03a450f80b91fe524ae07c93f4923724dc48d8649087a126c49f8959125528a61d6934c944b12bc39243d78d2a008433583d6944702340c584391e663cc479784ff0f4e3cda50dc2330cba286a50fc97504f224b250dc51722c9285e009802505260a341f383e50ee606da371c2970dc51a96352918294230eb4b224a098afa5382501c6ff0dfa2a3a4fec9fd1e9644ec106909a93fb27f479a820721b127f610081ff1f3d03061bd80c106e920ce1bd95eb1065085610a82fe937b005c00689bc93f3190443749f18a5e186c2da49e78cc624f24eac4ad243915d6276857493a312b4085826c938b1e1438f93c0937f12b44c449bd8cc621d4083826e937703fc84649ab891e193ca2589ab25ed26c698595a30fd526ae26d896f1b2526961e1965e80ff0c041ba933100fe0cea4d0c6610d552646331887a9313198c90e801504e10996abe8264930b4e2485f42458c8606341224335838e357a193c327066a11ea4c0c661023125fea96835a87ef0fdc1f9923487eb44dc1fa912492f304f449c4973878a0d4a1b9c07706e525be0538049002925ae985896588ba09524acc7891afd255603c937892a315546c5805a928f09e443f49438f5612c4993493d8c9a163433749358dbe0dac03082bc925f0524a0949258de602a428f4015802a4c32491c0152059247600a8fda91f300549f148f3802a30e2477c0151a9523b600a8edc91d30054af04875802a21d244ec0151bf521f600a8e7c9067005475f42b9802a0ae23f5c0151b05157e00a855e81830054060469f802a1a7a0f5c01503d51f7e00a93608fa30054a8b4345802a0d123d1c01527f11e4600a93ea8d37005434d4029802a00a23bfc6650f0e1ee2388c14d27051ab621f93928d2f170c10f88e88d2701cc30492130cfe4f4a342d5110aae138a292cb47157609f45da44d1808e138a04cc3990131133637f86fd1891132e021806f02de07d42fc81ba882701c4a49435384022cb457d81cb16690a7e14f8b8c857f1c6c65b42758e36329a112c153204d07660218274837f05cc993813588ba4bda099c4a52bd104ae237846107c904a614b831a822700540668f7281db005406a931c818f031c8858f5903fe42a2063d0971e5e07f47a2407f802a1aec060403f802250fa013c015025237ea00ac015018d008e14386ad007e29fa00ec8b51139005630580c7044a03b400e87a3004619b4335932508ca0054013807f0c0a13341a984cb144604d43d0847300021e9c1f381bb25ee04ac4bc4023803a0894076802312a224bc13d89a0804700742f4822501da1e8c33193250256149200ec225003a005401187ab0c4a18b404b84d11445008e112801d002a008c0df864b0c9a19b432785ff057e025c209857b1065008e112801d004619ac3318113026506fe1129325046a0d4c30284d103b2286c0df892312a903ae180839906f501fe075877f00fd089611280c68bef199c0de42258bee198c11b860501da1a4c3428027002a132c4a886970c9e53cc46b9325137603744fe82250e221c0c76646978c0a03b45018663046e17fc26681d912f2061c34b82250c9a4c9443e8dd88d2f03b426684cb10fa437a2fbc6050bfe03b4013801d03e225445048a031342071c34b81d90bee23cc4bc469781da25442ff8a091342071c013801d03e218143498685002a132c32794f311ae26ec06e89fd044a1c4438191488d1b19843dc42bf81da27e2099c13301d60afa2f4c6250c5a19ba2b3c4ab0f7d15862ea91928967127c259443b88764e4a294c0db0675133e2429058896710ec3c84353803a1f7a09bc13706a60b6416e82c524710d4e1a982c729851096a99809e878f12943dd436987224a1a15fc4cf239215ac81e413381d6133c2b08563208503b606380ed0c160f1c075866d0c9a189c31293b5004e1a5c15f84490f4e110c1dd813306d22492099c4cd0996288c099875100690da625984b5073623ba15fc0ed0c160f1c3468685004e007400a8023013e109425184bb091a0a941b494a3057e1bac72943699b26128c3468685003a008ca0183690dd617a2212c68d0d0a1bac21245258cda193c32685251301109630585ff004e00740f8852901da027c336864d01d64ed434686970f521e4c9a7849f08be10949d0839b124914a6076809f0c9e0764336864d0c9603ac9da8685002a1a5c3ba87a1091612ec23395e5073a2492267c0eb099a46ec81d8567238103b6013801d0c1617fc267866b01da08dc26d932503ea1194a6340ed899e19ac30583c70bfe03b407593b5004e00740f88a2309a2) (q (ReplayFast.packedGroup 6 0xa4c146813d03c612ec24f84a5094612844f989ad13a6044407b838907ca0ab482f9033086e25140d3896681330264496893903c711241c44099925a026424584bb094a24fa04cc389127101a6a7f95250f7100f614d88f88077107c20d847a805f00bc7b48e371c6a00ec8e882e9233a0bac8d682d7231a0b8c8bd803d00971cfc005403d8d760cb42e282a3001e00341ec83d529660d9c344830b00c24e2a017c069238600ec8e8802f22f60b74170804b233900be03491c3007a4634038803b23a201140178bed233900be74280450f8e00ba034cc49007b00ec8e8803d22f60b448ce8a89001602648e1806917e1026601d91d105a2467416a804ba35a519c376802f82ae00ba01ec03b0596474201dc03b231a00f48bd87a7058e46b201ec7a703c63da49809119053242e40b38099237200f412e91ad0402012c596429983c63da4980911927ca097401d918d1b4208a48d6842b013a0fcc1668ce3073a467212ec1e31ed209748bd80450532470c03986d72426026a14cc1e31ed209748bd80450d6a02648dc84fd2396139c388841284bb1e9c8d6803b058e46320f1cb7300760b4c8c6403b80763da436c87a703c646b201dc2db21721b6471a87ef29b645ec12e8ff7121a411c01d91cb0532467472391d70e5e375c00542998702057c16c9467235900ee04c91b90486002c2958317053200ec8ce4299813246e46c386eb088a1ac48d691d9078a16c414c403b862e02648dc852b007a56743f6882f0f4200ec8ec490d8db213d4400919d23ae090c61c425d808224340a2825c921b411c0208071121a4dfc8e1490d80e2017c71a87ef22f646b416c919d0ad6391c8eb4413921a411a16dc7a708263da48d686d903c70b7c9d1917a835b1b041a6409983c64744490919d05b646b417582e105aa3da48bd918d008e513c53586c10bca0a941538071065202640d68e3885b724848ce8e351c6e0b6c8c68c6922f6014c360911f146e276c15291c300ee0c848238935121931a616d918d18d23da40f182e323a131a6023822d26d10b6e0f191d1265a014c490919d03c6474416b8f690dda08b404d8d87208e01cc16d402f805e472a624d45323192fc63a091ca97db0b9c5f6492183c61d348e841e383c6411c35984e71262475c2b591c2921b15ac8eb42dba386158c8e541e383c601b403b8f69231a24348bd82cf233a003449041e385b645ec0298921233a4dfc8e18bf123ae078c8e5959f18731cc40054bf18d66139a5f6c05f235924862e292ad00161cb48eb42db921a463427a919d12420b6c7b4490d858a467448682c91ed12436036814b12192dce3d391ac96df166c9274b2d8f4247622dbc643031a16da30fc6450a2e187a54dc00d26f12a5e054853922412596137826d0c422592272c4e52922150429a85b90c7529fe008800d03e929ae022936882f71054204817a948f1234a584a3f84721f449a140098012016a51ccd7926211c363868388864f000419349438cd2250a51bc0011991288e11b94ba93c70e1ca08472b870e278a21dc49f08750f2e21f872a80770f2c01d47ef80021fba492c53f124928660008e3c883b127420e43c388fe0f0a50bd5a31d690efe1c383be93ff1254ae049238926248a108c747042127a6244960c93c7121c9b942b9887e0ae24edc001209d275e3348ee4932723647be498d8002380a4bac49b270925b6221938092c312941be495b876a075ca10495785220a4c3d584a508f52246496894d1392006c01284ab0fca27ac0f79649112226724a9c4af08f514a624a852892531994494494b8b4e51f24a4c5b922e125164d6827913251da607f871b0afa420a3b3c6950d0e4c0c3844215830a085233ec7690ece19f20e1c2ad0566070a494c7870f791c36330860b125225b4386492980260094146860b0c0a06dc494470d942e004c0128293051a18143d2870c87db0fb43d283e492531e7c3cb83ea923f1c6ca98491b8cc609c23f2c2370fc924663cf93aa8fcb1eac258933287ef52e43f243f592320fdc1fa912887ef0fec1fb922a923349741fb91368fcb1f94252838914851f9625e848b091e10341c487e4900b0b447ba47e593c627040128013036a0a344b0898d030a164a3e2d1ff24b20c44808440f881e3e2c164922a8b831bfc4e043f98d1e1a1c37543898c161f1434386990c0a1dd42e08013004a06ec1c4894b12b61dac147828d0fca19342e8894507f2063486182c9218d1f9634a8687051e0a3438489570dfa493491382c91fad1706009801b01350e26009860b0036026c30583890c0a004c01281bb0bfe17043d3879b12ea425c06382050dc7082c79345c180361a3c30587c507121a1c3028013004a06eca4885ff26be0a3c14685c103ea136c0b88e530f3e268451c8a2313d117063e2828f051a110c72943898f8a182c00980250712193c2e085d087130e2430586870d320a3430287750fca252c4a486e312b51f960128013036a1a1c34c877512a61a1c009801b011a026ca4889da87131f143058013004a12341c4864f0b824bda1c4c7c5091a1f94012860b002606d43e294c70d1e1a1c148801b0d320a4c30285ff0eea254c0fa935f2922025c1c484db13b6560c23d84a5100a02244b348058c1624a448c891b123d1f963e2848d0d2a1a1c148828d073a40ac3f2833a8f8b) (ReplayFast.packedGroup 6 0x1102376c4c30992131c320876b0dd9210e16d9464878b0f1400e896282431f7c254865304da4c2c0f2862b01da04843e847df820e55922ebc14729a5105e3818532878b175c00e898f146a29141e289a90466196c0e38417141e231441387df127609ec07c82628fbf123c00e89cd113a28aa1e2c01d0cd20f1450747d1812a47ea3e3c62b02411c360838842878b123c25183c48037128c00d85d0832b1a8c0ca45d78e1a175a34dc01d131d175e00e8a450aee00744d4457781e61c549d587770992131426386590bae230c3ec93550aed100e1568402888304f449d401d916217fc220801d1482261c297c9a1094a15c200ec4410d3622c429784c5098e1f4451089950f8e193ca2a85d1091e02cc0be801d145e27344a080f91baa249c4fa81c7288625a200ec4c30992131c00e47d18d3623bc45845718f3e3f62220c4410bfe29043ef852f0c86130c26487d10ae11f7e458852f0bfe061c0c6895f2a7627822b8c7df088217fc4588a41276a1c5434d88a7098a131c2b8865d01ea15744d347df888217fc4588a41276a1c54118869b0a5e132426284c713f2229c2b6444191da196c48687df0882071c4b44441916223b4486865b0fbe072c4fa849f038214bc32182310882510c22f88f908511f7e297864304621f7a486c65b0a5e190c11888b111f22682476c69b1162243434d88b10a5e13142638d9311da136a486c9af11df4ed447789a08d3714bc3208581144217fc2c08a1d0af222c44d0946f0eee193c4be82310cb21a6a47cc7770d3523be38a877711dd23b60e080f5124d22c6458860b129d22c62ff8a0711da25dc118852f0c86061c26184c90b6a22c4263865910e523b650a88f90a5e17fc50384c309921314476899f28ca070432085b5116222ac32c85d891f3193c297817d0316376c4ec48ed8a5e17fc3868a068a5f14bc30288ec91df132426284c70cb215b4ab585d68d371324262869a91db182c4ae85ff147623b44c18649046228cc4ac89ed039219643ef48ed891e181451d88e9934212943cf84ba919319ac32785d128aa08d43d593b5152e16fa44ec6450fbd14be3028a00803b18fc297801d0b69203e24c81c501ee203a448c73f237d21f628c80248fbf132426287de90eb157497789d69087040c04a878a905f4ebc2ec482b914a15b2407d42d02811fbe24a8885019e4bdc07083d68d371a6c9ad47eda8ca285c6c291208fd72a6c27147e58c9e125444283f325ed1f7e34d88bf0bb11f4645985b48f8f26bc1c489948f7b198c3cac64f0cdd1da645588b08ecf1f642b647118b1214ba386c65b0466132426389f9117e105a385c9f9114d1bb6a5b88c8882f132426281c70bb1085e20b836b0f81050e0438217101e050a34fcdbd2b02284234dc4c7099221ba34cd19f234a13fc8d0469580f2237a090c0ed105602c2047c08f02411a3e0cc80ec8d0f198c19f82708b83150c75d41bf846a06fc31d455f804206d40dd80cf1a5d104e027961487f3125412a43f787ee0fe4575818d16a50fe60c2818b17850fde5d18b31030e332a1fac145204d004e0098a3e87e7004c4b743d9802626f21ebc013137d0f560098988878b004c4d84389802626aa076c01301d9044e0098112804f004c0134015802600521b3c01312450d1600988ec867f004c47442db802621d215cc01311390a4e009887c8523004c15c428f80261faa146c0130abd07be009869e83d7004c4e541e3802607aa04ac0130fbd017e00987d08053004c1a2402580261a6a010c0130051006e31082708027025400983f7091a40ac37d803112ae078a009ca0d004a0e24509870d00260a4400d80210f5612bc4774025804a0e2c4e44025942624a450281ef004a28341c4863900be10fc22583e1086205f404a86950d0e0a3c146899d13d6253432e849b0396446c892913505921ec442191311cbe1d9c38541ef812a0a3c14683f9026d0096506805f03de0254147828d026e004c012860b0c0a0b6c0db41ef83de519450941ef804a006c02f821d067d017e506805f003600941c48293089610fc0f7833f8f9a284a149c389012a0a3c149828d026e0f941f5845d0f2a4e94509405f867e0a3414780951d520254147828d026e004c00d805e867f025414787a70f3610ac1fa89ea862f558c174c2e9248e0b247e642e985c60b2c7c242db8026006c01083890f421e9c48e425d8926273204ac09503c71a3c343828f00360a4c1468a1314860e240f186eb09160f94a498e52812b025434a868f0d0e006c146802105b60e6c1ce87250e164ed49d980f313821884315862f0cca046c4ab848b096a09740ab8151014a155c14b89dd13361da44e3425d8d0e1a54385828f051a097216dc0250d32283433087bd0f0e18142d382db0f560254336870d046a0f5a16dc6610cde193c386412182423fb214cc33f049d023e4998121011d09762e08ad082231e5c1f34099a2e218ea04ac0950222026400982910036008450989790f560e2424887e504ba1c34aaa88ef2846224212ec7e5133a1eac00982910036008425788ef26664d2c50f80f904b90256088809900260a4400d8021074a0a644bc8a130f5612bc4778094853304441d280990d0e1a5438589b70dfe24dc4ce962f14250446088848b071225e212ecd9d1b3e4cca088c0990d2a1a3c343828f0d32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30d205ac01b003a09f433093b529f21c542bf8a27195630a467a838d093a03dc0e28261103e208c3fd88510f0633ac17f835b06ba1c6405a80b702fe070a2bfc66129f2007413e887f0176204440b881d0ff2184c5fa838d0afd184e32e86128aff15fc5fa4613a2de4eec646460f803a130c1db86630946364c26d86a30c0a133405d8d2d29f2518a266c1b904fa183c38780ef1fe63f7c0c284cc8c1f1234a6384bd14fe1df49ff80871e25023e04789328beb31ac20b8cd48b4706140c38cd88b3b19043b5965e89870edc00e8bd90cc22684a7c8777175e130c5e6864d178a02242d48b7904f616745cd865d0502168c1c98b8a8b531984a7c89a1276a364c26d80751b0a51bc2ad879f013d130e33094f9175e4ed438a85a916f209ec32e80f9098657722d4c6a30c0a2e945e98483086a062c1d6876b07a24d1cae345a3a9f2105c5d7844717491676a7c8baf098a2f12072c01d037e2eec13e83b701ca306468b89590c0a19746738d0f0427126c0e2810f830e353a072c3b7037e2eec2ce801d0b0a15c4684827d1a2e03cc9d5871d051a1e6c6818089021e02cc67588170ff2167c3a383930e9a316c38380e51c823f32087c01d04fa043c62d81418f0602e41c988170ff2167a087c01d0112345c9d580f30e3a0a343cd87ab04fa1c1c2d182ff102e20543fc85f5021e14ec0e08212821f03d4087836f02820aec3a3874d0cf63f322d1c17d030a330c5118df725d516765dd859d1a2d167e04495a88b3b007464c838d04fa25640798ce70e2a03ec2c28d03011205043f9884b055a0d6a2c5d2fb19d515c613e864910fe02ec37e8e88837f06fc2c583b728aa02cc2b8848f003a1674250859f097a0e04a63827b102633ea2cfc571186916762b8801d186a09ec08b8119057e16a22c9cd2d0b1232dc696838d0c8a1bf409f458b803a06fc60c827b076e345c4ac8ce70cba4eec41187f904f6340c04483951d8d13161c6827b0112162c407413f81ee04fc3f987f5103a226c30b916e837f0edc2628663095a09c44c883890c9e1ef468b87ab0f9a16440df816f0a72482a2bbc493099113161db83890cc6345c25894650aba2564ad1888e883319246de43ff875a0ffa1dbc13d00390c9e252952e80ff4cc419d807f076e0c9a00ecac10aee00742628381094612341cb8a9f15b2364c26d80f503822b6c9da89a10e2a1ddc25d843108321f6c55b457795822a4400e8ad90cc6364c1c4860501ea29d43518ad50c922ab43b58915159e193433785790dfe597c484890f114a22d42db861b0c2a15cc38a93b515b5007600e860b15b115c6a5694550c9e08d43d58661276a2684a378a97119253c431d45338966477c21d401d950a007452e8ac104ee29d42478ad911d22b6a262c4c515811326327944b25ee0124053c4a90d0e029c90e44c5881a2b6ca5e848b11c2131453a8a5d155a06145488ad9003a09dc54284db0c0a027c0dc844314fe131e150859286ff03d41bf44c5891e52f2220c65d098900765608ad915b612944d0801d0ae229d200ec4c7153e0074a578a90803b2b6c2638a9f15b24ed44ac8ab70dfe13241b2836f1b2600c4542865d08822ab41d684330039110656c8adb12b22adc24d89a10eee12943d5848b2a7611ec2208a5d0756208421b81c52689132656c8adb094a256455b840d0246297455683ad086a00769a6801c898f2b6456d89a1094a256455b8347098e1234a8a82ad099211243cc8605155a462c3b58ad48993550c56d44c795b22b6c4ac8ab709320d1c54882f507462b6456d84890c9208c42528959156e103452e8123155a0eb440c8dbc898b1c6c07f90bf09874dc450444479bbe4eea220c4a512b2539c55b93bb14b9105e1cb84490b3d00763028ad48037007400d8a4484ff2274985401b803a283c00d86490462007426484c5098e258451e827f1352196c4398871118e21bc40888530fb2207c20b8ceb1bc642fc05989ef139e53e43c48443273250ec406862b0e2a270c2b68db90af228ac2a994170aad105e00d801d04ee09e44b1893b081a0e041cd839d139e270c1e2c71b093a552213fc01d12c215dc51e4257892a036c12b4253867e09b210ec0d101c600820edc78b01ba1954ab9819903b50676333859d0ca608d4137930b12d6078c23694728037006c00e819d147a258450741a78b46079c0cf827e833b0074522401b8d3611043e383c500364d8c12981a908be117406a80c9033a069c00e86451455069e059801d098613242638a2b1352270c119865b0e0621cc44c8532833b067444e82db04d9006e1e287c7034e006c31e860f0c264c54376401b803606640d2817d0986132426384470b6a22dc44f821d0166036c46289a3082e265a462c0db019202cc44e82db0b5e231210ec199034a00744d488b1043a374450748b1913a2592223c01d1469006e00e8a35003a28ac4d4844701aa032400d8a0e888f007426184c92a7e093c4f284950ed6270c2d993d71b45006e16d801a834f0f143e3865b0466132426388b1262a069ca9f8d790c7a02cc06a88731132111c462c4c3098e26e420b89fa9163196c11986ed803a28d437689e48f8f0f1400e8655088235cc06e93150f1655cc0cc81db1352196451a89e504661bb20edc25508ba2274136896b03b61f1c16d489d820e040c0104441803a) (ReplayFast.packedGroup 6 0x254e5a585170cb22dbc30a494f9692251c119895916761914aaf8b4d0a2e19746f1881f10de166c3028b4a929b072c88a47ed81e600b432787ec928f110459049458f0e1a323f6c66909621eac3f64941a8c65192434c8690cad24fe0e481c7181122fe40888ab263d18de24794b087974e6431b88330795176e45f85da9277122ca63428f894a1e24a6384432c5504860e481c7180902563ef812102060a3c3e8809508be0354076833f29f5050e0e48437028524e63b59664926f061c66d417b82f603b249ac1c9038e29ea2d1c5a3174a062c5e949338d1239da33dc4990cf504ae190812a925b50ec6cc467b886e19ea094c391025112de25180db1b320e74a2f8621096e568c9c682709257042caef89d0925300b468c492387220a5c8f94921892a036c1cc93310e12125418080db0f8524760d881a1121b0414084802080ff129c11a84950602036c1cc807f01d523e626a950491e30a5c53343c390b221041c883c32625195e24c82ad0cad23be1c382f5093a145c38d953891db0a5c546476f95be2bec48a8b028a5311a429444b3896606e2294c48f01b614a43b7945e919b12341ce94d2919705548e348b18852117c25d46f98df2147a419c6df1de11be637c847a8f971c6c5954217895e085a3bec7490f951a1e240877c899712a4343432789160c9a1fac06d07e9086e10d84ca8d2312b4419431d84ee0c7221ec277087908663aa82188ccf061c660419d8ca6199c0ce80d512d5069e33381a70d220354064889d03c609ba348c667034e232c45881e3113a1a42465c493035e093a348d30b08d21a444b548c9a5a24b8c27f92bc8ccb199416080688d3f1a7c3d448c5918a016a463d317274619c2352c6a51ebd1e8e3d1833a918b4be44624819891a206419d48c5a45a0b2c93b488f8d5e583a441c62128b11db6a3d876d0e4921c61a087c30e11206623484bc901f58641a0480d80b620164028f9f059248da402c2df1f011ffe77b87ff05aa55fa3ffd173058e46123fcc05b0ff20b8416392448ff34a7c16592368feb081c79447f3855a25fa3f7d1c523460b548c147db8cfe220a3e9c6830f9f1a2c3754737a81a1f2c970873725cd1f2e398874325c51f2611c87fe8f8f151c4028f6a8f870d0435d833a8f234c5c9b594388f1b2f84b2f477d875a0614b2d40678f22019a3bcd441277d1a6e34d86e58ef213fc3724779a37a14347ae469ba35e46cc2838f5a81a71a6c0698020827704ec5398a5b030a2aaa3b6c30506811d8e3d5830112a51d7624a92f68e331bd4382c0ad0a3d1bb66b387be8d9b1c1c38280248d371a6c01046a18aa6298c2ab469f8cfe1dd234dc7a309811a4631180b08b4316843b1467d812e485c036826e8cf70ab41fe4133a9fe5494099463d803200340dd42b98f020ae230ec71b2855186e3ae81770b4d185ea1890a88c2b1c6c5044613891a3522307c683240917d632086451a550ede1db860b0169164e32286fd027f162409f435d8b260eea0e1c1c306b916a630e93ac8b3f0c84194847a8b271a2c34887251bfd15fe37e86ff18d5099e3f987f504ce1fec2298998898b027472942198eda23c410c401b898a006a2b8c64f0fdd006e00d867c8047006c01144cd80361f2a262c01b0fa5130e00d87c286bb006c46642198036232a0e1c01b0f9d06fe00d87c88283006c3bc40e5892a132205ac3b7003a02d45a68141037e19340728b0503862bc413c8219162e0a0605c83930f06205c3fc892a843319340728b0503862bc413c848d072e534c5a083950502022c5aa41c383864c0c37f8b16837f02d45ae8141169a0edc00e86fd03862bc405d86451be2228c40d8947160a1a8ca5781be838712842479455295a3f64a5794c7097a02cc0be8449162e2d041c08a57166906fe3028b35162e24545b14141816a0edc5a6801d164e2da42528661134253e45a08b552a2a0274156808b0dd21e6c7c140e58b522da205ac1bf016a039205bc6a103e102d61db80b5098602dc00e835d028230d413e8d2701f2161404481c3101a110c67d83950501050633093b7276a0ae44d094f90912131430283ef003a09f40a086770f1a347c32e849b021d050600e827d043205046388c510cba084a10cc01d01121e6c13e8489101a0e5c38384310f32084404e82191e9e071467b44c5803a09f46118c0d011210dc10c860518590d76326827d0cc6364c2d480f5295e19bc2bc81c38c92235463a40b7816a130c1db801d04fa02dc0e1811702320afc61a80f906ba110c83984c5103e1fec17f8201041a40bc792803f242d131685f8cb686bb07cc81781c519f5070e00e827d016e193433093b5134253e41f786db1ace5314a3d86f70dea0d746758811102e20743fc861303850d76340811729f2007405980b9016215641ae84cd188231442628c62899b53e425287ab091a0d0c034809d1782014c04086cd11e50d7608b801d17ea308c04480fb0dd602743748f2283872fd4611838d0b3d02de326801d1b26136c35185a900ea181408a8119057e06e400790b5012e0fdc0448f64816b02d400e84c304fa19241db80b7038630a46968661134253e43bb8cf5093607142c280f90d3e23542fa41c38ae2007205bc4a1076e00746c984db0d461814a5784cd017602e463540b5803a130c13e83b70c1e02d469680bb0b26)) (q (ReplayFast.packedGroup 6 0x2d605a858b017a0d4c2ff80ba81f703ec07c8af88177181405d8b5b14b22d844d0852f15da09e45808327166606e43b5818d0ffa58bca57809f0e1e2c543cc86ff220102ee30281ef07121a8c32286fd027e29845b28af501762ce209fc6630946568c26d838913421f34b1f87fd295e58bc387813f201a1e6c3a6901883df0edc2c486d10e1619844d094f9276e0c9c2cd86fd07de07bc4468adf15ce203c119865b01f2187c24d882704d107be0dc93c902761f940f7909e911b18fc13c8afb017702ec3b5965f267a52a2407cadf03962b9a3f2c1b92792294409d909f0ed61adc8514589a8aa14bc46580b314c22d942c486450dfa241a385cb0314b609e457746d194c22bd413c8b0886a7162c2ff83528af7096c8ac4353817a02d41a9848d12060e745b488cd29721694a5784bd02e207cc5a28b09165611a40e586e907160ab489791251bae203a1a9c0bd0b1602d41a983890946198c6c984db2946568c08186a30af62d8458a8aed164a2ccca7c823109121c6c17a83870fc915ee30281b928921c3c44693b5134253e436d8d6714fe1a0407884e301360a84375857b0dfa1b4405f88e916251b4680c8f1905c640122bdcae115de1c0457584d50dd24b0a1a9c0bd0b1602d40b8835316ba2d8458a84ed134214bc193870f0c0a53145768b3303721bfc5ad818d21d90d4e0b8835316122da458d85870dfa196427688ef07222cac387839b01de49ba1a9c171276a268429783270e1e1c5430294c503721b44119864506a615e437e870b11d215ec48f8907162d15ee5b186a7283615ea48fc645122a2cd4483c59b143523a605f823f162e13b4876470b95e22bbc32c857b0b36145c38543538cc2181429783528fcb4c6459f435393420c9ca7c83ef0f2e1e7c0dc85870dfa4a848ac92e921ea0f241a9476f8fae1772368c76f15ed02f65a4858b016a02f436888e916a229542c4855d28ca00b43f28605076e2ba45a582310c8e02ec37e859b0a2e19648b248e98b1602d405e86d116a253cc57486470462528c590855d005a03d4302895316991ff633194650962256401694628f5b1964aad46d196921bf4322857d15fa197428b8605169608cc0b885ff09aa440c5a640bd8ffa1b445a88b1114aa0e4c5a480bd0dfa1c3c2ae946500ea1eb4590962f201a41143e646d18b161ff4a518b4916222c844748b5129462c8417a855d096203d428b857d0e364e943c4878716762d3424c86d08fdb25643f6487981ea196428b857d123d1ff65a480b50b161ff45908afd0dfa1c3c5a895590bfe256438f8b4d167607cc0b884f309da4f123fec6450dfa2c445a884870ffa21e457447fd8ffa2bf2474c38716211ff6327946f0af223a22bdc6590a2e15ec3fe458b8b162d3c483839d11c22daa483c58b16d62d3c5af8b190e0219144838af3017e1a9c4518849064e04a459b4907920e18dc5a7490796322ca45af8701120e2bcc323848510f302fca94884710f21a9a483cb5f169e2dac4838195160d241e5948b1911e315f4474c65d11dd232e1c4852f1611223658d8b3915ea24545b2487f89da4532122c76b0489176e4fc85da902f11841838e7281df03bc27947f38926376c0cf80ed04a91eb65888e9114a91b4632c95308d97191c38088168b1704f452f44e989d21cecb2944e9a3361d348e744b9865a19c21acc4e9068503be4aa80ee84cf2ba45a5818d165d03be36e945306f102d605a8b5f0c8a1bf44a3813d14be2dac25280ef0e1e2c6440b8af3091e18dca638b292a2a1b2c5a140ef92c22d9c252813d14be12341ce85a5119a223409184b9160e2d0caf98b370862196c6f183ad1046209c3fb85170afa187c3ec87770b9e1eb41e340b5928e02d45b08959167e14bc57683270c0a2ccc5ad8433145102d64a380b50e1e1bf413380ef091e0e242978b090bfe531c5b481f3129a2d12077c0ef1fe604fe09f80bd01762b82133c26706b22c6c5958907070e2bd45ac919928aa161c4654359a76a19844d0852f0e2a0d641c086d1296a461c2c594f90fe6241c1568ae68fe70ab4587458b864e162a368c4a51c5212ec8d3847d0916162ca7c86d1120e0bd4572931915cd1b465868433161d162e5858ae311e22c721acc9a1013e46643a6879d2399099e250839b013e46643a691cd0f3a4e941c88b1a827f292405f8a4c816b02d44a7813f1602128c24684bb16c21e7c4d0413f94b22d849da94af12b2258438a8b25167e2d741c680f70fe502d6322894f0dfa02d4a2a83890a5e02cca57813f161102d605a94af04ce2c245958a6115ea364c1c68589017603d42c54267891a23a205ac6fd0c8a52bc05a813f14c202ec57a40b5a76a129438a83590da2099c1c680f712b2258457380b50fe71fcc6f146d195c621fc4ac896110222c7c3688b2686b326843bb93b50e2a0964527849d12b225844ab8a532792208c410838b055a2144433906306b1257607a8d92827f2cac530838d027d255e4ac896114a6378c00e494f92062d8448185a5148e2cac2208b0884cf03dc1c680bb04ce29a240bcdb9017e205c44f86a6928f2d445a78b490c8a1bf44ac894f14aa251c57e87ed15d23b5443f494794aa16244ac8b3b128e556438a85172bba197407c94d6929f25645a48645129e2bf4258802d0fda528c5a68ae916424874302823101ea) (q (ReplayFast.packedGroup 6 0x11ec38483570de237fa05dc13303de0e641b0946502ea07a405d940b120a37fa05dc13328ca05ec1b080bb03de05d40f481ed0e1612c411b87ab1ca62f042cf83571bfe4e6c3918d0482eb0e640bd9465096208dc3d588d31ca6167c0ba835706b90d8648c813286a7053c2ae42e9a8ca12c411b87ab096a15749d580f3058f02ac42741ef826619a40de83a082f7052c2ae413f827e0b2c1718f88827f49241648fd0826704fc1ce839b0266415c0a5815703de05ea15ec2bd05c20b1c92342bda43e0b548f24133827e0e74174945b02661c3c750839b15a21b6415e8ef1051d0c2e217830b05aa0bac7c2430ba48e0b4c7e64217842e0c2c16f82e11f990c2e7d182e3254d0ba6099813f073a3a84387839b03de085c15182a128d219fc3408011001a1c949d083c72766550421786210ba21e240fc8791045e02d421c8352842f47fc90f82eb1eed04ce3d3813282f725840524133827e0e741cd81ef096a3a84387817b20ae052c0ab80a5058204cc10b41ef850e07bc14b875718da310c30f816c83df335c0f78c02842f11344b081f306be029489382cb22bd05ee00184a50f5605ec10b831705460a8433f8681001e1c941859425078d085e3d594b500c20f1c37b93f282f7000c3d5951505d2558c15182a10d061a040078011112504fe05d813f0e1605ec9ef821707321c3c75087a70f6d085e09f817b27be02ec38581fb02a205543d583a101b60cbc06b8323042e4e5c36c801900f60af40da80c700c218bca7c421783f6540c352857d1a1505ee05d870b03f604fc0a881550f560ed41cc870f1d4250d400184090d52113c1cc81470f560d841b582b7042e50a43148497049605ea204ca6f2ac50ed605d81fb02a20e8406d832f06460caca818a2d076a1b44030844e876b38946a282e31c1506461d68a8c827f0ed405d813f1a161bf40c8839928b629bc38587a723fd064605d84091a161bf4a8083b503f604fc3cc80bb03f61c2c1d09011092a33e412784130c7a4e5c568815703221dd495047998f3a0e84496844e881310243d383b48e6b01d49c787e6876b02ec385813f076a1cd468586fd14f24a9a3bac52725251cd61da840981761c2c09f8409234d10be9538fa305ae48ea1dac3b508131bf468543b58e6a02ec0fd844f0f1212ac09f87ab076a055c3cc80031ec6473416b82e3230e45d4204859e876b1cd405d81fb089e1e2425587750f92540424a8cf91b32093c3108043037650543e083b51c8e10ba3e4c13f239a1d2c8e347758e6a02ec0fd844f0f121dd43ccc92d2a011dd605d81fb089e1dd49cc880102b51dd609f87748e6b02ec750813f0e6a1f242c787988f931c2c82b87b794de47fa3cccea1027e1cd405d870b0d531aa468247358b1e1cd23bacf63239a0b5c8c3473587421cd40a5955f20ae29bc0524757852e2fa239ac0bb03f6113c3c484af0f760dbc0ad46a9a54e4a842878fa28c2b01f40f8455f80b23b2c3ba44eb801e003427543af801e4c1a09fc70f0fb60ebc1cc80bb03f604fc22743af8fb6090c38783990fb60ebc09f82bc875f1c3c05d870b065a07ec19283310f56394c30a81570ffe1fe4a808d99049e188431e804329f2157ca0a87c90d521edc37883ae8d531dfc354470b8872331230accf90c291b46a8194388d530d7c8a087352279187e5f480ff18851856a8187fe8bf705bc9f645ad828e15722d5c38b1935162e24d843c8b1329fca1843599d760d622bac67f267e39da1b8cd8b06e1114e08295768587415c16143d3a86a415c0ac43b38766083c1028f5087673e94101914086a72cdc18dcc0304ee2e9a178cd050dd20bc43a980830af2056a176c2fd05d9094e2548252861f146450b42fd9b162e542ac42b18b0215d2148c0ff0e3630cca96942a818311bc1d980c0817702ec68541df87320c0451c41c38bf6344205dc0b51a3202ec37e85170afa00c40e18c9b06020e6447a8a3918362ef4af9848903be0a4467484af07320c0404895cf1a0a03d46ea8f0a85231bf40e18c9b11ea0c041cc8a392be62ef424486450a2e15f460d865d2a3602cc35391651146227c40d891104920c3cae341df852218520e1ca0b0e360c6c1c5816d1836077c7748d1519d21964156858882db0e2c38d857d0a2e1bf432282330cba12745049531114e22bc22982fb05fa226c485886f104e215435395052b8e09a41ad80390d521d5c0b682af0562070a18dc0f501fe56d20d4d371186502ee68c8c5d0e021914243858b11ea306c18d81a9177a02ec28b857d14361a9c6b588a310360924187c5ad2c3906a667488f518361914380857d035233146a9953f1a2202cc50d859b1e1506a632e857d0a2e126c11983ad035235ac3b5961c8353121c3228701016606a4688876b2b8e2424487891110e621b442d889f061e16ac1e9431b91ea306c1198c5d090e191438085170afa11141c88353177a02ec3538d6b11461d9440d884904920c6c094817d052a0fac6624353888a317424383530c2b3314b0e85170c8a1dacae389090f5a3c2a2c5cc5d19360bd41c3858b19d2126430a8c1b03be157443c8d148c2b31744788c9a8b17317464d8ee911e2306a2c4c35b291e18521d7ce4d0e110d4e1d7859683df31344788c82835703fc30a419b833606ac010413fa8f64e6205ec3ab0fed02ee62e80bf1779) (ReplayFast.packedGroup 6 0x2ec1cd80932c72046405581551a52512417e8d35052e0902055c07d0736024c1c0839d017654ac0418cb905ea11fc251930b0c5618842d783c12c722f6c14b823105da4c6406c80cd067e33f2049c0bb01060d4c03e839d073603cc0e182e906e21574400817b03d1020e03e839b017654ac1ce8381012603d40a781470106338465c9485015631dc24082f50c3a2134420829701a61d1418c4083812603d403e839b073a0e040418c4d1906300c38d849d0cba0cc44298961114233741588cce8107024c0a3814b029e03d405d807d2a5657cc1cd839d0702020c055811317d2192432e871b12c231cc18e8b19089a31942c082b101a6201445782ab10aa0d6a089c4810c92044a085c71b0215044e17a829701a61ce40859319093a303c9cc94f903864e72041c147029e01f41cd80bb073a310c14b808301a7016c5ca8950812701f41cd80bb2a560e741c0809319c258e4af98cb9015632e4a42864918ee30dc07f810a812701f41cd839d0702024c6268c831806127407f865d066225844298cdd104a0a441348cbd03820a3a049c0bb00fa54ac1cd839d0702024c0ab815502261c6c2bc84a52be6075c5f4861f0cba319424e86e901a6258414f8c73089a0ac425d88af08be209c42a826918660d6c0e095b318a5075e38d829703ae309437f872b0dd223ac3a941d785ea1c6c24e80ff0cba54c4308810a822715e46218bf7173a329424186490dfe0a5c32e86e912c232d427681130e2a070c3a988e311ca2294420890b0ada0c64192851508ae32c421e865116520bf42ac844d042e24c49074113878e4ecc2f9879b0c4218ac17e920c8127024c38d838100fa0e7405d952b01561924240839b2be6044c5f487570dfe0bd439589612632211c4228361181e4bfc48880b3286a4e6422187b50492070c1e491fe82271c6c324807d07360e741c0849d01fe042c4b08c73063a2c6422681130386075c3a287b10e7e421483f86b109cd075e840858118c9070ea3d867f2691044e9cc90730866314a085c6ff05ea50ac1ae884c81572e345bd84832a69024e03e839b073a310c14b896106c250d402d80838b02329203ec0bb00fa020c9818bbd0732326c06f8cc51a324eaca328353299a1ddc3c28781038233a4a8f84030d9a0eb443281f910b227a4688408380fa02ec11b8d19125203cc9d587ab096219a4a3294cd0f0a0d5c2ae810b015611ec24b86550e4a076c187407d983602ec1c08d1900fa0e6464d93030106053c682871b01fe1ba406995031e1603fc38d865d093a024c1588789088a22bc413885503c1034e821903f017b19d4273408380fa02ec9818bbd18360e6464d80df1a3233141c080bd2a06020c07a814b01a6547c6748093075a0ab468a877f0e2a107442b89e90385034e9cc94f9088a20049ce832d105a394a049c49d198a547c67483ad055a072caf38c3281070e6464d80bb01be346466284830702056c04180930122341406986e90226547c6748e39075a0ab441e82ef106e107439c835120c102f603e80bb26062ef43248c1b0732326c24e80df1a3233140eb80f5029602f45a78419087a204468a881d05824d7413040bd9936306c17880bd1e150bc69cc94f9088a200425c939c83af4c0c5de86491936127406f8d19198a056c04181d7169e1c2c0c2843d291634540e282c3858233a20ebcc9b0126024406981132a3e33a471c82ad045a45fa089c4ab0f1211140eb9634817b1274662951f19d20eb41568de30396579a03ecd191836331405d8c5d0dfe0e84aaf8d15052e02f406e878b02fa51a4089814f02ae3414afd84ed045e34446b987d1169e071c0468f4300fa3dc2117c4832acd044e6628c5d052e3464aaf836100b60dbc3a5873927824e64910951f0f3a480205ec0bb0742317468c8c1b177a02f4a81822f029e055416193990f1253e4222836b06ca50ec31580271c9a044a161c6ff198a0a5c68c955f1a2a0e04a8f8ce909360eb40e582c313d25872161c85710ba218c41d88e708020bc43bb8715278108be60d8cc5074202f4a81849718ba1bfc01882971a32557c25787ab05860ed41b0836f06c64f049cc847b0f024ee41ab879f045d0ed66628c5d052e50d402d81298b0205c205ecbbd0c92125c62e86ff0062331414b8d192abe34542418129016602f41b08157076a2d3c682870b038e0614046948a876b34641da9399088a0dac38f88c6876b3464aaf8d15198a0e04a8f8ce9075a378c3fb88230eee20ec47393c10e2a0bc21b0c2c302b502f6aaf8d15095e1eac1b7836327824e6423d87772a3e02f4674412982523bfc123435d8906242c4d2433181fe18720f0c71b01fe0d6c13482ab2a15044e3c4844512b6078401381130ab2130426f8020864b1dac758424189da48420cec70d033907e62aa939509ba21f209fc13f1ef2488c16b91e6817702ec68c839d07361c3c75081192c7207e49128ce1052e31da0fcd45b20ae51349768fd505ae492a0f7cfbd1f9e13fc7d841ed88be09020bac011001a07e2099cfa3234e082486d40bb86c204cc0bd946501760e7447a870f1d4215740ba945b09ea2b420bac30b042e3bc433f82a2817704cc05d946503de05d41cc86690962202c77893ab026605ec1b0835328ca12c411b87ab06ae167c0f4cad10e8a20320bac4b1046e1eac19883250d5e)))) (q (q (ReplayFast.packedGroup 6 0xdbc9cc45958ebe0e6c1cb8a9307760a543628aaf052e47fc56e896106de48049e087330f3647f21b7c36b06de56c4729859501491b1624583bb0d891d7e1cd83970ebd0eee1cd8397027a2a4c25a8449155e110c2268ab90712297c23f829714ee1e0442f92ff083207349908adc852b0e6c1cb83810f1a12d409e875f0942112454984870062000414a82a105463b0c55780110d0629dc221844d07762ae452f847b2ade1e023c6c13d072e581482b945b172a0e6c3af830b06d64d4c9cc8adc8ebf1bfc5494729864e01f22d4c7290b5256e403e47298b52112403e46e38c1602d2329c67f1365175e37f86fd187916be06385af0dc63d022d7c20d212e4242198d36f06610d0637f83408a971bf437f8be287a3372c6e68d4503fe379a1c4c3890be6297a1c4cadd15722abc1c48ad70ca61f8c2528961076e152c44c885707122b5c329843509060eb41e883cd0f661ec49a880b30d4e1d7c14b93031525152e00a8a8707122b5c3298435038a120c1d6849b04662074436808305e62a8430e94af26a217441c08a93016605f430f4389886a120c1d6864103161dac1e8885f115a4c8c2a583b6832b10d41d6876b2981005600a8389032a069c03e8876832b175c1c4819515b9152e4b08adc8a37433c8cc82091f29093e021804128bd005600a85f3049e16bc6c2854b09460e2472786690a3516be2d785d7871204f22d7d465002a0e2456e454b90ee00541c4813d2c5e2b7225bc3b323510d167e3820322b504ce09982531ec6082c79c4253841a083c859424f8886374200ac48f002a094c1a282550c4256b40a794d2802b005412785ae802b005406480d5096e54ac1c482db049e56b42ae86210ba205bc47d942f0a96055443b454b82c20e6c08c96391d421c3c2a5424f802a051c43b40158946123c12782550c4256b41388103002a069453f434589460e2424787df04a6093c12a86210e5256b4138810300520d14021807d02c5094e24780d50192175c1294781875a0614b1e477da3120b5c7b2477583e60d7ca8191130596441a3a7c4930fa900f6248847b11e600f406b87748e7b1df439b873d0e9e4bb23bac45f1c7d1dbe06f85550bca07e2395c09127411c9616491891bae1c863a291d28e3f158c8e043f9887210dc68c8ce1127633f2087c65b038e043a14cc00d00320a641fc470da1c243cc27f90e88daf02d413b857d18291b4618096512661190e276858125a106ae32e81aa89731c6c32c864309711b360b585528d5316049d846a58cc648746e983d48d3f1abc07e4675a94638aa15cc2b9062b12bc9d242b985725562142c45d05090c4e1c087c506260c547fd41e18c9e376a069c04f1a32326c68a8c1b01fe034c6748c3310461f6438d82b11a09034e6628c9b0e3611143c480ff093a196c68282b1114e22bc485882710aa07843a3859d2c39013e02788f51a31013e64d867519d22ef403e8d19096251942ae866911a6568c0ea889d01a6017c0798e2b0de20aec02785ab055a45f4803823f218919d67748d188c3b072c40e88630c39191e3058d18881331fc63d8c7d0462191c20444bf8c9a12fa261c2f50985199e2a292288ca34584844825b239d18a66628ce909060eb43c6413f827e1ec418b461f8dfe295a30ecc332c460ff2260c4f30dae130230cce4304e2117473746118dfe1bf462b45f38c1604f4561888715b916a609e8aa08b3f0a5c6294569827a2b0a28dc13d15b9067622e82708227067408944f5831606145ea425782e606ea03fc257123a01fa26fc4a508864e643c4945d298e0dac98444dd80de07c21ffc86907fd130e2d48618898313cca62868b0d3d0ffe21983fe84a350d4a34825089332734a81445b89420e6ca58809f08c2110c495425f8912071c118859b030e41646a78811103a22ac3d6825f1b9d0d4624d835087070e0c14b82f509320eb42198a8d0f62116a0d5c1ab26e2020a25cc59b0a2e08c49278a088957099c2408666892f4de4a24807904d912060c2818b177110be3b788a8848b166c122441d80f20562209c76b23f1102628b87ad113223e2089c9cd08ba1e2c06e81128807147c50b440181fe32720d4c1a90561084e13b821286b348a41ac42b18cb20ac21e7c60b0fd90f1e32e8984864b236419243b58c863a521bdc0010b3d0dc6320893885db035c1764367829a53921b0c47f052e0d821b1c89b116627c21b0c433079d0d7638d8bf886af4b8495c852b20290d461c3829086831bf4637425f84be15a42ec40cd80ea57b2060c7ab095e4754248839901be03049a1876281831244180839901be033417683410f8603040104105890a562491940cd860e041428d80cd0161030608480c0867f3c7404d4331a5ea1c82192c6550e260d9a18ed37528ad0c3e3d083ea85fb409475242f184021fd2177c30906f50bb61cc830109225682174c345049d0b1e341867f0f2503ee07d93e6853f1294091428f870a50aa120c15f29aa058a10bca032ba105b607f816c83f3037c15d41e989864ca20ebc5d5005d06861c3861c8227025438681a104da549c0ad40d3892e024a05dce4d269102ae13b8418812708dc3d584b101e64eac2ae82c728c9020e24e94dc80fb024c670807d073a024c05d8c770106051c0a7829701a61604694408380fa020c251930b0c5618842d783c1073a) (q (ReplayFast.packedGroup 6 0xec8e48359086705440a5843286b30e6408c804f29e6014c135803b236e47247b2850b0c0a06f41ac84b4807710c408c8157029e00ec800851d06b2181425ac5ff216a18e41fb4359870618e421f85f90ef100ee7188e2f243a09cc234803b0f4e1df48e7426b80a60e6408c91b70b520c3488b84b5235209ac1ac814f1c8512d608e82071eca055c0a8814b239210ce7fa90430072149c05180c50fd2220433c91cf1fba1c7a1acc3990232445c02991b70b5253cc027826b02ae3d943d3856f239e143430285ff037210fc33b426b873204648e487a70e96473a029c60500a5032e3f784b5234a4684281867680a7032c0298151008e0c1427140538196014c1cc86050866138c91484ea8197163474081cf02ae0e6430285c109c2138c724826a80a7013c331805302aa053c2c6921d04de09cc0e784690c4612a41ac93350bf229fa029c0cb0cc618144f3805307321b543d387a509c23aec271826b8cfe00349d0813e8197279c029860509c21ae413580cb0206188c90e426b80a60e6433f86b304d61f7c26593a1008e394a135c6b900a6198c027826b01ae188c13885ff14fd09ae30289e709c5068e2e185fa82b73cac10790a480a7198c11b800106560c8419486c100a62f0436a815b0206041c44e88f304d6068ca4845a9809e02d42c6864d01be1b3402785a90c851b560a588ff04dd1b1635e8f7105d6483235ec2e105be3ee234dd433165d190e321804f016a163406f83990c8d1a3e4008e4702b5191e30293d509d65242321c04f016a163432680df0e0e05ac2ab462388ba4fa22fbc03f288d16b688a85ad1ec517766d483d08b5b07fc8594595a22607fc858456fa22e07fc85a4531a2ae453c27e91468a3b1a6c3d386e0898710dc6028bab190e33942ff8277093a043c67344b5a21652fc98b4497927e0714614447d84ee2eda145c71b195905b624e83810e36197428b80ff2a620a2c0b6404f8c16013a22dc58706ad10ce2c680df13ce056c1d78304809f180c02741a982da342a027c07d07320e7468c83cb009e341464d8d1519d2306c38d81a8880b1c6c64e43d9913a390a1e0c11918320d74321416b8c4605aa182c64d127a4e743159512807700ec869430399fe27dc609816d192502c618180cb0162147443842b1830a09dc6a741ef8cc211a418083050dda4e920eac4f3298a1b74346412b825631720cbc14d0ab900b60cb94cd032e00b49d587770cd212c43df8715009e06f40ea8b4f1a2a33a40e484ed0cb2177446187d926aa0ac20eac197064e01f425a4197837a065c03e8d190946169425e847d03aa17dcab883c12c7203d46708c7719fa32e42c083ad070e55b426141d59a32065c03e84a3037a125c2d28d3509da116cb1c8119197231dc1c39270832f1a8c68c412b870e326a027c12b0daa013a095c12b009f013c323412b8c160f6202ac1ef00aa141c28092c480ab4b6428692b2809f182c33484b128ca2024ad181d500aa01f4095840d009d04ae0ed80ed2a350156a32821f0cd212c40cb880911ea3ba446983270c1203cc41a805922e239142ae8103108623d433487ab046e16b41d0805509220a6c0958343080a1af21ecc07d081906f60de860b037a10cc32683d909731634a374433837a024c67f81bd01260f642ae80f504920dbc302802d176a340425c8d0287b306f40498d06870718140dc41bd9a5219a46828015037a169435194cd178e32946328ccf19e208c42428382834b0f64331864f0d1e069444e896a88133f3c10490fc812717fc6c9810709b6528c20493b51342240c71586db28161a0435182a30dd6182c3518093299a29fc04d8433096b246404f4433896a394a204d4a30232364c00a84a30492125c351860513ce1694204870f06821c6c96e8531070e4a1c0a5814f0ade3f5497384330a0a34722b7c4ed179114c62768c6688670e1c05f9287028e4072204cbd91a5a337c698891518e9092630283bb002a182ca5189e70b4a02d42eb8409173232a461f8649091215f428b80bf0a62228c40d8249030a1a8c63f4409877616944f380152946102435184330ade00b45cd8c41122a32022b7cb9f188a24546424433995a00b46554409a946279c1dd85a50bae182c05a8d95002a1a8c5c88c7d0afa10221ddc3bb0b2a528c217c60519650eee30294650382157407a85ff0b2a528c65786590d5632a42be851708660eec9d5856f0eee10ba355c58d122d16a64f380b48b2b528c2ca946519391656a518c9d2946279c64a93ab0afa145c2ae80f5294607042f68c99124e13b46494433a946181465043bb89da32ba1cbd5550cc212c43f695a3064906a607f81a886df279c3f6436d971e0af614a8b6d171a2e0c25882bd086212ec2458b7f12b22e0421a836c857b2e3415e836d8c162b8215ecb8d17060a545b6802d064e18144ac8b8b16fe2e245c084830ed60eb41b8818b2a1d0a5614a8ae10c162e3214acb8f170625845c582bd052a299215ecb8d0cc22e0c49e8605064e2e1c5c4836d16fd0a565c6866129f22e0432d827b277620843eb81cb0d561ddc98f86051711009e09e85a907362b742ca875f07760a54250839b072e2a4c1b78027170a2aba013c297087210cc52f8ab90c124e6456b836b0ed60af401386b1244d0dbe1cd839715265814557829707360e5c2198ab912c2) (ReplayFast.packedGroup 6 0xb9e250839b097a118404f82470f3e18144d08163009a15d4a4842d7808e0cfa0a2c5310a12140c8a1404f8736128425e8461148e091c027864d0b1a24f4441946f0ca60cc473b404f948e12841cd870f016a027c16b84bd08c2048c9ac94a3048e17fc3d3860503e603bc17082e729ca05141b386e9009e14c4175c497127e33d2173c0350e9a1d1c96b92c30a023f32170c1f307ee05c433b909085af12841cd812326b20e0a157c2031e710a6e13b86ca84d713b4936424788864f720f4c313201106a62d083b903e106560ca81a923e60b9c90f41a985c20b6493f4195a4b24a9c16e91fe8317129ca7b418380760e820bfc11d0be505ee2558481174105b692a91950416432a098c73f0e663f52083cac5019709f45df40c58e9a43f2047d28f252e14047cf40698316065202ac02d0ad1013e374845a80770e7401d8d1900d2015401d804f07320e741c0830d023a023c2909303169e282c64d8c1b177a25ec38d80ff217e122432482fb103e208c3fd8851048e0bfc1ad818302fe0abc0f44055807601f4248804f07320e7402a8499011f282c64d81a91835015602a80698aba00ec03e8491020e08dc2589465009e0e6471587cd07624e1a02ac03b073a346201dc399073a53cc2d4803b00d20154029406980d2015401d4069873200ec034839d080901a601d87150b5253cc0278399073a19842b389450c0a1a3403481d5011e19b4261879b0f3e032a047d46f02ae1e6c3cf931680ab1c6c124405380a61c6c5c9405384ee1c6c5f7403b873a53cc2d4808f083e00ec02a83991d96139c3308053009e181449e80c501fa17fc8f786a902a205ec14d83590dd20d5a062d4f307320e742bc815706a60d64062827702da2e4a062c08d182e13543748fac80ab023c01d866100a653cc027839d018a2514079893d0536107c0ea805502ae2322062c26b0075023e01d80c5011e04c48e7826b8f361a32098c57907323b2c273891701fa1d148e6408f8076031404785790a120e641ce8917037a0c0a047c03b018a014c8db87ab00a60e6416b808f02623d6a047c3991d9615e40a8814b02f6023c81c826b20b625c42b191ae85af143c2818f5b0a9e46ba062c03b0f56014c1cc80c5236e46c4765815709ce3d6c8d981319c320b8c17582d722da467c1909180818b014c199832907323b2c06284e723890316062850d09fe3d7c2a791ba818b0e64765830d023a0cb47f7868f0072460c047813111021fa406280a3207a052c16b8f5e811f148407e808e865b05441958f5f05c6016a194c39906660164765803b0f5616a4a79804f073a055c0aa814f0b1a0d4c273834506f633fc199858d00760d4c3d583991d9601640ab84e7009e53cc2d48155029e0d141bd832d073a0b8c17582d707823f946bb8fe71fd60c86190832900c253fa1e0c52318260f1c649432d87323b2c273814f02aa055c7898f1f04d614ac1968f6286f714343728d4523de1b74a3c86f500490d162738f611fe240fc1bd83450dc90dee273826b0a564734196c32d1a8228b21a2d1ef07b640042fc8e6b0b290cce01d8661073247240ab8155029e16341a98f651fea410c199850d239e1e6c3dc433384d614ac8e9832d22ee0b2417191891bae473a135cc9f01fe307a01dc0530b520e6408c803b0c56197c3318345066609ac33591c884d7014c01d862b068a09ac1cc81190b52197c33183331eca0dec8bb832d0e410dee39282e3239d0ccea79804f073a0d6414d833286b311f460a43458b1a12fa199c39d29e60e64199839d18390cce13b8bbb1726071ca4f429b8dae15f45db426b8076055c0a5826b0cbe0e6408c85a90c1a0a6c8e4871f20850a6e32f860d0296055c331839902320e7420f829b210610041e0429b8a1213f414d837b253909ae01d865f0732046402985a9236e09ac7d8815702964af483c860d0ac64aca135c08d083d00ee1cc811900a616a401d826b068a4a5419992bd02ae0d621a2c20b040a083c873914b28123ec2199c26b00760e6408c80530b520ccc7d882032296107c282900125650cce135803b07320464029841f06664acc28187a725890cce2ff860c84d700ec1cc81190b5209ac0ab8333068a107c28484fd06f64aa47ee929c86f7082c102837b281243f47ee90ee86f745847ee9152868b4a8c105820521ee50248ad433384d6055c01d83990232014c19985ff083e18343d388c8866709ac01d8399023216a420f850909fa0a6c7ee860d00e623dc2f590fd03fa458214dc7a725b109ae01d8399023209ac14d841f0a12142c3d38fce853716a41d9841f0a1613f48008fbc84d700ec1cc811900a616a4a79804f04d60d1420f83b306f61e6c7ff841b1f4a082c79d87a10c0a17fc0b781b7037239ac0fa829b0665106e107850125390d161cc85a9023200ec20d8fc7068a107c280900125a1106e01d83990232014c2d48359829e0d6420d841f837a05c220dc7a706f7400402a435984de05c404687a7146109ae728826b00aa4e5c03d87a7076509ae1359593068a053ca41426b8766434c20f826b1f8e083c951426b829e34f201dc3990232014c8db8e2f04d600ec8d483592392055c1bd4359a35238bc1cc830d06b20dee7b282d32312434c03d841b083e4e5c1bd943886b30474219403b84d6014c1cc8119236e53cc027830d023a))) (q (ReplayFast.packedGroup 6 0x43e694813d159206f461281b3020a126c0738b57038a001c13a8649094a0df4692843d0312196c0878ccf1042353c690848b02461124433817d0ee6009c1f483ab0cf506ce0038275027a2b2432481bd184a039c5ab8247194a127469482c11a4a10f449d8cce81cf182c186840d00fa0c9c69440078366039c003952b061906ce073852f0709039e682800701ce163432a946f2a420992073c0e71a0d064e2ff8d0481cf34143308cd30f7e341466986610be62d1c00393a501ce05c4a079303072e17b462a8cbf076e1bfc6ca950681cf334c68293a50cc21eac55d85f3168e001c11a80e718264c0c3de83970aba519462a8cbf2c3e17b41c986ff23320edc2a485371b2a482c2df8d0081cf334c68293a50eee039c0d9819318a906ce6828abb0cba17cc5a383932abe25641db81050936111c4098335197e02cc0d98d0083274c0c00340e7957603e432e8cd31a0a4e9436d87150cc21eac2f98b47000e195411a8c93093a098441188510fb20a3c62a849501ce064c11585790ae651ec0f785150ab20d0c2e385e4845719843d596550d41001e0038d1b061a341400a8c2502e208ac2208ca4845718dc682400785c20e24683864f0456117497b944b08d20b841c48015094205c41ce809f000e0e641c1833d1b420ec63a3873f232d001e00387a709d10e668cc874d0f4e4732115c2e10712193c11a8399091e0054a5694551fb212f40b8822b073a52bc73988170e1e0e0c716948d0c0a59621cec381016605c46538d1d1596164c613439985c2341c1c4c64f0cc25362170c2e1070b17fc13243838dfa1bfc63042e1837a05c4a79864f0f5614bc3308c1319fe315438089e30e1e324caac83150e3a1e1c3c4860b1a060b8405a812122290dee6f1810486eb13242278f5886cf0e9c2b883a8861b04f4564426181ee12746f78261076e0714160810485e305f4a5683f684cb341c69382f116b20be418682751a52193c00a85d11bda309c0be81050cee196c24d843704c90c3617c82f116b2349c683830d19a211243518c27038e0c921b0c1872b4a4162192c93b020a07ccb00430d9a52106440a88b506e2181469142f99a5205c433182f116b2349c68380150c0a1a8c13a8d2319a209f41b88acb117624f42d2881b1a3a52ac63342f18c1634a200bc4f30d161a249bc80170032252a170c1f31b0a12b420140c7818e16bc10282f0828b06e40f9842d028a0b82176c437197505160a282ed040207f434c42ed85da1c32177c43915490bb617690eb09fa438a176c50305d905160a282ee85ef306413b8bba85df455c8a284ff22990bb628490de80cf1bdc03342e98bfe0eda13acbc9178e09d457582ed1746120c1748bc512b218140828bc307ee0eb421a83710ed6543a176cbc9064e2ed2174cbc912c22ed213ac60b178d08f6a7985f2820b338c11e8ced020a33c41818c89037a05c4174423d99e20414326858d047a05c43058b3d28de013c2ff893d03e619dc4c08275222d08f6082809319e104166788ab319c604140b88015175a09f43058b3c820b338c6788105175a14bc6794105956619241768c89047a313c05c838505ea1bfc082423d99c6123411e8ab319e233cc4b08cd329ce027459e808705de136c35186050b120fdc79442ef967a33c44d0896107de19dc7a042ed99c60bb4a578c4e85db19246718ab319e21e0c05c86ff07262044082881d08ae161471988d512ba301a174c441180d0ace28f86f505dd0aae11e83f705fd09a60de8ac8839b1cdc39e874b0e8a49fa0c5c01f09260c9482282e8831305c46f18c24830301ec78384d72782434a085d4a3005903061c4803c8163163c2c088c4807b00f405880c10c2615a2060c5690162123401e84a301822b74334896126422502060c0c1007902c601e80b10183533456e40b194ee2a4c242803d04622ae40588aaf075a2b0c56e896128ca157407980f50e2a4ea4550802711a2297c53f8589030a131a058c569064e2b7201ec56915ba00f45438a7704621134252840d097655341c08027091a2abc24e80ff15261924085403d94ee2b74324803d14be2a1c2b48961064e007421e8aae807b2a1c24e849b15422ae456184df15b9004e17687ab095e4754486830100760dd406084910162004c03d853b031603ac36880b30e3a24841558715082e306caf98bcf1a16197437e857d0a2e00c435391650ec62264aaf8ce9075622944318d15093615b40e585cf080d004e009803c803710e40fd8297061a0ef400d9503089e0f8a00dcb7b05ea07ec14b83bd004e006c1868a77039a0e3c8cc8b9522d1006e17a8b9d0942009c5d881c508b2115c17984390302215c00d4181903a218c0c0961a80370bd45ce84a1004e2ec40e282f705f2116422b82f30872262c14b847f061a0ef41b083cd003621ac412818107a6577ca72910504123d0a0c0c0f50cba09a200dc18103120eb421c81c512ea0ff436782b300350d5e5d882ad17390d4e2438c5c868b519403a855c867f167c65e4333815e11ea198c1fb047a061430b432d8a524d6218cc90b1082121c3da946106310ca605685be8643145c38843139266147a181c39b081a013a17dd37526ed0b9e173820303fe42b2173d10f0412426216bc73b22c1013e250839b097a118404f8247009e0b5c173858d0f3e18144d0857509c1) (q (ReplayFast.packedGroup 6 0x4a640ab86bc80cf006c0138c5d0dfe04f401e802d183634643bf93991a2a33a40e5806707422714046960903e6450489f8733048644f2046c13d007a006c68c802700ce0e849e089c5005a306c3bf8d15273233a40e58c5d0dfe02343cd88cf000e1ba427692d6811b182404680ab000e53142c0887e815705d426b953d000e090c2c087f8811b055c2e08007298a1e6c39186e909da1b148a781750b89019e00d813d007a00b460d8d190efe34549cc8ce90396126c0138c5d07221bfc1a9823300ce02341488c9a811b4e646748c5d095e271473b845327820bcc237846106120a340468cc514de0642046d4a50ee2066cae280cd2261019e00d813d007a00b460d8d190efe34549cc8ce9039658240334027815604f401e802d003600ec0138c9b1a32557c0098b4f0e16306c68a8b4f038e001c077808d09da44e42fb8f9c8157006c09e803d1a32009c64d955f1a2a004c662803b03be2ef400380ef0dd213b4b0e876b031a08bc3a3926d0f4249ca033c77f03e644a439d9140804f006c09e803d005a009c60d83470156125409e803d01b600ec68c81bd27321e24a1d80590eda3b2c369806713fe1ea20dec3470b56547c3ad80ff1e1902ae09e803d007634641e58d7919d22d3c0e296090b5644a43ad81812455009e00d813d007a00b460d849d068e00ec68c8bbd0c92009c5a795030156463c0de8cc5079658220dec43d086a0b0c68a40ab80360d1c2d54027868e006c05585ab004d02ae09e803d0c06034a013c01b027a00f438d802d183603fc1a38d1907961d6c674835b10a620946198f0a8037009c0f784a5027a00f4016829f12c2103400d8b37015606f41af81f32a2a52bc58c9353072237aa0dec247045502ae09e803d081a00b400d8b3712c225b41af81f311c22c641c886ff052e20fa00dc13d007a10344b084a526b200b400d831b18061974055896d03e632f49dd8823112e23840168c0319ba071c62683910dfe44948988b952236001c16482cb0b02144a055c13d007a00b400d8c0312c233740e384a526b20c6c2069427015631341c889e31906091c0f9912b030b13b400340ab894a04f401e88cd295e545200dc13d007a10344b084a526b200b40de8247138a0d7c0f9801b28d6006400681b511c200b49a980ab0cba061419f829703660a520c2d093223606141c882bc81571d5c5f483912235006e09e803d081a258401681bd048e07cc1af84a526b2238400d875717d22dec1c88185223651a484a401b8872120caf9865d01562ec424d83ad057a0e4437f801b11d902ae3248277015606cc158881108aa2074aea826306fe0cfa0dec13d007a10344b084a526b200b4115835f03e654541228bf7191e06f45ce4245871644941ab82ad181e197424e82b084574e644b68833069506ce24d81b283df009c09e8729007906ce0e282b0804f009ca2e8027027a00f40d9844903de54ac31b832d0e1e3a8408c963906d231da0f7c1b3089204f401e8027081a2dac0168bdb19fa30dc67081bd84ee061424d81c50cba353a0d9c09f004f04f401e8381007601f4013839b18ee122c22482f503662daca21954d08ce165cb1c8cfd17b61bfc32b8649063221320d9c13d007a01f4224839b004e00ec0d981bd2a561c3c08c963907f24aaa0dec13d007a31dc0168c3717b609dc4f141b3827a00f401d86ff18ed064eaa391cc82f707ec0bd4189830a061c6254171a1ba46ac1048fa682474c2c1388a1701d20fcc4ef40e99b0a29fc074408f811e11447cd85052519043e0468006820b1aa400340e7827a00f2060c4d5000d00f656e803d064e15a201ec569007a37b4060400781ce001c0c98d02800f043c0738123000e09d42448d05168e041440f87fb20b2541a082c0e7168e039c32c85cd0246001c13a84891a0a341c4ac81b3020a304c0e493ab0eee541c45f90588247039c6838d050cc2001c0918cff127a182c292412381ce341c0b893ab28ca17b4681877703823414330800704ea08c4091866f0c9634042cd85170cb2176a091c0e71a0a341c3308d5b02e203cc2908719275651942f68d030eee070411b800704ea19243d582310cda18ec2cc88c0821f5424073c00704ea039c08781710246043c0b881bd0312043c0b883b70946198cad184db01ce001c13a82310d46181417881ef016a2d4c598864d0c92166c32c84130a2a0be44a187cc83df043c0b886050d4606241db800704ea09f45638aa70ed60dc445d87dd0d0e04144ac82f8831317fc087817101ce001c13a812396ae09f4134410f8312048c08780e7000e09d430282aa83130c9c0c48264824707bc408881d021e039c1158b310d462bfc091824512c225641bd83b6848b039c5ac422b821e07bc40a88b510222074073800704ea08ac2e681b3048a2ffc24484a309b618140e082f10372332c1b09419076a10c43d884bb04a612345ca82df2149091611584490d461734073893b0ba60c92115c1ef0312333435180e7199a122c22494c70cee0c920f7c811103a043c0c481ef03660edc18190bf194506ce6f181b283df043c0c480e7000e09d40f78b550c0a09145a941ef821e06241de80e7000e09d40f784db04ca53340828a7f123210d419841ef821e205445a818918460dc43028c20836704144ac8264831317fc0874123821e039c18190bf1645) (ReplayFast.packedGroup 6 0x162a186c013073610ba109c39b0076004c1098d951caa175c3558c448427024c5f5865b190a25642978c7904262e42184c39b0076122c49d8449064e0c2425d8467061a1d943b98cb3064e0e6c01d8c450026043c03e830900761bfc18c81570b1a1c3c7e6430d861a1ea218cc01302d61bfc243859b0c82122c22484bb08ce0e6c01d87b5121e22d41da93230b6605f406081e107da07445cb430d858e3a92184c48b0076112425d846705fb1e8417e4301830a40a217cc6052a2102de01f90a7016d07460e8816909e22182154c08b031a0aa2179c0c102850bc60448f408287305c05cc0b9091a050c58194eb1861050e1718a83010e07ec6178c311342256411083ef181630b40e4807d013a1e6c7a640b997ca0bc45818c3105c62a0c1ca8c2f0a5e25641108b77181630b40c6827d0172050a178c60b185d0b8e6188c17185e256460582f117ca0b8c60093b513420c0c38a877707fe2fca178cc311206305a172c93d0e1d0b8e60b832718610b86338949728710b5e01e866115890b260c2903a858749b492082c524190b0691e9263058a481a02fc03b00bd001e2888006857b1434003408b8116001a042c085000d0ac62c080068557142c003429f8a12001a14cc507000d0a5628280068523140c003428f8a02001a146c4ff000d09d627e800684d713bc00342698a1e001a0c5c0190315099e01d876e836306c43524265892a0a62131c301102d09860bd826684a71eac562421f82aa0b920eac22103a90696305836e833306640d241139ae6044a0c0c1fb0301068e10f81a284930eec01642458be2186a119c6b327a9024e049802c845f092401641dd82160772115c64f2416010c46b42278176581a110c5ff002502361d7808d036d08561d0803b074d0846302801283f31814336866b25e507be05a86071c91077e180848d094211ea0dec6f90c7506d600a85ff1bda07ca0cdc03f02de07cc6f68533036902260448006832318fc1b1418d8b06001a0c1c0b5260614bc58d945501ba29840c180b3295a05f41c7818d0c3e2ce20c6d455016a0374981848f089210920c1c52f1bda2d120c0c235046e05d6a008a7d04ee29b209bc71b154504ae08c8405072a3e5a08dc38b192903be037952725fa07c2056c9250a3e02b40ac40d3a3921cec8ca40bb8022006404d405f80be1e8a047c08f000d02c61ae81c7057d023600f8019023501fe2c38006806f00dc3a6874b24a900de94f875124ad009e8cd8f970412434200dc4f51751004e00d8d19004e004c046803707421e7c9e040378036023462e86ff06a634640099399017600dc24d8233004e02c403f84af138a112c73b8cc514de0bcc1c8819080ff009c09e803d0036004c68c80b127821e749cc877f005a07cc1af807e816304f401e801b1a32004c9cc877f004e00b405881f306be03363d3807e8163023400d812b027a00f468c80130efe009c22580d30162117476189cd1d421c3c53791f2816304f401e844b0efe034c9cc87bf0f765454310879d04a23aa4113878b0162001a046c08d027a00f401d801b1a32004c9cc84af138a0c0473b408d827a00f401d801b1a32004c3bf8027011a2d3c22580d31b3228e431084690f7d023609e803d0076006c68c801327321dfc01681fb03e60d7c066807f80fe1d3416b407fa2661ccc8974037803604f401e802d1835004e01387a70036009c09e803d005a004c03f8037089603bc09b873f0dfe023401d8c5c826f009c01b813d007a00b4009807f089603bc09b807d011904de00d8031027a00f40168027006e112c5a78c1b002601fc0778d150cb618e405d81c5093608cc68c87ab00760d4c62e83a1095e0dac1b2948d131a04dc24988d90e9e11ec6888d0b0e1e0eac320859b0a2e15f450d877b224504dea818775220903be00d813d007a3464aaf86650eb6060c917807d8dd2001a01bc07f0036009c2278f0b00fe004c07785cd003602ec09e803d005a306c6628d110466196c0e584830c821dac2cd80371a16244cae34037827a00f400d8641198a1dac09b80bb075a01f4013802d03021bec39f86ff225e31740ba803703f10606662876b0c8210c42ce8629121e29bc42d930313d22ef209bc13d007a006c013844f00fa10c468c8211250644d431482cb044206041718f7a81df01fc013801b026d01fe009801b004e04f401e8d19058210fc03e8d15000e47bc374826a8027006c0138431027a00f468c802d07021d1c2d583911836557c62e8d1500260c0466280ef1a2206343c4943b088a01fc5a78bbd2a06071c10a418d827a00f400d8d190b560e043a3839118ba0c040098cc501de344401381378c12113a077c01b027a00f468c955f1a2a12bc0168c1b004e10c46ca859d169e242422280bb09360eb430e40cd8f4e009a05dc01b19d102360f9835f225d00d601a800680cf1ae49ea40278036009c62e86ff027a00f40168c1b046634641c88067019a1e2405d808d19360e841e5849d078a496466283bf10990336033801b004e31741c886ff011a0e843ad94ff246256c4add8136811b019c00d802718ba0e4437f813d007a34644e2955f1a2a0234055c00723de160437484ed259e49bc96b815706d64e8c568408d803604f401e8d192abe3454033802718ba0e4405d95b12b76001ca6285810dd213b4966920d24da))))) (q (q (q (ReplayFast.packedGroup 6 0x27c1b58d87262d03ee5a68b3b15fa222c5a540f78cc202d449e81d501f6045c07b8221076e070c17682c8838708841db81d501f6045c4d0879b030a01f483d40f784420edc12c93b501ee045c07d81d503861bfc0c2907c81ef08841db8959161e2bdc0e58a4d161603dc0f9811703aa0c0212ccb11164208841db895916760d4457e40df81be017a0d0c18505a5057e48b80b481ff49cc3d8926e81bf037c073c02d01cd037e25886692b4609c42ae8221016a19344ac946f01e629fc6c289e7123220d42ad83731c82391202fcb5101be2c2402f81a11635017e5b5818315ea52bc59580df1612197402f83810106298413c82a881bf0c14183405f816a52bc08c848d16d6096407f858d01be058c120815f00da007c140800f00bd0a0605a94af023203fc5b5858d01be057c0b1806d290d03fe59580ff04b21f2c5308117071a41ba0d0cb6b03062bd411880b50c9a0a04530858d127a020c181809f2a42260459587cb08622da41a8849d01fe068417a8387168a213493d893b0e8a0f0c59c428196d6060c57a827905010c1e5b48b6b03062bd426d81c10c0a1a8c5b28b390cb2166c0c2876b0bb21da42db43058bfe2daa176c0b5260626d2169c891237901860438d471eae3514195832f0646018451642bf94aa0e4c58842ad977203045db42a3820a1814a48422d8f4e3d12112c69b28660bb2109cfb504ea3f020a2d2c125aa0a3c7e540a9815205120e8d1c5057a46c20a3c14703a107be7df82751f9107467ad8f61051a3d720cdcf41029f17547ae4147828e46cc14791bc828f0a6415e91ae828b14e428f40a58bf2004a04dc16f1d5201ec20a959318763c1c01083070d21016e04d91f1014a051c8f5814500b60a4413491ed0d263db20a2c0a50c16051c8f581450a8647cc2a282bb014a026c8f8814f23da0a647b6822d0452513c0f7414f9c76051c8f581450a6a150450c85df284e026c754814723d605142a280a50452066a0a3c0a50c06026c8f882bd1eda0a3430691ec828b026c8f881451eda051c8f5828d23da0294301860c828f02940a28f6d0c1213420a2c0a5013647c414c82bd23da47ac0a286030fd5051630480a5814a026c754809b23e202947b682990289029611080a5013647c430691ed051a47ac019873f23e5029604d91f1014a016a0a2d45323d9029614f829123d647b40239048813705148f681471eda004c0a7805b04ea47ac11980470c0e17e4052806d0135053e009814523da0c240a780b50b1a0614174414f828e3db43d391e90612004c8b482050416446c85d806f02de010c0ec8225029a03bc2fc822b277d051e0a291ed051e47aca3f90bb028e08248b4414783a2053c0a3805b028a47b414791eb259602d42a182bb16321bfc8f941efa3d242ec8fa83eb07921bfc62641d1829e051c02d814523da0a3c8f592cb1ff251fc85d9169047e066c72485fd23f606145eb419b9ff242ec8b4823f0a86063c8f982bb0dfe0db20a7c14700b605148f6828f23d64b2c7fc947f217645a49058209047e04bc0f7858d0c1629220a3c145052a47b20a2cfdd1eda004c2ff87a7284e47a416991da827f18344aa816082533f0c3a28fcc817b0ecc25b8f65040e445a041c13f0106024c1098013073600ec09481570b1a1c3c2a581451302046405e8ecb094a256419395ef05460c5a0a2c093276a1c6c7ea91d31822110c955820f0dc504a609f80930026084c1cd803b02d6051c0a883050e1e152c0a280bd0e364b9c09491d2828b004c0a386050736024c0b58151060a134430580b5027e00ec2a5870f28aa17fc109819b023226844ac83270289051e009860502d617fc049839b0076051c38782bf01b20c120a3c01302d6182c2ff813f0126084c1cd803b028e05a42a580b5029e04148f7819b8e360c64973414f817a1e9c3cd81330e36066c1d991d2828f024c0a3804d09d5051e30285ff09c65244355867f283a1acc38d84f306323f1c971829925a104fe0498013073600ec09f858d0d5624f42ff860b02d6046430281d1028e0c140a880d9057e220ca4886b306320ab40a743198e721d2c3a292ec857f194c5ee9511057d0c16326858d10c2155c35c8646829f472402d908304b6456c0f985f708863f1c16f92a2828f004c2c6860507360ebc0a38304827f053c00993b50736256433084a52bde0c9c302852f04422684049803b017a3b2c2af82a309c204fc0ab860b016a05163cf8144827f1c3c09f414f80761c3c109839b06820ab408c82b125ce053c4dd42ad8e36084a041c0130bfe084c1f8809300260e6c01d838101060c6438d82b10cb20614156858d0d56182c08c81f322b6072458442ad8a960ac438d807d055a1d4c5f188e30a2e20aa18cc0830126084c01d838117ce1bfc156c07d0e360ac432b930f0ea5020e10983810e360ac407f807d055a0d6c429884b104a238c0418c330ea6071437f803b0026182c58b430d8cba166c0e58185105e30ca15fc4f30209084e11080130736084c15f86ab196d0afe1cd821300260c24593810f0076310437f809317ea1c3c655807f061a2e6c247944b0a5e05440aa8119057e3f1a186c0bf04ee3fcc0a88f628613182c00942138026182c009839b042602d43558b2a8427024c009839b0612084c18686ab12b214bc3028ca919162e6463f8bf30c8a) (q (ReplayFast.packedGroup 6 0x5348438153203200ec93f811d14d6004c90f82f52b4e081487d8057254d01961468064820301c40a681d302a600ec93290772026452412d810114d6482415d95a70622439457b8057040a4a4a080c11d0009019601d811d20fa4544032800583f61caca6d834707e20012032d26f14d60b749074063a36a473414691be8073054c0a683530076018c01c8357045200ec93f9247059a0b149539493243e0f741e98265044d018e031828d00ca421a031d07d00c6490a01cc03b023a0d4c1ab927f2032421c923915f21f600e405183490512059c26687f1239a551c0804357851a49bc168924286a700ec932923f05a24b0a1a8c03b02c50d2e79790d7051e43521a1c7310585037e06f8fc685870b0c930433fa5360a3c949430f9e424194147906685ff4fec9bd855885eb02d42c68a4a85830b0495d40df81be4af207fc28f01fd0b0e7c8828f24d50b06967828f1f890ace34683151d950a5e7ad8295235d03e605587490e5e499c1558f96815702ac13a82951f5d02ae95882ab1f75022e16082750585020e3278d9900d231d4041809301f201a46968c3511e20c0c65b40839a2e01a632784b90a5e342432281a50106193c6cc857f0a5e182c04584830c0a2564687806919cd020e2978cc30a5e193c6cc8c5b0a5e3424327946f2432032405988d90bea193c6ed81af1b3215fc29786610f5608d401d8579125e30644788a1b1932166425782b30c7500ee1088013015608840418d0f0c8200ec62d82f501f2342406087030a2e01fc296889f1222167466182971a2d0bd617a83310156088404182f7177602ac11080831a2e004c055803b0442020c62d8d0f0662133c408881d05ea30644ac8ed919cd0a6e60e8c5f177e0a6c68642e39eb60a7c7b042d39e6e0a44799425f85a6097c155829f1f410b4e9478f9f057a4a7a12fcf9b04d24a420abc2ab236505568ab82ab228d05468af82032399037e14782ab25a102fe32787f2815702fc16981510026181401d80ab017e1c3c19882e3038e173417a80df02aa07ec88a803f0c724efc0994155866207ec17a801303c2264c0cf91150c2a0c6206fc151002600ec05580bf0e1e0cc417181c70b9a07ec17a80df03c248644c9819f02aa0ac495d8fc522b20a3c30a92ce82a3004c302803b015602fc387833105c6071c2e681fb05ea020c0a8815709a2486412f82ff04ee0d64156807f25750bfe2fb911484bf0b4c05fc211017d0976279867f1536524205fc2ff0156097405f833105c6020c5df8d130cb6097a17fc0ab04ba037e05f833105c6020c13b8bbe804b155443086530c1e146427980df00490b963d3830e817f004c330893d01560a5c2e682f5066207ec009895903e6084417181c7010600ec38782d3222a09dc05f82ad20a6452214bc0130c9e48640aa946e8157020c10a80130c0a004c17283810076020c19885cd03f60a5c62386ff01f2331c38789592ab2271422780aa852f004c172864f00760944041833105c6071c2e682ff18b20a5c041803b18b21bfc19881fb05ea004c07c8d130e1e25640f9912285ff0cc40098d9501f20b4a172c03b01060cc4171821105ca0db45d08e5517710b96041833102f6071c32d801304ee353c17f849b102a0b9445a83711a26256467242e58662020c01d80131742311c6638277090a25641088cbb19824eeca3b905885c70b94171433381f2004a171c2f506660b8a172c2e505ea020c0098b710c9e48640aa946f18390b8e10882e285cb0bd40418c1d01060bd42e6833103f6004c4ac821103e60484171818705ca0bd417180130cc2020c01d8bdf0dfe24f43878c1520a603048a44335851e4532172c0130cc2020c17a803b17be1bfc172909e86670cc417a808300762f7c72a8bfc8663004c305805e865f061496840f98b1a1e2c06e80f885070cbc83a400584b600144148282865f3c8c147907a865b451c8a7828f1e9907be0f792d31f920a3c95f432b853e0af47e44325a5c20aac7e64323853e0af47e2431b9f820af495b43199ec646d414791be861b0ccc31d41ef83de4ad414a8fb283df0aac0f74007830a001a183c2991ebd0a8e43a80f30442256441a82a2860b3d948e08299051e473c8db86051fd10c060c28d1685eb020c085821485473b2c53f82a285db1ef4009414b82de03ba05fc0830076004c38782d3055e052c0a881571c86482c1ac82ed04ee2f7c05f8fe103fa3f8a176c0131c86020c5b8807f0af64202169c08300761842157c5ad055e08240fe8f4e855f0abc84f41d183a23d7a0c4c18906d90b26171827717710aa691484d102c50a0636384fb0875057e0af8281236609d48de4281853e0a448d74267a342467c14691a484bf192412f4259a53e4a3c146929683974f0c3d441c3851a3e720d0c28d24dd057e8dd91b1051a471208bc02d007903ee0f98d850946024c3318e4e81f31934ab440df8d5e041202fc05f01be03de009808b844202d404580f705721c1c07c83b7062a1e6c0ea94af05da068207cc58d0c0a099a045c08b0a5e02d433089590442181449e83b714aa2cec57e8b4b01f20c32045c0f7062a1e6caac80b50cc2193407d946f127a1e7c3cb89b5013e0c9c1b58d8700fa394c5ca830b0dfe1ec4526808b1fa103ee07b83150eee256411081170c0a03ea08bc15f01ee0c543cd95590f3e) (ReplayFast.packedGroup 6 0x2b4c04d8613151d026e01e84b10be629c4118848929962ad490e80f5157a4ed4a9d871515520eb446893a9153902560268162810f05d405a4077830a3ef2036d10f22260a3488640658076027a02bd4270501015618681bc800f01540099555016a2af416b88d9157e015c2bc8493289602cc0f0817d021e03040c885ff112a001c1db40578f2a004a02ac0132aaa02d4016827b182a23640a18493289602cc0f0817d05d2030431f859b0b6a22dc44f8320805b015401680950be61ef40169303012a021c46c80150caa015c97b88b9289603441eb8a99073e0f54233812300da198c11a93390c76019472181e311ba45c4341868b1d4a0d34375809a80cb00b432a9303012a01b402b88b92896034497b83d5010e0a4c00a83d715320e7c23384c900ee0192043c02d0caa015c04a92f71172512c06883d7026a390c08a86050c79015e01680952606198c22e95a304e2015c07187bc80af198c22e8271005a02540c7816f010e015c007819480af00b404a8493031e1174331827102de04acad18273022a1184036801500ae029c227895903a60e5456240a7846a00b432a866326060254232845d04e2124c05395a30fa2036c00a8251019e035206dc5370c1e026206ac02d012a01b422e846104e6124c0c7866304e205bc09595a3022a015c3e681d2819f0afc1ca82ef03d22a2a02bc6632b460bec0a3805706ee1b6412186eb0d620c643a38f5701fe4642053c493005a063c22e866304e205bc095827308c2025403693030caa00542ff80e0812b00ec2c680dd139a044c0ed878b02c61174389804307a900b601680950cc6193c2f9819924164bdc06a80c905b6067204ac02d02fe045a016c02d01cd0186ac98551271500b60168493016a198c0f0819f035e018405f81a729e622741ec95a301de01ec2338095021e029c1f083dd0e1e1e9c2a393cb062d029e17e834e812b00b403081e1035e067c44e803b034e0f640778663017e568c233807b092653cc2bb806582020bf472240618b221ef2016c065016a0254016808900c1021e00a836680c304740368015072a3d5c03080e50751018622782251eb100b600a8095072a04740168065016a1c2c030844f231e021c7ac81f7092a077410a4061816a00543858095023a00b40328061014e021c7ac40a787ea559481340618952025408e802d00ca02d406780a7002a0e5408e83a90f4e0182067c3f50082200c13640a7816a02541ca811d005a01940538495019e4cea053c0b5012a0e5408e802d00ca07dc99d4095816a043c0168065012a015406d943501aa042c00a864f014e069422782e0812b019400a803d00da025424a80e5044a0dd204ac03d00da01943878a031ec500b6032802d00262214327806d04a2025408181e7021a3c4c7a983111529079e1e78012821b043c05a4103812a004c442802d00ca00541d48216812b004c442802d00da019405a8015072a0ea499d402d805a00ec03280b50cc6193ca25920b12d6117408183d5008602540878f56812b00540f34065802a0194086809503cf0e2c12441a587ea09cc721821b25ed04d630294148247193c236846507aa4bda086c065034a039a032c0e7079e0192055c0ab05810196073801500ca048c54c89910702193c13184ad00da04d44ea82fb1cde11940868395046a079c00e95710bce448418941e78c9e094405a839505de043c0f3844f082a1e9c3e341e7830a3e72091c12300ca039c09a864f0cc609cc4b584c925ee39cc6fa904503ea17e4b2c412380ca039c09a8075024504d632786630c31048e0e980e7012a01943de822701c7193c33180e3043a14e4053816f03ce04d40914227812a16420e9c09500ca00541d481d283b30a347b882cb1efd074e073920b02de193c331819528961174095845f12d60254036806504a2016c0e988bd0bfe1e9c3cd87a114fe109c36c824303b20b7c7cc41d99f1603fc92841d381ce193c032825100b6482c0b7819528961174095809500da40042ff8a7f03620b7c0d084151d5106c67c68f8f051a3e4a0d0d2531f160a6492b4195a896119422e86630c9e25ac905823707aa0ca446b412ba72216f40d840e18aaa154c28c8bcb1d9e04141d4831c80db01b403781d9204e482a036c6631c8609c4036845d2b350256073803b012a0054264810b0232113c112840524b50256085803b01ce193c0328251002a1174139891b012a113caa580e1044a0534207409584e6040c22e891b021600ec04a84cb03ca0354115920b02c64e442c680b50e1e04640878f151f1a3e547cb852b0515038607080b5007604ac0b1824b032a083c1058f2c832b3e2c10490c882570fd410d920a81c300ec2c680dd0f16086c0b140cfab360fd4ab2406580ca004a02ac01500a9019603294f3002a125444280cf01c2193c97b83d509622b12032c885019e038424a864f25ee0f5425894f3002a08f43318065260602d42b88087042a04aa080c015089e0f743d38ea880cb0fd40ec826e80af1b4c02b4005800a018e369801300af1baca50879b056500e64ac8012800b001401c80570076153c0328063044601bca4382d1058a487a032c1a124fd018e923828d2485015e01d92650e9a4b0a01cc005044600ec53586df11fa0652002c54f029a047401c80710dbe074c031810100ca421caa3915f000a))) (q (ReplayFast.packedGroup 6 0xbdc28b86450cb2286c8b2823116e1031609587db09e651b419b83390df616642d3817302f203141f68838818b054c049814701661e3c184819d025615e402f82c906b20bdc3208d9514362ff2034c12b0e1d014e02f812b059205841ac805300d1028606180310df600ec061803108c611ac09584bd0142035c30840a18422028401d80c308c611d411d8235025603c419e823900420c240db80c5054e1e9c23184712b31028601d80c308c611d411d8235025603c419e8239004211e404986b5053a1afc050824d06120316061803b02a6017c06293c6814305f42e54093825600ec0509229039e013426c8681029602a40bf85b90126030e31d800188ca0002049c23508c611d404980c2818b1d3439f851a81270cf48fb404f825600ec11e80930366060ca2e835d04ee013a013c03b013e07ec01381ab038a02ecac680cd03fa1e9c06241c58e9a1e9c20441ab825600ec3a384e91e06474a066c03b0199009e0fd80272336434405d81fd2b1a44ca027cb7d17662f440e281fb03562e7c0278bbe82db0b241ac816101821bf49584161830a0bda01bc1fb00760ac4a248161006e07cc01c8301008749ac3a3873b0e9a4b3c968921b259900de0fd944902c20ac4085822f0e3600dc08c832f1a2d00de01d944903f608440e982a9021604d41588253123208740798835008600dc0b686f102be082c3a390f482c3024c01d823d0e6a17dc0b042b5a39a471c14891be81f3177405a40df81f2037c05580f9068509fe1058f348087369447d804303cb12a40f2827e8193007c064822a85674984931829124bd09e613c90f285473d2c7a3829f1e990a6e7e8832b1f650a4e935828d24c10a2e96a92e5051a4b02142c237033209c403c8955095a201c2ef4281833a1c3a13cd0e9051a4382139c03b0aca1a540b0417582ea26d2136cac5183a09e45df4265a48e421c1aa92ec837f06fc41882b48237045411d932e82273c0c01d81130182046c1c8837918ae222415d406981824aca009c0690025098e182801284af0bd400942558566004a129c2a30025020e0418012817f02fc0094251a432004a012c0250025092617c801281f703ec00941b5836a004a115c22b002503be077801283f307e4009416982d2004a027c04f002508f6181801283ab0754009422d87b2004a0b5c16b0025089e1cb801283c30784009421f8572004a10ec6750025086e18a8012842f14bc00941f7a8de004a0f4c68d0025079e9d2801283c7556400941dd9342004a0edc3d50025074e4f38012837b275400941b3a95a004a0d7c4db0025069e6c98012834b512c009419fa43a004a0ced4f3002506667218012832b482c009419184e6004a0c1d3b5002505fe335801282fb181c009417b8c02004a0a5c64b002504f63308012826b198c009412b8b1a004a091c66f002504763368012822f193c00941158c9a004a089c03b07220e2c62c8c97050a03aa080c6e703620a6415e925e815b1bcc0564029802610c401d820f040a05b47c8912d008600a40a540e7802605ac0b440cb85220a647e5409b813604da000c013000211dc316846d01ce182c065809d0076054c0a684bd0676487449e87ab053602d2065c01301ce182c2368101019612ec02f87a7011201f46b240cb8f56032a080c0130202039c30586050372044c09d805f021e34fa089c013037218b4236803b127a12f405a810f02f634fa080c01301ce0004316846d08e6182c2ff86052a5e0fb47358101127a4b7c05a93790222524c08781148223000423987a70f420f9a080c0130c16181473587ab293a094c065cb510f56032c0448d4681cf004c23680e72aaa044ca9780132aaa189497b819f0bfe045c12a80490f56345c0808c1d007653cc4e680bf038e1c3c0888df30e8e3812088c0130bfe0004236847300f618e40f981110d59045e009862d08da132413895a303e904063d58253183a022413d8101242e351a089c0130f56060c5a840e7802618140734101838e09ec6f440e78026189497b81130be618f42ff93790026189412a86670c5a11b497b8049022617cca0a82710c7a5274b2c83b701ce060ca6384bb097a1e9c10f8015126a0cb439f8e0481cf1eac0808b51022a1eac073410188da11cc3cd87a70852089408041159aba35941468d588227004c312825525ee012423687ab00762734064815326b24b7c09185ff183a182c3028d17016a18f4a0a81c726f2350c6fe828f1bf1043631d85bf04ad040e2f4801282033a9c6aa828f1d45038e0718ac481ff53f400940e781122b12072d145229a0a348ab40e384f6307200ec18d00fe0072070c6dd00e74ddc01d807308390376037815881b700ec09f40cf9fd2025601d80470129029e13a8f48802b029c08e813d02fe060c06783b7002a09ec0e3809d036a3d02068c0d11ebd005609e817f019e060c08e83b70a5e029c00a809d1bda06d403e80db01aa304421b822c81b73d3406ac1c9182103461028f9e819f17fc09e40a7827a047404485f30305026e13d835c807b4cfc0e6401d803a2aa455e832715a5007600e80b50c1600f200ec09b150200f4569895904422ad400e865b036629c42978abc813700f404d8ab512b22b4a04dc0a71552026c05a8435075a2af400a8a71007a18141108acd076e0dc4a8689e8814f1a8c55e409b957a) (q (ReplayFast.packedGroup 6 0x34a00fc005267e00ec00f86b301bd007e01d933f003d012614c82911e6900d601d803c803f007c03d8052804f4b5c1478fcc800b08440028063004d00ae02c9340804f009c0958f030009009e095802b09c200ec01a8049004e4a1c932926f051e3e540a6856b20d9009e0248035007604ac01584e1000a009c3969267201e49c429587a7013e06141108d0880931d1c39d8035007604ac01584e1000a009c96e92c9051e3f540a687a7013e044a01ac005004e00ec7ee88bd02b1001601d804f00aa0014040801f806a01ec93f400580aa013c095802b09c200ec00f8035000a1d1c7e692c3051e4b5a01ac07b0e764bb2002c01f025600ac27080550e8e001200fc12b0056138402a804f004e00ec93f900b24c600d4936919700f614ac0a6809320d6007c054912f04b606141108c28803f00ec027814d20d6015493f807b0126009c805812b00561384931852b232e3a340bf811d018655ec8908049003e511c897825b030a30a40bd80c9036e43345ba4055809e04ac01584e100761f6c02a805b250201cc01a926d029a15ac83540a98446178c0bb80ee80b704ac3ed80730df600c40158055009e04ac270873b25b24b141478fcf023a05fc0a6946d0e121bcc06191710ca206640a180c1182a060c615404f825600ac270803b009e1bec3ed80ad00ab04ac07e404f8076015439f80050102013a02ac03b00f600ec029c74d0e664a1a015c027025600ec33f8055267e00ac029807b015202bc056807b00b64bb2057c6bb10321c3a054c03b00aa4cfc029807b0cfe02a4056c74d0e664a1c2e09267057a0a347cb84f724e102a601d8055267e014c03d802b0cfe009c095805b25da406c2e092c500e64b648e78281051e3f3c156823f21fa08a405d95be80b719fc34e873b250a49fc36486bb0d6e016c94182870eaa1c5c0a085cd030a13cc936407b8e5a1d1c39f928080a70154013812b0076223c1a0803b0ce61abc015800b0d6200ec013888f0d6a1acc02a933f0d3a04ac686805301824b2439d926480a731641c8892300b64a1c94482870d921c5c10c402b8d021a0c013812b007601ec0bf802b08ca118c22e80550d021a0c013812b0612088416380a900a6065412881f92cb2147a054c6810d06009c095803b04e207948b8804880a700ec02a8221058e5174015811d08c6117402940a18372031a015c17f023a1a043418027025600ec015807b89c6004405480488057009c01d807b005602b434086830256069425e8053033e09c43828091a2e2030a029c6830f3602bc184805f0d0204ac029814d0e0a030c3cf80b280a7015499f812b0076017c11084e900a605b4075870e80f702bc056879b00aa4cfc013812b0076003427181a5097a01ec062814d012201c41bc822101410316013812b001a138c03d8055267e00ec0ac8147021208841848052815f19fc03940ad8d0219fc095846b08da02b4a629377291217ba056c027034a1e6c02a933f025600ec18482210f3e017c163809f094e12a421080ac80ab015412a8027027a1efc22e88cf0f36078c079818302560694110830907de1e7c02f80ad8142134482980c6814300ec02984e880ab047401d8ecb014204240958255003212bc09e87ab0d06009c0ac8f1d08de118423a8055015317842d340a1804e00ec0158ecb095e042c3d586810d0604ac12a80390f3e0c241f780a1029a02a428f80af2b9d02a634187ab004e00ec01582550f3e3b2c085830907de0284110811d027a18ec05d85a680d301a485840a18612017c1108027025600ec0ac80c70e3207e2049c10b032e0462040c02701c101ee0068019007608b444e80dc80e7009c0394069a15a0a34855404982fe0474007800d0a3e00ac061402782fe047401380a90d12012411084f28093009c05486890d0200ec0a980930dd600d43a3803b02a604ac01380ad1e1e02a434086890dd6024c024873b020249fa024d2ed25ba0a3496440278442009c050804904221f4c8b840498612054c01393a7014218d4319814900be08443d387a1018e02cc0248173036e0434125876101da0f9c4448080804f028431a86330126054c01381470bbe0312013c2210612017c050809302a60524066806902ee01ec01380d70216157408c803b0e8e0404396928081af04ac308819d0dfa0d6203dc149025600ec04f823d034e03ec20881f126b212f424691f6804f009c050806902ee0c2402f814900f6067c254821114fe035c01681b681af05242ae810b0232054c01d851b080a1d34204407b82a6009c050806902ee0c2402f81f3007e07c403d8039183a09dc1088bbf22e2067434182a5062d01a6066830900be009c05086350c66024c0a981490076066406b82af009216ec0b9810d26ca169ca5c805900d2307206bc03b02a6024c3a381b10202080c89740cd8142031627993790d16006410885a680b307a410d805880d301a412d804f065901a6141874d061d013e3a68100804f028401d80c500d21034095803b0e1e123425e849f28da1f6c11e947b0292069c06286350c66024c0a9805f044207e42798027009e051a062c12b02a60c243d3805f28da02ce10882210c6a18cc0fc9171018d01a609580a1029251b4034826f042245c2034c069033a04ac3ed86fb014216640498153016615e411084f3028e03140be805f06b2) (ReplayFast.packedGroup 6 0x108c09c82b7120a07c40b280c90f423fa46eb800301c20d2c0ad810f1e36002c79d8f331e223cfc79887550d921bbc13580a30045038637f818881930284110830903e6108c0da8211016206e4021900100be1ea406480e081df028411083090976531c25181f281c3051c06a820b041203843d740bd800a1642058c22106121a8c49d81f281430c2402f8211016200142508fd90976027424580a0816300142c8811d0612017c10880bd0162085c19381830f0a550c0dc947b1d96595424680c727aa575c2ac40b1844206bc00283090162017a05ec1af000a0c24110805f03ba02c604e8119017a02c409b809b05e1035606390010696051c1078f371e620a347994089830a02247ae40d39ea2082485040cd838e0352027c04f0091032601f81f308461c9c3d440bf81a602fc94b8269253102fe14c8295253d013e02789fd03fe083414a913880f33d341488f4a809f012406989fd04023d341488f4880970884027404980960124875829521e5013e10883090012022c02f800911fe013a013c0b5003a009c03c408b8492392c06640598c76014e46e82450f510126025804904d243a2020c0390081011602c92e51fa60a5496d4041844201140b58040808b0024108811509c60c2453f404180820024108830914fe1a12020c0090422013491494910d0645c40818221008a153409a8040808b08dc020c30903e5007e26c801e801303b4077803b044613e4a048045017e02d4004810b2002014c02a815f041602bcac9808b1189002611184f901de00ec02082110bee17ac02980c92812015405d958d09f20114020815f04560022064c00f007608f412040bf844613e4020800f017603bc01d80f12b1a02fc1238240817f088c07880bb2b1a502427c8041200203bc022805500a600ec3c5815f001302fc4629591001102fe06480af082a022e05f808b053e0a4490140c984160b64574823f019103c60e980ee80ab015413c40efa7e203b6800810481d70a8c0aa82bd04d24512053c0a71e8d03860e18f9a81bf0744134815681973d6c0bf8f5f01960a7c9d38f6081bb0a5414c915681af060470a40d39f3e3e741488fa0819b00fc062c135024502be0578258815702ac1614053800a00ec062805281970a5c13a82ab1eb90326801829f1ff903161598275053e49b205fc2dd011502be0578275053e4a62059c005012a5242057d29105224a32056c115024502ae055827505563e3a055cf8d052a497a052c00500761cfc3a39276812700ec3a8927e810b001401d92790e9a4b8203ccf9f04fe3d7a013c02721b2083c8574027841208348d1400b9ece05c41058f3c8007002c0018027010a02aa013c0030016009c7dd8fc505223f32013c02704d20a5496b4027a5c20a649674003801601e4049802700060cc202ec001023a05fc96f80510b86151429a84e501861a0c02e817302f6169a001c0ad023a05fc00181fb0412029496f85c30a8a14d402e80c2815b46fc14c91cc814b43ec14c90ec81270c24042800b063201e402f820f0f4e0cfa042d47f06121e9c099805e80f300140058fbb044201e203ec11d02fe138c270800f0d061a044a4851f018501e60c283b680bb01440b988d7206d00ae8b882450055002e054800b00ba01e47e68131044247ba03cd001057a473477c811d02fe001403e8127025e421c80c8079050a4fea03ec2bd02a23be408e817f000a134c14285910612095c0c9807905fd0176054800b06460c92005c07d0126514c05680af248e0a2402e82cf010a0c5c185927f0bca06b49f080a521f64064279944912aa47bca6286c322be421c132800b07f6059c05181be815f24c4056c07d258602a611093a681273ebc040c22104220972039d37909e600647034027804e4b0c7d782992561009e01382bd051a3eea037d14922a20a348af405580aa0a4414f90de80ab43ac13a90e2809f043c03e812880970b4c79a4033809e00cc025828b053e0a4495b404b8066015402781fb00960a346c3874d24e9012e0fd8d870e9a49a2019c055008e013c019804b2a22002c037874125a901be02a8047009654440058033009e0a44017806f00e64a92037c0470416081487c915d03461a5c03780bf242d01ce02d874324f9016e01d9466809700bc02780330b86012c02a81fd0416016c14888ff22a9016e02392a520a24572025d0f1052243e2019c055009e00cc0254055809e016402a831b051a0a647da405981963f0413492d480ab08442e0804a809f07ec96d804f1fa60a3c14a92c725ca047401782030412458c87f81a30b8601440b7866711ad013e96d804f00aa00149728275258e011c124405583f60272027d2db03f6013c9728275258e011c02a93f70ac6422a02ac04f25ca002c01d87492509013e0fd8043800a027201bc46b08c612ec0c04029828a084c1558295256d004e002803b044204fc1088013009e0254067824907620ad2009c0050076088409f830900be004c08a81d3066607dc0b082b10085004e184805f0442001401b803b027e084415482b100521cec3a6874700aa4b8c96692e10fb651ec9b781850216004c17b40558612017c00287a700aa08148ac869f22b50156951812d254100a61108309000a00ec01480530f4e4952029c00500760a4c93b404f8442001401d813f056200140af803b00c6)))) (q (q (ReplayFast.packedGroup 6 0x844027808f03de08141038029066602040dc87b10196020c045803100fd022e23281108107015c11093a7001e1e840f7800b0f62000c357802706660c2410881d300760574046821f00c90206047804f040e08044fe8f3304ea3cc203fc02701b2003c02b83330f4207bc08a8309042240dc31d87b10a7e000a014c00f0442015c9d3808f009e081c102879b0052053c1db4057801e015c082900101d6020419840578442003c3068057009601e202bc30900be003c110860d015e08140af4027801e088418480b500ae024c041807f023a009c306808184be081c10282e301a101fe02b82210c1a01fc0bf8005012a024c0418057061202d400582210422005c06b8037040e351203fc0570442531404580950126020c1108057284e0c2405a800f0422020403f8237026a005a03fc25f040e10ac175809700fe0edc7d581c705e5025e01d8e4480cb019468b40958002040a049d00100ad009e110805711be15941848211022e04747358273004d020e1108083274e015a045c0a900ad020e02b8309016a003c1108211010203ac002817f023a00040418016810b07e40b993650395020e01b8de68103015c110860c80fb020c1db407985620392036c20100d9015e05e805680a7000408e817f0442084402980c280af0c2402b8071813a0166005801280af015c0078f030209015e00781050f4207bc3d88002808f01e47a4401b81ba453c134914c802b00543a58745012500560528084801f005411083090422006c02e800f0046015c02382330069015e05a84d1018d011e00d8001023a05fc00a8221042214d431d80470022169c9b287590f51011e00d8001002a05fc08e85350c7608441848221001e008c02e800529221a0c2d380418032025c01ac0c700bd008e000811d02fe00fca4884e30d0614d404c400f8036000408e817f002a0884108800f095209c4011807d0a6a0162011c001023a05fc1088e490d6614d431d87cf22e1003e00d817f000a08841848211001e022c7f4400f8612006c002817f0046005402e82110cce06542e080810bca002c11080350082003c0068a7f1449010600d811d04420c2410894910e4e138c3d48535058e250ca3283450f9900d69858199032206f4233862314fe384454c839f044a0682011c0470cf9006e00d813500ae008c020946480470c24110801b006a04d40118071011729fc1378271095a3702038c2110612088400a801b00e200d409a80570046040c04085e500165244393951109c60fac045933f012a568c43d8623074a073204ac097044a02fa045c1150d0604d429e854d142e45c42d384ad2c8e09ba038c1350206179402885c920a65244a88868300e24bc42a64071822a24040ed845d209606940dc4035803604d401a8057842202b47244035826a12a402582708047006c01d821103a60aa200dc2110036045c0fb806b1fd25244a8880350422006c0358fe9022e07dc040800b04420c2402b83b7158a017c0328c1d04f6008a035c04d00a2065202bc221061200fc02b401b8612002c00d817500d601340238051004e045409187e1023e0b5a035c3090016006c0ba8221076e02041088fe909c604540fb80570046019602f81c71839015e1088fe90095008e88791130522444200dc03b04220aa408a81f7012a544405980cf0079005610885e5001608841848237047608d411c83df002a07cc011805702ea001404a802100e2006a011c221046e0c2400a81f30c5e189c040800b0046010c0914057846e07cc231847107ca379c6e68e0b12e63852021c235046e00141db81751bce075c70e4023842217943cd802303d601aa011c79b044208dc184801507be18bc313800b04220034a4882c701ee048c11a8237000a05d49e380d705aa383200ac239046e08442f282210612005401f84dd1fd201aa00ac30907be11ac238821127fa10a43cd801503d6006e1e8805e802b1794038806a80170884108802304ba010c03280250036002c00a80ea808702a4011401580460194012801b035e002c184822100be08441db8043126a00540c689fd1cd603349cd818280870884011821100ae1302011c065004a006c0d7800b0612088402f8211004604143cd81dd00520edc021804f019a37b4259404f809e451419a8f4a809f029c14a82ab2285010e04789fd0086022c10680a68087081c021402380ca009400d81af00160c24110805f04221794027879b28fe0b940ee81b313fa0edc011808b019a127c458408ba1320a54793404f8422179403280250036002c184822100be013c02885c929221ea40458ded042e0b1a045c1b927da122c81040438baa0804799402586120272011c18d0275006e184801b013e00ec04e401b861206d40058221042205ac04f80b1007606e40138115024604d40f994c7091a02dc012808b0aad002e184822100be0844002809f014206d402180b1037203bc22f845d08c612341db83a3001658bc0de81390b22008c27a89370035008e1849001000204740bf82210046109c50b85350696028c10781851e65028e85590ad051e3ca2011c11d02fe08443cd824501aa14d4061400b8442028418481f3007e03bc246845d08be02c400282a10016109c3cd84c4801703bc24680a101620884184803f0542001404f83a3036a02dc0f983b7042206e4021900100be) (q (ReplayFast.packedGroup 6 0x28b2007c00704424de41088309001a006408e817f0002002c306800f00e60044061853911ae39ac00b8003000a0edc8f781d520020a14021805f0886033439680d280230844003822126f20034279867f29220c24005860d000a1e9c11a8010802f0844184822102fe04740008007001618340079379001a13cc33f9491003201cc00287a70a9214dc46b80c3002339ac0138030801f4de40068017047608d411c80f91cd60082003c005061202740078309000e009402f80230022002c48c82110cce065400281068023002c11083090422110c00881ae804708442e086670612002c3d3800504420edc0018195004e008c0ba805f0892110c3cf81dd005252bc08c809b0e7e1022014c0cd01c21cfc84e4025800a003c0038027023a05fc00587a50f3e1e9c1108309042200a40d9807d0eba065407f805f08be00cc0168025007e4ce40619171035237d42a4802b075201ec00140298612017c003800f000a002c3d287a7061208440148175123200bc01b8035030e2efa01ac035051e0a648714037806e43ac79982bd21bd00de1048fbf0b623ea2017cabf04fa2f52014c00b0f3e1e9c0198005001e001c01380010f4a08841848211088607741db802f004b0094173802903fa3cca017c005076e07cc0d3807503ea102cb2381df01d2061401740359e6e0a34798402f821e3efc7998fa91e2e16c411f8bd4804f002c1108309046e08d40ba805f088607cc6e54007801e001400583090422017c0038235030211240dc400780161e7c3d383090442009c02f8033000a0edc0178025000e00a2017c00b04420c24108802f087e18e49c6802d1cd500be0dc863d005a507a003c3090442002c3d3802700be00141db800f0422080c0e38fb91f52001c2218039087e06e40168c1c800f07040058309000a003c0bf8211006a1124003802f020e24640ba400787ba001c0438e6b03b204940304035800a088400583b7038e07041848211089e06e40d780b9005e0304175402f80020884981873f000614dc30781f88053453c7a482bd228500962ea832d05320a347a3400f800a002c3d38309001e00940a3802787be0172007c00b0f3e00bc00287a70442003c013805b076e00a401a85d50e9a46f201ac74d222500a62b09108804f003c005879f005e00143d3822106120edc0cd805f05ce0a642ca400f800a002c3d38221061208440128147001e004608e817f14fe07cca4884e3046e1a0c29a8090801f0014108800b0f4e00940a385e5082a28b2005c309001e00a400280110016009c04e8146804f088401383090422183480093791cd600d2018ce251c320a3415e8e1d0c1a3512013c0110052009c11a8031031e00dc29c80528063009c014823500160044002800f04420c2410880310a72069424984c1009e051a01bc00b0022003c110830904220784260826700d201b402f4031805205fc013811501860044000822104220212005c011001608840148005076e009c000817f001e0c24108804300620cc401b804104f6015c9818059277a2f7c37f8c1d0072048403785490a6e183c0fc819480b3015c0148005066200dc0088027022a0884184821100a614e446d802d007d015e198804104fa00a4002803700621c54008800b04420edc0bf8579061208440ba8bb9277a19640c2859b00ad01060148005066200dc01887150022002c11083b702fe15e41848211157e19640c2859b008205d49de80578382014c2ec85150ece230a020c029000a084418482210016009c0218331076e2afc0088115001e4c0c5628a8b00721bfc5588d9503922a940c5831f044e235c0f9854900dd00c61108029000a0edc0c282110612088400580270052010c0088005001e00c41988029000a084418482210016009c021803700221cb4399929925ae081429b8053229d00c60208030808700040bf8005022a4004142937909e605d400c800d0d1608d446b85a70a72030a020d2d9057a4aca018c031013a3ef2018d4270c1a3e1c7e782d51f4900460058221005200141db879b274e018c0f480110062101403b8309001600a4002879b00c607a40088041080a08849d383b7030a4a74107805e808300c40318221274e003c02091c1236e0a3c7b2404180521e6c018801100c607a411093a7000a0edc184805f011204da008c7d30f36018c0f4822100524e9c0058005076e0c24008809d00be0224562401180820704014802706120884005879b274e018c02b8011008614540f48005076e15e408a821100b206f407a802d00be01fc0388abe80ff09f45dc8071830a249a02cc03f11b609b2020c02906120884005879b274e018c0f48005076e05fc09280590082017a02cc065030a443a020c79b00c607a4014800b000a038a008c221005200040028309042218c431a91710b4e07e4008804080af1e6c0318221004e00a49d38001000a002c18482110a72015c021c00102fe001408a80c3023608dc235823908ea010c995960303e1015e31a91710b4e07e400c9027006900a6184805f00b2009c08a822100520c2402b80c503e5015e02b80710db2003c013824301cd01c601c800f0442015c9d38025011e1e6c0058071272610e466340718072003c012800b094e085456283950155013e31e949c805300a4018c30900e100a61108057274e1e84013800f0612) (ReplayFast.packedGroup 4 0xc2402f800b0f4e1e9400080110536001c07582210422005c2248443035e0edc0e381c901721dac5fd401780161e9c000800701d6088408294270036005c9bc401b800a0004005891905da041a00cc00b00021e9c082800701d60cc401d8221284e002c0ea937912aa066400b8443019a0eda00bc00500161e7c110830904220edc0ba8121087e07b431e80fe8023000400587a7000a0c2400380eb0406017a003c00100161e9c07640058002002c3d382210422001400380112a2218340e880df05c50056000800b0f4e012a008c2211535001e00283310002002c3d38211000e0414a888e4b00d6048c09a800100161e9c0828051009208442f287a50f3e0884184803f001e0044224844303ba03342d1401184c2019475681e6801f006c0234007800a000400587a70422019c0af4005800a002c3d38309002a0272002c001000a002c3d381050422001c9148351003a46ec18391c4800f0004005816b000a000c3d38105042204542ab81f7009a524499f872d04c50016000800b0f4e0884108860d04ba05ac0e8816901b60072000c00b0f4e0c240039001042208843069379001a13cc33f9491001e005c08e817f000200140ea82850022019200bd113221a0af47a04011800e0884005860d001e4de400684f30cfe509c3d38449054e))) (q (ReplayFast.packedGroup 2 0x3efa006c00d00a24de4009c04903fa003a008c03b02c602cc09f801e8013001c000800b0f4e084402d806727aa134408a81f70079001e1848007013a0c2402f8013000e0014000800b0f4e08841848211089202ec004824f037606ca004c0090372183403c81fd00a9001e000800b0f4e08840828019027e) (q (ReplayFast.packedGroup 1 0x84400480030fd6414c00a8012800700240038001000a002c3d2879f0f4e0884108811503ee0054008800d2a22000c12e83b7008a003c10185d50f62) (ReplayFast.packedGroup 0 0xc2402f8007000a000400587a70442)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39385 : (runProg 6 (evenMask 217) (s39385,get4 s39385 0) p39385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h56 h62 h64 h80 h84 h100 h103 h108 h120 h124 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s39385 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,Z6951,(R u1 Z5 1)⟩,⟨Z568,(R Z4527 u32 32),Z7518,Z568⟩,⟨Z1383,Z5240,Z1383,Z1383⟩,⟨(R u108 Z2275 108),Z6272,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z139,Z3635,Z7147,Z139⟩,⟨(R Z799 u48 48),Z4775,Z7674,(R Z799 u48 48)⟩,⟨(R u29 Z1506 29),Z5515,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),Z6454,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z321,Z3857,Z7284,Z321⟩,⟨(R u93 Z1070 93),Z4928,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,(R (R Z5710 u32 32) u100 100),Z1822,Z1822⟩,⟨(R u56 Z2750 56),Z6664,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z462,Z4156,(R Z7413 u80 80),Z462⟩,⟨Z1201,Z5090,Z1201,Z1201⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6056,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z3026 124),Z6810,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,Z7039,(R u65 Z29 65)⟩,⟨Z599,(R (R Z4587 u63 63) u100 100),Z7553,Z599⟩,⟨Z1405,(R Z5270 u100 100),Z1405,Z1405⟩,⟨(R u109 Z2313 109),(R Z6318 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z194,Z3677,Z7184,Z194⟩,⟨(R Z930 u84 84),(R Z4821 u48 48),Z7707,(R Z930 u84 84)⟩,⟨(R u93 Z1581 93),(R Z5544 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z6494,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z355,Z3984,Z7312,Z355⟩,⟨Z1122,(R Z4968 u32 32),Z1122,Z1122⟩,⟨Z1924,(R (R Z5769 u48 48) u100 100),Z1924,Z1924⟩,⟨(R (R Z2834 u103 103) u120 120),Z6736,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z492,(R Z4212 u32 32),(R Z7435 u80 80),Z492⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5116 u32 32),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2121 109),Z6113,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6833,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R Z7077 u80 80),(R u65 Z62 65)⟩,⟨Z688,(R Z4691 u63 63),Z7599,Z688⟩,⟨Z1445,Z5425,Z1445,Z1445⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6362,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z268,Z3719,Z7211,Z268⟩,⟨(R Z986 u84 84),(R Z4853 u32 32),Z7746,(R Z986 u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5601 u32 32),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2558 113),Z6536,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z378,(R Z4047 u63 63),Z7349,Z378⟩,⟨Z1145,Z4996,Z1145,Z1145⟩,⟨Z1961,Z5966,Z1961,Z1961⟩,⟨(R u56 Z2852 56),(R Z6764 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z512,(R Z4350 u48 48),(R Z7457 u80 80),Z512⟩,⟨Z1310,(R Z5148 u100 100),Z1310,Z1310⟩,⟨(R u108 Z2176 108),Z6150,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3263,Z6854,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3570,Z7099,(R u1 Z99 1)⟩,⟨Z745,(R Z4750 u63 63),Z7644,Z745⟩,⟨(R u93 Z1486 93),(R Z5464 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),Z6412,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z290,Z3823,Z7249,Z290⟩,⟨(R u20 Z1004 20),Z4906,Z7803,(R u20 Z1004 20)⟩,⟨(R Z1759 u100 100),(R (R Z5646 u48 48) u63 63),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2615 113),Z6592,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4102 u48 48),Z7384,(R Z404 u80 80)⟩,⟨Z1175,(R Z5028 u63 63),Z1175,Z1175⟩,⟨(R u39 Z1983 39),Z6000,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2939 113),(R Z6787 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z546,Z4447,Z7493,Z546⟩,⟨Z1349,(R Z5212 u100 100),Z1349,Z1349⟩,⟨(R u108 Z2218 108),Z6212,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3352,Z6912,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3432,Z6971,(R u1 Z16 1)⟩,⟨Z576,(R Z4532 u32 32),Z7526,Z576⟩,⟨Z1388,Z5249,Z1388,Z1388⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6280,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z159,Z3642,Z7159,Z159⟩,⟨(R u49 (R u1 Z846 1) 49),Z4799,Z7679,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5522 u100 100),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2511 113),Z6462,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z332,Z3873,(R Z7295 u80 80),Z332⟩,⟨(R u93 Z1083 93),(R Z4936 u63 63),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,(R Z5719 u32 32),Z1830,Z1830⟩,⟨(R (R Z2781 u120 120) u126 126),Z6676,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z473,Z4168,(R Z7419 u80 80),Z473⟩,⟨(R u20 Z1207 20),Z5095,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u56 Z2046 56),Z6068,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3032 124),Z6815,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3469,Z7059,(R u65 Z34 65)⟩,⟨(R u108 Z606 108),Z4600,Z7559,(R u108 Z606 108)⟩,⟨Z1409,Z5279,Z1409,Z1409⟩,⟨(R u109 Z2318 109),(R Z6329 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3683,(R Z7191 u80 80),(R u65 Z227 65)⟩,⟨Z934,Z4829,Z7719,Z934⟩,⟨(R u93 Z1591 93),Z5552,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z6502,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z360,Z3998,Z7332,Z360⟩,⟨Z1132,(R Z4974 u48 48),Z1132,Z1132⟩,⟨Z1940,(R (R (R Z5782 u48 48) u63 63) u100 100),Z1940,Z1940⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6749 u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z498,(R Z4235 u48 48),(R Z7440 u80 80),Z498⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5126 u63 63),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2136,Z6122,Z2136,Z2136⟩,⟨(R (R u124 Z3100 124) u128 128),Z6839,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3534,Z7082,(R u65 Z66 65)⟩,⟨Z696,Z4733,Z7620,Z696⟩,⟨(R u124 Z1452 124),Z5434,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6370,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z275,Z3735,Z7227,Z275⟩,⟨(R u20 Z992 20),(R (R Z4863 u48 48) u100 100),Z7759,(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5608 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),Z6548,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z383,Z4062,Z7357,Z383⟩,⟨Z1154,(R Z5003 u32 32),Z1154,Z1154⟩,⟨Z1966,Z5974,Z1966,Z1966⟩,⟨(R u56 Z2856 56),Z6770,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z522,(R Z4378 u32 32),(R Z7464 u80 80),Z522⟩,⟨Z1323,(R (R Z5156 u63 63) u100 100),Z1323,Z1323⟩,⟨Z2182,Z6164,Z2182,Z2182⟩,⟨Z3320,Z6860,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3577,Z7110,(R u1 Z103 1)⟩,⟨Z750,Z4755,Z7650,Z750⟩,⟨(R u93 Z1490 93),Z5474,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),Z6420,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z294,Z3830,Z7257,Z294⟩,⟨(R u20 Z1008 20),(R Z4910 u32 32),Z7809,(R u20 Z1008 20)⟩,⟨Z1763,(R (R Z5658 u32 32) u48 48),Z1763,Z1763⟩,⟨(R u56 (R u20 Z2647 20) 56),Z6610,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4119 u63 63),(R Z7399 u80 80),(R u1 Z414 1)⟩,⟨Z1180,(R Z5046 u63 63),Z1180,Z1180⟩,⟨(R u39 Z1990 39),Z6012,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u62 Z2964 62),(R Z6791 u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z555,(R Z4466 u63 63),Z7501,Z555⟩,⟨Z1356,(R Z5217 u48 48),Z1356,Z1356⟩,⟨(R u108 Z2223 108),(R Z6236 u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3375,(R Z6934 u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z6987,(R u65 Z21 65)⟩,⟨Z586,(R (R Z4536 u32 32) u48 48),Z7535,Z586⟩,⟨Z1392,(R Z5257 u63 63),Z1392,Z1392⟩,⟨(R u45 Z2299 45),(R Z6302 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z172,Z3649,(R Z7173 u80 80),Z172⟩,⟨(R u113 (R u65 Z875 65) 113),Z4807,Z7691,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5531 u63 63),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z6474,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z347,Z3877,(R Z7299 u80 80),Z347⟩,⟨Z1107,(R Z4955 u32 32),Z1107,Z1107⟩,⟨(R Z1840 u44 44),(R (R Z5733 u32 32) u48 48),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2785 u126 126),Z6714,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z481,(R Z4172 u48 48),(R Z7424 u80 80),Z481⟩,⟨(R u56 (R u20 Z1214 20) 56),Z5102,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6080,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z3044,Z6821,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R Z7068 u80 80),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4620 u63 63),Z7573,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1413,(R Z5297 u63 63),Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z6336 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z244,Z3707,(R Z7196 u80 80),Z244⟩,⟨(R u20 Z943 20),(R Z4838 u32 32),Z7736,(R u20 Z943 20)⟩,⟨(R u93 Z1595 93),(R Z5567 u48 48),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),Z6514,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z365,(R Z4010 u100 100),Z7338,Z365⟩,⟨Z1136,(R Z4981 u100 100),Z1136,Z1136⟩,⟨Z1948,(R Z5842 u63 63),Z1948,Z1948⟩,⟨(R u56 Z2844 56),Z6754,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z503,(R Z4252 u63 63),(R Z7445 u80 80),Z503⟩,⟨(R u93 Z1286 93),(R Z5133 u48 48),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z6130,Z2156,Z2156⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6844,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,Z7086,(R u65 Z70 65)⟩,⟨(R Z719 u80 80),Z4738,Z7633,(R Z719 u80 80)⟩,⟨(R u29 Z1469 29),Z5448,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2360 109),Z6386,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z282,Z3741,Z7234,Z282⟩,⟨(R u20 Z996 20),(R Z4871 u48 48),Z7772,(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5616 u63 63) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),Z6556,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z391,(R Z4080 u32 32),Z7365,Z391⟩,⟨Z1164,(R (R Z5011 u32 32) u63 63),Z1164,Z1164⟩,⟨Z1971,Z5984,Z1971,Z1971⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6775,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z536,(R Z4404 u48 48),(R Z7477 u80 80),Z536⟩,⟨Z1330,(R Z5164 u63 63),Z1330,Z1330⟩,⟨Z2204,Z6186,Z2204,Z2204⟩,⟨Z3326,Z6871,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,Z7123,(R u65 Z117 65)⟩,⟨(R Z773 u80 80),Z4759,Z7656,(R Z773 u80 80)⟩,⟨(R u93 Z1494 93),Z5488,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),Z6432,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z298,Z3847,Z7263,Z298⟩,⟨(R u20 Z1015 20),Z4915,Z7844,(R u20 Z1015 20)⟩,⟨Z1789,(R (R Z5667 u48 48) u100 100),Z1789,Z1789⟩,⟨(R u113 Z2708 113),Z6618,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4136,(R Z7403 u80 80),(R u65 Z440 65)⟩,⟨Z1190,(R Z5062 u32 32),Z1190,Z1190⟩,⟨(R u39 Z2000 39),Z6024,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u124 Z2987 124),Z6797,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z560,(R Z4496 u48 48),Z7506,Z560⟩,⟨Z1360,(R Z5225 u100 100),Z1360,Z1360⟩,⟨Z2231,Z6246,Z2231,Z2231⟩,⟨Z3385,(R Z6940 u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,Z7022,(R u65 Z25 65)⟩,⟨(R Z591 u44 44),(R Z4562 u100 100),Z7542,(R Z591 u44 44)⟩,⟨Z1396,(R Z5262 u32 32),Z1396,Z1396⟩,⟨(R u45 Z2305 45),(R Z6310 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3671,Z7179,(R (R Z190 u84 84) u100 100)⟩,⟨Z908,(R Z4815 u32 32),Z7699,Z908⟩,⟨(R u29 Z1564 29),(R Z5536 u32 32),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6482,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3974,(R Z7305 u80 80),(R Z351 u103 103)⟩,⟨Z1117,(R Z4961 u48 48),Z1117,Z1117⟩,⟨(R u109 Z1905 109),(R (R (R Z5746 u32 32) u48 48) u63 63),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2791 56),Z6726,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z486,Z4196,(R Z7429 u80 80),Z486⟩,⟨Z1230,Z5108,Z1230,Z1230⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨(R u124 Z3082 124),Z6826,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,(R Z7072 u80 80),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4670 u63 63),Z7582,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1427 20),(R Z5420 u32 32),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z261,Z3713,(R Z7200 u80 80),Z261⟩,⟨Z980,(R Z4844 u48 48),Z7742,Z980⟩,⟨(R Z1654 u128 128),(R (R Z5580 u48 48) u63 63),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2554 113),Z6524,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z369,(R Z4030 u48 48),Z7344,Z369⟩,⟨Z1141,(R Z4990 u63 63),Z1141,Z1141⟩,⟨Z1954,Z5958,Z1954,Z1954⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6759,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z508,(R Z4327 u32 32),(R Z7451 u80 80),Z508⟩,⟨(R u93 Z1299 93),(R Z5141 u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2164 108),Z6138,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3258 u128 128),Z6850,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,Z7091,(R u1 Z89 1)⟩,⟨Z724,Z4742,Z7638,Z724⟩,⟨(R u29 Z1477 29),(R Z5457 u32 32),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6404,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z286,Z3767,Z7240,Z286⟩,⟨(R u20 Z1000 20),(R Z4889 u48 48),Z7783,(R u20 Z1000 20)⟩,⟨Z1736,Z5632,Z1736,Z1736⟩,⟨(R u113 Z2605 113),Z6582,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4088,Z7372,(R Z400 u80 80)⟩,⟨Z1170,(R (R Z5020 u63 63) u100 100),Z1170,Z1170⟩,⟨Z1975,Z5992,Z1975,Z1975⟩,⟨(R u113 Z2927 113),(R Z6782 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z542,(R Z4427 u32 32),(R Z7486 u80 80),Z542⟩,⟨Z1344,(R Z5182 u63 63),Z1344,Z1344⟩,⟨(R Z2211 u44 44),Z6200,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3335,Z6876,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7133,(R u65 Z127 65)⟩,⟨Z779,Z4770,Z7662,Z779⟩,⟨(R u93 Z1498 93),Z5509,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2498 49),Z6440,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u39 Z309 39),Z3852,Z7270,(R u39 Z309 39)⟩,⟨(R u29 Z1051 29),Z4923,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1815 u100 100),(R Z5693 u48 48),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2726 113),Z6656,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4148 u32 32),(R Z7408 u80 80),(R u65 Z452 65)⟩,⟨Z1197,Z5067,Z1197,Z1197⟩,⟨Z2030,Z6046,Z2030,Z2030⟩,⟨(R (R Z3020 u60 60) u63 63),Z6803,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z564,(R (R Z4516 u32 32) u100 100),Z7513,Z564⟩,⟨Z1374,(R Z5234 u63 63),Z1374,Z1374⟩,⟨(R u108 Z2269 108),Z6256,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3395,Z6947,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3424,Z6953,(R u1 Z8 1)⟩,⟨Z570,(R Z4528 u32 32),Z7522,Z570⟩,⟨Z1384,(R Z5242 u48 48),Z1384,Z1384⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6274,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z141,Z3637,Z7148,Z141⟩,⟨(R (R Z802 u32 32) u48 48),Z4777,Z7675,(R (R Z802 u32 32) u48 48)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5516 u48 48),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2508 113),Z6456,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z3861,Z7285,Z328⟩,⟨(R u93 Z1076 93),Z4930,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,(R (R Z5711 u32 32) u100 100),Z1824,Z1824⟩,⟨(R u62 Z2754 62),Z6666,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z470,Z4163,(R Z7415 u80 80),Z470⟩,⟨(R u20 Z1202 20),(R Z5091 u32 32),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z2037 39),Z6058,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3029 124),Z6812,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R Z7053 u80 80),(R u65 Z30 65)⟩,⟨(R u108 Z600 108),(R (R Z4588 u63 63) u100 100),Z7554,(R u108 Z600 108)⟩,⟨Z1406,(R Z5271 u100 100),Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R Z6320 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3679,Z7185,(R u1 Z195 1)⟩,⟨(R Z931 u84 84),(R Z4825 u63 63),Z7708,(R Z931 u84 84)⟩,⟨(R u93 Z1582 93),(R Z5545 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z6496,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z356,Z3992,Z7315,Z356⟩,⟨Z1124,(R Z4969 u100 100),Z1124,Z1124⟩,⟨Z1931,(R (R Z5773 u63 63) u100 100),Z1931,Z1931⟩,⟨(R Z2835 u120 120),Z6742,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z495,Z4219,(R Z7436 u80 80),Z495⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5117 u100 100),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 Z2122 109),Z6114,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3093 124),Z6834,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,(R Z7078 u80 80),(R u65 Z63 65)⟩,⟨Z689,(R (R Z4706 u48 48) u63 63),Z7600,Z689⟩,⟨(R u124 Z1446 124),(R Z5426 u48 48),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2336 45),Z6365,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z269,Z3721,Z7212,Z269⟩,⟨Z988,(R (R Z4854 u32 32) u48 48),Z7754,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5602 u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z6538,Z2575,Z2575⟩⟩,⟨⟨Z379,(R Z4048 u63 63),Z7353,Z379⟩,⟨Z1146,(R Z4997 u48 48),Z1146,Z1146⟩,⟨Z1962,Z5968,Z1962,Z1962⟩,⟨(R u56 Z2853 56),Z6765,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z513,(R Z4351 u48 48),(R Z7459 u80 80),Z513⟩,⟨Z1316,(R Z5150 u100 100),Z1316,Z1316⟩,⟨(R u108 Z2177 108),Z6152,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3317,Z6857,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,Z7107,(R u1 Z100 1)⟩,⟨Z746,Z4751,Z7646,Z746⟩,⟨(R u93 Z1487 93),(R Z5467 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),Z6414,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z291,Z3826,Z7251,Z291⟩,⟨(R u20 Z1005 20),Z4907,Z7804,(R u20 Z1005 20)⟩,⟨(R Z1760 u100 100),(R (R Z5653 u32 32) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2616 113),Z6596,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4103 u48 48),Z7386,(R Z405 u80 80)⟩,⟨Z1177,Z5036,Z1177,Z1177⟩,⟨(R u39 Z1984 39),Z6006,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2942,(R Z6788 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z548,(R Z4450 u48 48),Z7495,Z548⟩,⟨Z1353,Z5213,Z1353,Z1353⟩,⟨(R u108 Z2219 108),Z6214,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3359,Z6927,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z6976,(R u1 Z18 1)⟩,⟨Z577,(R (R Z4533 u32 32) u48 48),Z7531,Z577⟩,⟨Z1389,Z5251,Z1389,Z1389⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z6294 u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨(R u20 Z160 20),Z3644,Z7161,(R u20 Z160 20)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4802 u32 32),Z7680,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),Z5525,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z6464,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z334,Z3874,(R Z7296 u80 80),Z334⟩,⟨Z1091,Z4952,Z1091,Z1091⟩,⟨Z1831,(R (R Z5720 u32 32) u48 48),Z1831,Z1831⟩,⟨(R (R Z2782 u120 120) u126 126),Z6678,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z475,(R Z4169 u48 48),(R Z7420 u80 80),Z475⟩,⟨(R u56 (R u20 Z1208 20) 56),Z5096,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u56 Z2049 56),Z6070,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3034 124),Z6818,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨Z35,Z3471,Z7060,Z35⟩,⟨(R u108 Z607 108),(R Z4603 u48 48),Z7567,(R u108 Z607 108)⟩,⟨Z1410,(R Z5284 u63 63),Z1410,Z1410⟩,⟨(R u109 Z2319 109),(R Z6330 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,(R Z7192 u80 80),(R u65 Z232 65)⟩,⟨Z936,Z4831,Z7723,Z936⟩,⟨(R u93 Z1592 93),Z5553,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),Z6504,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z361,Z4002,Z7334,Z361⟩,⟨Z1133,(R Z4978 u63 63),Z1133,Z1133⟩,⟨Z1943,Z5796,Z1943,Z1943⟩,⟨(R u56 Z2841 56),Z6750,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z499,(R Z4236 u48 48),(R Z7441 u80 80),Z499⟩,⟨Z1254,(R Z5127 u32 32),Z1254,Z1254⟩,⟨Z2145,Z6124,Z2145,Z2145⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6840,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,Z7083,(R u65 Z67 65)⟩,⟨Z714,Z4734,Z7623,Z714⟩,⟨(R u124 Z1455 124),Z5436,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2356 109),Z6372,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z276,Z3737,Z7230,Z276⟩,⟨(R u20 Z993 20),(R (R Z4867 u63 63) u100 100),Z7761,(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5610 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z6550,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z385,Z4070,Z7358,Z385⟩,⟨Z1155,(R Z5005 u32 32),Z1155,Z1155⟩,⟨Z1967,Z5978,Z1967,Z1967⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6771,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z531,(R Z4382 u100 100),(R Z7466 u80 80),Z531⟩,⟨Z1327,Z5158,Z1327,Z1327⟩,⟨Z2187,Z6170,Z2187,Z2187⟩,⟨Z3321,Z6861,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,Z7112,(R u1 Z104 1)⟩,⟨Z767,Z4756,Z7652,Z767⟩,⟨(R u93 Z1491 93),Z5475,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2466 108),Z6426,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z295,Z3832,Z7259,Z295⟩,⟨(R u20 Z1009 20),(R Z4911 u100 100),Z7810,(R u20 Z1009 20)⟩,⟨Z1765,(R (R Z5662 u32 32) u63 63),Z1765,Z1765⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z6612,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4120 u63 63),(R Z7400 u80 80),(R u1 Z415 1)⟩,⟨Z1181,(R (R Z5050 u48 48) u63 63),Z1181,Z1181⟩,⟨(R u39 Z1996 39),Z6014,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u62 Z2965 62),Z6793,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z556,(R Z4470 u32 32),Z7502,Z556⟩,⟨Z1357,Z5222,Z1357,Z1357⟩,⟨(R u108 Z2224 108),Z6238,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3376,(R Z6935 u80 80),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z6996,(R u65 Z22 65)⟩,⟨(R Z587 u44 44),(R (R Z4550 u32 32) u63 63),Z7536,(R Z587 u44 44)⟩,⟨Z1393,(R (R Z5258 u32 32) u100 100),Z1393,Z1393⟩,⟨(R u45 Z2301 45),(R Z6304 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z178,Z3651,Z7174,Z178⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4808 u48 48),Z7692,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5532 u32 32) u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2516 113),Z6476,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3878,(R Z7301 u80 80),(R Z348 u103 103)⟩,⟨Z1108,(R Z4956 u100 100),Z1108,Z1108⟩,⟨(R Z1843 u44 44),(R (R Z5737 u32 32) u63 63),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6716 u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z482,(R Z4186 u63 63),(R Z7425 u80 80),Z482⟩,⟨(R u56 Z1217 56),(R Z5104 u32 32),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6082,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3051,Z6823,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,(R Z7069 u80 80),(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4651,Z7575,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u20 Z1415 20),(R Z5298 u48 48),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2323 109),(R Z6338 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z247,Z3708,(R Z7197 u80 80),Z247⟩,⟨(R u20 Z944 20),(R Z4839 u100 100),Z7737,(R u20 Z944 20)⟩,⟨Z1637,(R Z5571 u63 63),Z1637,Z1637⟩,⟨(R u113 Z2551 113),Z6516,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z366,(R Z4012 u100 100),Z7339,Z366⟩,⟨Z1137,Z4982,Z1137,Z1137⟩,⟨Z1949,(R (R Z5846 u48 48) u63 63),Z1949,Z1949⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6755,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z504,Z4314,(R Z7447 u80 80),Z504⟩,⟨(R u93 Z1287 93),(R Z5137 u63 63),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2157 u44 44),Z6132,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u64 (R u62 Z3170 62) 64),Z6845,(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,Z7087,(R u65 Z71 65)⟩,⟨(R Z720 u80 80),Z4739,Z7634,(R Z720 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5449 u48 48),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2362 109),Z6394,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z283,Z3756,Z7235,Z283⟩,⟨(R u20 Z997 20),(R Z4875 u63 63),Z7773,(R u20 Z997 20)⟩,⟨Z1712,Z5618,Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z6572,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z392,(R Z4082 u100 100),Z7366,Z392⟩,⟨Z1165,(R Z5014 u100 100),Z1165,Z1165⟩,⟨Z1972,Z5986,Z1972,Z1972⟩,⟨(R u56 Z2863 56),(R Z6779 u80 80),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z537,(R Z4418 u63 63),(R Z7479 u80 80),Z537⟩,⟨Z1332,Z5172,Z1332,Z1332⟩,⟨Z2207,Z6190,Z2207,Z2207⟩,⟨Z3327,Z6872,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3594,Z7124,(R u65 Z118 65)⟩,⟨(R Z774 u80 80),Z4761,Z7657,(R Z774 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5494 u48 48),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2492 49),Z6434,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z299,Z3848,Z7266,Z299⟩,⟨Z1042,(R Z4916 u48 48),Z7846,Z1042⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5671 u63 63) u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2713 113),Z6620,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4144,(R Z7405 u80 80),(R u65 Z441 65)⟩,⟨Z1193,(R Z5063 u100 100),Z1193,Z1193⟩,⟨(R u39 Z2001 39),Z6030,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2988 124),Z6798,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z561,(R Z4510 u63 63),Z7507,Z561⟩,⟨Z1368,Z5228,Z1368,Z1368⟩,⟨Z2232,Z6248,Z2232,Z2232⟩,⟨Z3392,(R Z6941 u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,Z7023,(R u65 Z26 65)⟩,⟨Z593,(R Z4564 u100 100),Z7543,Z593⟩,⟨Z1400,(R (R Z5263 u32 32) u48 48),Z1400,Z1400⟩,⟨(R u45 Z2306 45),(R Z6312 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3672,Z7180,(R (R Z191 u84 84) u100 100)⟩,⟨Z926,(R Z4816 u100 100),Z7700,Z926⟩,⟨(R u29 Z1565 29),(R (R Z5537 u32 32) u48 48),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z6484,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3978,Z7308,(R Z352 u103 103)⟩,⟨Z1118,(R Z4965 u63 63),Z1118,Z1118⟩,⟨(R u109 Z1906 109),(R (R Z5756 u48 48) u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6731,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z488,Z4202,(R Z7430 u80 80),Z488⟩,⟨Z1235,Z5109,Z1235,Z1235⟩,⟨(R u45 Z2084 45),Z6108,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6829,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,(R Z7073 u80 80),(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4671 u63 63),Z7583,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,(R Z5421 u100 100),Z1440,Z1440⟩,⟨(R u109 Z2328 109),Z6354,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z262,Z3715,Z7203,Z262⟩,⟨(R Z983 u84 84),(R (R Z4849 u32 32) u100 100),Z7743,(R Z983 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5587 u32 32),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2555 113),Z6526,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z370,(R Z4031 u48 48),Z7345,Z370⟩,⟨Z1142,(R Z4991 u32 32),Z1142,Z1142⟩,⟨Z1956,Z5960,Z1956,Z1956⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6760,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z509,(R Z4328 u32 32),(R Z7453 u80 80),Z509⟩,⟨Z1304,(R Z5142 u32 32),Z1304,Z1304⟩,⟨(R u108 Z2166 108),Z6140,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3259 u128 128),Z6851,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,Z7092,(R u1 Z90 1)⟩,⟨Z729,Z4744,Z7639,Z729⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5458 u32 32),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2395 45),Z6406,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z287,Z3771,Z7243,Z287⟩,⟨(R u20 Z1001 20),(R Z4893 u63 63),Z7785,(R u20 Z1001 20)⟩,⟨Z1737,(R Z5637 u63 63),Z1737,Z1737⟩,⟨(R u113 Z2612 113),Z6584,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4094,Z7373,(R Z401 u80 80)⟩,⟨Z1171,Z5022,Z1171,Z1171⟩,⟨Z1976,Z5994,Z1976,Z1976⟩,⟨(R u113 Z2928 113),(R Z6783 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z543,(R Z4430 u100 100),Z7489,Z543⟩,⟨Z1345,(R (R Z5186 u48 48) u63 63),Z1345,Z1345⟩,⟨(R Z2212 u44 44),Z6202,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3337,(R Z6886 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,Z7139,(R u65 Z128 65)⟩,⟨Z782,Z4772,Z7663,Z782⟩,⟨(R u93 Z1499 93),(R Z5511 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2503 49),Z6444,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3854,Z7278,(R u39 Z310 39)⟩,⟨(R u29 Z1056 29),Z4924,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1817 u103 103),(R Z5697 u63 63),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2734,Z6658,Z2734,Z2734⟩⟩,⟨⟨Z455,(R Z4150 u100 100),(R Z7409 u80 80),Z455⟩,⟨Z1198,(R Z5068 u48 48),Z1198,Z1198⟩,⟨(R u39 Z2031 39),Z6050,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z3021 u60 60) u63 63),Z6806,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z565,(R Z4519 u32 32),Z7514,Z565⟩,⟨Z1380,Z5235,Z1380,Z1380⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6258,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3397,Z6948,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3427,Z6954,(R u1 Z12 1)⟩,⟨Z571,(R Z4530 u32 32),Z7523,Z571⟩,⟨Z1385,(R Z5247 u32 32),Z1385,Z1385⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6276,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨(R u20 Z157 20),Z3639,Z7149,(R u20 Z157 20)⟩,⟨(R (R Z803 u32 32) u48 48),Z4778,Z7676,(R (R Z803 u32 32) u48 48)⟩,⟨(R u29 Z1508 29),(R Z5520 u63 63),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),Z6458,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z329,Z3866,(R Z7293 u80 80),Z329⟩,⟨(R u93 Z1077 93),Z4931,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,(R (R (R Z5712 u32 32) u48 48) u100 100),Z1825,Z1825⟩,⟨Z2770,Z6668,Z2770,Z2770⟩⟩,⟨⟨Z471,Z4164,(R Z7417 u80 80),Z471⟩,⟨Z1204,(R Z5092 u100 100),Z1204,Z1204⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6062,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z3030 124),Z6813,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,Z7054,(R u65 Z31 65)⟩,⟨(R u108 Z601 108),Z4596,Z7557,(R u108 Z601 108)⟩,⟨Z1407,(R (R Z5272 u48 48) u100 100),Z1407,Z1407⟩,⟨(R u109 Z2316 109),(R Z6326 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R Z7188 u80 80),(R u1 Z200 1)⟩,⟨(R Z932 u84 84),(R Z4827 u32 32),Z7710,(R Z932 u84 84)⟩,⟨(R u93 Z1583 93),(R (R Z5546 u48 48) u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),Z6498,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z357,Z3994,Z7320,Z357⟩,⟨Z1125,Z4970,Z1125,Z1125⟩,⟨Z1936,(R (R Z5774 u48 48) u100 100),Z1936,Z1936⟩,⟨(R (R Z2836 u103 103) u120 120),Z6744,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z496,Z4220,(R Z7438 u80 80),Z496⟩,⟨(R Z1251 u120 120),Z5121,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2128 109),Z6118,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6835,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R Z7079 u80 80),(R u65 Z64 65)⟩,⟨Z694,(R (R Z4707 u48 48) u63 63),Z7606,Z694⟩,⟨(R u124 Z1449 124),(R Z5430 u63 63),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6366,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z270,Z3724,Z7215,Z270⟩,⟨(R u20 Z990 20),(R (R Z4858 u32 32) u63 63),Z7755,(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5603 u32 32) u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z6540,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z380,Z4050,Z7354,Z380⟩,⟨Z1147,(R Z5001 u63 63),Z1147,Z1147⟩,⟨Z1963,(R Z5970 u80 80),Z1963,Z1963⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6768,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z518,(R Z4352 u48 48),(R Z7462 u80 80),Z518⟩,⟨Z1321,(R Z5151 u100 100),Z1321,Z1321⟩,⟨(R u108 Z2178 108),Z6154,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3318,Z6858,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,Z7108,(R u1 Z101 1)⟩,⟨Z747,Z4753,Z7647,Z747⟩,⟨(R u93 Z1488 93),(R (R Z5468 u48 48) u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),Z6416,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z292,Z3827,Z7252,Z292⟩,⟨(R u20 Z1006 20),Z4908,Z7806,(R u20 Z1006 20)⟩,⟨(R Z1761 u100 100),(R Z5656 u32 32),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2617 113),Z6606,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,(R Z4104 u48 48),Z7390,Z406⟩,⟨Z1178,(R Z5041 u63 63),Z1178,Z1178⟩,⟨(R u39 Z1986 39),Z6008,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2946,(R Z6789 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z550,(R Z4451 u48 48),Z7496,Z550⟩,⟨Z1354,Z5215,Z1354,Z1354⟩,⟨(R u108 Z2220 108),Z6220,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3372,(R Z6932 u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z6977,(R u65 Z19 65)⟩,⟨Z579,(R (R Z4534 u32 32) u48 48),Z7533,Z579⟩,⟨Z1390,Z5252,Z1390,Z1390⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z6298 u80 80),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩⟩,⟨⟨(R u20 Z161 20),Z3645,Z7163,(R u20 Z161 20)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4803 u100 100),Z7688,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),Z5526,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),Z6470,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z340,Z3875,(R Z7297 u80 80),Z340⟩,⟨Z1095,Z4953,Z1095,Z1095⟩,⟨Z1834,(R (R Z5724 u32 32) u63 63),Z1834,Z1834⟩,⟨(R Z2783 u120 120),Z6682,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z478,(R Z4170 u48 48),(R Z7421 u80 80),Z478⟩,⟨(R u56 Z1211 56),(R Z5097 u48 48),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2071,Z6072,Z2071,Z2071⟩,⟨(R u124 Z3035 124),Z6819,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3472,Z7062,(R u1 Z36 1)⟩,⟨(R u108 Z611 108),(R Z4604 u48 48),Z7570,(R u108 Z611 108)⟩,⟨Z1411,Z5292,Z1411,Z1411⟩,⟨(R u109 Z2320 109),(R Z6332 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,(R Z7193 u80 80),(R u65 Z233 65)⟩,⟨(R u20 Z941 20),Z4832,Z7725,(R u20 Z941 20)⟩,⟨(R u93 Z1593 93),(R Z5558 u63 63),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z6510,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z362,(R Z4006 u32 32),Z7335,Z362⟩,⟨Z1134,Z4979,Z1134,Z1134⟩,⟨Z1945,(R Z5806 u63 63),Z1945,Z1945⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6752,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z501,(R Z4250 u63 63),(R Z7442 u80 80),Z501⟩,⟨(R u29 Z1255 29),(R Z5128 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2146,Z6126,Z2146,Z2146⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6842,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,Z7084,(R u65 Z68 65)⟩,⟨Z715,Z4736,Z7624,Z715⟩,⟨(R u124 Z1458 124),(R Z5438 u48 48),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2357 109),Z6378,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z277,Z3738,Z7232,Z277⟩,⟨(R u20 Z994 20),Z4869,Z7770,(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5611 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),Z6552,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z386,(R Z4078 u32 32),Z7362,Z386⟩,⟨Z1158,(R Z5006 u32 32),Z1158,Z1158⟩,⟨Z1968,Z5980,Z1968,Z1968⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6773,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z533,Z4396,(R Z7474 u80 80),Z533⟩,⟨Z1328,Z5159,Z1328,Z1328⟩,⟨Z2189,(R Z6174 u80 80),Z2189,Z2189⟩,⟨Z3323,Z6869,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,Z7113,(R u65 Z115 65)⟩,⟨(R Z771 u80 80),(R Z4757 u32 32),Z7654,(R Z771 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5476 u48 48),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 Z2472 108),Z6428,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z296,Z3842,Z7260,Z296⟩,⟨(R u20 Z1010 20),Z4912,Z7833,(R u20 Z1010 20)⟩,⟨(R u39 Z1770 39),(R Z5663 u100 100),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2681,Z6614,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z421 1),Z4132,(R Z7401 u80 80),(R u1 Z421 1)⟩,⟨Z1182,Z5058,Z1182,Z1182⟩,⟨(R u39 Z1998 39),Z6016,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2970 u60 60),Z6794,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z557,Z4487,Z7503,Z557⟩,⟨Z1358,Z5223,Z1358,Z1358⟩,⟨(R u108 Z2225 108),Z6241,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3378,(R Z6936 u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,Z7010,(R u65 Z23 65)⟩,⟨(R Z588 u44 44),(R (R Z4551 u32 32) u63 63),Z7540,(R Z588 u44 44)⟩,⟨Z1394,(R Z5259 u32 32),Z1394,Z1394⟩,⟨(R u45 Z2302 45),(R Z6306 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3653,Z7176,(R Z188 u84 84)⟩,⟨Z883,(R Z4812 u63 63),Z7693,Z883⟩,⟨(R u93 Z1534 93),(R Z5533 u32 32),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),Z6478,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3879,(R Z7302 u80 80),(R Z349 u103 103)⟩,⟨Z1111,Z4957,Z1111,Z1111⟩,⟨Z1871,(R (R Z5738 u32 32) u48 48),Z1871,Z1871⟩,⟨Z2787,Z6719,Z2787,Z2787⟩⟩,⟨⟨Z483,(R Z4187 u63 63),(R Z7426 u80 80),Z483⟩,⟨(R u56 (R u20 Z1220 20) 56),(R Z5105 u100 100),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6086,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z3080 124),Z6824,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R Z7070 u80 80),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4655 u48 48),Z7576,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1416,(R Z5302 u63 63),Z1416,Z1416⟩,⟨(R u109 Z2324 109),(R Z6342 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z249,Z3710,(R Z7198 u80 80),Z249⟩,⟨Z962,Z4840,Z7738,Z962⟩,⟨Z1643,(R Z5572 u48 48),Z1643,Z1643⟩,⟨(R u113 Z2552 113),Z6518,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z367,Z4016,Z7340,Z367⟩,⟨Z1139,Z4985,Z1139,Z1139⟩,⟨Z1951,(R (R Z5856 u48 48) u63 63),Z1951,Z1951⟩,⟨(R u56 Z2846 56),Z6756,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z506,Z4316,(R Z7448 u80 80),Z506⟩,⟨(R u93 Z1292 93),(R (R Z5138 u32 32) u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2158 u44 44),Z6134,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6846,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨Z87,Z3543,Z7089,Z87⟩,⟨(R Z721 u80 80),(R Z4740 u32 32),Z7635,(R Z721 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5454 u32 32) u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2364 109),Z6401,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z284,Z3763,Z7238,Z284⟩,⟨(R u20 Z998 20),Z4883,Z7774,(R u20 Z998 20)⟩,⟨Z1723,Z5619,Z1723,Z1723⟩,⟨(R u113 Z2603 113),Z6578,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z395,(R Z4084 u100 100),Z7368,Z395⟩,⟨Z1167,(R Z5015 u100 100),Z1167,Z1167⟩,⟨Z1973,Z5988,Z1973,Z1973⟩,⟨(R u49 Z2895 49),(R Z6780 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z539,(R Z4420 u63 63),(R Z7481 u80 80),Z539⟩,⟨Z1335,(R Z5177 u63 63),Z1335,Z1335⟩,⟨Z2209,Z6194,Z2209,Z2209⟩,⟨Z3328,Z6874,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,Z7131,(R u65 Z125 65)⟩,⟨Z776,Z4762,Z7658,Z776⟩,⟨(R u93 Z1496 93),(R Z5498 u63 63),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2493 49),Z6436,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z300,Z3849,Z7267,Z300⟩,⟨(R u29 Z1044 29),(R Z4920 u63 63),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5674,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2719 113),Z6624,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4146 u32 32),(R Z7406 u80 80),(R u65 Z446 65)⟩,⟨Z1195,Z5064,Z1195,Z1195⟩,⟨(R u39 Z2002 39),Z6036,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2997 u126 126),Z6800,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z562,(R Z4511 u63 63),Z7509,Z562⟩,⟨Z1369,Z5229,Z1369,Z1369⟩,⟨Z2235,Z6250,Z2235,Z2235⟩,⟨Z3393,(R Z6942 u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,Z7027,(R u65 Z27 65)⟩,⟨Z594,(R Z4567 u100 100),Z7544,Z594⟩,⟨Z1402,(R (R Z5267 u32 32) u63 63),Z1402,Z1402⟩,⟨(R u45 Z2310 45),(R Z6314 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3674,Z7182,(R (R Z192 u84 84) u100 100)⟩,⟨Z927,Z4817,Z7701,Z927⟩,⟨(R u29 Z1567 29),(R (R Z5541 u32 32) u63 63),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z6486,Z2522,Z2522⟩⟩,⟨⟨Z353,Z3980,Z7310,Z353⟩,⟨Z1119,Z4966,Z1119,Z1119⟩,⟨(R u109 Z1917 109),(R (R Z5760 u63 63) u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2828,Z6732,Z2828,Z2828⟩⟩,⟨⟨Z489,(R Z4210 u32 32),(R Z7432 u80 80),Z489⟩,⟨Z1241,(R Z5110 u48 48),Z1241,Z1241⟩,⟨(R u109 Z2110 109),(R Z6110 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3087 124),Z6830,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R Z7074 u80 80),(R u1 Z44 1)⟩,⟨Z671,(R Z4675 u48 48),Z7591,Z671⟩,⟨Z1442,Z5422,Z1442,Z1442⟩,⟨Z2329,Z6356,Z2329,Z2329⟩⟩,⟨⟨Z263,Z3716,Z7206,Z263⟩,⟨(R Z984 u84 84),(R Z4850 u32 32),Z7744,(R Z984 u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5593 u48 48),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2556 113),Z6528,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z374,(R Z4032 u48 48),Z7347,Z374⟩,⟨Z1143,(R Z4992 u100 100),Z1143,Z1143⟩,⟨Z1957,Z5962,Z1957,Z1957⟩,⟨(R u56 Z2850 56),Z6761,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z510,Z4334,(R Z7455 u80 80),Z510⟩,⟨Z1307,(R (R Z5143 u32 32) u48 48),Z1307,Z1307⟩,⟨Z2171,Z6146,Z2171,Z2171⟩,⟨(R Z3260 u128 128),Z6852,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3568,Z7095,(R u1 Z91 1)⟩,⟨Z730,Z4745,Z7641,Z730⟩,⟨(R u93 Z1484 93),(R (R Z5459 u32 32) u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6408,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z288,Z3773,Z7245,Z288⟩,⟨(R u20 Z1002 20),(R (R Z4897 u48 48) u63 63),Z7787,(R u20 Z1002 20)⟩,⟨Z1755,(R Z5638 u48 48),Z1755,Z1755⟩,⟨(R u113 Z2613 113),Z6586,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z402,Z4095,Z7375,Z402⟩,⟨Z1172,Z5023,Z1172,Z1172⟩,⟨(R u39 Z1978 39),Z5996,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2933 113),(R Z6784 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z544,Z4434,Z7490,Z544⟩,⟨Z1347,Z5208,Z1347,Z1347⟩,⟨(R Z2214 u44 44),Z6204,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3339,Z6887,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,Z7140,(R u65 Z129 65)⟩,⟨Z788,(R Z4773 u32 32),Z7665,Z788⟩,⟨Z1500,Z5512,Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z6450,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3855,Z7279,(R u39 Z315 39)⟩,⟨(R u29 Z1057 29),(R Z4926 u32 32),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1819,(R (R Z5701 u48 48) u63 63),Z1819,Z1819⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6660,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z459,(R Z4151 u100 100),(R Z7411 u80 80),Z459⟩,⟨Z1199,(R Z5072 u63 63),Z1199,Z1199⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6052,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z3023 u60 60),Z6807,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z566,(R Z4520 u32 32),Z7516,Z566⟩,⟨Z1381,(R Z5236 u32 32),Z1381,Z1381⟩,⟨(R u108 Z2272 108),Z6260,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3417,Z6949,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3430,Z6959,(R u1 Z14 1)⟩,⟨Z573,(R Z4531 u32 32),Z7525,Z573⟩,⟨Z1386,(R Z5248 u100 100),Z1386,Z1386⟩,⟨(R u108 Z2281 108),Z6278,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨(R u20 Z158 20),Z3641,Z7158,(R u20 Z158 20)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4779 u48 48),Z7678,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5521 u32 32),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2510 113),Z6460,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z331,Z3868,(R Z7294 u80 80),Z331⟩,⟨(R u93 Z1082 93),(R Z4932 u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,(R (R (R Z5716 u32 32) u63 63) u100 100),Z1828,Z1828⟩,⟨Z2779,Z6674,Z2779,Z2779⟩⟩,⟨⟨Z472,Z4167,(R Z7418 u80 80),Z472⟩,⟨(R u56 Z1205 56),Z5093,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2042 56),Z6066,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3031 124),Z6814,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,Z7057,(R u65 Z32 65)⟩,⟨Z605,Z4597,Z7558,Z605⟩,⟨Z1408,(R (R Z5276 u63 63) u100 100),Z1408,Z1408⟩,⟨(R u109 Z2317 109),(R Z6328 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3682,(R Z7190 u80 80),(R u65 Z221 65)⟩,⟨(R Z933 u84 84),(R Z4828 u100 100),Z7718,(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z5550 u63 63) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z6500,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z358,Z3996,Z7327,Z358⟩,⟨Z1128,Z4973,Z1128,Z1128⟩,⟨Z1937,(R (R Z5778 u63 63) u100 100),Z1937,Z1937⟩,⟨(R (R Z2837 u103 103) u120 120),Z6748,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z497,Z4231,(R Z7439 u80 80),Z497⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5122 u48 48),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2133,Z6120,Z2133,Z2133⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6836,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R Z7080 u80 80),(R u65 Z65 65)⟩,⟨Z695,(R (R Z4708 u48 48) u63 63),Z7618,Z695⟩,⟨Z1451,(R Z5432 u32 32),Z1451,Z1451⟩,⟨(R u45 Z2338 45),Z6368,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z273,Z3733,Z7224,Z273⟩,⟨(R u20 Z991 20),(R Z4861 u100 100),Z7757,(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5607 u32 32) u63 63),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z6546,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z382,Z4052,Z7356,Z382⟩,⟨Z1148,(R (R Z5002 u32 32) u100 100),Z1148,Z1148⟩,⟨Z1964,(R Z5972 u80 80),Z1964,Z1964⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6769,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z519,Z4370,(R Z7463 u80 80),Z519⟩,⟨Z1322,(R (R Z5152 u48 48) u100 100),Z1322,Z1322⟩,⟨Z2180,Z6156,Z2180,Z2180⟩,⟨Z3319,Z6859,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,Z7109,(R u1 Z102 1)⟩,⟨Z748,Z4754,Z7648,Z748⟩,⟨(R u93 Z1489 93),(R (R Z5472 u63 63) u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),Z6418,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z293,Z3829,Z7253,Z293⟩,⟨(R u20 Z1007 20),Z4909,Z7808,(R u20 Z1007 20)⟩,⟨(R Z1762 u100 100),(R Z5657 u32 32),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2628,Z6608,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z408 1),(R Z4118 u63 63),(R Z7398 u80 80),(R u1 Z408 1)⟩,⟨Z1179,(R Z5042 u48 48),Z1179,Z1179⟩,⟨(R u39 Z1987 39),Z6010,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u62 Z2953 62),(R Z6790 u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z551,(R Z4452 u48 48),Z7498,Z551⟩,⟨Z1355,Z5216,Z1355,Z1355⟩,⟨(R u108 Z2222 108),(R Z6234 u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3373,(R Z6933 u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3436,Z6978,(R u65 Z20 65)⟩,⟨Z582,(R (R Z4535 u32 32) u48 48),Z7534,Z582⟩,⟨Z1391,(R Z5253 u48 48),Z1391,Z1391⟩,⟨(R u45 Z2297 45),(R Z6300 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z163,Z3647,Z7165,Z163⟩,⟨(R u113 (R u65 Z872 65) 113),Z4804,Z7689,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),(R Z5527 u48 48),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),Z6472,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z343,Z3876,(R Z7298 u80 80),Z343⟩,⟨Z1101,Z4954,Z1101,Z1101⟩,⟨Z1837,(R Z5732 u32 32),Z1837,Z1837⟩,⟨(R (R Z2784 u120 120) u126 126),Z6684,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z480,(R Z4171 u48 48),(R Z7423 u80 80),Z480⟩,⟨(R u20 Z1213 20),(R Z5101 u63 63),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6078,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z3038,Z6820,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,Z7064,(R u1 Z37 1)⟩,⟨(R Z612 u80 80),(R Z4619 u63 63),Z7572,(R Z612 u80 80)⟩,⟨Z1412,(R Z5293 u48 48),Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R Z6334 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3688,(R Z7194 u80 80),(R u65 Z239 65)⟩,⟨(R u20 Z942 20),(R Z4833 u48 48),Z7733,(R u20 Z942 20)⟩,⟨(R u93 Z1594 93),Z5566,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),Z6512,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z364,(R Z4008 u32 32),Z7337,Z364⟩,⟨Z1135,(R Z4980 u32 32),Z1135,Z1135⟩,⟨Z1946,(R (R Z5810 u48 48) u63 63),Z1946,Z1946⟩,⟨(R u56 Z2843 56),Z6753,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z502,(R Z4251 u63 63),(R Z7444 u80 80),Z502⟩,⟨(R u93 Z1281 93),Z5132,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2154,Z6128,Z2154,Z2154⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6843,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3539,Z7085,(R u65 Z69 65)⟩,⟨(R Z718 u80 80),Z4737,Z7625,(R Z718 u80 80)⟩,⟨(R Z1460 u84 84),(R Z5444 u100 100),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2359 109),Z6382,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z281,Z3739,Z7233,Z281⟩,⟨(R u20 Z995 20),Z4870,Z7771,(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5612 u48 48) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z6554,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z389,(R Z4079 u32 32),Z7364,Z389⟩,⟨Z1160,(R (R Z5007 u32 32) u48 48),Z1160,Z1160⟩,⟨Z1969,Z5982,Z1969,Z1969⟩,⟨(R u56 Z2859 56),Z6774,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z534,(R Z4403 u48 48),(R Z7475 u80 80),Z534⟩,⟨Z1329,(R Z5160 u48 48),Z1329,Z1329⟩,⟨Z2203,Z6182,Z2203,Z2203⟩,⟨Z3325,Z6870,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,Z7114,(R u65 Z116 65)⟩,⟨(R Z772 u80 80),(R Z4758 u100 100),Z7655,(R Z772 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5480 u63 63),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6430,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z297,Z3845,Z7261,Z297⟩,⟨(R u20 Z1014 20),Z4914,Z7835,(R u20 Z1014 20)⟩,⟨Z1774,(R Z5666 u100 100),Z1774,Z1774⟩,⟨(R u49 Z2682 49),Z6616,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4134,(R Z7402 u80 80),(R u65 Z434 65)⟩,⟨Z1184,Z5059,Z1184,Z1184⟩,⟨(R u39 Z1999 39),Z6020,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2976 124),Z6795,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z559,(R Z4495 u48 48),Z7504,Z559⟩,⟨Z1359,(R Z5224 u32 32),Z1359,Z1359⟩,⟨Z2229,Z6242,Z2229,Z2229⟩,⟨Z3382,(R Z6938 u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,Z7011,(R u65 Z24 65)⟩,⟨(R Z590 u44 44),(R Z4556 u100 100),Z7541,(R Z590 u44 44)⟩,⟨Z1395,(R Z5261 u32 32),Z1395,Z1395⟩,⟨(R u45 Z2303 45),(R Z6308 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z189 u100 100),Z3656,Z7177,(R Z189 u100 100)⟩,⟨(R u20 Z894 20),Z4814,Z7697,(R u20 Z894 20)⟩,⟨(R Z1552 u126 126),(R Z5535 u32 32),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2518 113),Z6480,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3881,(R Z7303 u80 80),(R Z350 u103 103)⟩,⟨Z1114,Z4960,Z1114,Z1114⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5742 u32 32) u63 63),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6722,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z485,Z4195,(R Z7428 u80 80),Z485⟩,⟨Z1229,Z5106,Z1229,Z1229⟩,⟨(R (R Z2082 u100 100) u120 120),Z6088,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6825,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3508,(R Z7071 u80 80),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4656 u48 48),Z7580,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1421 20),(R (R Z5306 u48 48) u63 63),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2325 109),(R Z6344 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z258,Z3712,(R Z7199 u80 80),Z258⟩,⟨Z979,Z4843,Z7739,Z979⟩,⟨(R Z1653 u80 80),(R Z5576 u63 63),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2553 113),Z6520,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z368,Z4026,Z7341,Z368⟩,⟨Z1140,(R Z4986 u48 48),Z1140,Z1140⟩,⟨Z1953,Z5954,Z1953,Z1953⟩,⟨(R u56 Z2847 56),Z6758,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z507,(R Z4326 u32 32),(R Z7449 u80 80),Z507⟩,⟨(R u93 Z1293 93),(R Z5139 u32 32),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2159 u44 44),Z6136,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3255,Z6848,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z88,Z3563,Z7090,Z88⟩,⟨Z722,(R Z4741 u100 100),Z7637,Z722⟩,⟨(R u29 Z1474 29),(R Z5455 u32 32),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,Z6402,Z2382,Z2382⟩⟩,⟨⟨Z285,Z3765,Z7239,Z285⟩,⟨(R u20 Z999 20),(R Z4884 u48 48),Z7782,(R u20 Z999 20)⟩,⟨Z1735,(R Z5620 u48 48),Z1735,Z1735⟩,⟨(R u113 Z2604 113),Z6580,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z398,Z4086,Z7371,Z398⟩,⟨Z1169,(R (R Z5016 u48 48) u100 100),Z1169,Z1169⟩,⟨Z1974,Z5990,Z1974,Z1974⟩,⟨(R u49 Z2901 49),(R Z6781 u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z541,(R Z4426 u32 32),(R Z7484 u80 80),Z541⟩,⟨Z1336,(R Z5178 u48 48),Z1336,Z1336⟩,⟨(R Z2210 u44 44),Z6198,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,Z6875,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z7132,(R u65 Z126 65)⟩,⟨Z778,(R Z4763 u48 48),Z7661,Z778⟩,⟨(R u93 Z1497 93),(R (R Z5502 u48 48) u63 63),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),Z6438,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z308,Z3850,Z7268,Z308⟩,⟨(R u29 Z1050 29),Z4922,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5687,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2720 113),Z6654,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4147 u32 32),(R Z7407 u80 80),(R u65 Z447 65)⟩,⟨Z1196,Z5066,Z1196,Z1196⟩,⟨(R u39 Z2003 39),(R Z6042 u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2999,Z6801,Z2999,Z2999⟩⟩,⟨⟨Z563,(R (R Z4513 u32 32) u100 100),Z7510,Z563⟩,⟨Z1370,(R Z5230 u48 48),Z1370,Z1370⟩,⟨Z2241,Z6254,Z2241,Z2241⟩,⟨Z3394,(R Z6944 u80 80),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,Z7029,(R u65 Z28 65)⟩,⟨(R u108 Z595 108),(R (R Z4572 u48 48) u100 100),Z7552,(R u108 Z595 108)⟩,⟨Z1403,(R Z5268 u100 100),Z1403,Z1403⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6316 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3675,Z7183,(R (R Z193 u84 84) u100 100)⟩,⟨Z928,Z4820,Z7706,Z928⟩,⟨(R u93 Z1580 93),(R Z5542 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),Z6488,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z354,Z3982,Z7311,Z354⟩,⟨Z1121,Z4967,Z1121,Z1121⟩,⟨(R Z1920 u103 103),(R Z5768 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2831,(R Z6733 u80 80),Z2831,Z2831⟩⟩,⟨⟨Z491,(R Z4211 u32 32),(R Z7434 u80 80),Z491⟩,⟨(R Z1248 u84 84),(R Z5114 u63 63),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 Z2116 109),(R Z6112 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6831,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,(R Z7076 u80 80),(R u1 Z45 1)⟩,⟨Z682,(R Z4676 u48 48),Z7592,Z682⟩,⟨(R u124 Z1443 124),Z5424,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2334 45),Z6358,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z267,Z3718,Z7207,Z267⟩,⟨(R Z985 u84 84),(R Z4852 u32 32),Z7745,(R Z985 u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5598 u32 32) u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2557 113),Z6534,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z377,(R Z4046 u63 63),Z7348,Z377⟩,⟨Z1144,Z4993,Z1144,Z1144⟩,⟨Z1960,Z5964,Z1960,Z1960⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6762,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z511,Z4336,(R Z7456 u80 80),Z511⟩,⟨Z1309,(R (R Z5147 u32 32) u63 63),Z1309,Z1309⟩,⟨(R u108 Z2175 108),Z6148,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3261 u128 128),Z6853,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3569,Z7096,(R u1 Z92 1)⟩,⟨Z741,(R Z4746 u48 48),Z7643,Z741⟩,⟨(R u93 Z1485 93),(R (R Z5463 u32 32) u63 63),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z6410,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z289,Z3774,Z7248,Z289⟩,⟨(R u20 Z1003 20),Z4904,Z7789,(R u20 Z1003 20)⟩,⟨Z1757,(R Z5642 u63 63),Z1757,Z1757⟩,⟨(R u113 Z2614 113),Z6588,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4099,Z7383,(R Z403 u80 80)⟩,⟨Z1173,(R Z5024 u48 48),Z1173,Z1173⟩,⟨(R u39 Z1981 39),Z5998,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2934 113),(R Z6785 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z545,Z4442,Z7492,Z545⟩,⟨Z1348,(R Z5211 u32 32),Z1348,Z1348⟩,⟨(R u108 Z2217 108),Z6210,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3351,(R Z6902 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,Z7146,(R u65 Z130 65)⟩,⟨(R Z798 u32 32),(R Z4774 u100 100),Z7673,(R Z798 u32 32)⟩,⟨(R u29 Z1505 29),Z5514,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6452,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3856,Z7281,(R u39 Z320 39)⟩,⟨Z1065,(R Z4927 u100 100),Z1065,Z1065⟩,⟨Z1821,(R (R Z5708 u32 32) u100 100),Z1821,Z1821⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6662,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z460,(R Z4152 u100 100),(R Z7412 u80 80),Z460⟩,⟨Z1200,Z5089,Z1200,Z1200⟩,⟨(R u39 Z2034 39),Z6054,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z3025 u63 63),Z6809,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z567,(R Z4526 u32 32),Z7517,Z567⟩,⟨Z1382,(R Z5237 u100 100),Z1382,Z1382⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6270,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3420,Z6950,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39385 ok39385)
