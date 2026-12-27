import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s26519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 10330573028832560988168) (lf 8264843985735028801552) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094009373) (lf 8264961099116549947444) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 134153707094086) (lf 1810525) (lf 1810525))) (node (node (lf 13356032135) (lf 774708756306296856) (lf 13356032135) (lf 13356032135)) (node (lf 15369347237) (lf 7084261376612771282968) (lf 15369347237) (lf 15369347237)) (node (lf 98530627489893313900199942) (lf 140747891343368) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15638241445)) (node (node (lf 7527046286980976582794) (lf 783720896249823267) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 96218744414351) (lf 7822203199355556839452) (lf 96218744414351) (lf 96218744414351)) (node (lf 647241) (lf 891802896575283236) (lf 647241) (lf 647241)) (lf 16577781975)) (node (node (lf 99516339626131) (lf 107215269249088) (lf 99516339626131) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 6715398563727063498796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 90169349013516) (lf 119311441748119) (lf 119311441748119)) (lf 3162391))) (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 972878684850651272) (lf 7822194185559232315408) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309023) (lf 8265006136212335362102) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 17181884534) (lf 6510338135) (lf 6510338135))) (node (node (lf 9731907717) (lf 1008889885857701912) (lf 9731907717) (lf 9731907717)) (node (lf 15503515783) (lf 7895990173451506008088) (lf 15503515783) (lf 15503515783)) (node (lf 48933166964745) (lf 698140415144149006) (lf 48933166964745) (lf 48933166964745)) (lf 16040911047)) (node (node (lf 96217938911371) (lf 1008900885470511148) (lf 96217938911371) (lf 96217938911371)) (node (lf 385041) (lf 918820091125661724) (lf 385041) (lf 385041)) (node (lf 14295916691) (lf 891813891691561016) (lf 14295916691) (lf 14295916691)) (lf 17248919773)) (node (node (lf 7822230218758660702340) (lf 954873085252239432) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 7527136367765052981292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1071946880797409294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522847))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 121506572181645) (lf 7084369458605781860368) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151800) (lf 954868679756595264) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 141302345474265)) (node (node (lf 11476787339) (lf 89620667285532) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279761125512) (lf 7822320290746845429784) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044945627757707400) (lf 127553751908372) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906726093)) (node (node (lf 1140957193) (lf 1008901980485435427) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 7895981169550786134046) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 127556637646918) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140753999085758)) (node (node (lf 87421443301511) (lf 117660831105102) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526455) (lf 8265105209906579554348) (lf 12953526455) (lf 12953526455)) (node (lf 5973286937) (lf 17181098006) (lf 5973286937) (lf 5973286937)) (lf 3391797))) (node (node (node (lf 4764803079) (lf 819744752043212816) (lf 4764803079) (lf 4764803079)) (node (lf 999903581552459926) (lf 8265060158517142978576) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115941660810297348) (lf 8265096220299510841420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1990887)) (node (node (lf 95118293049483) (lf 878301993499017246) (lf 95118293049483) (lf 95118293049483)) (node (lf 95119232770189) (lf 711654508266242076) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 13288562758) (lf 130305886822541) (lf 130305886822541)) (lf 2007157)) (node (node (lf 12013723795) (lf 864791188308672547) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 7527136360068471586846) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 6124994647185017716744) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178761)) (node (node (lf 7896026202252887867526) (lf 7379382255796850196496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 8265006131814288850990) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 107764488110136) (lf 778323) (lf 778323)) (lf 3408193)))) (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 101715094462601) (lf 7084261372214724771856) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581245) (lf 7527172400960118521908) (lf 1581245) (lf 1581245)) (node (lf 6241820749) (lf 15839461464) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760533807327459983364) (lf 819738699561877528) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 6420241640352802766872) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 10403020812) (lf 118210990497927) (lf 118210990497927)) (lf 16443547845)) (node (node (lf 25840603766799) (lf 819749701120606252) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 8264952078723155656732) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510190665) (lf 1098968479434702884) (lf 6510190665) (lf 6510190665)) (lf 7986913369)) (node (node (lf 99516339658901) (lf 963875884313002048) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669491) (lf 7895990184446622285868) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 108861046964236) (lf 119311441649815) (lf 119311441649815)) (lf 3375385))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 221195) (lf 7084333429808762830864) (lf 221195) (lf 221195)) (node (lf 12953575583) (lf 7896125297933001785398) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 1153040265150922822) (lf 6376054815) (lf 6376054815))) (node (node (lf 13490004101) (lf 878288799225069596) (lf 13490004101) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 8264952076524132401176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286921) (lf 828747553117241358) (lf 5973286921) (lf 5973286921)) (lf 15503777959)) (node (node (lf 783705509597364358) (lf 878300895061114926) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 532497) (lf 954848888547295260) (lf 532497) (lf 532497)) (node (lf 8929188018558074372242) (lf 891820486613844036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140753864851676)) (node (node (lf 30238650343447) (lf 112161125417036) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 8265006130714777223212) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603545) (lf 134150351650836) (lf 48934106603545) (lf 48934106603545)) (lf 3260709))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 990895282651873420) (lf 8264961079325340647440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 565315) (lf 8265096213702441074752) (lf 565315) (lf 565315)) (lf 140752589652184)) (node (node (lf 24740957888523) (lf 963856087936163868) (lf 24740957888523) (lf 24740957888523)) (node (lf 3154485291) (lf 8265060162915189489688) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 747682760361295894) (lf 5302231115) (lf 5302231115)) (lf 15906676909)) (node (node (lf 79724123619464) (lf 819754092724666420) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987297813) (lf 7527055295275178770462) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 140750777180230) (lf 134705007239381) (lf 134705007239381)) (lf 2105569)) (node (node (lf 118207768879239) (lf 963886874261880899) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 7084369475098456277038) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509721) (lf 91270471270436) (lf 123709622509721) (lf 123709622509721)) (lf 3359031))) (node (node (node (lf 2617434119) (lf 878307490117713936) (lf 2617434119) (lf 2617434119)) (node (lf 319523) (lf 8265096187314162008080) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 698134917183275016) (lf 117111478853765) (lf 117111478853765)) (lf 1925315)) (node (node (lf 95117487743109) (lf 900827138461597726) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 6641602571436743295004) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 1900667) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 134706483601589)) (node (node (lf 29139004465171) (lf 100060793167926) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 8265006123018195828766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 101164197019656) (lf 65426915254343) (lf 65426915254343)) (lf 3293449)) (node (node (lf 13745439023113) (lf 7895891089861657165840) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 7896125293534955274286) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 15973417016) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 1138821) (lf 1138821)) (node (lf 119307280490633) (lf 8264852992934283558928) (lf 119307280490633) (lf 119307280490633)) (node (lf 12684992669) (lf 8265060178308352278580) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 17181638744) (lf 15101304989) (lf 15101304989))) (node (node (lf 9740205143287027277828) (lf 878307490654584856) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 10846928735012479320070) (lf 774702704026288152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 828747552983023628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986798663)) (node (node (lf 43432789794827) (lf 900814488306475052) (lf 43432789794827) (lf 43432789794827)) (node (lf 1071961176664260750) (lf 8264961085922410414108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 630801) (lf 891803996086911014) (lf 630801) (lf 630801)) (lf 206716105818200)) (node (node (lf 117110136316053) (lf 1008911876090257472) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 810742496161595436) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 82472901722126) (lf 135804116164759) (lf 135804116164759)) (lf 3522841))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 1269899) (lf 7822203192758487072784) (lf 1269899) (lf 1269899)) (node (lf 1564855) (lf 8265105215404137693238) (lf 1564855) (lf 1564855)) (lf 15101321375)) (node (node (lf 13490135177) (lf 878297595318222876) (lf 13490135177) (lf 13490135177)) (node (lf 15637733513) (lf 7896026202248525037592) (lf 15637733513) (lf 15637733513)) (node (lf 128107668906183) (lf 130852286742542) (lf 128107668906183) (lf 128107668906183)) (lf 128108541542600)) (node (node (lf 1187857) (lf 878301994572759086) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 8265096193911231774748) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 127556503167044) (lf 48933972254741) (lf 48933972254741)) (lf 134156258083004)) (node (node (lf 47830836371475) (lf 954875284275494988) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542169) (lf 7822338316140471222316) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973401625) (lf 91269531746326) (lf 5973401625) (lf 5973401625)) (lf 3211559))) (node (node (node (lf 11074183301) (lf 711647910458277904) (lf 11074183301) (lf 11074183301)) (node (lf 10551960965571011592206) (lf 7896071233846752313360) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 963880277192065096) (lf 1614019) (lf 1614019)) (lf 942147)) (node (node (lf 42334217707533) (lf 774708756708950046) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452171) (lf 7896161310237346398232) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 11007123492) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040911023)) (node (node (lf 9731948680) (lf 900827139937992756) (lf 9731948680) (lf 9731948680)) (node (lf 93091568025198314593222676) (lf 8264925058224903012382) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 130856380489816) (lf 134704738771093) (lf 134704738771093)) (lf 3195139)) (node (node (lf 118209782145171) (lf 1008923977362178134) (lf 118209782145171) (lf 118209782145171)) (node (lf 516157) (lf 7822239238048180518958) (lf 516157) (lf 516157)) (node (lf 123709622395033) (lf 134151425392676) (lf 123709622395033) (lf 123709622395033)) (lf 3522871))) (node (node (node (lf 10134560903) (lf 107212048023568) (lf 10134560903) (lf 10134560903)) (node (lf 1400995) (lf 6420169582758764707864) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 738675560167014408) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1597603)) (node (node (lf 112711552868493) (lf 86866653634590) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062952877763674252) (lf 774704903049543708) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5302181903) (lf 16375832692) (lf 5302181903) (lf 5302181903)) (lf 134705544077493)) (node (node (lf 46732801155093) (lf 1008906378532118582) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 7822338308443889827870) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 135249057988616) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195149)) (node (node (lf 48929945346057) (lf 6420169578360718196752) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466523) (lf 1008901980485697582) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 108864805060676) (lf 1810587) (lf 1810587)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 972861642219094152) (lf 7084324422609508073488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592311) (lf 7527136373262611120182) (lf 4362592311) (lf 4362592311)) (node (lf 1810637) (lf 16510730358) (lf 1810637) (lf 1810637))) (node (node (lf 10268778631) (lf 107212584894488) (lf 10268778631) (lf 10268778631)) (node (lf 11745419399) (lf 6715398552731947221016) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964805) (lf 127553751842828) (lf 48933166964805) (lf 48933166964805)) (lf 16577798375)) (node (node (lf 96216999387275) (lf 94568939372588) (lf 96216999387275) (lf 96216999387275)) (node (lf 3154485265) (lf 7896071240443822080028) (lf 3154485265) (lf 3154485265)) (node (lf 1728595) (lf 1098969578946330662) (lf 1728595) (lf 1728595)) (lf 206715971371064)) (node (node (lf 117110136283269) (lf 918844288233209928) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 7527091331768779194412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 134149948997646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3522845))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 10478164998020038606868) (lf 7527082309176361648144) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581121) (lf 918839882334961728) (lf 1581121) (lf 1581121)) (lf 1843297)) (node (node (lf 80396297311661228071944203) (lf 864780749122306076) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15637880969) (lf 7822284261949826400280) (lf 15637880969) (lf 15637880969)) (node (lf 119310502109321) (lf 828747553519894548) (lf 119310502109321) (lf 119310502109321)) (lf 15906726059)) (node (node (lf 1140973577) (lf 918829992434565166) (lf 1140973577) (lf 1140973577)) (node (lf 12282388627) (lf 7084324430306089467934) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 140750642249755) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248936159)) (node (node (lf 84023517546404981246148614) (lf 1008918479804039244) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511056563710617616408) (lf 963864884029276204) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 5973385289) (lf 15570485270) (lf 5973385289) (lf 5973385289)) (lf 3359023))) (node (node (node (lf 1105927) (lf 878296495001272336) (lf 1105927) (lf 1105927)) (node (lf 105014031999119) (lf 8265042144118633463824) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 954875276826361932) (lf 1613893) (lf 1613893)) (lf 1990885)) (node (node (lf 81000834017446539126980612) (lf 878297595452440606) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020251173) (lf 6420178592157042720796) (lf 3020251173) (lf 3020251173)) (node (lf 130305886871749) (lf 12349038648) (lf 130305886871749) (lf 130305886871749)) (lf 16443662515)) (node (node (lf 3422740499) (lf 954862082686738484) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573477) (lf 7084369466302363254814) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 135255500480630) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3350935)) (node (node (lf 118209782145159) (lf 6420151563962208682000) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 7527136368864564609070) (lf 516147) (lf 516147)) (node (lf 1008925627771322520) (lf 15973269542) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3440955))) (node (node (node (lf 11208351879) (lf 1008885487811190800) (lf 11208351879) (lf 11208351879)) (node (lf 10773348923200854310916) (lf 702645109988229144) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 127553751810056) (lf 1630279) (lf 1630279)) (lf 6778560549)) (node (node (lf 112711552966797) (lf 963877533244899358) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 6715398554930970476572) (lf 3154468903) (lf 3154468903)) (node (lf 6510207053) (lf 2097275) (lf 6510207053) (lf 6510207053)) (lf 7986667575)) (node (node (lf 83418980840614172431630340) (lf 918839882200645667) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 963857187447881758) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215052822) (lf 1044953869933281288) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3490067)) (node (node (lf 48932092846101) (lf 7379400270195359711248) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575917) (lf 7084369478396991160372) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 17181474884) (lf 1728715) (lf 1728715)) (lf 3342663))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 548869) (lf 548869)) (node (lf 10330573028832560971784) (lf 6346391609265000529936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559221) (lf 7527136372163099492404) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 135253218738246) (lf 6510321749) (lf 6510321749))) (node (node (lf 7305658333200028598407) (lf 810737553325326360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148056197) (lf 7526983234382605828120) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 698136016963354636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443613413)) (node (node (lf 7527046286980775231620) (lf 783720904101576748) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384971431) (lf 8264925057125391384604) (lf 131403384971431) (lf 131403384971431)) (node (lf 794703) (lf 972867689868099620) (lf 794703) (lf 794703)) (lf 16577781943)) (node (node (lf 117108525670547) (lf 954868685058244672) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 7084333445201925619756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 91268860657676) (lf 122610110881991) (lf 122610110881991)) (lf 3211543))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 237595) (lf 7895981161854204739600) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 900819986267308086) (lf 4228243487) (lf 4228243487)) (node (lf 6510338127) (lf 1062968271663988792) (lf 6510338127) (lf 6510338127))) (node (node (lf 110510650499205) (lf 1008913529116033048) (lf 110510650499205) (lf 110510650499205)) (node (lf 100617059360903) (lf 8264925054926368129048) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973286981) (lf 10403037198) (lf 5973286981) (lf 5973286981)) (lf 16040911015)) (node (node (lf 96217938911367) (lf 1008900880973979692) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362444817) (lf 7822338307344378200092) (lf 4362444817) (lf 4362444817)) (node (lf 16309215443) (lf 972878684984377400) (lf 16309215443) (lf 16309215443)) (lf 17248919741)) (node (node (lf 7822230220957683957892) (lf 963880277192015939) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 864785691690139692) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 101165002326036) (lf 1777753) (lf 1777753)) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 846763051944411276) (lf 7527091316375616405520) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441922748) (lf 963875879145553984) (lf 140750441922748) (lf 140750441922748)) (lf 123709958095064)) (node (node (lf 13624270987) (lf 85767142006812) (lf 13624270987) (lf 13624270987)) (node (lf 127555698213000) (lf 8265042148516679974936) (lf 127555698213000) (lf 127555698213000)) (node (lf 8560262138234951729288) (lf 130852286791700) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726061)) (node (node (lf 139277) (lf 1008901984982138926) (lf 139277) (lf 139277)) (node (lf 31339638579221) (lf 8264916051025648255006) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771155) (lf 127556637384774) (lf 134704738771155) (lf 134704738771155)) (lf 140753998954686)) (node (node (lf 100615985504407) (lf 123156241842254) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719513) (lf 7527082325669036064814) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441764553) (lf 7305658333195195957270) (lf 119311441764553) (lf 119311441764553)) (lf 3424565))) (node (node (node (lf 1543626759) (lf 819734301515366416) (lf 1543626759) (lf 1543626759)) (node (lf 999903581552459918) (lf 954842291477528592) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111747322053) (lf 8265105227498765598796) (lf 117111747322053) (lf 117111747322053)) (lf 1892547)) (node (node (lf 112710479093899) (lf 864780749256523806) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739125925) (lf 7822131141761518780444) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464516) (lf 14496784472) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7852433461)) (node (node (lf 14161207443) (lf 864791194952532022) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 864777995108745246) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 7305586267904576503816) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 7896026205551489900678) (lf 7526956208386795044880) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548467) (lf 7896107279136445759534) (lf 1548467) (lf 1548467)) (node (lf 1007711) (lf 108863999754296) (lf 1007711) (lf 1007711)) (lf 3440961)))) (node (node (node (node (lf 548883) (lf 3408215) (lf 548883) (lf 548883)) (node (lf 119307280507017) (lf 7526983229984559317008) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058221) (lf 918833285265195060) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 15973679192) (lf 6241820701) (lf 6241820701))) (node (node (lf 9740205138888510980100) (lf 878301993096364056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 6715389545532692463640) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044231) (lf 9396248588) (lf 127008023044231) (lf 127008023044231)) (lf 16443547813)) (node (node (lf 43432789811215) (lf 878301994438541356) (lf 43432789811215) (lf 43432789811215)) (node (lf 855780147877691534) (lf 7084369465202851627036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 630857) (lf 140748495478820) (lf 630857) (lf 630857)) (lf 7986913337)) (node (node (lf 117108525703317) (lf 963875879145463872) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091735) (lf 8264925065921484406828) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 118756651761676) (lf 135804250415255) (lf 135804250415255)) (lf 3408153))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1286299) (lf 7379481334988652527632) (lf 1286299) (lf 1286299)) (node (lf 1581247) (lf 8265060179407863906358) (lf 1581247) (lf 1581247)) (node (lf 6375989279) (lf 1108013064970485830) (lf 6375989279) (lf 6375989279))) (node (node (lf 10268844169) (lf 774708756574732316) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 7084369463003828371480) (lf 11208532105) (lf 11208532105)) (node (lf 119310502125765) (lf 882790748645785614) (lf 119310502125765) (lf 119310502125765)) (lf 9076870068535266164902)) (node (node (lf 783713206245908618) (lf 819750793317302307) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1369129474180087824) (lf 963856087936253980) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1744981) (lf 972885282054144068) (lf 1744981) (lf 1744981)) (lf 140753864851644)) (node (node (lf 47830836387863) (lf 112155421147203) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 7527172396562072010796) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288983) (lf 135249863294996) (lf 6510288983) (lf 6510288983)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 878285499884830736) (lf 10000375941) (lf 10000375941)) (node (lf 8117414155484147122316) (lf 7527136352371890192400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 8265105220901695832128) (lf 581699) (lf 581699)) (lf 843877)) (node (node (lf 42333143932939) (lf 1008895937198424092) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745468587) (lf 954846689524039704) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 882790749182656534) (lf 15772262603) (lf 15772262603)) (lf 15906480301)) (node (node (lf 79724123619464) (lf 864790095440904244) (lf 79724123619464) (lf 79724123619464)) (node (lf 93089501971846011145191444) (lf 783713201815928862) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 140750776918086) (lf 121510599237781) (lf 121510599237781)) (lf 2105537)) (node (node (lf 118209782161559) (lf 1008922871206674499) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 7379517380278345973806) (lf 12416622745) (lf 12416622745)) (node (lf 119311441666201) (lf 118758262374436) (lf 119311441666201) (lf 119311441666201)) (lf 3408183))) (node (node (node (lf 4764917767) (lf 900827137522073616) (lf 4764917767) (lf 4764917767)) (node (lf 417827) (lf 8265105194513416765456) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 698139315229851656) (lf 125908377247941) (lf 125908377247941)) (lf 1925283)) (node (node (lf 112709673787525) (lf 918821190502998046) (lf 112709673787525) (lf 112709673787525)) (node (lf 846771849111306380) (lf 6715389547731715719196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 1933467) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547861)) (node (node (lf 46731190509587) (lf 107214598160438) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 900806792127774750) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 118756383326216) (lf 48934106488855) (lf 48934106488855)) (lf 3326217)) (node (node (lf 31337759301653) (lf 8264825971336519286800) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564843) (lf 8265060175009817395246) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 134152767569976) (lf 1827037) (lf 1827037)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 119309428007061) (lf 6420241635954756255760) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548461) (lf 1008905279020580916) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 16510681206) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432583) (lf 900803493190197272) (lf 84122371432583) (lf 84122371432583)) (node (lf 10847144907794593103878) (lf 7822194189957278826520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575395639430) (lf 882790748511567884) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986798631)) (node (node (lf 43433863667727) (lf 900827139401121836) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071961176664227982) (lf 7527136358968959959068) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794697) (lf 972868789379727398) (lf 794697) (lf 794697)) (lf 206716105818168)) (node (node (lf 99516339626117) (lf 1008913531800387648) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418983) (lf 7822230229749414133804) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 90169483231246) (lf 135804653068487) (lf 135804653068487)) (lf 3375389))) (node (node (node (lf 2483101701) (lf 3162487) (lf 2483101701) (lf 2483101701)) (node (lf 1286173) (lf 7895990169053459496976) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 7527172407557188288576) (lf 12819226783) (lf 12819226783)) (lf 1827031)) (node (node (lf 7379382255801213173892) (lf 810737553593761820) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416491657) (lf 8264961083723387158552) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125705) (lf 10403086356) (lf 119310502125705) (lf 119310502125705)) (lf 1925227)) (node (node (lf 9346855575561) (lf 864786796906020910) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 8265105201110486532124) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 130855038312516) (lf 64327403610133) (lf 64327403610133)) (lf 17249001711)) (node (node (lf 47830836371463) (lf 963882476215304259) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362543157) (lf 7896125292435443646508) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 101165136543766) (lf 53332287332425) (lf 53332287332425)) (lf 3260711))) (node (node (node (lf 13221666949) (lf 878288798419763216) (lf 13221666949) (lf 13221666949)) (node (lf 10551960982613777399830) (lf 8265006115321614434320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 1008916274136858696) (lf 1630403) (lf 1630403)) (lf 106994141370981130044981282)) (node (node (lf 24740957888517) (lf 878296495940796446) (lf 24740957888517) (lf 24740957888517)) (node (lf 15772016811) (lf 8265096191712208519192) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 11141341222) (lf 1679437) (lf 1679437)) (lf 131407344877742)) (node (node (lf 9731932296) (lf 918841538447507508) (lf 9731932296) (lf 9731932296)) (node (lf 101716973740197) (lf 7084360459103108497438) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 140751984877656) (lf 121510330671253) (lf 121510330671253)) (lf 3219847)) (node (node (lf 100615985488007) (lf 5756068777307456864272) (lf 100615985488007) (lf 100615985488007)) (node (lf 499763) (lf 7896026214343152943150) (lf 499763) (lf 499763)) (node (lf 1008925627905638600) (lf 135250937036836) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3277113))) (node (node (node (lf 11208302727) (lf 954842291477438480) (lf 11208302727) (lf 11208302727)) (node (lf 1466531) (lf 6715317487938654404632) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 828747552714588168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8929278100447367282850)) (node (node (lf 95118293049477) (lf 107212987547678) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 7822194192156302082076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 16509747227) (lf 43435743043599) (lf 43435743043599)) (lf 1103514964915290292)) (node (node (lf 29139004465157) (lf 1008913531129298998) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 7896125284738862252062) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 17180983304) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3244301)) (node (node (lf 48932092846103) (lf 6641530507245635469328) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400987) (lf 7896161322331974303790) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 118760409858116) (lf 1827027) (lf 1827027)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 972878684850667668) (lf 7379472327789397770256) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592303) (lf 864791189248278582) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 2097390) (lf 14832738461) (lf 14832738461))) (node (node (lf 110511187370119) (lf 954846689523949592) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503581351) (lf 7084333434206809341976) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 130852286726156) (lf 40136939708425) (lf 40136939708425)) (lf 15638257863)) (node (node (lf 87420906365063) (lf 107213927071788) (lf 87420906365063) (lf 87420906365063)) (node (lf 385069) (lf 8265006121918684200988) (lf 385069) (lf 385069)) (node (lf 5839167571) (lf 1107976778201088038) (lf 5839167571) (lf 5839167571)) (lf 1007731)) (node (node (lf 6641530511650192507012) (lf 109962102161480) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 819749695416352812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 135249460641806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 10478164998020038606860) (lf 810727102998806544) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702584) (lf 7822338327135587500096) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 6510321753)) (node (node (lf 9597722763) (lf 864776894858919964) (lf 9597722763) (lf 9597722763)) (node (lf 101166211170440) (lf 7896071238244798824472) (lf 101166211170440) (lf 101166211170440)) (node (lf 128106595131529) (lf 882790749048438804) (lf 128106595131529) (lf 128106595131529)) (lf 16040943819)) (node (node (lf 1140973577) (lf 95668451000366) (lf 1140973577) (lf 1140973577)) (node (lf 16308953267) (lf 7527046288075924013086) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 140750642962500) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248936127)) (node (node (lf 87421443301523) (lf 116553870327875) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719541) (lf 1008900880974069804) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973385241) (lf 15838920726) (lf 5973385241) (lf 5973385241)) (lf 3244337))) (node (node (node (lf 1006706695) (lf 783715955024183312) (lf 1006706695) (lf 1006706695)) (node (lf 122606218043535) (lf 918813494055895056) (lf 122606218043535) (lf 122606218043535)) (node (lf 55531042086981) (lf 963882476215320652) (lf 55531042086981) (lf 55531042086981)) (lf 1876163)) (node (node (lf 86321394720907) (lf 810734798842003486) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020251149) (lf 7084261378811794538524) (lf 3020251149) (lf 3020251149)) (node (lf 112713566560397) (lf 13154607172) (lf 112713566560397) (lf 112713566560397)) (lf 16577880243)) (node (node (lf 82814444134824463330082835) (lf 963869282075697204) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573461) (lf 7527091324072197799966) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 17181819035) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 6641512492847125954576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516123) (lf 864786791201767470) (lf 516123) (lf 516123)) (node (lf 778333) (lf 134151559610406) (lf 778333) (lf 778333)) (lf 3506491))) (node (node (node (lf 13355835527) (lf 1008913528579162128) (lf 13355835527) (lf 13355835527)) (node (lf 10773348927598900822020) (lf 7822122132363240767512) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 130852286693384) (lf 47834058006599) (lf 47834058006599)) (lf 15906709733)) (node (node (lf 6346382602072256233604) (lf 1008895937332641822) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154436111) (lf 7084333436405832597532) (lf 3154436111) (lf 3154436111)) (node (lf 647245) (lf 747687708499165220) (lf 647245) (lf 647245)) (lf 13798700558169410289718)) (node (node (lf 86321931657363) (lf 918839888039215168) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 1008893184392675358) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 81373255860236) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178773)) (node (node (lf 48932092846089) (lf 7526974222785304559632) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 7379517383576880857140) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 118760544075846) (lf 1728667) (lf 1728667)) (lf 3539277))))) (node (node (node (node (node (lf 90119) (lf 3490133) (lf 90119) (lf 90119)) (node (lf 84122774184073) (lf 6420178585559972954128) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 864790089736650804) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 17181491270) (lf 6510321741) (lf 6510321741))) (node (node (lf 1122313) (lf 810731500307120152) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 711652309242986520) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821732469624815622) (lf 698139315498287116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906676933)) (node (node (lf 7527046286980976582788) (lf 878297596391964716) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403384971407) (lf 7527082315773431414812) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510206993) (lf 127554355945508) (lf 6510206993) (lf 6510206993)) (lf 16577650871)) (node (node (lf 117110136283283) (lf 954868679756505152) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 783720898397323308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 101164465455116) (lf 122610110881943) (lf 122610110881943)) (lf 3277079))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 253979) (lf 8264916043329066860560) (lf 253979) (lf 253979)) (node (lf 12953575607) (lf 918834384776822838) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 1044943978355015748) (lf 6510338079) (lf 6510338079))) (node (node (lf 10268778629) (lf 734173611149213724) (lf 10268778629) (lf 10268778629)) (node (lf 127005875364007) (lf 6715425574329711493144) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899512329) (lf 738675560569667598) (lf 4899512329) (lf 4899512329)) (lf 16577781959)) (node (node (lf 6420178585566483398790) (lf 1008913530458210348) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 532525) (lf 7896125283639350624284) (lf 532525) (lf 532525)) (node (lf 14430134419) (lf 130854233006136) (lf 14430134419) (lf 14430134419)) (lf 17248788669)) (node (node (lf 7822230220957885309060) (lf 1008916274136809539) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558581) (lf 7822284272944942678060) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 118757188632596) (lf 53332287348821) (lf 53332287348821)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 990878240020267148) (lf 819734302253563920) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441922744) (lf 1008911876090347584) (lf 140750441922744) (lf 140750441922744)) (lf 140752589668572)) (node (node (lf 7453250302387237781643) (lf 107212853329948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 127555698196616) (lf 918817892102406168) (lf 127555698196616) (lf 127555698196616)) (node (lf 1044953874296258696) (lf 10403102742) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 130307900154029)) (node (node (lf 139273) (lf 1008901980485607470) (lf 139273) (lf 139273)) (node (lf 31339638464533) (lf 6715398556030482104350) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 130855172530246) (lf 119311307530389) (lf 119311307530389)) (lf 140753462083774)) (node (node (lf 118208171548823) (lf 123151745400899) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 810743595673223214) (lf 12416639129) (lf 12416639129)) (node (lf 119311441764505) (lf 7231952421693516349462) (lf 119311441764505) (lf 119311441764505)) (lf 3506485))) (node (node (node (lf 2617368583) (lf 864780748316999696) (lf 2617368583) (lf 2617368583)) (node (lf 8191210140077751713934) (lf 963849490866487312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 1008923970718318670) (lf 112713432342661) (lf 112713432342661)) (lf 1892515)) (node (node (lf 112711552835723) (lf 864777994370547742) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125901) (lf 8264852999531353325596) (lf 130303739125901) (lf 130303739125901)) (node (lf 990904631520952460) (lf 14496522328) (lf 990904631520952460) (lf 990904631520952460)) (lf 16443662549)) (node (node (lf 7748434236364146507923) (lf 864791188510081078) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 7822284265248361283614) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587207) (lf 90169080578056) (lf 48934106587207) (lf 48934106587207)) (lf 3227913)) (node (node (lf 7896026205551422750854) (lf 684626313432203280) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 918829986730311726) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 118759604551736) (lf 778267) (lf 778267)) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119309428007063) (lf 711647911196475408) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685058205) (lf 7822338320538517733428) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 134154915053656) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205143286557491204) (lf 864780748853870616) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412526040113556504708) (lf 7084324427007554584600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 738675560435449868) (lf 963880284776317062) (lf 963880284776317062)) (lf 15369543845)) (node (node (lf 43433863553039) (lf 864785697394393132) (lf 43433863553039) (lf 43433863553039)) (node (lf 1071961176664260774) (lf 7527091322972686172188) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 794701) (lf 828753601303609382) (lf 794701) (lf 794701)) (lf 7986683961)) (node (node (lf 99516071190661) (lf 963877535526600768) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505339063) (lf 7379508371979579588652) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164807) (lf 134149814779916) (lf 135804116164807) (lf 135804116164807)) (lf 3424537))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 1302683) (lf 7527055287578597376016) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 1008906378532208694) (lf 12819292335) (lf 12819292335)) (lf 15101321431)) (node (node (lf 110511187435657) (lf 878296495806578716) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637733541) (lf 7527091320773662916632) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147973) (lf 891797947900542990) (lf 128106595147973) (lf 128106595147973)) (lf 15638257865)) (node (node (lf 783713206245908614) (lf 819750800632234030) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466419) (lf 1008892084881047580) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 972885279906660420) (lf 64327135158341) (lf 64327135158341)) (lf 140753864720572)) (node (node (lf 47832447000599) (lf 112163272900684) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543159) (lf 7822320301741961707564) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348761) (lf 17181081620) (lf 53332287348761) (lf 53332287348761)) (lf 3326245))) (node (node (node (lf 11074117765) (lf 734172510832263184) (lf 11074117765) (lf 11074117765)) (node (lf 1302559) (lf 864770298527350800) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 918844280381472840) (lf 614467) (lf 614467)) (lf 827459)) (node (node (lf 24740957921293) (lf 1008892084880957468) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234443) (lf 963853888912998424) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 891797948437413910) (lf 13758980235) (lf 13758980235)) (lf 1067481769849749676)) (node (node (lf 79724123619464) (lf 864790088998453300) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337380) (lf 7822203200455068467230) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 127557845606488) (lf 134704738771141) (lf 134704738771141)) (lf 17248821441)) (node (node (lf 100615985488019) (lf 1008922877850550356) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526425) (lf 7527091332868290822190) (lf 12953526425) (lf 12953526425)) (node (lf 123709622493385) (lf 15839035428) (lf 123709622493385) (lf 123709622493385)) (lf 3424567))) (node (node (node (lf 4765048839) (lf 918813493921341456) (lf 4765048839) (lf 4765048839)) (node (lf 1351843) (lf 5829873772398985314328) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 10402988040) (lf 117111747289221) (lf 117111747289221)) (lf 1990851)) (node (node (lf 95118293082253) (lf 918841536971112478) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763674276) (lf 7379472334386467536924) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097415308) (lf 1933435) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16443547829)) (node (node (lf 29139004497941) (lf 954863182198366262) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 8265042151815214858270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 15973023752) (lf 65426915254295) (lf 65426915254295)) (lf 3457291)) (node (node (lf 48929945346069) (lf 5829873768000938803216) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564827) (lf 954858784151945262) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 135252279214136) (lf 1810643) (lf 1810643)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 119309428007049) (lf 6641602564839673528336) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548445) (lf 8265096207105371308084) (lf 1548445) (lf 1548445)) (node (lf 1810645) (lf 2097384) (lf 1810645) (lf 1810645))) (node (node (lf 9731907719) (lf 900827138058944536) (lf 9731907719) (lf 9731907719)) (node (lf 10847144912192639614982) (lf 7895981166252251250712) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 891797947766325260) (lf 1646665) (lf 1646665)) (lf 6912794663)) (node (node (lf 81605370723237347941498886) (lf 918828892922937388) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 864776895597117468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 598033) (lf 127554490163238) (lf 598033) (lf 598033)) (lf 1693418338862694456)) (node (node (lf 117108525670533) (lf 918844280247222307) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 8264952087519248678956) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 101164599672846) (lf 135804116066455) (lf 135804116066455)) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 10478020865789331144716) (lf 8264925050528321617936) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564847) (lf 900825483825446976) (lf 1564847) (lf 1564847)) (lf 14967038111)) (node (node (lf 1138699) (lf 878300893853155356) (lf 1138699) (lf 1138699)) (node (lf 15637880997) (lf 7527136356769936703512) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147913) (lf 738675560972320788) (lf 128106595147913) (lf 128106595147913)) (lf 16040960235)) (node (node (lf 1140973581) (lf 900815587817930787) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 6420241643651337650206) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 1098986071620747332) (lf 64327135043605) (lf 64327135043605)) (lf 17249001695)) (node (node (lf 47832447049751) (lf 1008918477656555596) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 8265060173910305767468) (lf 3825639449) (lf 3825639449)) (node (lf 6510288981) (lf 108861718052886) (lf 6510288981) (lf 6510288981)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 774708755769425936) (lf 13221798021) (lf 13221798021)) (node (lf 10551960982613777399822) (lf 7527172381168909221904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 8265096218100487585864) (lf 1663171) (lf 1663171)) (lf 1892581)) (node (node (lf 42334217805837) (lf 783715955963707422) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 8265105198911463276568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167947789) (lf 11141079078) (lf 5167947789) (lf 5167947789)) (lf 16577896691)) (node (node (lf 1204243) (lf 98966985883700) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 7527082316872943042590) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 15973810331) (lf 134704470204565) (lf 134704470204565)) (lf 3227907)) (node (node (lf 118208171532423) (lf 5829855753602429288464) (lf 118208171532423) (lf 118208171532423)) (node (lf 499739) (lf 8264961095818015064110) (lf 499739) (lf 499739)) (node (lf 1008925627905638552) (lf 17181212708) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 963849490866397200) (lf 13355786375) (lf 13355786375)) (node (lf 1351717) (lf 7084252369413516525592) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 882790748243132424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7852564549)) (node (node (lf 112710479093893) (lf 954849988058832926) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062952877763625100) (lf 7895981168451274506268) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322848423038629232654) (lf 16510050422) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 2023543)) (node (node (lf 46731190509573) (lf 900825483422752832) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772796967) (lf 8265060166213724373022) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 7305658325498614562824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162383)) (node (node (lf 31337759285257) (lf 6715317483540607893520) (lf 31337759285257) (lf 31337759285257)) (node (lf 855787295240175770) (lf 8265096203806836424750) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827019) (lf 134153572876356) (lf 1827019) (lf 1827019)) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 7969822186296669536392) (lf 7527046280379342618640) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592287) (lf 7822284278442500816950) (lf 4362592287) (lf 4362592287)) (node (lf 1810589) (lf 135256305746036) (lf 1810589) (lf 1810589))) (node (node (lf 13490004103) (lf 963853888912908312) (lf 13490004103) (lf 13490004103)) (node (lf 12282290311) (lf 7527055291976643887128) (lf 12282290311) (lf 12282290311)) (node (lf 5973286983) (lf 1098963530625744908) (lf 5973286983) (lf 5973286983)) (lf 15638257831)) (node (node (lf 96216999387271) (lf 954857689941966892) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362461201) (lf 7527172387765978988572) (lf 4362461201) (lf 4362461201)) (node (lf 14430150867) (lf 140748629696550) (lf 14430150867) (lf 14430150867)) (lf 17248985325)) (node (node (lf 7822122132367603810436) (lf 109956397858883) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076626847213796245654) (lf 7896026213243641315372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 17181032462) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 85837127663780156267462668) (lf 7822230214356251344912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115624304824) (lf 7896125303430559924288) (lf 106115624304824) (lf 106115624304824)) (lf 1585320401457348696)) (node (node (lf 11476770955) (lf 900827138327379996) (lf 11476770955) (lf 11476770955)) (node (lf 127555698213028) (lf 8265006119719660945432) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107668906121) (lf 891797948303196180) (lf 128107668906121) (lf 128107668906121)) (lf 16040943787)) (node (node (lf 139279) (lf 107214061289518) (lf 139279) (lf 139279)) (node (lf 16308920467) (lf 774706002561171486) (lf 16308920467) (lf 16308920467)) (node (lf 102762974708232082422267924) (lf 140750642700356) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17248805055)) (node (node (lf 100615582834835) (lf 116561319460942) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639157) (lf 7896161321232462676012) (lf 12416639157) (lf 12416639157)) (node (lf 6510288969) (lf 134150485868566) (lf 6510288969) (lf 6510288969)) (lf 3195187))) (node (node (node (lf 1543577607) (lf 878297594512916496) (lf 1543577607) (lf 1543577607)) (node (lf 855771350710796430) (lf 7822338300747308433424) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926090784102505085681668) (lf 1008918473160114252) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1876131)) (node (node (lf 95117487743115) (lf 878300893987373086) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741897609229) (lf 7379409283991684235292) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 13154345028) (lf 130305886871693) (lf 130305886871693)) (lf 16309182643)) (node (node (lf 10134659219) (lf 1008905279020490804) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 8264961087021922041886) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 76974940848136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 6715299469142098378768) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1007679) (lf 7822284274044454305838) (lf 1007679) (lf 1007679)) (node (lf 761939) (lf 135251071254566) (lf 761939) (lf 761939)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 878287699444989976) (lf 11208417415) (lf 11208417415)) (node (lf 12148121765) (lf 8264843990133075312664) (lf 12148121765) (lf 12148121765)) (node (lf 56630687948871) (lf 1098963530357309448) (lf 56630687948871) (lf 56630687948871)) (lf 16443580645)) (node (node (lf 7526974222789667537028) (lf 1008893184392585246) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 25841409253391) (lf 7527055294175667142684) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231057) (lf 828752501791981604) (lf 5302231057) (lf 5302231057)) (lf 16577880279)) (node (node (lf 99516071190675) (lf 918839882200670272) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 8265096195010743402526) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 7231790286609372577804) (lf 119311441748167) (lf 119311441748167)) (lf 3195157)) (node (node (lf 10330573011789929414664) (lf 702640711941718032) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094074925) (lf 7527091336166825705524) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 15570878534) (lf 1663131) (lf 1663131)) (lf 3359055))))) (node (node (node (node (node (lf 548871) (lf 3539285) (lf 548871) (lf 548871)) (node (lf 101715094462613) (lf 6715326490739862650896) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559197) (lf 8265006135112823734324) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 15571026008) (lf 6510321693) (lf 6510321693))) (node (node (lf 9739988966106397196292) (lf 878300893584719896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 8264852997332330070040) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 698140415009931276) (lf 127008023060679) (lf 127008023060679)) (lf 15906676901)) (node (node (lf 1171471) (lf 810742501865848876) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 810733700068573212) (lf 131404458746023) (lf 131404458746023)) (node (lf 647185) (lf 130852890828836) (lf 647185) (lf 647185)) (lf 1112522164304265398)) (node (node (lf 86321931657349) (lf 963875879145439267) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957911) (lf 7822203208151649861676) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 107761535320076) (lf 135804250415303) (lf 135804250415303)) (lf 3326231))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 221203) (lf 6715398548333900709904) (lf 221203) (lf 221203)) (node (lf 12953575599) (lf 7822338321638029361206) (lf 12953575599) (lf 12953575599)) (node (lf 6376054863) (lf 1044953873959813188) (lf 6376054863) (lf 6376054863))) (node (node (lf 110511187370117) (lf 711654507528044572) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005875298439) (lf 7084360455804573614104) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933166948361) (lf 747682759824424974) (lf 48933166948361) (lf 48933166948361)) (lf 16577781927)) (node (node (lf 711647915559436422) (lf 810743594935025710) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 368657) (lf 8265060165114212745244) (lf 368657) (lf 368657)) (node (lf 16309182611) (lf 891820488761327684) (lf 16309182611) (lf 16309182611)) (lf 16443613373)) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 7896071249239915102252) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401685) (lf 15838904340) (lf 5973401685) (lf 5973401685)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 990895282651873428) (lf 7822239221555506102288) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441906360) (lf 7896161332227578953792) (lf 140750441906360) (lf 140750441906360)) (lf 140752589668568)) (node (node (lf 1155085) (lf 954870333855924252) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 7896125281440327368728) (lf 1400875) (lf 1400875)) (node (lf 1044953874296242312) (lf 10067337238) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15906676941)) (node (node (lf 79724190736521) (lf 1008913530592428078) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 7084333437505344225310) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 1107994370387132486) (lf 117112149942421) (lf 117112149942421)) (lf 135255903944894)) (node (node (lf 100615582834823) (lf 123158389325902) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526453) (lf 8264952088618760306734) (lf 12953526453) (lf 12953526453)) (node (lf 123709622509769) (lf 1153040261929697302) (lf 123709622509769) (lf 123709622509769)) (lf 3522869))) (node (node (node (lf 4764852231) (lf 864770297789153296) (lf 4764852231) (lf 4764852231)) (node (lf 303139) (lf 1008885487811280912) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 8265105231896812109908) (lf 125908377215173) (lf 125908377215173)) (lf 1990891)) (node (node (lf 86321394720901) (lf 878307491057238046) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304812884133) (lf 6420241642551826022428) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062962225558880396) (lf 1900699) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16443662517)) (node (node (lf 1220629) (lf 878307492667850806) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 7896071241543333707806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721031) (lf 91268592222216) (lf 52232775721031) (lf 52232775721031)) (lf 3260681)) (node (node (lf 1253401) (lf 7822104113566684741648) (lf 1253401) (lf 1253401)) (node (lf 1548443) (lf 7822338317239982850094) (lf 1548443) (lf 1548443)) (node (lf 1007699) (lf 15839199288) (lf 1007699) (lf 1007699)) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 101715094446217) (lf 7822131135164449013776) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548469) (lf 7896125296833490157620) (lf 1548469) (lf 1548469)) (node (lf 1843421) (lf 135254426697816) (lf 1843421) (lf 1843421))) (node (node (lf 9740205143287027277830) (lf 864774695835664408) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368103) (lf 7527046284777389129752) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 747682759690207244) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1892455)) (node (node (lf 25840603750411) (lf 900814494413422636) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071952929991475342) (lf 819740899323330588) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510190609) (lf 882796796832153638) (lf 6510190609) (lf 6510190609)) (lf 7852466233)) (node (node (lf 117108257235077) (lf 1008911880586788928) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669463) (lf 7527082324569524437036) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 135249326424076) (lf 118211661586583) (lf 118211661586583)) (lf 3490073))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 1269907) (lf 783705505234534416) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 8265096208204882935862) (lf 12819292319) (lf 12819292319)) (lf 1843423)) (node (node (lf 13490069641) (lf 783715955829489692) (lf 13490069641) (lf 13490069641)) (node (lf 15637880999) (lf 819738700300075032) (lf 15637880999) (lf 15637880999)) (node (lf 110514274869385) (lf 127553751859214) (lf 110514274869385) (lf 110514274869385)) (lf 15638241481)) (node (node (lf 783713206178758790) (lf 819750794189783086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 7896161312436369653788) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 127556503429188) (lf 64327403610181) (lf 64327403610181)) (lf 140753327849660)) (node (node (lf 30238650327059) (lf 954875276826345539) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655833) (lf 918828887218683948) (lf 3825655833) (lf 3825655833)) (node (lf 48934106505241) (lf 1153040261795479572) (lf 48934106505241) (lf 48934106505241)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 878287698908119056) (lf 13221601413) (lf 13221601413)) (node (lf 10551816850382935736334) (lf 7822284257551779889168) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 680003) (lf 954873077803106376) (lf 680003) (lf 680003)) (lf 843843)) (node (node (lf 42333143965709) (lf 1008913529384468508) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772000427) (lf 1008889885857792024) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 972862741730230294) (lf 15772246155) (lf 15772246155)) (lf 16040943791)) (node (node (lf 9731948684) (lf 878307492533633076) (lf 9731948684) (lf 9731948684)) (node (lf 93091568025198314593337364) (lf 7895990176750040891422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 127557845344344) (lf 119311307415701) (lf 119311307415701)) (lf 3162371)) (node (node (lf 118208171532435) (lf 1008923970718318659) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845495992472) (lf 819750794927980590) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311307448473) (lf 15973253156) (lf 119311307448473) (lf 119311307448473)) (lf 3506487))) (node (node (node (lf 9597689991) (lf 918841536031588368) (lf 9597689991) (lf 9597689991)) (node (lf 1368227) (lf 6346382606463792283672) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 9127813128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1990819)) (node (node (lf 112710479126669) (lf 89620801503262) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 7527046286976412385308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 1949851) (lf 5302214727) (lf 5302214727)) (lf 16443416757)) (node (node (lf 46731190542357) (lf 963870381587324982) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 918821190637289502) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 134149546344456) (lf 65426780905495) (lf 65426780905495)) (lf 3178765)) (node (node (lf 31337759301641) (lf 6346382602065745772560) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 963865983540903982) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 17181376568) (lf 1810635) (lf 1810635)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 828746454143238280) (lf 6715389541134645952528) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 8265105214304626065460) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 16510713974) (lf 14832803997) (lf 14832803997))) (node (node (lf 110510650499207) (lf 83568118751256) (lf 110510650499207) (lf 110510650499207)) (node (lf 12282355879) (lf 8264916047727113371672) (lf 12282355879) (lf 12282355879)) (node (lf 4899528773) (lf 972862741059141644) (lf 4899528773) (lf 4899528773)) (lf 16040927463)) (node (node (lf 87420906365067) (lf 918841537910636588) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362461229) (lf 7822284264148849655836) (lf 4362461229) (lf 4362461229)) (node (lf 794641) (lf 130853025046566) (lf 794641) (lf 794641)) (lf 206716105588792)) (node (node (lf 117110136348821) (lf 918844280247222339) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 7084369473998944649260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 15973072910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3440925))) (node (node (node (lf 1409392645) (lf 3342711) (lf 1409392645) (lf 1409392645)) (node (lf 10478164980977407000588) (lf 7084360451406527102992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564831) (lf 8265042170506912530496) (lf 1564831) (lf 1564831)) (lf 1826975)) (node (node (lf 1006739467) (lf 878301993364799516) (lf 1006739467) (lf 1006739467)) (node (lf 15637717129) (lf 864774696573861912) (lf 15637717129) (lf 15637717129)) (node (lf 128107668906181) (lf 747682760227078164) (lf 128107668906181) (lf 128107668906181)) (lf 15906726091)) (node (node (lf 1140973581) (lf 900815593925050414) (lf 1140973581) (lf 1140973581)) (node (lf 16308936883) (lf 6715389548831227346974) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 1107993270875504708) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17249001663)) (node (node (lf 84022336846697872777953286) (lf 1008918473160097859) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543129) (lf 954857684640317484) (lf 4362543129) (lf 4362543129)) (node (lf 53332287332377) (lf 118757322850326) (lf 53332287332377) (lf 53332287332377)) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 774698305241579536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 86441664369572064459407374) (lf 900799095546380304) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 8265105225299742343240) (lf 1728707) (lf 1728707)) (lf 1925349)) (node (node (lf 81000833945388945089052676) (lf 783713201077731358) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 6346391615862070296604) (lf 1417261) (lf 1417261)) (node (lf 12249052438445024641036) (lf 12349300792) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16443662547)) (node (node (lf 1543675923) (lf 98961281540148) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025331) (lf 8264952079822667284510) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 134155989114996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293443)) (node (node (lf 118209782210711) (lf 6346364587667236257808) (lf 118209782210711) (lf 118209782210711)) (node (lf 1007677) (lf 7379562416274619760686) (lf 1007677) (lf 1007677)) (node (lf 1008925627905540248) (lf 118758396592166) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 963877532305375248) (lf 10134610055) (lf 10134610055)) (node (lf 10773132750418740527108) (lf 7526974227183351070744) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 972862740790706184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852564517)) (node (node (lf 112711552835717) (lf 963857187447791646) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 8264916049926136627228) (lf 1433647) (lf 1433647)) (node (lf 5302231113) (lf 16509788278) (lf 5302231113) (lf 5302231113)) (lf 7986798679)) (node (node (lf 46732801187861) (lf 900827140743299136) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796951) (lf 954849988058923038) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511405016791359471638) (lf 1044942874816839688) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244303)) (node (node (lf 48929945329673) (lf 7084252365015470014480) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575925) (lf 8265105211006091182126) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 135253084520516) (lf 1826971) (lf 1826971)) (lf 3293511)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 972878684850667656) (lf 774698305979777040) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309039) (lf 7896071254737473241142) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 17181868148) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432581) (lf 963877532842246168) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503646887) (lf 783709903281045528) (lf 15503646887) (lf 15503646887)) (node (lf 4899528713) (lf 1107970729880502284) (lf 4899528713) (lf 4899528713)) (lf 16577847527)) (node (node (lf 96217938927759) (lf 954857684640227372) (lf 96217938927759) (lf 96217938927759)) (node (lf 532527) (lf 900805692616146972) (lf 532527) (lf 532527)) (node (lf 16309199059) (lf 882806692436803640) (lf 16309199059) (lf 16309199059)) (lf 17248985309)) (node (node (lf 7822230220957885309074) (lf 109964249645128) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651826838) (lf 8264961094718503436332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 6125057700878335901710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 103914386137229) (lf 8264952072126085890064) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 8265060184905422045248) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 141302345490649)) (node (node (lf 13624254603) (lf 918841536836894748) (lf 13624254603) (lf 13624254603)) (node (lf 127554490237064) (lf 900803493592891416) (lf 127554490237064) (lf 127554490237064)) (node (lf 972888033719779464) (lf 972862741596012564) (lf 972888033719779464) (lf 972888033719779464)) (lf 1071986469458493610)) (node (node (lf 1140957193) (lf 963865983540813870) (lf 1140957193) (lf 1140957193)) (node (lf 8929043885775664726162) (lf 7822194193255813709854) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726246480931749908) (lf 972886379418288198) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140753999085790)) (node (node (lf 118207768879251) (lf 117653516173379) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974297) (lf 8265096202707324796972) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288921) (lf 135249997512726) (lf 6510288921) (lf 6510288921)) (lf 3375413))) (node (node (node (lf 2617319431) (lf 810727102260609040) (lf 2617319431) (lf 2617319431)) (node (lf 999886538786652302) (lf 7896125277042280857616) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681079912863791333380) (lf 7896161338824648720460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925351)) (node (node (lf 112709673787531) (lf 819744752982736926) (lf 112709673787531) (lf 112709673787531)) (node (lf 3020201997) (lf 7526983236581629083676) (lf 3020201997) (lf 3020201997)) (node (lf 130306960629957) (lf 13288824902) (lf 130306960629957) (lf 130306960629957)) (lf 1108019665060905138)) (node (node (lf 12013707411) (lf 1008913530995081268) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 7379562407478526738462) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 9076428662987640897544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3383707)) (node (node (lf 7896026205551489900690) (lf 7084234350616960499728) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 94905178124558540946620442) (lf 7896071250339426730030) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007709) (lf 17181229094) (lf 1007709) (lf 1007709)) (lf 3375425))) (node (node (node (lf 13355901063) (lf 711652308504789016) (lf 13355901063) (lf 13355901063)) (node (lf 11611185285) (lf 6346391613663047041048) (lf 11611185285) (lf 11611185285)) (node (lf 47834057990151) (lf 1098953084124430344) (lf 47834057990151) (lf 47834057990151)) (lf 15638241477)) (node (node (lf 7527046280383705464964) (lf 1008913529518686238) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142112669538808283150) (lf 783712102304301084) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510207049) (lf 882795697320525860) (lf 6510207049) (lf 6510207049)) (lf 16577880247)) (node (node (lf 117108257235091) (lf 105558351306816) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633159703) (lf 8265105202209998159902) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 7969669056758351577100) (lf 135804250415315) (lf 135804250415315)) (lf 3277077)) (node (node (lf 10330573028832560988180) (lf 7822122127965194256400) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074909) (lf 819754093462863924) (lf 4094074909) (lf 4094074909)) (node (lf 999920077649821850) (lf 15973531718) (lf 999920077649821850) (lf 999920077649821850)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p26519 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114c03f859509213df634d848f88a601d4247477590861dd27b7c20d1edd3dee010812e9e9b19fc7a64f79892a1ac27a6c54f1e9920be34e86b08fab21243ea83de8f0b1e1441787669ec31a6c7b04f4b84d23d2a7a2c56b1e89024633d80909eef199c3694f4588961a547a2837b1ea13dd62158e3e8ac3114c34d84b5091d15762ae85ed0ac111d622884749e8b3d1424247f5890604543bb87f49ee7185c1224f718bf217d42cb478190861e027b1c451009e3d8a7b7c58b071e077a7b6c3610aa21bca7b5c6db07e93cee34d845309623cea7b4c6630cca00aa7b3c2f702513d167a287f69ecb114c33d804f095a3d8e27084729ec319fc7b0458d8b1a17fa1cac58b03c10e4e1c9839507e920de3ee88369067210c41940918d6a1b32047c43507e90006047800101213d8625686b09ebf112401a84609ebb1ad43694f4d88a23d327adc7950f393c0616983f48fdb3c043f64f59806a14ba7abc2690d260dfc14a4f558d363d4e22984b1091d3d360298f4c9ea309a434a82949e9f10dc31b87429e9b12dc23a4f0984d207bc1bd8f09011d3d2e17d82929e930bdc0974f47886e18dc1304f45903e1ed27a1c5850b0217fa297c4490cea14bc230459f8e460fd22cec59d0be6167a354c0810d513d062e28f3f8a3a166a79ec6d50d1219ca25cc6890a9a12e2725c4511c9515be348856f090920d60468769903e1da21cfc6a500ea12421cec39d07d20e7a3bbc8350eed3cee2c484909e73004c00781da9e6f09a41498f0701193cd641787849e6701ec2474371850606641b6c37107c60db2798c1c50c6a166a797c67f0d61078e0f18da303ee37920f1c1f503f636920efc1e30036077a70fce1f1baa0d246d64f2d82ba066a2a3c5470bfd0e3605d80fa87130e341c483f49e5710b41cb4f2982ba0772793c5070a2e144462e4f2582ba0682791c19706d53c8605d80fe82c708b40b185fe8c93101421584428c8f19242f586468f9b20fc3e642498456092278fc231045603f278ec51f0dbd3c6e05d81269e3309c4166802a9dff018477f4f17803a19ca78ac6950907112c2414f138ec6022a788c44b00da1212787c33307e93c361f383f305d53c2e13786a30ce53c2614a8f078f5e1d82782c4bb0d61357e0a181451abd3c0e04587a58f4a3c0642287628f7720d43dd4eff8896120c77ec08b0fe71fcc4218760810704ac0414efb85960c2a401c83f100512e622884b9009211d277cc3af1bd93bde411863c907b106c21d475b8eb620f222fc44908bd35f601c80411af93bd642187f29de717c42fe84e4800b001406c427984ce09e2778c07101653bbe18586d29ddb27a44ee81b513a93bae14c86d29dd31a5c3584ee7879a066a36bc6d70bfd3b96377872c9dc705740ce4ee1886e0982082c637086e1d12080c10100220412726c42f1c993b7e309846309c93b7631987050e853b6e11284210352094a76cc2250846044c12a4ed78dd61b943394ed5904e20a43f24261845a09823a6c42b0c5e1d343a1869f0812183c39786b503493b4e317874d1da310ac3a24ecf8aea3b36744879e888f186439741a58e5a1cbc36a86830ce5067e0cf80130349111622383e108893b2e02984708ea71d8c3a8c00d0ea61d42764c6bb09a1124e03f84928f1b20fc3c6449388a6165435284929d8f10d43a34ec588621d02761c33b07e93b0630984e89d7f0ccc1cc4ebd80a606823e9c82f0fa53aee228826d00aa00aa75cc51d0bfd3ade2568eac8efb21143be4eb5996217fa759c68d00aa11ca3f7c81f0fdd3ac642287a49d5f1b543834ead8d363aaa3d6c05106ca06823acc7590f59031611880c4891b114c2464eab88a6123a354c4530d513aa613f802a9d3b18943158bba8f373a743cd4ea78d0e1b32154c2a90d461a9c3a346a98d52123a752c26f05513a8e0b081da9d4305740ed4e9f8822091a74ec84910413a6e0ca818300553a660bf818f00553a5e1658310848f185c1234e958c261562749c45309253a161158e848ffb14742af4773906a1dca3e3c8490ff91dfe417877e8ebb1d743e34e91908a1fb2747c821101321244044e8d8f2a208a745ce870af5203e414880e9d131d6c4064e87901e20a43e74e7b845639ea742c61b080e0922741c7ef103e1eaa740c61909d538e630d8e389cff1f0c41f87969cf7187473d4e7d845a08c40934e7b882a092273cc2cb061939de34c86b09ceb0f3421e4e73879238f2738c3a107de0c52737c27104e60fd2736c2cb05e139ae20986cb0e6139a603b81269ccf10647274e658fc21e5642387949cc709f420582ea82c7058c13047c1908e1f02730c45508ae17fa72fc32f069d39762d3851b0a75396e28d85749cb303dc14382f29caf0ccc72ac2cb08160fd2729c3250652286a728c40d031238ca3afc75f101215d25e5c41b08322f2a727c32f0709393611681c304c1392e34484748f5f210c3d74e499c161ccc707412d8226365a095c12b003204b23f3c75d0fcd1ee642487b89c8f05740154263845a098a722c51d0ab5390e3ef8e4190921e6a71fc3c71c7b100c21e4e3b88160bb271cc22b01f210441244e378cce195c20a861d1c66091c39881890de5091e115818b048d38d6333865f045a09840e281c30e0d38ce11582469c63088c30383fb047138be1128625083a094a716c0b10441) (q (ReplayFast.packedGroup 6 0x10ac3a58440a0e31d2c396506f8312090a739c4271ce541b62039020a0d71b6c7f5506988061102833c113206d419634586870e613a160778e84a04310ac810506388121d2c80050618b6a14ea82fc4150e5d417620a8246a0b70f641a7505982ce14e282bc3cb0441415628d85a70ae9414e34186f320a3199c366504f85463caa826c3c1087940c630784130c5e1d24218872f0e861d143619030a08f03a4823504b859610d41885049866609f41b3504781ba00aa822c27d0575410e199836aa08317d4274503f8d0a11d281ec6f90fd140ee1a790398eba201a81bc4210c5206d437c8257070a40d63e6879ea06710d418550318d3e0692323c7490c8d40be2908164a05b201c3ae8350a0571e6440350298fce2102813c405204b10ac73a502388561014810c74b0885407e13e901b203b1c74176501b84fa0da280cc51d0b31405e0768e7aa02b1b8c38a501381da090a808c19106d5403e03c802aa01b03c4178500b88124002804c16d0471401e1b783ef05d9401628e8556a007065c7195001884e110a2a1c5430bfd3ffe0d68384891f1a942474ffd89a217fa6e1c0ed049135d60d386f50735358e14b830a9ac310941e1844080d7370c6b1806d00d635826b1cdc31aea01a46b14dc380ba017c0308dc29ff7017c2508695011a1fcc2424fb58cf23ed27fcc2051e513fde02d8139010d3fd60fa8fb30f4a0002120c04b034608ac12085fe9c8f01dc7234ff3828a00027f8c69505253e1637983331f093fbe7da813f1e053fb63b480009fd7057c19f4fe980f2152a3d6c5510f593dee03b8f7b03c93f9e0a080009fcb01ec7c34f3d8a6a3cf20d7c1af0ea13dde3308f769fc713c477f4fe18062129c2984fdf868a09da743ce870ae93f7633b8349010e3f6e3d2827a9fb318d413146d98db20cfa7ebc80b0ae11a360188efe80ab1a3402a84769d9302fc7644fd58d7a0b527e9c6670cae1bca3bfc77f04f53f4633c85309f9f19e422f827909a60b5c790484580a621127e6c67f1f753f2e16f80d89f93020475b4fc3868e3f0a7e3c4d31f8b19e422f4fc38cee09ea40fc679103d3f0626586be9f7f0ccc1cd477f8efe05e27dec08b1e0e0a4a7ddc4ad08e53bc63b780d88417082c7784fb9884a38fa7dbc4970f6d3a96037814701763a927dac03905be09e27d9c03f1f630d1413d4faf8bd6166a7d6c40b1cd93eae07884e69c8b064472247a9837e05923acc7f10eb209ea298c53108c100363b9800c8eff1dfc3d44f95831210343e5c61b1c6513b63e5838489cf139c2f784ec9ee71ebc7528f3300423dca7b3c03f1f293a9634a806d0f5e3d9c149454b86121a8c75245458a9615127d4c79904753e9e17286b91f3110fe212843e9f4b18f43bc88229f4716fc2d58acc9f430ccc1b34f9f86763c727cec2d30ce53e6e2aa84769f3302f416a4f978d2e3d727cac53108b93e4e21883f49f231e547184387870e07823dbc0650f6d27a62df85ab13d13e3e21b8f8d8c6e098a7b9c37303c13d160c281649e7b19d423047778eee045279bc0490cfe11ca769c4071c6539c6214825c9ccf0cd40b24e4b94760ecc52647778eee00326d0c559109317e427248478c6e097a422c5551c95210e217825c907f133406248319a0217fa416c42d1ce120a61f783a0904f1d5c3da481f89aa117a26dc0bf09b63b2240ec67b0d61206e06d802a8f6f120c34a82fb0f6d1fe62788da08f6f1fe43db82929033017c79b481780da3d12154c26f0551205602f8f4a9027114479e456f889615ba3a6c74d1da508e61118238849f08941274255844a095213bc26704ed09ee133827a8477088c11d423d844608f211ac223046908de111823688bb112422e47e9874a399a12bc22504ad094e112825284a30894128429184d20a42242c44b09090a4e13482928903112c24047d18fd21f423d0c7e90f411e663f487988f231fa43c847bd90521ef20adc82902b5201641488268fbb20a4402478f90521e3a3b5c7dd0ed51d5e40f87568fef207c3fb40b9906202e23e1c83f0f851de642387788eab211c3aa47d790921f5a3e4c8490f910cc642283308ee321143b8474f90861d3a329c82d0ca517a640e85e88fb7205c2f447d9903217a23ebc8130bd11ef640d85e88ef320542f443df8fb60f7a3b6c7d907bd1d563eb83de86631ef4198415b8ef2056a05cc76d017100363aa800c8e9f1d3c00647578eae0032241c69500da13c42414f5184563dca799c06d1ea10e7e229839e9e2b114c7994edd80da3c526bec03d1af93b2622a8ec89db318ac76c4ecb88a23b2a0b2c22f02c90b5613882d489a3115426842438456090a122c22b0489092e115824a851b09b4146447188a211c223bc45108ed0cfe139833e8a53115c294425f845a097a132c22d04c90976116825c88e71144239446f88a211ba248c6a509213ace2188edc9cd711447594d9f8c3239aa033c06700da367a7c5c3ef07d60e6217ac1bb00550bbe17783e505e93e262578eaa9f0f1a847554f638d0a3d8a72bc42d1cad1ede3ee87b6906f1a7c35a86728f0f20dc3c348019046154e42388008a8f154c2a344618892118214ac26905293e1620783f49f0700c40fb808c901b17a4406883f102d3e0605f85fe8b2701ec749458d8b2616327bfc69b092a3aaa79dc07f1e7515162a285fe8923) (ReplayFast.packedGroup 6 0x514006845d19d63024195c08b0ec61d943b887bb21c60ab4136822f046231cc35a869701221b4c13f827d05ee00ac4a983b3065530260178c0898e717f41f985f707da17c42fd8231045a0c3486b4c0980c20ab415a8d0d09061a5448b8ca8963b018463e4995932a1d8477a876305be0b5c017814519d6003422e867b163a30246398d0701223bcc63c8c7d99f6120c34a8917194931e62288697045e08c4137802b08ca1ac2639ce9105ae00bc2fe822f0bee17c42fd82311d7613940488d3308be192c77f84f11d6a245c1568d1698130b7c16b85fd045e17c41188d011d7613940488d44963b003458e845c932b0b7c006845d132a2c76030805f1a220ab46804995805e14be0a2808a88bb17f4117822b0be208c464c8c791a8200bc0a2849f089601842978c0905be34141368ebb09ca13046978b1d132a2664064802b00a233047898e910ea205ac22e4c09993231e46a081450a5e018424f802f0bfa08bc11585f1046231cc682826d1d7613942608d2f163a2eac4cc802b00a20a1c6608c0902da05dc04487ed08b931ce2978061093e00bc118822d01163fbc6aa87630c961dc48718caf122e04bc1848d148a5f018424f802f045e08c426a8d2f1d7634147f7864b09f63bfa006c52f1aaa14bc63c8c99046208bc2298d1304de00ac0168ceb0bfa17c400684e51a5e099c68286b50d0e43a2133c4a52225003667586b50a5e3264118822f08a6344c137802b07e60f9c3428ebb05d6341413382df0d9a014c6608c79028a3264016822b09a611942368fe5029a32bc51089ef10ae016c05b90e302d60032297cd1319d60fcc1f3867b0a5e1ad415682eb0d9a3d84779452f9a260abc7bf852e903f12a42528d2a8a5f356c6398ead09623adc118822f08a6344c137802b005a33ac40f8c911926325c86987631d2214bc38e8c9c903f31cc75684b11d6e08c411784531a2609bc0158d331aa213540168d2521a61d8c748881f1ece341c0288cc298e73ab42588ceb18e631dc640870f18f9344e88184530bfa08bc2f882311a263d4c75d84e522293d4e67591031a261ad433d85fd07e60f9c2f882eb1ec243ba689cc7b220633ac33d84530bfa0fcc11783e70be208c4689910f09ca3d4c64d4d13a2063dfc689511599d619ec1f9822f07ce08c47a94d13828a440c675867b08a617f41f9822f07ce17c4118910f09ca344c7a9c6b50d9a0bac1368ea89a2700bc229822f04624444136802b00a2344c02f808b0ec63a446998cc309aa3d9c7aa8d509a274444118822f08a609b40158051005e1a6c6878cb709aa44543b18e911ece3d4c6895115800243940fb8cc91e76344a888c02f2222343c67d91139f6a3a0c40f5111805e017c04587631d62341c7da8d32a21f3adc881c22f0462326463c8d15221e017c09f802f09aa129404587630ec23a443d7845f0c9620541499103195d443e6978ebb057d443634c87469f7b0c347de510b805e00d46494a19a2160c7c18d8a18a217284c1928a28a21300cc0178c8ca20f19ec77451058ec6021a881c2f71f7943de87b8cca98fb1c7463e510180a63cb287fcd350e3a34ea87ecc7d0e3a3202242c0610909434e01a81fb1fce434a87dc6b51e1543e632f86cca1ef08bc116858903b943d614382eaa1e70184878c1fb011943be27286cc9ed308bc1188f68a1db0fcc1f68231045a1a5c34e830d025d43ae13f8056a1d309fc36647858f0a06e2873c14309aa2872872c05d03d2021a547c3e704560fc45778bb102ee2a3c5c783cb06cd2a3e5478aeea1c702dc09a80d8a1c30184118822d025e0c2464790df8d2a245a86ec45f21b71fb404550d98c4a425286bc12f1d692a3e0b78a8ea1ab435417d8d16a1ab17f42fb85f10bf63ad27dec231045a04ba48bc231045a04bc73e82f702623ef248ac41d0875244e1178231122a245c0154859845e08c442c90d50056246c48b84f71225435648c891509ee243a42cc22f04624354015891b122e02bc27e8858a1ab246448a80af09fa2152869c231045a00047fb8131024e320a868c1ab04a13b9630a840f1dc9433e14c829b1d25433606a823aa1970644864c3cb0439431e34286830aad431620c83810876430e3e687e28d771aec2ff50c184e209bc18550bf8c2e030c2ff50bd8c0e402285dce7b009618b285cc1cf03aa00aa85bc59d0b4214742ec50b58a3a170c2ac50b3853e0afa858c2d1062142be37386ed0ce542b6217863503ae0982855c6610caa1bca854c4c7097e1a6c74950a78c0e0e72852c42f03860972851c635038a097a850c635038a098284fc42f03a6097284ec607073a3a3431e509b8d12211423a909981ea092a84bc5f90bea166a84ac2550f371e6c31e439d8802033411d429d853a0e72849c4150e59424628d85a90a75417e30e905e8c5b1874316508f8c3a3942846c2990575422e1e2829d05750c4e3198742861f0c4c1f5830e9ea3062c7a8506f881a41ba844c297073941de382907697f70ecc1d68bfaa10f1bd43a1508583161562841c2971f160c32840c1c9043d40561d99014a0ff10d43a2464581de39ea321c60f0c5e1d24322462d882a38ca2e4c62d0b92190a810c409204140962039024a0fb101c73ac4271ce9295e2818a56a0f71024397507988060f24220507783960e6a58fc503163d41d63e1834ca0e7))) (q (ReplayFast.packedGroup 6 0x32be6958d031a46327e33c8ff4993319e47d94c939926276c0b789f2992705dc0b889d2991b339c007800d18f2334c0258c7d197e32341578cb8991b003c006804d009632d40278cbb0cf200b46738ceb03f600043b18e911d623f1413c84d305ae0244640c00f001a012c6614c7d801e3d520f4c1f703d234aa63cc00f1efe339a0f4c1e703d243da63bc26d009a00aa63ac139011531ce2708cda98e31a0c3664c6b85ae040a634c00d07e60fb403c830d010a08b40a9812a9813346c3998d1c8f4b1e942fb83ed07e217ec36f871d0e852eae69b87331a752e1634a8814963b1c142d04aed8d463d72547c1470019286e11782310cd219ac01549f98d3e1b4a3bfc67706921dfa4d4c2fb03de0dec7fb8f0705212656117823104de020401549538cf201047818278923b017c04549139ed23aaa437c4f119bd216617d8a2c90633b6440bce4308751fe61f685f70e8916be2d781ab199d1fd60b78bec8f4b1ccc0d247658942205a22ec1f10ad63fea09fc00d191204d409f8ca300de31b2033c0410cf211747da4047887a286201dcd2f1a8212646a6400d8bfa17c4006804704de1d9427283f3045e0f9c118806705620aac175803b08a600ac0508d2f1a0a0b7c873403b9a5e34146a084d500760b7c33c8279092e1176741845e80cf003402382b11931011e22e868f08ba39f422e8067001a011c66f84af1fc9011e22e800d008e0f9c1f982eb00ce17f42f884e50f4a1eec0578fe48f7717f42fb85f10bf6325416f88308f4b028442c445d87e633ac1f6830b08ba43547cb854b995e0bec68a44f799f60bec652445d8a960fb41f9830b00ce0f9c02382eb001a08ac22e8665120622bc16f80d51a0224e47c48ef288bb152c0a183ed07e60c2c033800d045e08c422e84f700551d96117823108a20124015454b87da0fcc1858067001a32546478c83027a0bec229822f046213dc7b4802b1d5602bc42d44f78bfa17c402484e5014228b451784f7015228aa033c00d07e608bc1f682310a961d941858067191e320c09e84f105f624ec51780a10055019e1f683f30eca0c2c2fe854b07ce011c175800d0be21eec3fc84e50f4a1354437806705be2eac05190e680cf050c67d8067194a1a5427880b705f61fd2437c22f046200ac489886f13511fe61f683f306161eec0a1822f046201247b4802b0cd61fe436990d490df0b7c2788ca48ff3216c05789368f7708bc11884970f4a01247b4802b0cd61b4c86a890312760b7c3fc47a599fe32ac68782df09e20bec5c247658a960f9c1f9804705d6003467585fd0be2322434787650f4a13943dd84971a5d1eee0a1822b0f7602a40508a5513f2035450d47bb845e08c43dd802a8f4b08bc118804900561e943ddc7bb015e39f23ddc90f05be33423d2c3e707e2125424e903f1a0a35342a6854f05be355c660836f0692241a3b2cceb07ce0fcc02382eb001a19ec87680911e0a3bca347c3f307da3ef22a5c3e707e6011c1758ceb0bfa17c4228865b0cd243ba023c231045e3aec2fe85f109ca09b40068047005611746448231045e09b4023802b1d76336c0a184d5092e21bc057899888bb114c66f432b8d2a3bfa133cd2700c213c46998cab0d6a1a5c369830921be343a006c2670656117427d800c88bb08bc11891091d76442a006c32b001a117464a849f028a33ac1f385f11dfe1a3c34a86911936323c64f86b521c209bc399814d10e2069222ec00d08ba099c26a854b09a633ac1f9822f07ce08c42868d331a760244175874904da271c754454b865600bc0a2826709a6003422e8ceb07e608bc1f382311d760bac048850b1a0e35140308eff0c963fba195c26709a6003422e8ceb07e608bc1f3823118d2135463a8ebb05d6024463d426799d6003422e85fd045e17c41188267065631c475d84e518f61a5c136867b0a961ad41f885fb0a06320438e87330e921b7c4dc86728a970244118822f04da26b4754432b87ce0fcc13a82eb04ce33ac006845d0cf617f4117822b065631ac63d869701223bcc63c80530d623b7c0ce81a30a670f2c15d432b98f60f9c1f9827505d631a416f8ceb001a117433d85fd045e08c434b80911de611443588edf096e119463b802b123a14cc87e426799d6003422e867b04ce125424f8ee91a89099e0a2800d08ba099c64a8061045e08c41958c8d1d76442c649808b0ec63a4422f864b19363bfc27890e119050cae0308ceb0cf60fcc1f3827500660bac04587630ec23a4477a8fc51926326c0488c79191e120c34a89171905099e006845d19d617f41f983e70be200bc195827504ce0bac2a584e5012234ca2a5c99506560f9c1f9827505d60514006822b0eca2bbc50e891317560534029846917622a3c2a58cbc8ecb11441f383f304ea0bac0a2822f04621d94015815310a91d961f383f304ea0bac0178145001a08ac029846508da286c5768bad029a152c65e816f02ee00043d282768a9700bc118822d00c23fbc045864b0ec63ac413b812f122e05dc65b8cc3052e152a195c00d08ba33ac2fe83f307ce17dc2f885fb06560bac4188061005e051433d808b1a0e1d840488ef51de631e458e432b932a00bc0a28ceb001a11742fe822f0be208c475d84e50eca0ab415a8d111a42017c1954765805e05140308efd00c217f42f88231045e3aec2728995005e) (q (ReplayFast.packedGroup 6 0x3da47b18eab19b6338c24c8cde80e700ec2fe822f046202540578ca300e600ac229886f0d1d01ce65183ed04de430449b82fb19a500ee2fe8ceb045e08c40d7800d1e3e1384039826f0056114c158803a80e706bc006822d1e3606bc00685fd19d614bc03984951e3e1384118822b01f60b5c26983f3045e0fb418581e9034613dc42d885d0055068e039849519d617f40d7800d1e3e134c2708231045603ec16b8483034612d469741e984ce068c0f441af813a01ce02381af001a04fc1f6807307e601bc185856f0966152a2b7c0750bee17ec0388599045a28ac5198a05013216bc4ec44b3835e003403a85f70bf6011c038859919d6441c15b800d00ea01bc1f6807307e60c2c09f90d50ade28ac5198a2f08f61eea241c231045603ec16b8f1f09a6068c24141af99d617f441a403b9e3e33ac118822b01f60b5c269852f008e00ec6828d2f034719e40d14047835e011c03a84b30bfa244a347c22f0462266c4cf802a808f011c67345fd801e010c006452f845608c417480fa8907349c68787b71955068e020852e808f011c02c84bd18d9011e675867b105e33ac33d8ee907e60fb418681a3035e01bc86a8483008e02542b7c13f07e60f9c50982b705d5011e09f83e707da0b5c04a82b9008d120e67581a3035e3d8c03785fd0bee17c42fd8d171a6635147db8eb484cf04f465541e9827a32920d7c05918d9068e02c800d0346010c63d41a399d619ec7b486b080b333ac6738059092a441c02c81a3093e35120d1c059092a33ac673869b1039016602c81a319bd01660d781e919ce33ac22989951eca01642418e7d026215bc66d8453132a08c4117802b04da099c115803501161d8c74889170c96117c269810305ae31a2133c2671a1d15be02f8cd28907114c0f489950906017c02d8ca689070fb422981e9132a0fcc1858231045e0164015826d143606bc6738ceb1eca1a6c369856e84cf08ac1188cfb04ce120c4a94059835e339c6758f6508a607a44ca83f304560fb4118805900f60514185868f21aa15bc174810309a634cc01a808b0ec61d8474887af08be2054325871d0526347240ac03508be192c33a82931a311a3e34d8f5c8adf051411582311a0e34cc019895301160b5c3b181031d223f1a133ccfb1a1e00cc86d8fc4835f07a46758ce70cf6003409f801f04ce15bc4ca8fbb035e3c340489111193515be0d1800d003a007c6758ce70cf6351435a86970d1d06be0f4800d027e099c02c801f19d6339c33d808507e60fb44ca807f00f63eec185814d2216022c3b182b5035e323c6438c83135232420d7c3f107da0e5c116856f1a1e3324653844909aa02dc4368a0b035e290a2b7c81f0ade332c40a8ca0903f347c654881589aa21622b7c3ed07e20e8c1bd89a9072e32ac26a8a4284cf3bcc67382671ec2068c6738ceb220e3512133cef3001a016409f81a319ce33ac2568c95005e022c3b087af1a8a205403c80771a2233346a487331eae351a0d1c1e919ce08bc1158267005e00c42b7910b221232147a682b5192e32445d581a306ca207a5d5cce70ade099c0178031190a442c7a68c9722120ad46488555103f1c3c64e456f84ce00cc2b78cd08d1f1e94339456f99d607a41338035045608c41748c730205099e6778ce70d2e33ac35a856f00c207a433d83f304560fb4118868f106a04c404587630ec23a443d786d305ee3fc4604830b1e1631ac08182ad09a6099c7e2845f194a192c7f1426788a233ac33d86b50d2e207c23c82671dfe1a445d54c6b88a2018467581e90ade20d409882d705d2336c634c95319a130261848cd2906b08ac11880fd0d9603ea40fc01f1e2d1a3e34b86b50cda19bc34747a58d6a1a3a2b7c00d19d6339c3d2881500ee01e434b86b500c204fc04587611dea1ebc36982f71fe233242b78c08902b1a5c35a83f307da3bbc34b86b51dd600323d2c061027e022c3b087af19ce31a43d288150c96326c7f782ad1a0d20562fe85f70be217ec77f84f11d691e9668b90d51fe114be22f8e8304f1120e2698c6a83d3003c006804d0096013c0168ce703d2120c3d2852f102a0abc40f80611a4a32046998d07193207d441a87aa903f349c65e8d01195a348433c81391fe9205667381e909061e94007800d009a012c0168e7d055e04c467587f90e3a337c6598cd719a233c403081f51fb91e9667384830d3a005c675867b0d6a1e9478544838906005400b8ceb19ce19ec40a8d16890707a400a801719d6339c33d852f0906205635a86970ce61e9635a8015002e1a3e1f385f10f49120e147802d001e1a3c658805f0272022c3b08ef509063512297c00f001a013c252849f1a4d07a6007800d19ce31e47aa805f0d360134025804f005a0054007801719d619ec40f81e90a5e32d40a2808b12a61d8c16b8e911f8a134c0488cc28a5f013c40f805f009a00b4675852f0ec63a440a288151fc2117c6818d5109a6254c16b8090902b013467586791a0e005400b867b07ce17c435a87a50ce507a640f805f19d632ec67f8d2b03d205147c18fdd0ec234cc69a87af0d6a19cc36a8d370d26205448b8caa98f30514673800f001a013463c8cd318fa013c0168c8d055e32bc0fb80010ec63a447588cb71a3e3f4467e4cb7801e0034027804d005a33ac65b8cff1e7a342438e8d0a996f33ac64c8fc321fd) (ReplayFast.packedGroup 6 0x3d3c71a89f88f1f1e3c3e2508586720fd283bc8410bf23b7a839c27505dd41861ff860b02ee08e2820c419087532462108c90a06b1e5411c4f658f2e1f0c1a54e7f836a18a41c2903504a538f673f834e8883103c7b28440887b38f421e904087930f2462b4ca98d9e32a27cec36b00a20da2022c04505753c6e188830d00f23c6a786c40f0dde18543984d279a4e418271ec3c71c79315678685c10b763152786cad30b722b0a693cd271e1938f67ce84351c7941866938c20a09f0b44071883ea0830ca41938ba88ccf06b40d48b7e8cbf199c32f87069d2b170c28e884188c63a523e8c7d110811a9e3538706a01f1ccc807502f84e209bc186501f824e430280dc29b061d403e1818398a01314742e1861308c6155a801c1d3039a00aa7fcc3ef0621370e0258dc29f3b10f47fc8f9c9d73184c75c4fff801e04a27b2cf6514253f560608fd49ff30f1c6774ff78b76319a7fac61d0456417c22286b502093fc637c8ffe9fc314742af855b0b863d8a7efc5250bfd34863778d209fbb1e7c7e8c78d03fd3f1e85685d4936b26d44dc802a9f770d9c345836a992b0ccc64a4cef99de3eec5f04fc582ce18b27deccff07e93eee18e831917513ede2838bba9ac706346b14fb580ee076a7d9c63504c93e7662b832906422f82781c3331e053e6e31a81d704c93e3637c851b0b4e06d42ba4f83866631ca3a9c75301193dfe0d381fe9efb0edc4514f698c6e39827b3c69722193d961b0862c9ccb399421d443d865210f465b4f598df2146c2d7c6290b5d3d5616582ec9e97182c7a54f538c160fec7a5c16f04713cf60e3904e9e6f0fbc1ac82ec888b3d3c08286370d3e39f221ec40b078e10f41e3840b07d20fac80f844486bf102c1a982ed0be20d7c3984f0588160a1c7824f2388161bb4364872a9e430ccc1cb4f1f84c201dc1314f1780e2076a294c5290bfd3c4e3e487929e1b0ebc55e4f09885238fa783c16706dd3aee21a8eba9e0b03cc1754e5b8b52396a781c1d707353bf60d483849957185c6554d1d8c6e10dc68e4ef38e0a1d1a777c3fb07f22bda775c19106d93b3e3688ec69d771b443678d029d6b1a1c1b74ead885a08b40e184d907ea0c044234ea9881e407a741c71f1cc242ba73ece610349370e14183669ac70a0c1b64d378dc234da657c6ef195d356e37a8cac9aaf08341304d55839212242ce4d5184e634126a6c5eb2081352616783f485eb070417a4d0181f234026a3c1bb205d35160d38f409a83108c12a4d3b845e0cd472a4d118246344269bc287031a0db269ac26301763302699c6371c9934be0c08193005534ae3158eda9a4f0edc1d68ab29a4b0fbc1864d23883a0edc40b852e9a4310347914d1f9c86095268ec2a900f23e3268dc1ad03fd34661fa82cf0da5345e1d68b5c9a2b2b540da8a869a270fbc1f283689a2304840154d0f82fa00aa686c26102c60782685cab3186206ac5ae4d09866e1b7a490c921124a19ca683c78f0fc9341619a802a9a07102c72a8e6f066e19ca680c61b0495329e3818ca699ff132c26682d499fb39bc7ce83f499f7107420c8b5c99df0c741918b8a99a3106c6684ceb849238cc0258f2099a70b1c1794cd188322f52667c33707e9333632c86550e0d3236646836e99970fd473782cf0ce50d4e2058352999318ac661c8171db53306130826300ee04a265fc04f08ed32f601081e0997705046b94cb98f22204265bc507188932d606082d49967042c658c62b04a932be23185cf0ab90d4e176835307e932b631b84370e8d32ae0cb824a99531b443394ca78dfe19ca40fc617103d32961678fc099471f9c21d4ca18b9e421264ec62904a9326e20880f905e1325e3678fc0992b10bc1fa4a2b881a28aa648c1b5191f18a41294c8d87de0bca643c40d1c65321613e82c4990700f47ee49179226245a4d4c05f1351320611590be98fb017c8784c7b894243ca63cc60320c131de02f8f088f771a243dd44438852110a27bc62109ed016633b805898e710c483b4c6d8132422a635c62921a114c601890e4870f0ffc80443318816406a114c03d1fbd00fe01f8530844f05841c3406580ca3d2a0adc22702b502e611480b884d709ac198486d880221b2634c06d1fe1315e20490729813129c7ac4bab80e23fe2547c4111b8528ae30b90029437101c12342e98d0e0ba2133c35b04cd08c63448230932b114c4ca4a138c3a424a4cdc4bb1e6d24de11584150e621b1c36085ff0a4619ca41bc42b1da220dc3a149178c6e04147a78e4d0d3e1c1a489c429214121be21a86d1053639e2436c60d21992166306843b1cca433241ac60707fe16fc31e8e8d217920be12490bb01fd207e719824901763a6a40ec40f03221bbc1b54815852e3caa3ddc46f0c36426a067c60d019d1a3e076906e8d0703bc7a845fd8c42181c31e45af9d9e094a2b7c3eb07c20bb22a5c40d048d14be31481ab04a513de2d28e5a89bf10b46b144d9838610bc1cb44b587de0f8c13e82ec89670c3418880bb201d126630d824889071b2c22340cf819e08ea174c04d05d20a321f6c4d909be17fa1a4c68321f5099e0af86d88463014c7cd41e989763df20d7c0410cf211820d1c5c10b7e16c462b4073845e08c463b4059869209ea023c077025d00ee02c8c6d0076011c0378a8e808f00ec0238ceb00e6025424a85fd001a)))) (q (q (ReplayFast.packedGroup 6 0x336e28188c48c8318448d3463f88a6336c31f849719bd18fe8dd845508ae15ac31f86410bfd15ae22991b90ad5336e22984511bf237c466d849d236237ca8ddc45308a237e424b8e04a3731254331865b0d6146de7208ed9236b18dc47f51b384fa0bba8d8c6410c7e3982401c797100614e28d6d1ad0c7946be43d843d12bd46b63118621138146ae281850d135946a6281899ea34f18bc73050f98c46267a808c65521f1017602e803303de02326fec6ef202136d6203881e80cf1354033456b9bfa381a2b4c5691b6a15b470145698ad615a46df4c4d8a1a140c6264dfd893a37f263bc695093e051463b51a580c200c40fa808c904f13c409e8a2e86cb09a441342e986ca0ba2246c07f0b1212ac24651a38d2e1a8c15f48498c2621242af51a182de3f447a55149885a45228cfc3ad208134660d48edb074e3f72043c40b1caa3462002c005010d467607784e6a33700cc0454f118d2a3c428ccc5f90bde155a8cbc6130aad2956289851714a94656204872aa32706a4210914aa323102c13e8c8ca0230ccc1df9010a31f10cc31b8f8f04c206ec688518d8c0e462e28189fc9f831b047e051898d8e1bac398518787ee422a8c2c74b1d6542f631085ab0c793f3e1ff82389f1b18a47c64caf832232ba650c617194131ee0198c7a9ac70f2c6b14d4782fe351a64bc2d3192d016601e805888871014221452787fe42f219ec33d0a4d24de30e89369ee701dc7b947a580823f3a259d02f0965198633087a4a3030fec8c050ed845e43b28c1c40104754606732823a8f5305f43d4517f8956174a8bec41d0a5d45ee03e8f289a8304246a051798956175a8bbc6250f26390409e825488e7156c2ac86f1009e11ca65fc61d0c5a0d948b844e189c232fa8bac5f90bde156a8b9c401047145c620787309f3b1b847ce516f866e3c728b2c26d22c945b630e8730a2d703041fa4cab881a32aa8b4c5bd22d13d162908f44a2d316fc4f04549866e152264ac22d1929216620088589a5f34bc719516787f608ea8b2c27105d9458e302860318752f9e302860317cd1ea629287a89d9718143018a5c9cd739ac2378ecb0d120db2675c61d19d51f763ee87e4a2c3181c302860316453cde2058f369363181430189b0a2bf103c857873089c718642714d51881a35441b5836904da34ba8aec1a72295454e136915280af0a0c02b515ba2b6216c18b8854a2b70c8c18e8902a2b32ce44368ada81d703ac0154f45866a3d123d4c3350f511e6e0ef81648dd318943cd82508a931ba478e45438a92150a3f6c7ed18f9332e2058ccaa2af154c29b5155815e0542687c04b1a1d454e13782baa2a3108c5ec50078816401a8a7c68508dd32fe3428cbea1e310c437f90f0a29b063402b4ad18b7e2b428a5c6250f36094a8a4cca70e8d2b462d585b515a13e4e1998f92a28f050c0a28d5ca28b16ac2da8c46a28707142e58598a28310341158d059cde34141fa513f85f63762299c27d0a6512660778498a27b10641c151378b7e44da89dc81704a944e61d68b36a26f16d455c50958c4a107484a51358b7e1c5a899c6210ae132f600c8cbca2633d6c648424f88460894127512f8cda196c37951198156054217ec16d035616c421182fca227185476b872c9c7b16ec0ff87890f161f243ca838507a63d2a685c6e31c790e062d881ab05fb3f74297424f9c821f243ea824f05fa0e02333c6671a1541a621091189f6b1b4c7684d15885641a21e3c3c1078e0cfa092c1251f69199e3338d149feb10dc11584151cde3fd20c3c0f3030e090a86bd0d72226301a7ffc0111ffd44b6008800f024d0496010801b02490af615e82bb01621ac2895c3cd18ad44a6319907ea24f0f2c14180a50575449636d833e87370e6c0d382569cff108473f511b8c5a05ec88d90a4a23b186c0c3911ca0d30f1c8344d018822340284dc1a921353a8e03e8ea2a24718d479f51138872444a890c3f7069d447e0d387e8a23b03d4122511ba1763442793ce391e4d42460b89090a2331e7c3e68efca22f0b241fe87549dfb0cbc1d38efca22b18b485d81a08907104c2415113a1ae0edc5545111865e106482090c30705407e011801d203d443e20983f4a21b1a243794fb786523eda71ec3ff1c79334e13a8cd29c7b38f4830510b9b3e1b2c3998701194a3b5a884c023003a049287ed0fd1821441e37c85a70e29111621b822d1cde111439751038042006c0944fb7996e408c7db50ff874e0e12222c6c3088943f627e8c129a3716c468d4f6587fe05b47b28386a1ef1c147a046dd8dba149419f50f3a1e6368a860d0f72182301a87bc3b307523082879cf391e5943c619d8398a1df0cbc1a646df852e10b473c45278a4e1b7a862c32f074a4312876c33d07e94136212904ca1d30ec47328386a1cf09b413782bc9c7b05dc71e50e584fe03dc17750e186720e6a86fc5a31efd209e2258826a1b706ac0ff507589421a5440c476da0ea1db286bc3b3076a2af286ac10b18d53ede1938fb69de710c477950d382ee1b8c1a750d18a0e2dea866d061177d43061d68c009f3710bc7cd50bf852e20b2807c29709be0c3c1f7900e904f01b44138c68a127424c26f4d2584a2069c84488150e66349284dc4210f9239041c0824f051e041c185509387de20527e8cfd10f2d422e1d9843a9fab0c147ea47c5820a) (q (ReplayFast.packedGroup 6 0x1ac1c7838b0a8a37a481080cf0e6a46f400f84550b0a22442df83af12ce1c144c680170c2a24944a38e611e52239c0d58cc4802f00a400b85d5033a078c6b54585819e11542078735237a19c43348663076e21f41d6860711161c14199889f235a208c3ca8e3102ce24941b585d519c63a0a22ac45520420edc1da894e88ab408444883b3110d0e56229845707290e3e321845108a612fc2d180cf0a8a46ac65683cd1d0224f466d8455018e246a035cb1d00d6151421b8cad0c6e0e3a1c5c5451c3501ae58e85450052007c0358f6f03b607741c585850e8d01ae229845100d60abc260406b88a6114403584c1092a04c42a282b502a237642a28cdf1ada1514229919b0ec21ebc6ff801f004a3d246344cdf8a8a373a58ec45308a212fa4e6c637133110162028e74938322a408988c4935b059c11c49998e963b424afc4011e95089e11383f491db1514656863712bd21de8978730901b16ac84e474188561d02272c545101a13c46cb445588aa11442728b1d09cd21ae2df863c90971434476480d8a8a114c6ff463f901a396a1c7c38f04c114261fd86470c7e21ac31885d10b8e214c4258d2310ed10fe21f89ad0a12267a21fc4f909fe2662201c403087d23ce08f8cde8a8b190c06791ab1bea190c47989bd019e168c22a84510a8a186427280c701e224f448dc6070c7a208c3ca823b0802140c48d45458c8615144dec871019d23ce32180cf10e2190c06788f319b60f3622a8451079923ce32191ab019d22664e089bd113223cc4c083b70356273258ec6690cb6186436643c7878e0fd22a2c6690cc62c722a1c74b090508de0b380c7046d14d622a845108ae15142a185349c57114c2288d6e879b186c1e64df58c8e033c22984511bea380632380cf0ad646a26fac4bf015e21c26b7c0b1097d2c763698a55823e3e3a4e8d17d1c86245246cc8d9063e239a4e6c3fb234121c6281851710e1231e3038603118d271e2868a54936b12544da49b9876e0fdc0b886e320b610ea4dac5d90ad5264e76a843a92e718cc229845703962c724afce4d1add251e1168f68927b188c31288f2924308ac30d8e6091ff05b40ff48bf8c0e181445f489f8b7e16ac44f48cf84aa32cc084893c90f7182c299c6e31cb9126e830902b0a750f3607784e4819f033c46783cd13261d2c7db905f0a6621ea1e6c0cf119e0f3433486630cb619b41fb83f9093646ba299c6690cb63a1480b86cc879b471406788cf079a3a14334865b202e1b343a5905e879b264c1e6853312bd228e0778caa8a67033c46791bd0c3a3944451863313a2348c8da43cda38a033c46786690cc6196c33683cd0937405c49043cd93260ecc4e687df238a033c46786690cb60b5c8de83cd20be191436643cd8c3e39044c986370e7218cc39a89c711fe27448db841d04a6095473f8947034e041c85f8972819f126c33486630cb611543368451079a264c1fd8df50a6646bc43d83b3139a1f843ca8239046a033c30080c7019a26e427586cb124114ce1e6899307f6126c33486630cb600a400f80170cda009418f8325128e24840558e81136a183411c87950fc2467c4e6897307660a5c299895e9beb0f344c983fb093611542288f7d139a1f843ca8239046a180430680c709ca26e24e6c6690cc6196c336883d233e10ec48a894712e6105c47f8329064a21ec490811f052e3bea1e6c6630cd2315c1d19063128e3dd44af83ff0466126c6fa89cd079a0f044518973065e107c1a787bf0f923fc44e8874b0c663ed26fac029002e3b9a4e6c45108ae1b843718535139937863a58ee48937059c24d8fc5119e46e4451816d124a257a125c61b01de092a21fc3bb087d0e5631985a0871f00a400f838f072935be331866d0e0f1c1c6b4c4372141269e207836a924b114422b86ef0a6b18542af449b9bea38ac4c991c30b46059c24d80ab042e069c6b489a70b96173c4e889cd0a3614d41d983ad12be25cc0e1833311fe10742d786f508623afc207829706ce251c13e8317124914d68e18e2b132637d424d81670156085c6b489a70b9e27342288de10a6a37ac8978cd70ce219a43318def1d061ce46f44d698156114c22884951ad20ecc1d6895f12e60ccc0e5881d0ba5126e8e091c309360f148e3449b842a269c6b785c5078a126a6b7c3410cb619b46b74df5a386196c33691a7042a47041a083c5238e269c24d85c51adf273437986e31add126e4b9866308a619b422889d10e0e1be46b88df70936380a6b7c45308a235bc6fa8e00a38f25cc1a086630cb619b42e585cf13a21c1c4e686f30df21b8c70e51a7a35e38ac4c991c302ce114c1d98de30c5a233c0bb89cd0b9e17144d391a713a137d624d8df49ad335a46f0849b1bc539fe19783a90df239fa8e2cfb710f538ae2048fc5119e196c33191c30792257c0bb89cd0b9e17144d386b10e9619b433189d108a635844b98707138e1be423d8e2a9d03115422886cb01e23a028e1c167237e27348e1895f02ee18b446751c38796470a8a1c6352285470e2b589a702ce38b28e0c3cb12bd46fe22884570c2a15628dec22b0c3a39828ddc333077610941cb51b9939a05bc451485d90a621c476c885c8c63183c22a84570c61190611586408c6308b43184fd988523f62318c6310bfd403e218900ea36318cc2ff51a788f6271a66fc43304c5) (ReplayFast.packedGroup 6 0x374407d813f112a0f041fa823f1b520d144778906878309bc6ed842f085a44246cc915b05f624ca18cc131002a008c00683bd07820f1418c80fb04561054212c4311cdd0c6673d8015004e066c6bd831911de1094191888c91df0c8c4a5442582da268218cc907110205b4455413f84561092006c00d136a03340638431027e39bc18c88af080e0c8c4994319863226d2393c109021b0434477400d885a26d406680c70262005400e802704da00344d8901f1cde18dc7268e7b081e1c8c393819b1c3e22ca4dac507123126c616f8dcc93430c8c45c4425884a101c737499f865e43fa4c6c74d1d8909fe380873e814b029413f82ba93031bbc72245938d36164a4bbc51314ad25ce14b8ebe92d7145c28189e492cf140c2868ac486230c44341830a92a3283427c8a0a929f0c44817884a928f06d41d486f90842393a49ec5a71eb1205e40b8252926f0ccc1df836a92631b2c64d42d385a63f02494c1ab0b5a452a492c433023e0972490ce431db1109e2138e3e923b16b431e491b834a1d0a485c2631e3e1cd2482c621118914ee371853a91f314940e7859a91e71c0437e856a91db16b42fe48e9882a18740ca909880e70b2c74b830b1cda01cc17545578ab644042ab48e78406341c21d48e19c8238ba39fc6330e7d237620e862f9fba094a307c62f0c1e1d0c0d2874491b30fec1db849b9cca3d2a173c60b02ee126a171c2e305ce0fd23f9c6990db615aa242c695090a1fcc48e409b814e026c01548d3806a129402f90dc817702ec0258016919f098c463c3e104911e0e3778fe11e19069634f872f0d6a069202dc05b18e90dde35a86a10ad509ae6cd813b1ae105660ac837704d61e0c0dc48c58c0618f245fc43702c522f628d86210ae522de02784e108ee1a2439848b58d6e02fc26848b1893e3fca00bc0171c8d22b600b8db49153005c8a4489f802e463a44cc0171a5d225600b8d509123005c665488b802e457a443c0171a0921f600b914090ef005c8894871802e343a434c0172215217600b900285eb005c17a4853802e446a427c0171951212e00b8d10906f005c75d481f802e340a40dc01719f91d3600b8ca68e6b005c40f44b3802e12ca341c01721f50d2600b83488ce7005c49b4671802e20da330c0170cc119b600b90b88cd3005c74c4663802e42ba32dc0171d35191e00b90468c83005c8184631802e3c622e8c0171e15171e00b8ed68b0b005c3a641a5802e06922b5c0170ce500ae00b802a8a8b01d47c4451582763f8a272c1fb20e9115e02f919a88a710741fd860722ee08ea228c3b113a110fe165842d079b00ec1fa439587de0f941b340eb802e037c0754383802e039c40d40cf89c244343984073802e1a1c87d4029802e01cc00640258a26313200fc01721e232a200bc01f10561f9c00b401f8706139400f88f90b8e190c06785fd10e2212c1e688a8802f139400f8025005222a400b832910a500a600f84e5004a0c9446990210a8a0fec8cf88d90dbe238200fc643019e21c432180cf004a10741c185c7072a007c30383fb235a4254318919f0876208c08381a707460ecc3ca8e3102ce10fc0148451064a424c4854451804a0c9448240298a8a412c2098028887f0c7c012402992624124494401f802e171c32180cf004a0c94456801f212a3a0445f401f802e13942a28107209627044584017802e19a432d801f0c8a46f42f58028872b190c06786250b8e005c22884570fca201431e86070a2a336c6508683087d0e0e1ca8025075a0e0a1cac5c70c86033c319801708a617142e8856b0a8a009484a810712e625ac08983251262412c48543838c66005c22985c50ba215ac31881a7072a1bd42e38643019e189431e882b0fce20843e48025083a25cc21d83d307f60fdc2c28383237a22da2c2c5c70c86033c319801708a617142e8856b0c4a18f44108e410a8a009484a8107083a198c32d85cb0d62139414782fb061e24a4467885d01560f2c161456b802e114c2e58643019e139428988e888a718cc00b84e508a6115c2b58599034e16142e886311c5623a2318c5c70c86033c2e680248ba3190c06789b11242231a2c2c585237d173620e914a8b0b115c22986330b32171c00b84e5004a064410385851bca0ecc46e45c7802e168c7158e008b0b190c067802508ae114c3198599034e38bc3cf87cd0b2e1bd400b89730b8e46f42c245c78c86033c012845708a618cc2cc81a71c5e39043ef801712e610742b583fb087638ac5fd4585804a22d43f488b68a6b059c71845158c86033c4d88645118d14263f384f787f6467a272c8ed002d00a65478e51082a1b3443b4025a042260401480250a06033a012c025002d0e3e08f90a4805340844bb86430a26033a012c5d10c8d007e82e8017871e033c32084f7071e033c32385a3002e408400f802509ca17342e38631024e00a227bc38f019e005c81088690a12213a272c5070a2a267a22ac6f509ed0e3e31c801713790e2e7c8882283c70fdc1d8843a80d718d44794017802e190c06740178cc6005c32d86b10c7201ac2b589b50bae15ac67386330a6901ae810801712ee43e444a85bf076e01ac45e860707f620d431e895110461e547188f4b02ce24944d0406b8cd2196c3368e7b082a18b480b861d01de1b346f38e091eda1cc2014c4e51132231200bc0af0c86))) (q (q (ReplayFast.packedGroup 6 0x9bc09880591c1e012425d84ad1ae2054c70181f700c2320c70c8e171c3a1ad42e384e080cb0ac46b84059896e0126158898102a5010e0fd81f51c1e3d346d54009808635c40048e0300ea15847094043808637dc2528e13008637dc33c805f028a234c4a98e1909a60b5c0488e168087384c0048f611c0500260218009093e35c2004c0430012125c6fb400980861254709869500da01244cd867f08ea134c295820b0262127470784b91e9a38746d5803d00b21e8c3d387af0ee6019414a8d9b028e363c16f80d900121dfc15c8ef88417384c33f8043092a012423a852b093a383c10582b909723d346df8ded1c3a36ac01e815703d61dfa22bcee91c31010e22b80431ae1115e709869500da051470c84570d2e1d843d782931c2e0bdc7ae47a58e3a3872021ce130f6e366c4bd8d8f00863a940a387a30fd61e946fb84bb13033d8c70b497b9c32019c6fb84bb1c261a5c0338f2f1bed25ce30b822b0a3a17fc3168e7b0cb622d446385510b8e122c2cb48c7882a45b2009c25f04ba17ac463400f8026003c0f0452782ae0df40f581b88547149c74688ec80e710b4165830b0546104c0398647045e4212039c413085a0b2c01d8ec300e525561d983cc8fe718cc3f9493d87f61f7c3f08e410f2a38bc0f68238927710b41f7833b062124661fb8918917b169445e48bf8c6e22fa49cc5c513011e0e30a87828f6710843d9445187ee114243dc17710f51fce0e590f684e709cc3f948f98c6a23e2499c40f1bf924b630c9188916b137445a46c58d8a329248dcf1f1a1921a6434848292330e948884899881a2262484c3f72189241e1d78ff092070ebc68d403980723fba477c4211df9111620984448cc319bc33048ab8c663b1c16988f2910318cc479874290fb18cc42ac4090856183e3a5891b133111860c58d00879b264c31e43c18e92183a1cfc4130d9640320edc21510c9007600e812f84e209cc209803b025a0fd200ec6650cba00748738f79078100764778319121a09c400e8909077a00342308855025e137c0ee810711a2246420e89150c56347a097c31906c500764838881063209bc00e802700460dcc1e7839f12060f3446881db035236c417d812f1b210f3620783cc873f22044778319121a106400a8271003a008c21a839f10fa077445588d119922462487c62b102d241e18c890d04de09c41e283cb1212118420c919f0fbe3904483836303ba234421a830b020e32c448c490786320e7a477c319121a0e8c1d688ef12122204006812710a923be1db8319121922ae1fc83fb115504b621b812c827f44fc6cb412d920e23bc20b83e1063203f41378271003a09b401184350e7604bc6cb913f06c6243c09f901705d624e409680c710b5241e4778319086a1d241b1813f120d243e1d187ec920f263c286897a91df19ac33284350da6386a42dc60d23011fb6332865d21ce1fb48a940fd90b60c6407e485b847e10ac10a8865047e10d418f885a91bf0e941979120842b145c10a48c191f63b644e142158c86141c4e140fd802a008c10a839f027e03f2457c963083e24ca10ac27104da0c641cf841305d504b645788a5025a2302104c209042a166a46ac3fb0c1a08e244ac51b05cd220e37a87ef877a25ca3f6c0af0d61136620c841b09b2077449647d38c4a3b6a3e5c5b10df21c521e6c22d07991ece0da893c89370fec24d47278c4618f238bc5b51189186e3128607087646043ef80c71c820954083814c89b3107420c88de894f16c408444918b7646820eec26f04e210cc0ee446187ee0fe4483442f8b6e23121e6c4371cdd0f068a98319121e02bc1cf42458c3a09121dcc43b20521c5a1cfc39f06520c9442a439f90ca0c9c486436386c6240c192893286c70c6c18f890c863310ac138827308120f320eec11f061504fe365841322c9049e0559152821b106420d892c821318a40d588dc81670ffc874400d84e609b418c813f0dc200342078368801b00342838954801b0e7c09f86e1063200340988015004e09b40118341016602c408680fb01fe186c0848127047e0f841b181a108c64012093c26f002a009c13985c303420d8c1f083990b160e5a084c131002a008c136800d063204fc08680fb073e02cc058801d004e04240ee842f047d04260988319027e09b41378273072e3cac2178108821b36041a38d8481670e7c18c813104de005400e8273004602cc26c8127063209cc137813f073e04c400a801d01661364086842d04e20c2a086c26d026244241dc872707822352084d1090772043408483c1821624ea086c26d063204fc098826f04e63cac88483b9021a23521dccd95068e364a1cfc31922a504fe218813e86c7005401180fb0f9603fa09fc13f06320034098865d04de0054138866f04e609b4011837307320e5c11f80fb1b02360c6448d851f0a14ac1b185510a9a35ec6c38d7d0cf232643d187ab0f5e1fbc79984611b1212542484363801a04c400a8023027e08fc07d8c8904e219bc32e8373063209cc1378399072e0fd47c28d851b0609b46c08d8b06c635ec1a281f90782072c7168221073e362479987b10f663ac43e9822906460ee21e0c6ef11050d8e29583630aaa3cb46c38205008219e46ae84a70fda3d7a11fc22b04e209cc20a83f4827f0c640068131002a09c400e827304da008c6c68cf11bd6) (ReplayFast.packedGroup 6 0x2ea0f2c0011319026e000809a83bb00041bb41db800223ca0d2c001034906be00083c083370004485415b80020e0a075c00101d5007e000801e802f000400b4155800222b20a3c00111510506000889e827b000444c41398002222a097c00110ed04b6000887082530004434412780022172092c00105e904560008852821b000442741038002212a07ec0010e9903660008e7c81af000439a40b9800219ca05ac0010ce10236000866c8117000433440778002198a03ac0010cb501be000864680db000432040698002204a032c0010b8d017e0008584805700042b54027800200aa011c1af0cf21d6200ec0691ead00565558a8b062e2a62006c5eb04c10006000812d047d000618c801d0002076c097803b0fda04b4737840f001a0f3a000c64300ca079c03688b911c601bc1d183c50796258c4a5832f1cfe342c4c489830a3a171410a861510ca02ac136826f025e243410a88b9131e181c01380151baa37246b28dcb00be16f40008761025a0c6c1b187af205e0a4c399869300090056486803b065e22e41ff8223002a008c16f82d904761e4c3ea8633191633b42ff84dd020501be09381da80db019401386650cba09bc13682bd07460f2c03688a5119622cc10a862507ee213421d80ab0fbe390412a810702a101b61d1806d11f60fec137827108761f7c72088c11386250c3158255020e40ca036c3a301fa181c8c080c70156054a032c6650cba09bc13682bd078a0f2c07e8637086e077433586650cde1fb436983cf0e0e1d1a013c12f004e019420c84d906522182032c31900da258c210806511c501b608688ae804f01b401d8425001b0c6400688651172005401387ed078a0ef4446894b033605b46d687231b4d01b620e806d064a2342036c31900ca0d8a00ec3250039019e206849880cb295407e405d88163e4a02dc433221d01561408f54809307cc0f78d6a80871864398403f8e361bea01ec15700c61d3a004c063016e1dda002ce13000a01b46b84005807a37740048043007a377402f80051bee00d46798cf700aa374c024803f0f621ed474887690fee31f40468e0f03ce07d40f78dab1b7e057479d87ad1c0638747888edd0cea189c22f8f5f09921824296863e807f00f46ee805f000a37dc01a803f0fd61fc477a876b18fa02340458e0f03ce07bc09880651b7e3cec7018f110ac63dca01fc0551ba600f46ee805f000a37dc01a805d1c06019c6df8f3b1c1e302470e803f0c96016c149403f800a37dc22f803f09aa36ac70b82e91b1d019e01e8ddd00be0dec02d829080cb04e46cd406180ee01d4092405d807a3774634805b85ee385c7cb8e1880ab00f405c4049800a12946fb403d800a37dc1588d71094a00146fb82b11ae200d41578ded055a374c01e87631d623f0c0378e16807b00f46d580051bee0ac46b88035055e37b41568dd304de016c02e8d9b1b7e02ec0338d8e807b00146fb82b11ae20abc6f682ad1ba600f42528c9e807b05146b84005800a35c4709803d0562377201ece13000a01946b840098012374a002ce13009236fc0028e0300fe3ada002c0051c2600f46e982b51bda33d402980491b7e0ab46ee805f04d205747a68e0f03f609b40b38cf319ee112c25080611b3601dc05d80171b1e02d4061802f1fce1d4c2728ffb0ec61d842b185650ee21ebc799837306f20dd40f2815b04b6151c02a84d30282035c06c840105920f7a030c03d1ba6384c00282ad1bba3d3470784a1056a37b40fd8b8502723fb43da4049800a384c7a68e0f007a374c15a8ded0092380c3b282ad1bb901260028e131e9a00f46e982b51c1e37b425688450e1e387201ece13007a380c7e480b8807b00147098f4d1c1e12840308479006600246ee803d1b7e15a40f8808d0ec23bd42408e19009213c46cd404986123e5c70b403d8012377413780051c263d347078061007a134c019808500a60574157807d1bda00ac63d80b50ec61d843b88eb10eea04a46cd826b09e2012408a864b063609e2094c26f0176363c6af8fca807b00f405cc0091bb900f60028e131e9a383c0298fcd1c0608c470e803d0cee00cc63d83471fb501d6094825922d500160028e1280df1e94710405986122bb2002cdab000a366c02c8e0303d235c40188fc91bba00246e98eb700fe36fc4d4804280b30164036c2b11bba019600482b71ba501666d580051b3604f42788d710062127c1958ddd055e37b48d280490ec6192c75882af055a37b47d88dd28093127c28a4005800a01dc037807b00f236fc6b88e031bba00246e98c7700870ad46f640058cfe001470784b708ad001675b8e03000a374c15b8d71055a37746d581f70062168c6798cf708ba3fec2508dbf0ac6159c2b28e1900be02343b08ef51dba1ebc799837318d20bdc7bd825b04b20be42258269020e13bc15a822103c23dcc0aa81530ea6031c26d80b9123618043ec403d855e37b2002cdab0012377401e867f0092016470784b7056235c40a282af1bda010c1a280650a9a11bc23a84d3009e363c16f82770f4e1eac3b98769000901966d58ded068a35c413a8e1d06da320c4ed8061042e3cec70140599b5600246ee804900b201942d18085028a12a40fb89e1055e088202cc5a31b56012425d84ad1ae2380c0a281f711621d8c70c8eb106120abc7168ded13b20c6c11440498d3a)) (q (ReplayFast.packedGroup 6 0xdec0cd895d07ee10ec3f1878d06ea15a44e586e30a6d15a620e843b0fc61d6c2b486e10e3115ae48789c48ad3091430e8fe1118d0dd631986430892113c0b383750a7222844e581ff034e06a44b885158e0a3cfc2e189a50a0227120cdc6430892113c28a8167032e066a28ac643048a1e0c28a89ca8acf190c1d183ad07660edc4b8895d1f06228228ac6430892113c29b85390dc6059c4ae8245087a21e4076832512450dee1128643089e11343ff88070fce24541eb851480030dec30180010a0626ea17cc6331de610c4382841504563e4c1998fbf07420d8435183031b3e33fc05c400186f6181400085031355000617c851d09420dec3008415045624b431985ff099a132c0ed80008acb0ecc1db88848ac318cc28e8437011a32b413291230aab16842e18fe486f70be4250861d03e20dec277454f8c4625fa2a3c61d0a3a1bbc0cb84258b86156a1bdc2f9094210941bd80790c46189423c88f086f70e8c1d683b70a8e222438284310a821fbc7df887f06f645722a3d08f0941109617c800d084a01e4311862511e211e4250442587460eb41d983b71292221438281cb21120c7c21242f9801a26fc28288750a1a0be22a2c3af08320f32214c4291e8d150621b87051e0514f64d589bb2012267228ac5150fad14b6227844d044a18947d245158c562712272c623137d136e29281cf0302399a26cc9af13922614256c63303f5128646186430a062332214cf4f0b161654714400d8c86003425d88cc86eb190c224844f02ce062c0cdc53913950036006905d033509766a383d5024a09720cdc19b0852120423c837511d5127632184a1139618244db401387aa004a214c19b08521274250c6030c0a26ba24ec19b085218a424e88210c7912763148225089e11343eb8449089633746708ce50956453c67644298c5208943218449089e11344e589b70c5a08c430481670a721ffc66e87d6833719140cd43d58236045c01343c1889e112c1e042c98c4e27120cdc00d0336286c316816705921124227844b09ca180c29c87ff101244cc37c851710c60b661e18c568593190c23a419b8c86066c4c88643065221e20cdc19b0a2e219a0cdc00d20ba066a124c1251e8d066e27281458c42112422786030e2e128403c88230e16455a006c00d112e190c28188a081af046c84f400d828a06ac0068497114d01e6227844d0c7a01e441083d707aa1f5a006c145035a06ac0d3819b0c420b2400682d90852035c24b82490c0a23ac32284d888533d1c47a40d79456069c46d894901ae210a16cc1a71e8e239206bc4150c5a035c03d82d887b71124227844d1a7a34e47d2424987ee0ec403c41558d96367c2aa8faa80f3113c22683cd07b60f747d2400d880e06ac0d3800d1c66185c25688f4801b069c0d5800d00f23a1424b804b893a23aa006c407032a012c47a82490852003203cc1a7035610e40d680791ce2214428784da80f301e40aa84e590e614144dd4079834e006c03d807905b206848dd896c85b311242258df10a9e37ea0a2c19b09760b640a2844b089e18842b98e89104a18f430284e489df140c4bf44e588f2136e47588e51d0a136628b8850828b066c225844f0c4215cc74488250c7a181425d82d910221e441db81ff0402059c0a284d908f223aa26cc4151a02092c192885686f318540fb43198c6e07ea16cc44b089e18842b988110f221e84112837904a60f7418c86010c0a0b6425dc50311850b6612884bb05b23b4c0b381ff09ab0e8c62b44bb821625fc7698167027607f20cdc2c90c8623344e5819b11fa0de48368990833718dc21b841503350b7e16f834a8463105430e88b7048a014c11884770d0a231a25cc43d10f112b6214800d1da5127632188fd06eb13e447842c98592190c227844b06ea233424e88a68943113c22591331d1e241224ec621118a20844048573092f069c7a343758892113c30e84150902188430183750aa63bda240c64311fa11e67a38e7b0c5a02ec7c742c98c86113c226822506f218a40d582c910223a243d0825307ba1f6c3018609119a26444db8e8508eb3edc43c426b889e112c1354469899600aa18cc44f08960c621bbc44908960dda15bc7dd056d117e078845d8d9646ca22bc00b000e000c0bc877d22091096497893f1f06249a1e9c6ef1b3d0f060da8c911d9a15ca1c1c5990d4a3c521bdc41b083a235a135c26b1fad0de631482c91d9a45f21bbccdd19c23d8467441af886a06ba1bad0591c650dce23490b486c7075c382912285cf1b8c17343478892113c305816f10063d4a1a2c3d3120d0cae19983bf18e50c66135880b0ae50be64d9864511910bd6112844f089a17a43d0825285d318a48be85b10f3e3a2416442e1815a086210ec0ad04390b664be88670c8a22ea164c44f089606ac2b942bd8c6a406215bc53d0bba150215ac6a50a890a5621a83e307ca0e84149c73306290a46086814684f3040c13242778b7e2ada138c2e101fd09be19989a684db0e1c789899e84d71134227877884d310b4841425b87ee05b4732823484b30eb41d783a9154d01060bd815a80470104011423f882a33aa0fdc42b081218640fd42298822092210ac4351cf1082e80b86452022417a000c00112e501ce000807283f7000430741f7800221520f8c00110f907be000888083d3000445540bb8002) (ReplayFast.packedGroup 6 0x62e1fd81b502b718a440b40b588621bfc3a340538c86000431980b502b61d2c4c8856707f6014c6568ec711fa251441e87df1c8212ea029c6430002062c37081970dd61bb4029419783160dcc37081970002190c0ad874b13220fec2b380b50c66043401589450d42271420d883d0fbe1f8472085531db223f422389cb0a3a165c2e181ca888f00043218449089e182c24d85371142168c0e2859c86e71b8432180010dca1b9c029c9cb12ba182c02988070f32418218ac5231a11062e321815b0e96264419289231b3e062a0e5c5011349065e0ad873b0002190c3a5899107f6159c31986b50d9e27144a2841b107a1f7c3f08e410aa63b6447e822d0396065c392840f0d76257428e89cb0c161b8c02941978002190c3988615032d072e321800102b61d2c4c889c50d9e25141fd8567107a1f7c7208ed911fa08b420d873b0c661c7c35d851d032f272c24d90a11141056e32180b50c661d0c2158991086a0c7c4a240d98e8a1fe41f080d90bfe1adc39740b58c861c144b886f5032e069c05a895d0c6611d44e5837913221fa43e687e309ee000205ac1970b1616443198643081e02d40e589cb0c2a3c342b490c702b6076c47e86b7045a17fa05ac643081e1bf4380863300020fec2008991124607c4215874b0be23c8c05a88911e6e1caa0e5c0010c16190c20781970b2a1c144b8870106e6076c03b81cb0e56010c3a589b71322159c20c91812082216406387e112461e544d6831486e7065c0d386430e0a25c4319800106e626644c885670832111c47e81c509362282223c4190c8615aa1b9c6430e661ad4223818a8397112422586850cf638920cbc6430e0a25c40008449089a065c4e5860b03961ccc1b981db08ea25742078f230ad2248c30c8401136e035426b8fa90ff511d6000860b07fe0cbc37183a902ee40ec02943738e66000432189cb12e20dcc4ae8467865e0ea468543738c86271435a840f088e13ec4db41cb8002190c0cb89cb0c161c144b88633133226441fd85670832072c2f78619136e13dc8c088590fc2031c491879520c208e44ae8167062a0b3c36186be862b104c38081db00ee1b241448c8c8397190c31989991322159c0cb89cb0e0a25c438081cb03b61064000864309ee1f843ca906112ba04e436386c90629072e20c8643000213dc3f0879520c2257420781cb0dc21cc436186c1062b248c42c89b68397000430586430892113c3f087950aa63d4c29f85371142059c2d185b9134a02c486441978c861c144b8863306f2264420c85670c2a147438080011e8e23f40ad85690e660f9c20986bb124601940ed88590e521b1c4db415b8c8618cc37a870512e20de44c8856700020fec48a87df1c82106430a89c50c563b6476d8255128a228408384351272412c4ae89231232216414789b7062a07a41f2892c819f01948044081995a147431b88470aaa166a029c0010892113c0bb853e803305b41da8e5e8003190c02980010032272c2d389cf119a18740f889910b7622840ad895d07ee1b8c6b488fd083a159c2d18449089e39ec316816702f6033c21d87e10f82154c46f91210a7e25c4196849d0862072c1d080f501021672067c64300a6000400c89cb0b762284466862d02f642ec73d85a7139e18740ad84150b722694115844908961bf40678df10912163405f80268033190c02988cd000200644e785b10c0100663218053119a417402986430c66233411586170a3a17fc00085a306e623f400c8705212e27140d3862b032e264420e8567102e0fdc0cd895c832f190c02988cd0c2e07c200cc64300a6233430b81f100a6190c466862d0c86014c450837311fa25c41d781a9000217044d28633119a08ac30b851d0bfe168c224844b032e0f3c00c80750912378a00cc6330032133c7508f3f1b8a119c0ed437380a6190c00088a10b82269431988cd0456185c28e85ff0c1e0dcc00880c308e9183e3198ee08c034174450415b8c86014c46680010b46056c25c42658c6a023413244bb9db22712029c053097505fe28e8463108212fc0c7817f0912009c07584cd1dbd171e1bc84a089030fdc8cf40538002120428185b51375003620a80530f7600341224585839239ec07ac0e301ea009a2b4c7330349151e33e867b118d1206000905d09010dce30b81d5011a01d41b944818b7e28ac30b822b0b4622143168e7b0b7a16ac449889d0a3a18cc0f884810bfe223c43f80bf0aca0fdc312841d00ea205c24481a720310dee2df837a8a2b21fc2d688f689cb16d447a44e18b6a2612250c5ab0941097631084e4848f091c7a883e307c2039c06d825c894316d44e4415b83121ea4837815b0392024c10c44818c6a14740c1819508ea3204046802709120af223ac6350a3a185c115825f119e3e04046437b8b6a226a1bac4112025014e0298845207e231a15bc4f9137d066e28e86170a8e1bbc786819719563d8c2af418b936e13ec4e2400d89c2231a000c4a1001a190c00089cf0902190c30e81f1132210742b384490336176c1ba81670316272c24e82b712ba062445088dd0352069c17c8970856f0fdc37182b70875062e0b385670c66190c0cb818b12ba228468c88dd12e2069c28a43758c8618740f889910ace09141ba849d0f0615a41fb895c86eb190c07784748337190c30e81f1132210742b38449089e))))) (q (q (q (ReplayFast.packedGroup 6 0x189400086070446113c225844d230210ec3ef87e11c821f5c3ca825519c208e43528167026e0dec1358219012602b4755403f8112042c09980390c4a00043038223089e1134002870d08761f7c3f087d70f2a08e42248cdd000a069c044810b026601642b180390c4a00043038167007e336421d87df1c8209548c080c7026e168c84b803906f609ac10c8633013e0824056903f08e217b4274413380721d2c270410b80b200e431280010c0e190c224844b0a5a18f486c914b10461e5411d823919ca337467085830b0e12ac2be85d90ac633dc01f8cd908963384005800703ce08246378133021606e41bf86a919a9042e79a87670a6100fe003864f06fa149c3c3803e811300e40008607011233e42964089889638142248df9007218940008607044633e4226844f0bd21e8408584af01120f4412a81071ae604ec0a8826a828b0dec01c4089800200e43038625089a113c1118cf90bd21e6411d80c70472042c25784950f4201642b18089197609aa044c131029600e4312800b000e000c083825504a235cc21081ed0f0a0222085c0010072181c312844d089e088c67c85e90f321f9c3d087bd00b2158c3288007028a042c200886d047208748c1841d087638bc0fc82db07be0d0c0ac421d8ac600e410e85b309b108764ba84ad132d0516209848308de453c344872a821700e448f85b31221016601c86250002181c224844f02161284296863d07ae208c41587950aa61f9c11c8167043a115c0a280591316272403c919f0a6e0e8c4b786e104dd051600080390c0e14b41eb86250c7a208c3ca823902ce0f748a581a710561f9c2a988211012113c22583c122661bd40a2898512da01e4845843107463efc4ac4145800200e43038449089e05140ad853712ca2534370840f126d115e01c86250216000430384a10a5a1d2c1a3c03909420004303864308960f6c6a5917f1aa5087600080390c0e0872085c0010072181c085821d826a14b432184490896339466e917919c104d601c85bf0b562272085c0390c4a000430383470216262c1fd841d026a10ec8c080790fc2031c2d185bd0f2a268c11c816720ee14344d94135875a0ecc4b7893312b5042e1a381e70a5600e431280010c0e113c22585ab078242f42968821104620ac1ee83d710121e543f390d9226608e411d810b12ca10ec845870b129204d422b86ef10c602ac63f410b868e00e42d580010c0e14b41ee83d7217a20ac3f388230f2a08e40b3914b034e08ec86c8933093a422c10e8867021625fa10ec3c5007208742898974843b173c10e449d818e041c09a885f092f02ac0a643478072000430383470b560b2429643478072189400086070446113c226874b137e33e480585e9127e1e8476c42e98a0a00e2164c61508921d2c0fb8d3d0a9a354a135c0390b6a21ca0cbc61500ca1ca203dce93092601ec42340599392056c4ad4053807200042db83468073190c01c89cb00a6273c2d3864300b226443a5842b000200e44e5860b00a6273c224844f02b6257483c88a102de14e43ff8809092e100c4b840598002190c01c89cb0c16014c4e78449089e0fec02c88fd083a169c17487b3114225c4218815b12ba103c19983bf032e1e4c3ff82390a6e059c3708936832f18a4227844b1c8220241298d750ae1056e000844f05cd016632180391396000402989cf0b4e0d1c45083fb0c16088c224844f0896271431381cb0f261ffc83082390a6e25740b386e1081e24dc4b886f91e8e0014135849319c100e601c86430c2a1b840fb8991032e056c47e805912e218dc21b864300a6273c227844b1e8e098c72681a7114216c424e8811059215ca24ec00107f6190c3f38791087607fc20d816d128a257408f84b880b3190c30a80390dc207dc4c8819700b2271224bc6f9089e112c2d881ad0aed056e321861500721b840fb8991032e014c4e78001083a056c0c5897082b7190c02989cf0c2a00e437081f713220ba4450815b126625720adc643138a190c30a80390dc207dc4c8819700020ffc0ad81a70862107402989cf0c5210ec3ef87e11c821e5476c8cb304aa251443c810700e6248c43689b7088e0a5c14a8731125a1b0407e882d08eb0e8419d810c888f1854396872907c61b1c36080fd03ca3c74086415b8c86014c4e7841d02b507de20490708073190c30a8053139e0004227844b138a189c01c8991081207dc3a586371dca23f44ae844712e2358445081ab0b6205b41da8573197207fa223c44f08961be40da8e8b128d00e632189c5032e00e44b880598832190c02989cf0df200040c588fd088e01643ef444780020dce1fd904080b3190c02989cf0c4e113c2258809092e15ea01cc643032e00041fd8053139e2714313805912ba00e445083731a6623f420e8817122a15b43f1875b0e250dce32189c5032e014c4e78373039623f400083fb122a1f8c3ad871886e7065c41c87188073190c02989cf05d216c447e80390397189c227844b089a1f1c4048573034e211c08384f4807300040b683fb000e19343c487930f7e080c11a83510a0200e202cc4310c86065c00083fb00a6273c4e286271e1a24cc19988a105d216c447e8059102220243f38839107a1c54441894480b310c4227844b0ae215cc37a81a7195a0e8402c8846832f190c1d983ad076e25744b889331141) (q (ReplayFast.packedGroup 6 0xf3c12c8de480e3069c28b8633082208ac26b80f31c723b2c30e8e7b116e18b40ae835100e201fc29e858b1e863b243a384172296254229ec4bf08e103ce0798e7a88e338e44e344298b3610a4238453b995a3f944234539839206fc270453584b20f3c6f285c3138d14b637581da8a4f1b0c7e988c689eb18b40c090bb1cf608ac16584351caa0d6c46386c909df20dc259425989ea096427744f584b213d228ac1d903a2009a27ac3b707662a92277caab076a2fe2272c5bf13c513861a88e7a8893112452544298b3a13842448429045113862f68fae89b3176470844d78b6a16fc4f344cf86660e8225cc4b9004d03ce07080f284f310cc13c44bb88d6465a25cc631107d03ce079808c895f17bc062448b89160a843554021804214947fe44ad879609f404c908c895716d45f6444d839211321a8c0e106a112862da8c40893b16fc2da8aca891b0ce48874471882217b429282291c6603cc0d0446f87d63c7c31844578a0a143c61c44538b963552227c503141911360df80268897122425f409b8b96009c04d9080889313e4526442981c204f21f3c395203a0db21efc27d1cc60bbc38e8d1287b7099c7f588c70cb241421ebcad11fee2b521e0c6e30e310e4e1ec8d0a84bb190c12e437d854a206a044c0890615042e568810a86f716d45de43778c06181462f435181e6009a1a3c6cb1b3e325c437806486871a2c179425d84ba00fc2838c64826b16ec09a42f58dc605c463c42e9886a0b2c115910f08263c1425a8d3b199e1b24086894e85b741cc1a842c990de0ade36486c300550ad66ad871484d7199c6d9425d8a2e00fa10ec3930db61a9a0c3c187028108661d6883c830f10440c341eda23a05020e5c1cb03d908363118c42807b35047ad90a68003000401e400980020022104c0010e9d07b60008652839700043ab41b980021d420dbcd3b1cae07820d7c6230b7e15120b0c4630bae45d20adc3ab1985050e0a1845282b30a5c80781071a49052e21b822d081227343a589171faa3dac7a74145a0d23b6a09bc5e50bc61f54669834c826b05c429d410b8baa3842044c16100b101ee3a58ff480bf0edc1e6405980fa0782029c69f13f2021c199865e807f00fc3a48052807f0164528805f082600fc02f848314be29ac27c8a6480f30a241b4405f80b229441928a2280b3017c029ca6b0a062992025c2cb126100fe0d7831f146500e623290a88017184c075846d1b41000601c80890002168c2d585bd0016128409a89a3137e00fc174887509f2046c05690a908c626ca01fcf8f0111002e01c8503007200042df8089086e428444b40078d4a01ea001c1db0ac1000601c8003000e01640008623026e002c44b80530a1a14f2000c00b000e000c00080390c0e18f403c882307460edc1d685650f2a222429a826e8017022421b80010072181c1118449089e112c22690a11e8e04dc7d28ce519ba12346704007809600e42a780010072181c227844d04463e94025805912ea112422580071a7e34a425b8d42800f012c02c89750892001c6968f611a9d001e22484ab096234c2001c089086e012c00080390c0e112422786e1021618f441088230aa614dc001897f130a072c377898b129a20d4850888e80071b8400080390c0e113c224810b0c7a208c2a98537089a088c7d283d70f2a08e441587e7104a1d6c410880907ba00fc328800b000e000c327844b00f213dc84583b702f21dec3c08833036e15cc37d87108217012c01c862312fe00e43118621011210dc08581450072188c0ac814b026d056600080390c0e10644dd88970dde02cc4ab414b92d242b404441458072188c0298897026e35a4044413784ba00e2085d0a1137d022601f80390a0623c2025c03f009610ac044874b021604dc319837911ea056c83c88da826f042c01f80890e96000401c86070446113c22688f70c423e941648346821700fc044803909ca16ac30a81f111ed022602580390c6e244c2e3804b1e8e315c3a5820d1c21016628980388097000401c86070446113c226805900960b241bc861f1f49012e02c804b0e96016400080390c0e088c321844f089611347d283db1aa6352c25585d88097187c0fd803f0096187c0fd80390c4618843a5844b135610a415b4059828a185401f803906f207c431b8514807f00fc00080390c0e0ddc296403f80b200fc28e86150b4602243198133218e042c39686e5026e1cfc13f80d8826f06940ee8596821718cc08541338c66147430a87290e5e1bac085c3e107ce07bc35d87448113042c02c803f0112168c01c86250002181c111844f089a16fc099879d06ee1de2099c0390002181c02c8633083a00fc28e86151c5e069c79f86f50e0a04cc1d9908b0fc21f8c3ca875b0472059c2ad86e10e2504ce28e8615000200e4303813309ee1f843ca823902ce156c377850312ad04ce30a894912722222085c059007e185401c81f109dd022601c800107f60ffc2df874b0c2a223c49c894c807f000401c8607011204cc01f83d707f6042a099c089000200e430383dd083a042e099852c807f0224085813300b200e431280010c0e112c01f881705ea331c67085950e1a001201fc089021604cc2d180390c4a000430382230892113c225844d034e00fc09b83a3028a086c10f816704721e4c3eb8cdd056a338209bc5a30072) (ReplayFast.packedGroup 6 0x5ce30a80650b86155c79f416982e605a40044647885a3c3a320c325166d06560ca81830c7f0464307c11d004d162608e8299061d137e14b882909bd07e61fb815a83e70fec0fc8589122a1e4c0f988e083f338c41fd858903f22452300c4350c6641fc36781ef0e861bf43688413056e0152277c32515d101f621a8d3b007610d4165807d1f5a38ec074828909dd0d7e21a82cb079e0d7c01d807c8bff10b416584490da2104c039811d0076023c761833905150f1e215863304c2073c7ec822d08121d2c62b89990e863f5437e83c68bf706a41d7862e8bdf1c240ff45e98c3a07c22f2c387171d0e2e319918506f20e2a2dbc50316dd169641a8ade8b2b2f0c1c38afc87172b145b78c59184a16dc3019192851701bc15b82f105de0b3c318828b00550d5e2df85bd0b6a2b02189c5950c661d2c21587430dfa07c42f88ed10d3e0de420483131eba195c35e91950de60fd41ab8c5683d707ac1c5418b8842062a12dc3b104b51626303893c851b0ca414644298b1210a200cc3ff003116162d28904837f06fc2c2439187223a8a2f1c07104b9174616584de8b8f10b43f745b9883a205a2d9c3af0f95167620d84191799165628685030afe0c7c5f245918b6e464a2c6ce8d085d017e2df805e8b17181c1fd83cc8b0f11e453c437387560dca2c1c86d174516062818b148aff140c2868c388afb181c3028afc8af70fec71881eb122915de3118b4a8ad70b3416784d08acf2ad476d8c18888b188c3128b6286b32a244368a7085e73d3c37e8701020a10dc116841309b6111415b872b0626185435e8fd31a920d64179453d87f2467a26dc0e901ba14f2257c40f0dda1caa121c08d04c101460378e62802718d426d801301ce036c1ea808d04bd004e31a84db0486004c04683d500a1090e206819304850a3619083271705014613183eb095e233a026c28d00a2013412245658b863cfa0ebc1d70e0a02022acc5470d61155634e82b684cf184c235855880e301c41338648862727e418944e38c661ccc2d044d78e421b0c7fe4477890e1a642ce413d9eba04f2224c6331de50f9e23584e687330e54731413d827a1b4a143c27d07cd013e25f84c5009e1abc23b42678e9601c209bc5fb026d08be13e8d131cc50676178868705d504de36e83f4825718d40e2827880e301c4072c51705f5030e28b8448814f185449c408788163962038c071026e138c1a4407d8c661b0c364883703b63b1a038c3490906029c28b80710b9625da038c0a70b4601c428b813706921b2c78680c30256367c37683630dce18cc30c840b010e0ccc7798431033a17442658d49045e13a42fd80f701ca265403e85a0833b0ccc1de8398810f4634133863d10561f9c4108e41010e067427b89d2818708b46b480c2833b099c8c68555010e3b6c14340c38c6610dc7c78f471a6a33048818fff0b02030c0ce85ff0e421c7c8c84287941e275446c89ec814f135c1a48517026e120c6b487a91b3e1bb41b1812b12ee3554072828701ee1194053914c89af0d2428b81370d963c3426b8e088aab106420d8a268a9f3ce477143498a2e0d222a6c18510810d8e39983628a8b1bc425d407f8a3a165c03f8f3e891f432c058848e8a7f178438b453d811a3d1a29dc69b0b39138e6cf86ed0dce13d220bc61902710e4e2da8b2886c71b140ed41378a2e04dc17dc503149904de28180e1072601c428b8a3b13fa0fdc7258137141a24543f087951c62059c74a8348826f145c03880e10726170c09b851d147627f441a89e51e6204a417d41378a2e01c48c683930a3a03842e18a3b13fa392c11686350c2a17fc20983f71f1e0d8c27180c3148a450c7988419082e0cbc35284890dfa46043ef87e101160adc06387c1026e156a1c9c51700e2140c4fe8a63147641843ca87e11c960e4c8c3453982ce3a5229ac5051809148e37284f5821a07a2272c5b5079904de370813689c73e3c31a851d045a17fc0618363086e3d1c66081cf0aae1b6404744e1883202ca25cc2090edd122e3038603162d07262cd859703923e1a238c3831f1d11862fc84e28707071431a83831e6110a62c3853a80b70b2c02d4417a30e13dc4f9435b93ee418451b422f845e3f7a072c4b901ca009a079cc9313fe279c0b68a3c80e3145c03880f308c20d2628182fb8a1a296a133c6250c4628320aeca291db22932079c071211e03ca09ec2cf05e103ce03880e10a4e03cc37e870103b60adc2a388c700d2172c05884c681e714e42e586331aaa166c29284e081c3145c4bb408f8596023a06cc41d230d01c6038822b0c66147430b85ff0a2e38e451582291d923bcc29a850d09c9021e5228a41144e281c089909480e301c43198411045618e420b8e3901e617640ae861d0c5a08c404385690e0a1bf4380857f01b20adc09c873704ce231a043c61d1cf6038409e848909ea04ac31985a10a46021c509905f0e7e36747028349104e0bec6ef40878c66187473d80e1027a12242d08523010e0d6c15b86ad09150d6e319874707d6104465f82ec810f187473d80e1027a13d4316822b0e7610a47ae808706b6231a214cf67013a13020aece390c6608ac88a861d02b903ce28b807109ae18cc208822b0852384438286fd0e021cdc07982b70c3a18b4463813904cf099c6a44429885211c220bc0711e8d0576293802081e7))) (q (ReplayFast.packedGroup 6 0x2c346138b5b0cfe05bc494882307a240d21bccc29164a30f42df83af0832101c2c5425980d6109412c825d040214341bc83bb0d560cbc1f281f28777145c521437984ba01ec3a581df07b90966100850d00d609641dd863706f1109621284790c6e0804286806b06f2096612c847d0c4216b42578bfd160a300c2cac4190b1512be31084af065e16541f2c41909020f943ef4595906a2c4a23ec595164910961dd820b0a1a0804035825908fa16b41c4842517fa2d54279c6a70bba464a212c4f3084a11440f18b5b0fbe0cbc1f244f396c239fc60c447d98522dcc6078c3d035218941fb85b887770804035850d07750f761c48dc087770eec31085ad0b4a11f41ee8d19095f20d4586447d97fa194c58243dd82da39fc58643bb88fa2c921c4c1ad03562d6a07fc0bd01fd0d7e192851714390806100847907120d7c100822b0a1a01ac33583bb16c20c9418f85e4877716fc25783bb1cae0f74301916317620fe469143dd83561894112863d12521ba441083dd083a202461d851b117a3e942798c3887770eec72088210cfe458c18f8be68bcb2cec72b8b4887133ee41afc50d0b6e01ac286820106be0e242d685e50c5a059c325810903e5192e1da83b718051796035850d04020d7c1c481ab0c42405c2bf85e5018616e22f2c3b70afd0eee8be91510a5d0e262818c5a86bf0e24100c50d00d608041af865b081e3254199822d0862179447688230f2a0eec7a983250cea2ec4171c3bd05c50eee41187950c0e0eec2078c95066619d45d0840112be08e461d81671e1a1bbc35c8eb50d9917961dd822d095f30f421883250ce62eca1ddc40f192a1d2c4e683bb1e9e1af438180fd00ee12bc3438d1286bf080431b850d00d60de432d86070b2a188433f88230f2a0d7c1c383fb00be106c5e18517064a28e433885e48b2b303c41a84078c46316a1bcc50d00d618e43a583790b7e17540cf8daf080e2c140b88b22880f05b40b78c0c8403143403585951f72101c5898b2515be10741db86210b5a06ac8be89290c5e1e7c2ee878d1d1215d42b982010a06145c37b849f0d19101e286806b0c0e17dc4768821104639043ca840722fa3d4c5b883250dde0ef41178b3a880f23b441187950c0e2d8449483d104723d2c0b3840718751656286865b0a1a01ac30385950bee19fc41088231c821e541c386ae8bef30f40f58b728b2b181c218850d00d61d2c204847d0cfe20844118e410f2a192c1c38929062631ac1e88595020e3d2c6068c0b06f2185486a85f703ee41ec51c86e50dd601cc49d9011103511f65b98625106a303a0e5c47d08fe072a357cc0322fa192a355c51714710b8e78686ef0d720da41718ea68d4f108437c85ae86bf0d7c58945918b22317a351c3b111fd110e2218226888310ac220820a8d3305b47e845838b062c5234bc259079e36ca349c1ad03562d62342cb5315b622545b2427983be36da093c12704f119fe310891c851b0a3450c467d877a3c8233dc325166919e61de90428ceb10dc11686738826198a044c4370112211a1a2c419068a467a02cc437045a0b2c69d811f1cae211c02c830a8cc70ccc3314671823e1742337ccc10cdb0b3402e8cbc8cd70ccc1de8d20880f1bbc1de826e821718e408543898692082e203842b04561d2c82f862d1cf6402c62b820b1eba3e9c3a083f5071241aa113c637086e3c7c7a38f8f045a10244e68c571faa089a334c409209919967578cac8ca30ccc21886508cc73524328c3bd066201dc381829f1d7d193e27d8a4c8c9b28ac2ea8db687cb1f24483436b87de0f941b545ff810a42ca2bdc1ad0df215d22b3c5ad21b508be13e822f046e0db2283d0bb1e4a18b21c5c09702990c4e211892880d7259c0358348839f14748d840c387f20fdc5c7406b862601ac0e780c30a1a0e2c1db85bf202e141c1fc83f717322cec5c791930336180c5d84507884a10ec3ef8e410b6e189476d864e884b106420e8b5a8717073c061850d202e0e2c1fc86330e0a0edc01285b70c4a10742dc805f034e180c2b2850318b10e2e2818bae8557141c61c41cf871615fa061c1cf0a1a030c0d7c9fb0a0a2c82061c50d039e01c406182ab03d6109485686070a2e290c0d78a5a884b282c2828b6e81870e2c0e780c283e7292c2828c3883d70fec3038625083a07cc31e83cd03d6452a1afc387180507e62898c32839f143433183130a1a0e2c0fc811f1f36073c2bf83b7055607543f087950a063094590841911b20e1c71881670a1a140c62c8c0b0a3a185401286ef08490aae1fc83fb15dd075682083251731073e18981f90866047c7d981d5039e0b2c209806f06160bac155814c83f30c4c286838b0af607e42db838b0a1a18941af86510c0e2c4c5868aef083a0fe40ad435f904239042b383250c9907e6189850d071610d42bd82cb082601f41af825919ae0fd419685b70c4a17fc3038b13161a2c1420e81f88bff1944410882321361e54586838717f915ee2ff85b70af6198e303865b8a062c822bdc6511042208c4158e410f2a1f9c32d8e2f0af619761928aee8cb71c1458983870b8e300a329c60723251946312886a87170c4c1c5806b06910e2e28685030715193e2818c248c9b2cec76d8b988c972b7c1c38b548bcb179457745a58b4a2d52099c615218e04ca29ec53d13b9192620c83ab1945) (q (ReplayFast.packedGroup 6 0x211c0d381d3039a0edc2d880eb23422efc35585da832f0c945a1859d095e2ed43258eef032e2e54169855b152e348c5e04197864a12bc5da859d16863a7420e864b15ee3bbc1d9843b0b721f7c3f081a71c821e5412a9061020e2efc2b48a971a462f0431987050a3a19440cb4569864a192c2578bb50b3a3bbc5a183b31d3a15a42dc459d864a1672328c5a10aca1aa20d2c40f034a1cbc3418ebe85a718641df82950ca245c214ac40f086a1bb41694197886a11d41f18295074219340cb4475886a24b433884751d8d111e43d90390429065e64b8447032e1bac36881e48d5718dc36086c70c9a051c7a7810d0e3a3e7a34cc6ef1ac50b5636082d4816b3ddc05a45db89ce13a423684cd004d072680481c88ab7156c36086c709ea076c37383148ab718648b88c97082e1bb436881e88a4718cc2e2851d04ce059c11c85db04a6069c34c42678a3a18642ad82670a451a667a086fd09ea12ee37584ba8d1b0864861894685a71b9c338810d1d7e0b4c15280768ad3069c2b446819f3e04322b4c3c50d19147e21a840f103a3fe4097c92d0c321b3c3688569021a04bc032851f1e3a1ce4021855f07e20fb2134c0ab052e43c416182bb0d02043416980fd04d11a3640a83e301560a5c84482c305761a0433846298c5218ac63246718c3215a416980fc89bf0a5c26f8569061d19766008c91182d194e617818b18cd19462e3864d8d821b1c07e464b895e105419284991769129e1db84a68c932d744818b7e86070fd418183a08c031b1c20b45f78a5e16922f2c24d17ee12cc63245a5986234ac632459d863e2e2a26fc42d09bd013620a861d20ca0132059c60d0165142624386d2896724841bb442587d20fe61f7833706210a2e08b80ab02fa085a0a7cae516222cc43d98b3280a3014461f81b7029e2dd414581c108810a2e1928bb4829f014461f81b70516405c59384b31856053c0c5842518c618045f5414f896630ac80b8b2707f60eb48cf818b0fbe318c3e4863307f201f462e8c110c56119c19785b918c2053c6a243f9896630ac80b8b2707f6467c3ef8e4107f22faa259c07308830c7c5f5442587f608643ef8e4107f33b6462e428b80a22ed41928c3e80a301440f9428988260b2c1768e6d086a34ec14484b30da21b3c41b85f1027108561ff90d280f30ccc209870301fa01dc03c41f389f631120e0c925023e06ec0e0806f092d078631b84370f89014625781b707f229541f2843500e611041658413083a0144319860100fa04dc284860d2302031c736803b09ae046424b414f8dea1ccc89e828f042901460398425086a405c599814f161234ec1658050829f01cc80b8b11086a0b2c209832f128e40dc3e78107101e412c1858f8d0da21b3c598814f00ca185402a81f306221cc2039c4350596104c039811d00760784761828b054a1b4410a459189f6304a2b6c6371e8e10dc78f81bb00de054a256c1770959142680b84f389f62cb2257c4fb095d06e61d9883c831b06e4882417d82fa063401344af864a2eea256c6e311bd123630e8e5120ba417c8298a1288fb18541ff84131f9e08ec0b380c70ab61c74736442589f61092220c2cb218234ec028c4ad00a11096632818b18590fe627d831f17e104ce2e2851d02650f9627d8b7a86f32eec632837918590f761e3831b09f62fc21e3c4fb17750eee0ed8314873309f41e5839887572f540c58b5087132d0c0c58b9e820b104c1e5810486f344c4436418b875a062a1bbc9150876106c5a843758ca20ccc1678ea886bf146c2d382e6860f1c642b6871285e729b40da8a7285d31a742ac4243863e0c6c5464227878e089a11bc635048504161ef8237050d014e21b81051e9e08b4791883705e6014a0dbc643036e2b2212cc60d22cd0806192832913ad07ce1658299060e43b4037405588261b2402a41e1859610b424641d5955e0eb455b41b789f62b3a0d7c22b0822023a084c3a700f71a641c3405984b2016403d82010a1a01ac31c81af0b5a04241dd81ad036e07cc1af8517063e0ba451641b783be1932084c5ad0c4211e41c48109036e075407686f903c217743538575167620441fc864883c30eac20c9193079a0fe459d41d587560914655816711ba07fc5b887890df2202482a41b78b5a13cc5b0410998322d6c1db8d2302120fe40b38375173106be614825d187a11e420c85bf16e618948c9815b06ee0fe465580ed176501662868059035e075412c820100d60f7403d850d00b23d1c31b84371e3e07847c7825d0b5a188411688ed10561f9c1b98a4b213a2e840db910283ab0f7431b843700f6143402c8f1f1e8e01ac12e85ad0c4208b412c820118322c34521909d173206dc18e8bcc80b307541bc83dd00f60964286806b07ca2c4c32e8059063e2bf2203c5dd0ebd0f9647688250eb61be41d7913483ab0de431083dd00f60964100850d00d6306458683fb0c0e23b441587e7076e017c0ea80590b390de603d82010a1a01ac1bc43dd80f60804286806b07ba16b41c483e5080e13cc56f44078b5a181c4769193105614245b043e598322c340f58b5a87bb17dc592407b84b20804286806b0c721d2c77283dd00f611042df85d503be09741c48dc687bb01ac3a5844304b21d2c772916104021434035863903be0f741f285ad071217546e343e58b222dca1eed1611852) (ReplayFast.packedGroup 6 0x3c436584830e962af48d980cf08261b2c0788e6d09061d2c5f0812d1842107c3228b1b044631146cf86e12182301c0b283ff065e2da4833862b0226312c319839f05de0b1c1f582cf04ea1a2c877876d03b61efc3a38e410f721b4c12b82ff1ece0dfc6ac412d819e1b2c07891b3019e104c36580f11cda120c3a58be11a662da42118c450226367c1348629189610c43228b1b180e0e7c17783ef059e09d434580fd02ea3124096806482eb0ffc43d81770ffe0e8c720839a825b0f1414f8f8a80a3033c81180508003000412881f3025a033c36580f1236605967a381bb0c6e033c21b8f1f1ad2104c36580f11cda18646cf822d0db235240b281c9215505963698664825b082c1fd80cf090610e431b8d9f0dc2104c36580f11cda18645678aa31566349c41e87e10fc61f043ad850115863eac274868908ca118c2fc84cd09962b4c88384ad15aa2aa41b1808d0b42121c20b4111824a17b42f5826104be0fa408d83d5025a0592000c25103e6033c20980f10d9639b42418d9f0dc2186410583fb00022a1c5ae8d1716f62d4410c87e30eb614045b68fab09d21a242328463099a2df48838b7f0b960d8c22690968003082c067841301e21b2c736826d07f6033c20980f10d9639b42698cfb05ae04c418f8bf112822f541d5862b075a13dc2f285b90fbe1f840d38e410f2a0954088829517ea182c8b3823902ea000477842958c6604a60948f408417033c20980f10d9639b406784130932082a128c251019e34cc039826c84a3033c12881f31b3e033c039826d04d3112419587f304d10946128829503e50b7e2318faa852b033c0398295063e2d4214ac0cf00e6367c37086cb01e20c7c8d98bf70c520fec5e383b306ee16e43f1875b060d09b618f8aa284d342ac7e986d284a3033c20981f3093201cc105c31f160507ee0aa907683ef405c06741f3887201420f4c119216104260d6810883b3315470341c981d6176a0cbc5bb078105de0bb86e3205a21ea067c0cf032e40845d4414b8e6645bc086414582963e3a067d021019e29540a2410982da16c448186f90c4e04242038788819f07240cb8ba9019e0f240e48b95019e065c5d48b4303b2186462b83c3173e39fc0f88bc083b307241e38bb4839307640e480cf032e0f245b441d98392033c0ec81e71ce601440cb83cb1ce6103c16984350ab6308462587b318921bbc0c88371103a147c1f783f10232047444341c9819e065c0e48b6908120c6c73a8b508393033c0ec906303ce065c0288c070c8a2c6c0f98c211cfe119c6258c490b8a147425d863303d213d437e86e5039107ce0f38051078a09a20ecc0cf225605120b7c0af029905160cb831b17c1033e0cb80cf028a2ea45a18a9720da1d2c2158af71dca2efc0b78fb9173e10840d487b3178218cc3a186f5075e38f20a2c0cf1eea05140678197157a2da4610842103520c6c5f081d9187e18642ad8d27188a18a42fb8c4b0f3e16c43d986f907023a243538c4902ce15e428c86ef08f6157c2318c3683b3065c0f94145819e103c82680cf032e051418d8be102e718642e383bd0c9a0a548b84145832e0e22067c197041618640678ba916862a5c5ca8e8503f607dc57b861f0dc219a45cf82df1db5033e1058619032e033c0a28c0716ae2aa460081f103ee305c32e86e10f3e1d6c2d941458c3205cc74281f103ee1b840a28a8715ca2d740b680190f1e19220a2c61903ee1b840fd861f03e23a140a281d906f2094413643798b4a30c416fc79d0f820062136cc2d1cfe31920eccad51cfe2aca0a2cb1114fa2ccc37c814482e72af45b48c21074e06a40b98b1b02da0f3c879869682e70cbc55e83a707fa10541258167188a18ac76d81451a321e743e08709069d033e0cb80cf0cd2301a067c20b032e0764334823307fa2af45b4831b17c231141da8251189618cc22487050d9e1b44067826d034e4684624851d02e6140461b426d8e0a18cc55e83b508620a5c1d0832d07c6342c23a8c4884a318ac1da816d035616c403d81ff0bba1e24720880918d613c42b941d98cd2065c29183fd04162af458d822b082a03bc1258c45063618ac5f0826d08921b3c36880cf05be0ed40b381a703b218bc0ff83d90f121e2c72087c104a20d3c08386e3209e01d462440cf8b8216ec61b80cf18910b7e382844908620c0c19d833909ea1b1c4968ebd09cd09b61da84150496059c0778619189606ac2d881ff0f123904635810709be2eac0a6420b832e06dc1368ba9176a2d0c5ca820b15ee3a743068c57070e0e8c3c98e411db62e7c8c28bc1035616c403d426d836e065c1c784af07ba0e243a5842b07ca09b416f83a718550b7e0b6840104da3174615862b065e3b6c3ce87950f820b7c11a426d8c1a13ec1bc8c2d0c6610840d4908704d90f961f28b74895f164460843dd832e19a41c4438f836e065c2918569095e0e3c58d8b2716221d2c21583dd165a18ac0a286f50e821d0c36785eb20f631c40fb4569980e082c584452396d2082c57244af832e0e3c3348b1a871f065c836838983e630fa0adc41902b5065e2ce8a55032d074e38486a2832f0c940cb859d095e2ed43258af71dde2d0c5cf841907123a748cf8bc102b61f7c3f0855b152e39043ca8b950a4643320cbc59d095e0c945da864b15ee3bbc0cb8619023e3e6c5e0838f152e)))) (q (q (ReplayFast.packedGroup 6 0x6161928b8082ef16fc2d58aa0802b044422f808d034616d40bb87951c623d4c0c28a990c46106400a41a38a062fb20d0c6070c7a17f43118bee830b1fd454f41778c0e1f844118727153e0dcc5e741758a062bc20a7c5030a1a2c8209fc5a320ad04d62818a7881cf140c594408d881e18dc21b822d0dde3c344968eb9026a402407386c1099a066421481db011904f62868ac6826b186409a40158c0e0fec02f8439079a0eb400a41398b5616d459740d7a14a0efc0e180d7051504d63778f0d0a3a0fb43fe4111877a1502073c637045a3ae426684cb0a3a15140ed856100fe23e40cc800a811b099404685a10a4a0f5206dce5120de039c06d811082130c7c06ec5170a0628ba067c50314c502ee2d5825c815f32bc07040a38a0a2ca204bc1c50c6a17147a0848f057902263378f4680fb0cbc20f911709d901be4a387d1220d01760de90e080a7139c760846b08d101466bc8047894612a46bb40118146025c0134001819e00442a180cf002203c436591b3019e00446cf80f10d960bbc345839f059a0b3c0238637086e104c736800103ce435c02880651ece439411b846f1e8e07341e78d1d058602bc2eb81a31c45014685586f3027a1b546564047819e004407886cb236600040f390d7019e00443658047079e379a023c0cf002203c436582ef05020e7c16682cf07d60fbc2098d9f1cda03f40288065053e3e2c1d082b3008e0522028c6f31a9a02d2008c01100ba033c029805080bb033c00081e70022014433a84370c6e09f42098f8f1e8e3c7c02e91b3096a0bb405d806f0ad60dbc38f88be80bb3e3c08b863704fa1b0c364871d0e42134445f891b07aa0eec0ed80a1056e468c656405180a2408c067405180220174028800103ce033c1658413086a01f469381df0cce02246628353199e0b22044c1df04d50146067801100ba014480b800103ce349c07680dd011103b6791827d08261cbc39584b50ade17ac2f886e71a921d143a1869f0055037600080cf0022017402890171dca3c8c361817501da1b9c03b80dd04fe1a0c7cb817681bb079c0ef814f0272194c624405180ba00040f38d27019e00440fb8051011309f42098b6915ca2dd45ae8cfb06e6126c42d87e116fa031c3ca86ef1cc623541f78f0680a3033c008827d0002079c20980510c2a1bbc786808906de0fa41f78337066a398c15b878300de0a8404a82bf1ece1ab42f985d708e50226067801100a23c3401d86ef0002079c0fb805d1a4e09f40b38199030a04241aa81a101ba0b94037910f012a1cf439d87371e3a0adc15082bf0d361ab404490b7026a005c3c5813f0f2a2f845f588d5160502260f38d27011106860088167019e00ec30a80011cc615ac0e7808882133c3437783df066201bc19b8095056e0a8482240518002079c0fb805d1a4e033c008827d0826068438e8f370dce1bb48d9856f05da031c07483f300a222440d4810906c207240bb8f670d5a18cc2ec8c5504f1072615082a90c6217cc319879a834300040f381f700ba349c067801104fa05d48d99007018e153c02881a91b7501466108cfb00a105de067801104fa00040f382bf015e17640ec4175819e004413e805d0002079c20986c30d9203b40ba81df0a9e18cc0ed831506de0adc1f4833507223d9c78b82be82eb00040f381750baa04e46db85b118cd05d66de80cf0d921b0c008800103ce076c18a8005056e1c246db8db90d5a176209cc1e70baa36dc2d483d68213104c143854f1b6503b602e8001035205da02ec0110862033c02e83f30ce50176067803b00b902260ba84a70702108c5f040218c3a231c09c83610e060a9c7c54011819e408c0088089187e07dc58d860d0002079c86b8c070042308419781f71636033c1658001082610d462283871eca04243c982751896426c17584db16d1022600881f7004200040f390d7011212bc0088435019e0b2c076811f108e0c2c0d3828f121103b61978419002210d400081e721ae033c16581e301da426c3ef4089819e0b2c00081e7082630045888c2b0c1a02cc1ec8cfb1eca08b408f805b04ea022426d82ea804301cc0674011802200845f08c3f03ee00040678c21163618340f383cf180e2c6c0b683ff065e107c1d381e7082608e423387930f2e31243e487c30c2a241c00c8c4b0dc2147439886c30d92076c0d08081034e155c2d1807a83432da40d48cd9049d05de61584fb1859008600881f70002334418f8020826b147403f90df0b4103b65ba80b315c9008609a8bea80230e24220800103ce435c00881f7019e104c0108b03178e2d44218860d02da02cc31b838707b202d43cb8d0b1eca1e343e18bf504ea448430a81d70dc22fdc39885b1056e080c7b385fe8043164420d8001016607dc27940118002079c86b83890002004420e802101da04d658180b3178d03b62c8841d049a0fdc25980b31659004600080cf01da09140b384a702ea1874115841d0c663acc22487050042004428e86bb0da61a842718597034e168c2e1862f0c56142c6294021849a31746088beb07ee12ca008c52702ce129c0ba861d045610740f386331d66112401086d3034242ac00888c709ae146418f8bc717ea078c30487dd026905d663284fb18c505961f583ef078a0e5a096c23d02ce086c10b80ad0ba50146588885b185500060288001019e) (q (ReplayFast.packedGroup 6 0x18e42d681c300b100be0178067006e06cc21182430a5e390441088ed063e16020d9c01301ba00da0d8d14b036a2aac0d2c325151500be0098067051a00dc06e802f034a103c2b1866b15a210c4125824302ce108c3108563062606ac2ee862f0b5e0e8c37a8fbf22f63afa017c01300ce0a342078037005e069602c8242805f158c0ef86391456092c0778ad10baa059c12181310846188418981ab0a5e17746bf879f0b5e1e3474481fd0ae600bc24f86910a063bfa0cdc74b1dca042a0bbc5bd17590526281849c80cf3dd4033413d8c0e180c5714067806e019c18f80fd8a06310a065c0591575019e03380a7863e00da033c03701fa004c0658067027a140c0a480a70b0102ae28681f8814f01ac053848b0c4a18f441187950a0630e40558582829309dc05384a0827b140c18d845f174504b60b3884081fb004c01b80cb01fa140c2868b6e8223140c5bb40fd88be0372076c5030a262daa033c0fd01da019c347813c81fb03f4088831f025904f602c813c825b0c6c5d34111881a423c035824b063e066c89b819b0c4a044441088c5027d044603584230c4a390476c8253156e069c0d482f9183503f607e850316f103b634780ec81fb423c076c06700d5037618f831b1671036e2818b6281970974038828c8193145c22740b78c2a07c201bc0db002b03741e48014805b05f4110401581ba00b400a85ab0b7a16d45f18bf3195e032200ac01301ba00b407680dd0222189400a812d006e423c2be863d10461e540bb8e310392459a01bc625211e04b42be863d064a208c2a98795104220242e681a7212a1074098840f044a073405b81f3120206c446a82590b1605240b3803701960e8c1998933086224dc7dd8009170e3efc37084c90a361bd407e87790a6e15c4359871b08b6072a096c4d308be02de84781cd0292423c0e68639077e24cc0f9860707f617f484a85cd10460c940d381b303621e54480812d1c6200dc87180b7097105260a487df0fca39044028c910bfa2be200ac0dd211e2f7c57d85fd1042208c72087950aa632445e483bf12662f7428d81a5002a0dd424141a581ba2f244998bdd08620efc1998afb0c0e103c5c180150802460c30c8239018e059c49b8fbb0dc21b9c29b845900763ef4275871d0d8206940f2411184ba037408881cf211e07840a1850d1459073e06e81cf051a120c1e981d9077e0dd20f0c51713e107660ec81430316289a0eccb010f662be20e7cf9501b906160da86a6820b0efc199840f045606241228f9306ce370c05e827081db2d1c5a785ab211e2b6430385fd10461e54718916702ce031c1cc867a805b0374009802d030902ae1e580ab020a08bc8228c8501da1b9c2aa402d805a03720e4c167018e0e62016c02d014e140c255402d86561894847850317b62f3c57f841d005905260a484f703e506165a380a7169a16d41958b4508320eb4847818515b1037606e80da830b15dc2c54149830a2f2206ecf75002603740a480590a1a2a720a4c45f03921bbc78686c10076228c0a481e1039e07ac0de4149881e2d1c54d8b8315f618942df8607080218f48c9882317921e541998f9304723e6465a816702920dbc159826e839307640f181cf039207ac0f941e3968e2a6c5ee81e30c4a16320f9c32515cd078e54d8b8317ba257c57d41d9881e092c0d081cf034607640f0c503153d0766301841d0c4a10bc49481cd104239043e98e2f030a069c17c41cf8a062d2a0e6c325171107261928a8883870f4c36585d51c1106862818bda8223145c51440158a1a2f62009c015002604440d081c30e9607820e1cc0509f6300a088c111034201ac3a5844283430c64088c013002a035e2818c048027004c08880d71f1e34747a38117224e0492088c4371c7e005407241098a2e27da05aca4f011314146204013886e00540448e3f011a004c22f80588027004c21b8e3f011b140c55b4013802601647c781171e8e18dc21b822d016a103c0468f0d05aa3e4a05ac01300b23e3c08b8f470c6e10dc116840f0c32023419980b5039a3ef4294408d8c32103c78f822d001e246c67f888680273c24088806b0026023421b91370b02140c5d18c1b021231020b0c5f902c106362bd89f482130ebc0844089831a18dc21b822d044e01c404441618c2605842af418d8c6e10dc1168f4719820a34038866c827f140c62041098802257c8d08795034e208c130861f085d005600a831f01b7140c5e2402d875a162a001c46d08d6000a00ac109063e0054016813f01b605de57e84f915fd04fe016801500b211e4538402d802a181c1fd802d01ae10dc31b8d691f1e3c7c08b817d027e208c41587950fce08ec27b80c7179a03541cc8b80827f42f4064cbe909f22fba016c233045a01ac02c817715422a742fe882310561e543f3835909ee102c54c84370cc5005603381bd002a10dc31b8f8f1e8e3c7c08b81bb01d605f41cc801501ae34747c781171e8e049404f8699005a18dc21b8f1f02fa069c6b483fb0c0e079c098813f03422084411882b10121e543f3823b1c6213dc5e98bcf12562e045e888bd019205ac23f8365031a359a00ac067002a06f62818afe802b181c1fd801502ee0684411882b0f2a1f9c11d8e3109ee031c0b381bd08ba18642078637045a061405a8f931e8e33fc0e68528837b103c3778d9f0cf2) (ReplayFast.packedGroup 6 0x2e5a019c55b001214345d04009864a002400d842701b50026192842700122c5c00485b50c061894007863d10422024739803316321ecc0188b0a8067003c739855b162613e458a4009864a00240078e7300664514286855b187500ce3038625001e18f4411879510da30ec2ad82d3188e008460e40098a2e189438b803310461e5443688211012003c73980090842015c01a800f1ce610840244057987a0b4c60f40099042208c3ca886d1012003c73980090f6600d4024c2d30073140c60d403580623062004c8211c82189412982550c0e208c3ca917302d6460c06982f7130e0022019c60710461e548b9816b2306034c43688211c82003c739862505ee0cac2ad8c1912f2108412982550013140c0044031877e005e19985c7002e2052016c3c9001d00a62da81768047141460d4021884206d40c285dd22950076086843500520df4187401b94aa003c00d80b101c1006e00783cb001e006c7c78121024600b200dc00f211e003c7c78123024205f431b84331aae08b4207801b003a00841b3836d072a0cdc376810d195a087432f8273058100860078283028100761998eac80373e3c091812102fa156c08083cb012e172c00d8e6b00ad006e3d4812a801f003c1a0802f0042006c00e89668043006c4b5401d886a34ec205801d0076023a00ec40b059603c402281cf05e2067401c80268037003c1a0802f00b20b2c36580870511005e0d3845480232c2c00b8b96801f103c008806b068200bc00e842d0666003c1158a2b217618b43238f0102160604168802700421c743668687077a344a007c1e1002200741998341005e10b4207800f00760b8c323400f8022032c310805903ca0d04017842d00d6003c568810b0c7a20844118e410f2a006c1de8158803b003c00881e1003a032c2d58022803b00440078a2b0039008e02c81e501961884011863d104239040d98c91034900760358ad100b2032c01181cb0039008e2868a82803b06c420e84211555006e5418a6d10da29fa008c01d0022006c77283568037007400886391dca1362008c023068200bc02280110036168c0a485210a99006e00e8e11003612f470a401b868200bc01180450022006c00e84950262003c17b8d7302a200cc21682970b8e19f41de8ddf092607447948def1c0a36b40fa869500622062019ce11001e18e401985d503be3d12019cd731c2212541a0802f0ac6385425b84b11bf2381401a84851c360c246ef401d868200bc0b9801d068200bc0118435081e1bbc496855b0296003c0ef8f45068200cc017404585a2046426680df01890046008815102a604740754039823a0fe2019c1e90b1203ac013846d0332028402b401d803a07dc568401d868200bc0b980230c7207dc2ea8341005e10d4207809d003a00cc1588e0680670a6c14c8ce3006600e48aa811903b100ce3588e06803b18e42ea800f03be36dc0988dd7008a00746b582b91c0d0076019801d1c9100ce1a087b10f6a3ac43b485311b4a0d741b08dcb1c1a19dc019827a808b0d040178639084e103c21a85d519c6058c1fa82d11e02003c0ef8db71bca01140248095004e01dc7ea8e0a80ef0c3c03b873302c10126024850303a9027632a86570c01008e0d68ee5068200bc011855b0175008e0d68f0d0d82103c49686ef068200bc21a800f0076008c3268f930a92052c168802b054a133c734830e804706b40fb825d03c2003c0ef86ef145614ac1a0809d1b6e02a40f98de501c21254231855d1be60d740118dca815318843cf8e411d1220840e4863d0a2e0bcc2ee818c813b0d040178639081e06b449686ef029607dc12e800f03be3d1421a8a2b0bae03ec04e8103055e0c3c4b580c90a2e041c0d5918d0dd10276054809c820703ec0d681f70c72175c2318341005e103c49686ef0296040c23190cf0981040e0d68a2b001e0d04017830f057e44b41c6835d109103ee0fb86390bae0d0401781e1081e06b449686ef1e1a052c12e800f03be3d1401d86c10c4210d45158371013a078c0fc802b066e333c1b482d1055a03ec1879147020e463431e8821105639043e487e703fa040c0d941fd98d628241a28a06813b027401382d1099a3c6c76f41f98586078c14c802b004e0b4466741f78682156c01741f1a0120d8474a41ad868200bc0d6855b15a106b60078341005e18e4213855b02e6175412e81df1b6e07c47768693035606b432041f183e206d40d68329150107c60f8832903562aaa0f9c25d03e63bb41db869283e707cc34981ab064644e20f9c201036507c61938b3683cb181c3028a76839b40d441140cb80b201ac06583251529058619e810c820714f44eb40178802181c11c400f868200bc7c7811f06923d1c1a0802f0c7205cc31b840f039a158c219822d001e32f47c781230206005c4438161060a17545688e0a80ef1bb43738077021a406a022c283008a0e520b1c3ef066e043418641618c261bbc0b0816283c70a6c35682c28007147411686132362132c00141e18682109c01741d98602221a0e7c2cb081643d20e6c1cd0682295401741cd84ba0d04017855b00d5072e2b18ad10bba18140c28aac8393158c2fe851713d1066e64881b51c82208485e85dd0c761a9a017c0670ac6066c01741b395023244555402f806e00bc0d941c38a062a120d9c31f011900be01780670ac6))) (q (q (ReplayFast.packedGroup 6 0x240618b8f1762180c00b40df864a001c0218b3b000e13e459e40938c5a39ec020809320ba08c42e5844a802f107400b40cb8c4216ac4aa40438a2e032c02182fa81970c940218014813b002404e4089a30e2e42021c6450023010c2bf804301ca022402180110012034c28180ad01be310423185cf097e131c065859281bf02ec60240898b02010e02180110112037c3128107083a095472087df00120c948c38b8f09f22e4206fc625020e107412a879d0f2a38c40b386071c821f7c8b380c710420c948c38009172213fc5c680c5013b1c5c5c940638a062e42021c0430c4a0044083841d04aa39043ef8009230e13ba00bc62500c5004688c80e52232027400b8143064a004200bc007002e140c1918a0c81bb2d8c2828a0881a7144c067c5031869028621a80a0819702b40bf4089800e0222062c5cf20ed02861e28158812f107431289548113140c043c325167901f606e867a8087001c00d402d8c06039a005c0bb16ed001e003800b0691001e0168043001600b400480e108c6173c03e80071add01f67a78cad086e18dc7a38d330376021c6608f77067e01f2043cf4f195a184c0a086d10d9e063c2368065025e157c39184608087171428e8635038a16647a086a5045a3ae426580652012465c1c183ed1f660f84021407d899a08b41318d350182167c760400b805a002c043807d028a02242818bb881130c5c07e407d805a002c0438a550a062fba005c00b1a6601f40448145012e0c7c5cb4097862e143460c408980fa29540058d33179e13e45e6407d805a091c52a800b002605142bf862108320e9404485ab0b15002e6998a55001601f404b81450071025e18b8503173501f62818bce801700b41238a55086e18dc78f8f8f1e8e06ec0098117024a022c005807d028a140c5d1407d812e088c52a8f47034e004c050841f065e18841d485ab0df201f41c285e71d0d0286016824714aa10dc31b8f1f1f1e3d1c0dd8013022e0494045800b028a068204bc02d048e295421b86371e3e3e3c7a381bb0026045c092808b001605142c0400b8c4210641d280890b16168c0054089864a05d2043d0a30236045c04581c50b8a0b8428e8470805b11e4016407783da10cc116862d0c3a045420a882f05a20f6c1fa402d80ee025c0168145174900b60168077012e0284043825d12260222043c02d00ee025c0508621101a021a050c145149d025e03b802d019e0c8c2828bb6812b028c0674077805a0254050809700ee02ee8308795104616d405d4097814200b428b8096817714fc173409787f6025c83087970f2a1f0c3f083b308760f6410a40978012025a057c505162902a63828032814300b404ec5172315025628b802d001200fc2c288230f2a02540a2835a812b00b401f858510461e54004809520c2025e1928a14812b0c944f740778012244c29a8a3680670f14844402d828a00b403b8a55002635a4699803314aa0c7c0d14087828a2c5a03bc02d028a295400990610f2a1f846998d691046161403b80fc805b051452a802c80ef12045e983171739018e1d984e480af140c51d40498a062eda01ac621041900ce07e813f00720cbc1d48446805b160418f81bc8037140c57040158a2e00462818a1e8013003c016854b002a1814303802d00220d040048013001e2b7c657851315b90056016800f0a960d0400480670b56006c0168341001e004400480670c42004c00a863d10461e5402b831722b22d84657851316bd006e1a0800f005a24cc008800900ce158c0098ad7006a00ca008c3410012019c00d85ab0021006e1a0800f005a152c02b89330012005403385630c0e008c18b819b15d500461a0800f005a152c02b893300120054211852b00ce18842b181e721b218f48a5810f1042208c0da8e410f2a012418b8b0b0022460c069801a8093003c016854b1266012457540579bc200b602b83410012004c00a800f00c600b48478adb062e2b5a031c0570682002400a800f005a423c031860309160c5c579406386820024033856300ae003c8478139005a005421190d90226018c18b8b1480c70d0400480670ac6015c007908f0272005421190d902262bc202bc3410012004c02b801500c60c5c01680da80c70d040048013002a003c1e4831f1671015e1a0805700120c6c00a40578682003c00480670ac6007400a84230c0e436408983c9063e2e8a024c3410012019c00a84230c0e452c0da90d902262e6a01acb4122722cdc2d586210b2900ce6f08b388063144c58f40239616066c58c401b84aa094c031815702f21dec1048961036a261a004c00f0012006c1e581910dde3c3440e83711dd60dac1f48337066a0a14086831103d2183a010c0231481006e004800f015e0d2200bc51714050026007908f002e006c0048ad7167e04f40078427167200845a090bd104220ac40487e709ee00c459b40218036156c2868b3a802f005c004801d0ab616d42868bb0803b16ac1bd40178c4a002400e8af3118a2084404800f079600cc57a8021002e2baa019c55b0a1a2bba00ec6250c0e18f441587e710461e54207800f00660fec84a8e31122a041c0b383a3006a0ccc79e89371f423eec373801c806b20ac3f388230f2a181c8b380c7020e050c004800f09ee125c50b40338c4a181c31e8821101200240078427174a00cc5d387b30062) (ReplayFast.packedGroup 6 0x13d4363919c80e3059c2df8d190456079c8108037204201c403ac42f027d01c60b383b50b7e208c41285530f1a3dfc0384037812600da038c63300b218640f390210c721c1422480710a320bd409f40718b36168435d85090bb100e6077841520421b2c6cf8e6d0a4e42ac3698449007101ae81080fc8077005c20a80590042092c0b380ef076a40842b387891c8231ac083816f01a5008600b8021007603241fb8625083a017c28b918c807701641158415007624b406483f7076a016431284510b7209740d386331d72038426581db0ac900ee0f3862d02ce016471c841504560d0488a850702be03241fb83b50b7e1894228841d012e056c12e805f11ce180c09d8a21148e01040754021802e4084010803b00a72b6c22288348077408431288350211008681080dd2042005c316816700b239ec0718415045618641da802100ea24b401d825d0c6614748d884cb116a076c398855100fd00ee31285bf0ace06ac3c4878d1c8220244128c6b0cfe177428b857309e22932010d021002e079c31681670c4a16fc68c80591c7210541158341222a141c0af803b04ba0a340108041886a1c1418184488077010405a4017802e004c035803b03860ecc1fb862501b210742dc87e5034e201438b80710a06004c53c86072302162c063805280e31074312801314f605242c540538b4600940098fa30c663cfc38086fd015a014a01dc03b002d01ae00b805d802640840464017802e0d2471c803d800e25aa00fc055003d00a61e2805d06a2071c14e4023a042039200bc517002e00a412e802307ee4634065841d141613ec5064017804601ac28b83f7231a00f42f1800713aa005c4f3406b8046145c1d9918d007a09742f1851d000e27544e9862501b210743f0858b0f2a168c0749168807b46341fb80cf019642f420e882313aa27b45028795000e08ec20982cb0d96042a011d0210046115c81080230c9e292a014c06b00e2001a011d021004601c4003851713bd008e01e8341204200a412e85ab015e122c06290bd1042208c72087950206040420984830d96043453a80a10045043616583ff0476042e06382f08203001c546909d14e902be01e90210216040430380ae820300f4810825d021642f441088231c821e540808a7503660ffc1ce8fcf04762a340b380c708261b2c0978ec1125a325c2fa8146821740844ef8101868e001a01ed021020201c40038a8d1502277c53a8a9b0c4a00f2081c35b149d040681081010c0e02bc8c64101a042097485e88211c82145c0ae8a0881f70ce4093401f8dbe0a5c00f40df81be27ea075c31b146103a60968fce81cf28c41af89f081bf0d7c52e40c586821a143718b64815b1b1c36081da813b05b40b88b1681270c6c5cb4037806e2f2468c8a9a81131b2c7d540798b56009418c8013011a004c09a85fd10561f9c2408079023e140c55783250ba22a4203cc60707ee004c28180cf153d019e07886cb082639b2020c621085e180c3718801212100ee32280258026016404e4013800e004c202800700260b2c1cf857f000e004c03980250076031404980ad083a010404483ad0a062ffa009c0072046004c06f803700f2019c06b80df014d01e604984230b56181c86c811301ce452c0d3819b000e0c7c60d8431077e3efc03c850d059e0e7c61c40e7863e3012009c007204e037c0038013014e036a06fc007204e03140128093017602b4020813f000e173c06f80f103f5037e04980ad0afe010620e8040818b00940568007018a0094056856d000d033e20d80ca818b14340a980f10b6d01061d98088804b010400382cb073e009204bc625083a025a020c0072046144c02080a7019d010604980410a2604c406280cf0082108c04980bb07fe001c31285130c0e0ecc06585b92276069c0898c510c66313c0948024818b0ffc3128607126a2f5c20e80d907661f842dc918122761e547e7850302d1010600390270a26001c0208013006e0c7c5af40418682144c06f80c516be010461a84f91865031604983ff0c0e2f2c06580c51ad2140c62840df9a6603162818b6a812f0ecc89d40938126409c0034093800e405c2c0809301be025c302865b012e180c00380f10062039c0aa80c4812f001c0a783f70d96025c281839305be00c206fc14f0126006c1a0804081271434003865b01e21b2c28191b3160d00ee21a80931a760a2431f86c9084a00ec72a40c3876a065a055c6590775027e1fb81b8813b259c0db409381d2073a02dc22d00b5022e01b8bc6805f0d0401740678682019a02cc1e700b102261fd861a8087102c1434041800e1b2c07884131cda367c0208f8f1e8e045c08d8125011611b404f90ea80833f4c21b90ab1ad234cc31b86d31d5e1d1a009c1c10025007629c8fce802318940e6863c800f44ac2868043003a001c1558a4a800f1434008801d0086001c0048041012602aa037c6e3075201ba020cb61180630f4026905d0c5a39ec8b18c3b02ce010429987ff0f92251c6368c18805318843128b66803b022400e83250051022600e80df083a0c940218009143a2e3c8c387df1c8232cc5d7402989f2143c50f401d8022037c20e8625064a010c82e80c30c0a02241fb801d012600a44aa401d87ee1074312801d12a90226021832501be004482e80c3083a1894004809d10561f9c27c80888187)) (q (ReplayFast.packedGroup 6 0x5ec85d905d1cf6026c05f80e3048208c4058821f0b1e130a018c5591cee14ea017c051008e1294713402d805a000c677402d8006294c5128317146900a60018a3f0766294a012c0031ca630da011c2bb05d20b12010c00904ba008430885c880433c9c71c801d8006299c27d8a60802f000c7db4009a11e190c004400b820e069c2168297006605941494009801241f4001800b147e0ca4603400b801241f4004800b030e01da005c00b065200460018cb68017000c529800b001f000c1928a248017000c508800f149201bc005400f801241741158415011e0cec293886f00aa00aa004c64300060024007808b003628d2007c4790012003c00180111436423c60a4011802e423c008401b800610f2008c003063a28fa007c0090022003c00482d90456005c00d840d03123e4c1df8fa11f2a41bc14180fe8037000c1948a3e802f000c8478c06801f002400780118022004e001843d14221ecc5244011800630043d98b56801f002471c8003020a43f451f400988f20022005d05d14d10026004800b0c86000c1948a348017190c001800900164344508400b80060fdc194800b0d1a2922005c329000618b40b3905d14d239ec218841504560ecc04f86e30b4e1f843f187c10eb6448480a832d0dea0fd40148fa71c6e3e62004d0250012000c1a0905d223a38e43218e7b0c5a31240268b6901c605ec013806f18da3082004c0090016408c007400b8c86000c61f84fd14a50026004800b001f1d2c246400b8012002c3a4848c8017000c62240098012408c74f8c4080130024811832117b50026811800314a62824036806f1481001e0328f9e8007001c0018009086a0b2c20580110006001c004800f00260b2c205843504fa398c0058f551e36198466740158796010a008c22d199e002e205827d10de0adc7aa40038022001c01280670016000c19280628023145c00180568017408400180d6800f001c00180a6800f000c8108023002600bc06b40038016001c00880150036005c01284790a06144c00e81d70006170c0188c230c0e138200ec02518a2118c19280891771006e00580070022005400b82a308f20094281803108c602241928af0802f005c3f087950035000e31b822d0a3a3ae425d84cb099a076c0018cad1ee246643508064803711e403c80250026140c2898587159a2afc303801c802f11e403c8025002612048c3841b064a005c0eb8a8b00ce2a6200bcab1152a01cc5504015800e0044012800b08f218dc1169021002a16fc1da80d30b02181c41a807b006a069c75c90090102132c296401580ba00460058011002a145c7a381a7076a16fc8c6807b2315005600880070016008c1a4803d0a2e367c37085e30b561b2c20983b307ee463406780cb217a0f6441188250f2a1f043ad9121069a1c540b382750dea0bbc65680c7025e459c4f8400780160d040038059002a005c00d8021064a0122010c3b50b7e05c403a401ba042140c6208479204202ec2c04015800e0ed42df81e700160d048108639002a067c00d816d02e2028c079401b9b4636947e383ce802b001c2df80590016008c00d83250029006e1fb83b506821b2c6cf80f91a02006c370816710761f0416d401b8a4e367c02586e121561b4c15a400780160d0481080070026009423c801b002e0c9453780bb1525005e20980f10d96367c7368fd321561b4c656806909cd001e00583412042004400b83b3004209742f18007033e42b41e78da30a2e03ca010c5ab002200842fe858501290086411882b0f821f9c00b80110042001c1004021a30e106c1ec83b307ee104c01686cb1b3e1b841a6827505da0b2c010402d8a2e037c01680bb09f6298a016c4fb13f9008628b80e6802f004481080170bc6001c00dcab9017629d200bd02109160d0485e88230f2a145c081401188f2002e00b80590042002c008802d006e03b42318089003620d43118086806f0fdc1da862508a207ac2dc815b034e140c5878b2b006218cc3828564805b004400b902100a6005c81080110c4a20d42c04011802e0084005841500b2092c0088037005a060c47480ef007201140ca8027071603b201cd02100f900de0aa8058805b00ec008d02101b6008400b80590016105481084450496059c49680ef0b7e079c68c8011005a01ac27a86e52012034a016c18302ce105449688e90456408407e86330a3a3ae426584cd03b6009c03f8551118e284c6cf8037089214547cf81dd09c500462df8d19076a0164810856703560e043c4878b0f1a0f441ec84231c8220243e08825069e31ac33f86e10bba034c2b985751dbe13c437a85f518362f6c3408ec68017005c01c8011005a0104311800b15c101061da85bf106a2b8c0b886e300e100b61fb8625083a07ac016805e802300e400b85bf2042122c04e804107fe02ec0088b64808340842c080398042005c02c83b50b7e105412581670072010408880758dc601c42f082f5100e1f9c3ae89b880e3180c1fb842f079a208c1ec87c12241010601c803b87ee005c02c802101de10541258167076a16fc20e809711ce041c042814c8073005c810844500ea20943ad803901862d9201cc017076a105402c80210496059c2df90210682079c2228075104a1e340ff81a70eb6346401d806b007201c402080c31839010620a824b045601040af833b1d7a) (ReplayFast.packedGroup 6 0x3218001002e0024006800900060ef40034003800a18b40028479000a00240c98167000e10c4115840d1f26009c0058003008200e420e83811cf6097405e87050051003684780048017001c7dc8008800f00140228009000e11e46f085e9007200ec3d9803e800f0024002861d000e39440134007800a011430e80070082106400480051456321c01d816700560082004c00d204200140048011001e4454316815f035e010c005802c8023001430b800f0822408402080350012009c1d883f70456003401c8e3908a224541148e3304ba1f7c3f087e302ce1f243e0878d0022011428e91b11d921122008c3b1035223bc2f788de801f00cc810800e801b11e4002400ba042010420d8035000a002401383b107ee20c401c400788f200e2002c00b000e3454017800b000a0034022803508ce02dc01d400d800a001c7594005807e001c002800d006a00440098046801b00fc00584d50019004600580070805003601780050072002c00384091cfe01146b0800d05fa009a005c007000a00e401780410006002c01f83fb1bde27440c58027078a0112005c02f00820fec0028039083a000c0038def08761f7c3f08e410f2a00b4759804507f618ac76c815b0086009c89484350d9e07bc099803b20c20f2c01a4007800a00e4017874b0082000c20e83fb0022001c01a874b0006001401c8041083a00bc1fd843b0fc21e54005803b0c163d4c8c08239004e0054019801b0ab60b4c009803e802b059c00a400b806a000c020841d07f610ec3f087950016097431980230ab600f443680330dde3c3436180ab056d002e01a841d07f610ec3ef8e4122fa324401389330089001e3a58003000a00e4020841d005e0fec21d87e10f821e5411190610076001c022818b065e09740058043003200f400e88df047208d41a586e10bbe367c3aa82dd006500760b3816d04ce1714013401980820fec21d87e10f2a418401d851d0c1a21b40598033004e171423e400b883a0fec0054007805e1d2c00180050072010420e83fb000e0046021800b906200b2003c02f0e96000c0028039008210741fd843b0fc21e54830803b0fbe3904003803f22fa323c64e800b004d001e22487050c66008c3f986cf000e009c059825b007a031c36383e6801b40040214005802200cc0068005003e010c018831f00810046018800f864a0102006c0310082011420c802f07f6000c7a381a7001a009c248803b06e61f7c3f087e30f921f043c6800f002200d44cf81d3003100461e9801c801f003c020400d800a00bc01880451ad200fc37c8f470376069c7c784370c6e010420c8003045a00346568fe900221f7c3f187c90eb640f41c28035065a103c40e83f500763f548838d3708dd0046020804507f608641928043006602940a0400d9ad210dc31b80031c6a33340228d69007e1be47a381bb034e3e3c21b8041083208b400687df0fc61f243ad903d070a00d4196840f103a0fd401d80c1220e3e74124400d886e010402283fb045a086419280430066016c437881f224900160088045005e00c402083fb000600341e580271e8e069c248803b006e00940248733000a1be412e81f1003901260188041005e00341fd80030796009c7a381a70922011e772803a804b0094280802c806f009c020804508320fec0018cad0dea00dc01285c1077100de0228f47034e000c65686f50082106427b87df0f920e1419687e10f2a009c1fd849100763e3c01b803f0b620ee201bc437045a07c401e886d0066102c72a8060801b00c4008802f079e35a40208045006a13dc3ef87c9001a00fa008c0310006010401783c5077a009c01a90ad007e16c431b8f8f1e8e069c03d860d007a0c7c1928043002200ca018c319003900ae315802c805314547df401182420b2c02d84130d96367c19d80fb192e004407b83430de5006e00d803d01aa00ba00dc0d1019a00c2008c92d0dca0a42003c0070055000e0088047000600a428883b3006d000e00180110666006c1928033081610fc02440478022000c023801b02e6012618f8042808f004419480288023004402040038006011c00d8040808f000c1d6801b0089000e00190c0808b000c5244043800628d2020c00314a500f60018a608077000c53440398006284201bc003182100d60018a3e8067000c512403180062c9a017c003140100b60018a66804f000c4f5402580062962011c7011d9d00862dd85fa8003000c000400d9e8e1be488f40098c860034010800904ba18b410882050a8e02c40184021804618b40bd800d0a8e39ec010800904ba3ba401288c70ab239dc6b486330d361a748088ec7037e020c07a4025801a008c82e90ab0ab1008e004825d0b9618b40bd905d001a151c73d861d004218cc0118025040e11dc1578027118e137405c4027918e08fc048830f00590096004825d0b9618b40bd90bb20ba39ec30e822b043e026c0df80bf2362163c02740238c6608ac7e986f303b61b5c22980bf01ea1342006c62d0046083c109905d00660034010802f0049008e3168023040a05ec85d80211cf6105430e800904ba08ac04c8027017e02f48d8828d086a02a409b40238066008402680228067002412e85cb0c5a05ec82e8e7b0c6600cc10784c5091203d411884c68067002412e85cb0c5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26519 : (runProg 6 (evenMask 217) (s26519,get4 s26519 0) p26519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  intro h16 h24 h40 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u56 (R u40 (R u24 Z2850 24) 40) 56)
  have u54 := (R u56 (R u40 (R u24 Z2856 24) 40) 56)
  have u52 := (R u56 (R u40 (R u24 Z2859 24) 40) 56)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s26519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z590 u16 16),Z4763,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1508 29),Z5593,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,(R (R Z7458 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z922 84),Z4926,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1787,(R Z6026 u64 64),Z1787,Z1787⟩,(R u113 Z2552 113)⟩,⟨⟨Z297,Z4313,Z297,Z297⟩,⟨Z1186,Z5108,Z1186,Z1186⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6366,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,(R u127 Z3042 127)⟩,⟨⟨Z491,(R Z4524 u103 103),Z491,Z491⟩,⟨Z1381,Z5419,Z1381,Z1381⟩,⟨Z2219,(R (R Z6932 u16 16) u80 80),Z2219,Z2219⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z617 u80 80),Z4806,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1565 29),Z5658,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 Z179 84),Z4103,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z972 84),Z4973,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1827,Z6106,Z1827,Z1827⟩,(R u113 Z2613 113)⟩,⟨⟨Z340,Z4350,Z340,Z340⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z5157 u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u109 Z2116 109),Z6498,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u126 Z3198 126)⟩,⟨⟨Z509,Z4564,Z509,Z509⟩,⟨Z1412,Z5455,Z1412,Z1412⟩,⟨Z2241,(R Z7091 u55 55),Z2241,Z2241⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z715,Z4838,Z715,Z715⟩,⟨(R Z1655 u80 80),(R Z5725 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2473⟩,⟨⟨(R u65 Z232 65),(R Z4158 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1039 84),Z5014,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1867 u104 104),(R Z6210 u52 52),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u126 Z2768 126)⟩,⟨⟨(R u40 Z366 40),Z4401,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1307,Z5216,Z1307,Z1307⟩,⟨Z2162,(R Z6578 u52 52),Z2162,Z2162⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z543,(R Z4628 u103 103),Z543,Z543⟩,⟨(R u84 Z1444 84),Z5494,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2262 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4002,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z773 u80 80),Z4871,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1736,Z5797,Z1736,Z1736⟩,(R u113 Z2512 113)⟩,⟨⟨Z281,Z4208,Z281,Z281⟩,⟨Z1127,(R Z5065 u103 103),Z1127,Z1127⟩,⟨Z1969,(R (R Z6315 u16 16) u80 80),Z1969,Z1969⟩,Z2946⟩,⟨⟨(R u65 Z446 65),Z4469,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,Z5259,Z1349,Z1349⟩,⟨Z2188,Z6766,Z2188,Z2188⟩,Z3351⟩,⟨⟨Z562,Z4741,Z562,Z562⟩,⟨(R u93 Z1484 93),Z5537,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),(R (R Z7434 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z599,Z4773,Z599,Z599⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5608,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2334 45),(R (R (R Z7469 u16 16) u54 54) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z163,Z4075,Z163,Z163⟩,⟨Z927,Z4952,Z927,Z927⟩,⟨Z1800,(R (R Z6042 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2556 113)⟩,⟨⟨Z308,Z4322,Z308,Z308⟩,⟨Z1193,Z5122,Z1193,Z1193⟩,⟨(R u40 Z2041 40),Z6390,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u60 Z3055 60)⟩,⟨⟨Z497,Z4530,Z497,Z497⟩,⟨Z1390,Z5425,Z1390,Z1390⟩,⟨Z2224,(R (R Z6937 u16 16) u80 80),Z2224,Z2224⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4815,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1582 93),Z5674,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),(R Z7781 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u84 Z183 84),Z4124,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z988,Z4986,Z988,Z988⟩,⟨(R u40 Z1836 40),Z6126,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z349 u103 103),Z4372,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5165 u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2133,Z6535,Z2133,Z2133⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z518,(R Z4590 u103 103),Z518,Z518⟩,⟨(R u60 Z1417 60),Z5459,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2246,(R (R Z7199 u16 16) u80 80),Z2246,Z2246⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z721 u80 80),Z4844,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5733,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2487 u80 80) u104 104)⟩,⟨⟨Z255,Z4167,Z255,Z255⟩,⟨(R u29 Z1044 29),Z5024,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),Z6242,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u126 Z2778 126)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4423,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1327,Z5226,Z1327,Z1327⟩,⟨Z2174,(R Z6598 u64 64),Z2174,Z2174⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z547,Z4651,Z547,Z547⟩,⟨Z1451,Z5521,Z1451,Z1451⟩,⟨Z2275,(R (R Z7398 u16 16) u80 80),Z2275,Z2275⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4884,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1753,Z5954,Z1753,Z1753⟩,(R u113 Z2516 113)⟩,⟨⟨Z285,Z4216,Z285,Z285⟩,⟨Z1140,Z5089,Z1140,Z1140⟩,⟨(R Z1974 u104 104),(R (R (R Z6327 u16 16) u52 52) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2982⟩,⟨⟨Z465,(R Z4483 u103 103),Z465,Z465⟩,⟨Z1355,Z5263,Z1355,Z1355⟩,⟨Z2197,(R (R Z6782 u16 16) u80 80),Z2197,Z2197⟩,Z3357⟩,⟨⟨Z567,Z4745,Z567,Z567⟩,⟨(R u93 Z1489 93),Z5553,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),(R (R (R Z7440 u16 16) u55 55) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z606,Z4779,Z606,Z606⟩,⟨(R u93 Z1534 93),Z5620,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z167 u20 20),Z4080,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z957 u20 20),(R Z4958 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1815,Z6058,Z1815,Z1815⟩,(R u49 Z2589 49)⟩,⟨⟨Z315,Z4331,Z315,Z315⟩,⟨(R Z1198 u88 88),Z5133,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 (R u40 Z2046 40) 56),Z6414,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,⟨⟨Z501,Z4535,Z501,Z501⟩,⟨Z1400,(R Z5435 u103 103),Z1400,Z1400⟩,⟨Z2231,(R (R Z7053 u16 16) u80 80),Z2231,Z2231⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4819,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5693,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u109 Z2412 109)⟩,⟨⟨(R u84 Z187 84),Z4136,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1025 84),Z4996,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1852,(R Z6154 u55 55),Z1852,Z1852⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z353,Z4376,Z353,Z353⟩,⟨Z1278,Z5173,Z1278,Z1278⟩,⟨Z2151,(R Z6547 u52 52),Z2151,Z2151⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z525,Z4596,Z525,Z525⟩,⟨Z1425,Z5474,Z1425,Z1425⟩,⟨(R u60 Z2252 60),(R (R Z7294 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z746 u16 16),Z4853,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5762 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2502 49)⟩,⟨⟨Z263,Z4194,Z263,Z263⟩,⟨(R u93 Z1082 93),Z5036,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),(R (R Z6294 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u127 Z2831 127)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4432,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1333,Z5230,Z1333,Z1333⟩,⟨Z2178,(R Z6638 u55 55),Z2178,Z2178⟩,Z3319⟩,⟨⟨Z554,Z4676,Z554,Z554⟩,⟨(R u29 Z1468 29),Z5525,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2286,(R (R Z7408 u16 16) u80 80),Z2286,Z2286⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4020 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4907,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1760,Z5974,Z1760,Z1760⟩,(R u113 Z2520 113)⟩,⟨⟨Z289,(R Z4223 u103 103),Z289,Z289⟩,⟨(R Z1145 u88 88),(R Z5094 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z1984 40),(R (R Z6338 u16 16) u80 80),(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z2992⟩,⟨⟨Z475,Z4495,Z475,Z475⟩,⟨Z1359,Z5278,Z1359,Z1359⟩,⟨Z2210,(R (R Z6791 u16 16) u80 80),Z2210,Z2210⟩,Z3373⟩,⟨⟨Z574,Z4754,Z574,Z574⟩,⟨(R u93 Z1494 93),(R Z5561 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z613 u80 80),Z4802,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1554 29),Z5654,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R (R Z7484 u16 16) u55 55) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4092 u103 103),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z968 84),Z4967,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1820,(R Z6078 u52 52),Z1820,Z1820⟩,(R u113 Z2603 113)⟩,⟨⟨Z329,(R Z4338 u103 103),Z329,Z329⟩,⟨(R u24 Z1204 24),Z5142,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2083,Z6438,Z2083,Z2083⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨Z505,Z4556,Z505,Z505⟩,⟨Z1408,Z5445,Z1408,Z1408⟩,⟨Z2237,(R (R Z7079 u16 16) u80 80),Z2237,Z2237⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z694 u16 16),Z4829,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1606,(R Z5717 u103 103),Z1606,Z1606⟩,Z2435⟩,⟨⟨Z218,Z4146,Z218,Z218⟩,⟨(R u84 Z1035 84),Z5005,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1859,Z6190,Z1859,Z1859⟩,(R u113 Z2714 113)⟩,⟨⟨(R u24 Z359 24),Z4386,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1292 93),Z5211,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R Z6565 u64 64),Z2158,Z2158⟩,(R u127 Z3245 127)⟩,⟨⟨Z536,Z4604,Z536,Z536⟩,⟨(R Z1434 u20 20),(R Z5482 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 Z2256 60),(R (R (R Z7301 u16 16) u52 52) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3536⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,⟨Z767,Z4863,Z767,Z767⟩,⟨Z1712,(R Z5789 u103 103),Z1712,Z1712⟩,(R u113 Z2508 113)⟩,⟨⟨Z270,Z4200,Z270,Z270⟩,⟨(R u24 Z1096 24),Z5059,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1956,(R (R Z6307 u16 16) u80 80),Z1956,Z1956⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z420 1),Z4443,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1342,Z5247,Z1342,Z1342⟩,⟨Z2184,(R Z6667 u52 52),Z2184,Z2184⟩,Z3328⟩,⟨⟨Z558,Z4737,Z558,Z558⟩,⟨(R u29 Z1473 29),Z5533,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2294 u124 124),(R (R (R Z7419 u16 16) u55 55) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4031,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z906 u20 20),(R Z4913 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1765,(R Z6006 u52 52),Z1765,Z1765⟩,(R u49 Z2532 49)⟩,⟨⟨Z293,Z4232,Z293,Z293⟩,⟨(R u24 Z1149 24),Z5103,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u40 Z2032 40),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u60 Z3009 60)⟩,⟨⟨Z483,Z4517,Z483,Z483⟩,⟨Z1365,(R Z5286 u103 103),Z1365,Z1365⟩,⟨Z2214,(R Z6863 u52 52),Z2214,Z2214⟩,Z3408⟩,⟨⟨Z581,Z4758,Z581,Z581⟩,⟨(R u29 Z1502 29),Z5587,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z591 u16 16),Z4769,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1527 93),Z5599,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z139,Z4070,Z139,Z139⟩,⟨(R u84 Z923 84),Z4928,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1788,Z6030,Z1788,Z1788⟩,(R u113 Z2553 113)⟩,⟨⟨Z298,Z4314,Z298,Z298⟩,⟨Z1187,Z5110,Z1187,Z1187⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6374,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,(R u127 Z3043 127)⟩,⟨⟨Z492,Z4526,Z492,Z492⟩,⟨Z1382,Z5420,Z1382,Z1382⟩,⟨Z2220,(R (R Z6933 u16 16) u80 80),Z2220,Z2220⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4807,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),(R Z5664 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2384 45),(R Z7713 u54 54),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z180,Z4104,Z180,Z180⟩,⟨Z979,Z4974,Z979,Z979⟩,⟨(R u40 Z1829 40),(R (R Z6110 u16 16) u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u113 Z2614 113)⟩,⟨⟨Z343,Z4351,Z343,Z343⟩,⟨(R u24 Z1215 24),Z5158,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2121 109),Z6506,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 Z3199 126)⟩,⟨⟨Z510,Z4567,Z510,Z510⟩,⟨Z1413,(R Z5456 u103 103),Z1413,Z1413⟩,⟨Z2242,(R (R Z7191 u16 16) u80 80),Z2242,Z2242⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z718 u80 80),Z4840,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5726 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R (R Z2483 u80 80) u104 104)⟩,⟨⟨(R u65 Z233 65),(R Z4159 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5016,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1868,(R Z6218 u55 55),Z1868,Z1868⟩,(R u126 Z2769 126)⟩,⟨⟨(R u40 (R u24 Z369 24) 40),Z4402,(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨Z1310,Z5217,Z1310,Z1310⟩,⟨Z2165,(R Z6579 u52 52),Z2165,Z2165⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z544,(R Z4630 u103 103),Z544,Z544⟩,⟨Z1445,Z5512,Z1445,Z1445⟩,⟨Z2270,Z7323,Z2270,Z2270⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4003,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z774 u80 80),(R Z4876 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1749,Z5802,Z1749,Z1749⟩,(R u113 Z2513 113)⟩,⟨⟨Z282,Z4210,Z282,Z282⟩,⟨Z1128,Z5066,Z1128,Z1128⟩,⟨(R Z1971 u104 104),(R (R Z6322 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z447 65),Z4470,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,(R Z5260 u103 103),Z1352,Z1352⟩,⟨Z2189,Z6770,Z2189,Z2189⟩,Z3352⟩,⟨⟨Z563,Z4742,Z563,Z563⟩,⟨(R u93 Z1485 93),Z5545,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2304 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z600,Z4775,Z600,Z600⟩,⟨(R u93 Z1531 93),(R Z5617 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),(R (R (R Z7470 u16 16) u55 55) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z164 u20 20),Z4076,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z928,Z4954,Z928,Z928⟩,⟨Z1811,(R (R Z6043 u16 16) u80 80),Z1811,Z1811⟩,(R u113 Z2557 113)⟩,⟨⟨Z309,Z4324,Z309,Z309⟩,⟨(R Z1195 u88 88),Z5127,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z6398 u64 64),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,(R u60 Z3056 60)⟩,⟨⟨Z498,Z4531,Z498,Z498⟩,⟨Z1392,Z5426,Z1392,Z1392⟩,⟨Z2225,(R (R Z6939 u16 16) u80 80),Z2225,Z2225⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4816,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5675,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2397 45),(R Z7785 u52 52),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u84 Z184 84),Z4130,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1018 84),Z4991,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1846,Z6130,Z1846,Z1846⟩,Z2626⟩,⟨⟨(R Z350 u103 103),Z4373,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 (R Z1222 u20 20) 24),(R Z5166 u103 103),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2136,Z6542,Z2136,Z2136⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z519,(R Z4591 u103 103),Z519,Z519⟩,⟨Z1419,Z5464,Z1419,Z1419⟩,⟨(R u60 Z2248 60),(R (R Z7200 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z722,Z4850,Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5738,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2490 49)⟩,⟨⟨Z256,Z4170,Z256,Z256⟩,⟨(R u93 Z1070 93),(R Z5029 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z6254,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u126 Z2780 126)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4426,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1328,(R Z5227 u103 103),Z1328,Z1328⟩,⟨Z2175,(R Z6599 u64 64),Z2175,Z2175⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z548,Z4655,Z548,Z548⟩,⟨(R u84 Z1453 84),Z5522,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2277,(R (R Z7404 u16 16) u80 80),Z2277,Z2277⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4012,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4889,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5962,Z1755,Z1755⟩,(R u113 Z2517 113)⟩,⟨⟨Z286,Z4219,Z286,Z286⟩,⟨(R Z1142 u88 88),Z5090,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,(R (R (R Z6330 u16 16) u54 54) u80 80),Z1975,Z1975⟩,(R u126 Z2989 126)⟩,⟨⟨Z466,(R Z4484 u103 103),Z466,Z466⟩,⟨Z1356,(R Z5269 u103 103),Z1356,Z1356⟩,⟨Z2198,(R (R Z6786 u16 16) u80 80),Z2198,Z2198⟩,Z3359⟩,⟨⟨Z568,Z4746,Z568,Z568⟩,⟨(R u93 Z1490 93),Z5554,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z607,Z4799,Z607,Z607⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5627 u103 103),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2360 109),(R (R (R Z7477 u16 16) u52 52) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z172,Z4083,Z172,Z172⟩,⟨(R Z959 u20 20),Z4959,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1817 u103 103),Z6062,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2590 49)⟩,⟨⟨Z320,Z4332,Z320,Z320⟩,⟨(R Z1199 u88 88),Z5139,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6422,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨⟨Z502,Z4536,Z502,Z502⟩,⟨Z1401,Z5436,Z1401,Z1401⟩,⟨Z2232,(R (R Z7068 u16 16) u80 80),Z2232,Z2232⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3850,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z671,Z4820,Z671,Z671⟩,⟨(R u93 Z1593 93),Z5708,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u127 (R u109 Z2420 109) 127)⟩,⟨⟨Z189,Z4138,Z189,Z189⟩,⟨(R u84 Z1029 84),Z4997,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1853,(R (R Z6174 u16 16) u80 80),Z1853,Z1853⟩,Z2681⟩,⟨⟨Z354,Z4378,Z354,Z354⟩,⟨(R u93 Z1281 93),Z5178,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,(R Z6554 u55 55),Z2152,Z2152⟩,(R u127 Z3242 127)⟩,⟨⟨Z530,Z4599,Z530,Z530⟩,⟨(R u60 Z1426 60),Z5475,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2253,(R (R Z7296 u16 16) u80 80),Z2253,Z2253⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3984,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z747 u16 16),Z4854,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5763 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2505 49)⟩,⟨⟨Z264,Z4196,Z264,Z264⟩,⟨(R u93 Z1083 93),Z5037,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R (R Z6298 u16 16) u80 80),Z1924,Z1924⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4436,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1335,Z5236,Z1335,Z1335⟩,⟨Z2180,(R Z6651 u64 64),Z2180,Z2180⟩,Z3320⟩,⟨⟨Z555,Z4733,Z555,Z555⟩,⟨(R u29 Z1469 29),Z5526,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2289 u124 124),(R (R Z7409 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4909,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,Z5986,Z1761,Z1761⟩,(R u113 Z2521 113)⟩,⟨⟨Z290,(R Z4224 u103 103),Z290,Z290⟩,⟨Z1146,Z5095,Z1146,Z1146⟩,⟨Z1990,(R (R Z6341 u16 16) u80 80),Z1990,Z1990⟩,(R Z2996 u124 124)⟩,⟨⟨Z476,Z4496,Z476,Z476⟩,⟨Z1360,Z5279,Z1360,Z1360⟩,⟨Z2211,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2211,Z2211⟩,Z3375⟩,⟨⟨Z575,Z4755,Z575,Z575⟩,⟨(R u93 Z1496 93),Z5566,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),(R (R Z7446 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z614 u80 80),Z4803,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5655 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),(R (R (R (R Z7485 u16 16) u55 55) u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z176,Z4095,Z176,Z176⟩,⟨(R u84 Z969 84),Z4968,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1822,(R Z6086 u55 55),Z1822,Z1822⟩,(R u113 Z2604 113)⟩,⟨⟨Z331,(R Z4340 u103 103),Z331,Z331⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5143,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u45 Z2084 45),Z6442,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z506,(R Z4558 u103 103),Z506,Z506⟩,⟨Z1409,(R Z5446 u103 103),Z1409,Z1409⟩,⟨Z2238,(R (R Z7080 u16 16) u80 80),Z2238,Z2238⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z695 u16 16),(R Z4830 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5718,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u40 Z2446 40)⟩,⟨⟨(R u65 Z221 65),Z4147,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5006,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1860,Z6194,Z1860,Z1860⟩,(R u113 Z2719 113)⟩,⟨⟨(R u40 Z360 40),(R Z4390 u103 103),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u93 Z1293 93),Z5213,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R Z6566 u64 64),Z2159,Z2159⟩,(R u127 Z3246 127)⟩,⟨⟨Z539,(R Z4623 u103 103),Z539,Z539⟩,⟨Z1440,(R Z5483 u103 103),Z1440,Z1440⟩,⟨(R u60 Z2258 60),(R (R (R Z7302 u16 16) u54 54) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3994,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z768,(R Z4868 u103 103),Z768,Z768⟩,⟨Z1729,(R Z5790 u103 103),Z1729,Z1729⟩,(R u113 Z2509 113)⟩,⟨⟨Z275,Z4203,Z275,Z275⟩,⟨(R u24 Z1098 24),Z5062,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1957,(R (R Z6310 u16 16) u80 80),Z1957,Z1957⟩,(R u113 Z2934 113)⟩,⟨⟨Z429,Z4447,Z429,Z429⟩,⟨Z1343,Z5249,Z1343,Z1343⟩,⟨Z2185,(R (R Z6698 u55 55) u64 64),Z2185,Z2185⟩,Z3333⟩,⟨⟨Z559,Z4738,Z559,Z559⟩,⟨(R u29 Z1475 29),(R Z5534 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),(R (R Z7420 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z907 u20 20),Z4914,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1770,(R Z6014 u55 55),Z1770,Z1770⟩,(R u113 Z2549 113)⟩,⟨⟨Z294,Z4234,Z294,Z294⟩,⟨(R u24 Z1154 24),Z5104,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u56 (R u40 Z2033 40) 56),Z6350,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,(R Z3025 u63 63)⟩,⟨⟨Z486,Z4518,Z486,Z486⟩,⟨Z1368,(R Z5287 u103 103),Z1368,Z1368⟩,⟨Z2215,(R (R Z6902 u16 16) u80 80),Z2215,Z2215⟩,Z3412⟩,⟨⟨Z585,Z4759,Z585,Z585⟩,⟨(R u29 Z1503 29),Z5588,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),(R (R Z7454 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z593,Z4770,Z593,Z593⟩,⟨(R u93 Z1528 93),(R Z5600 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z141,Z4071,Z141,Z141⟩,⟨(R u84 Z924 84),(R Z4929 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1789,Z6034,Z1789,Z1789⟩,(R u113 Z2554 113)⟩,⟨⟨Z299,Z4316,Z299,Z299⟩,⟨Z1190,Z5118,Z1190,Z1190⟩,⟨(R u40 Z2039 40),(R Z6378 u52 52),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u127 Z3044 127)⟩,⟨⟨Z495,Z4527,Z495,Z495⟩,⟨Z1383,(R Z5423 u103 103),Z1383,Z1383⟩,⟨Z2222,(R (R Z6935 u16 16) u80 80),Z2222,Z2222⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4808,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1580 93),(R Z5672 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),(R Z7735 u52 52),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z181 84),Z4122,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z980,Z4979,Z980,Z980⟩,⟨(R u40 Z1831 40),Z6114,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u113 Z2615 113)⟩,⟨⟨Z347,Z4352,Z347,Z347⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5159,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u109 Z2122 109),(R Z6518 u55 55),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 Z3200 126)⟩,⟨⟨Z511,Z4571,Z511,Z511⟩,⟨Z1414,Z5457,Z1414,Z1414⟩,⟨Z2243,(R (R Z7195 u16 16) u80 80),Z2243,Z2243⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z719 u80 80),(R Z4841 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5727 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R (R Z2485 u80 80) u104 104)⟩,⟨⟨Z244,(R Z4160 u103 103),Z244,Z244⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5021 u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z6234 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2770⟩,⟨⟨(R u40 (R u24 Z372 24) 40),Z4403,(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨Z1321,Z5223,Z1321,Z1321⟩,⟨Z2166,(R Z6586 u55 55),Z2166,Z2166⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z545,(R Z4631 u103 103),Z545,Z545⟩,⟨(R u84 Z1447 84),(R Z5513 u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2272,Z7343,Z2272,Z2272⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z776,(R Z4877 u103 103),Z776,Z776⟩,⟨Z1751,(R Z5823 u103 103),Z1751,Z1751⟩,(R u113 Z2514 113)⟩,⟨⟨Z283,Z4211,Z283,Z283⟩,⟨Z1131,Z5068,Z1131,Z1131⟩,⟨(R Z1972 u104 104),(R (R Z6323 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 Z2978 126)⟩,⟨⟨Z455,Z4471,Z455,Z455⟩,⟨Z1353,Z5261,Z1353,Z1353⟩,⟨Z2191,(R (R Z6779 u16 16) u80 80),Z2191,Z2191⟩,Z3353⟩,⟨⟨Z564,(R Z4743 u103 103),Z564,Z564⟩,⟨(R u93 Z1486 93),(R Z5551 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),(R (R Z7437 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z601,(R Z4776 u103 103),Z601,Z601⟩,⟨(R u93 Z1532 93),Z5618,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2338 45),(R (R Z7471 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z165 u20 20),Z4078,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z934,Z4955,Z934,Z934⟩,⟨(R Z1813 u103 103),Z6046,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2558 113)⟩,⟨⟨Z310,Z4326,Z310,Z310⟩,⟨(R Z1196 u88 88),Z5129,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6406,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,(R u60 Z3062 60)⟩,⟨⟨Z499,Z4532,Z499,Z499⟩,⟨Z1393,Z5433,Z1393,Z1393⟩,⟨Z2229,(R (R Z6943 u16 16) u80 80),Z2229,Z2229⟩,Z3434⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R u109 (R u93 Z660 93) 109),Z4817,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),(R Z5682 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u109 Z2409 109)⟩,⟨⟨Z185,Z4132,Z185,Z185⟩,⟨(R u84 Z1019 84),Z4993,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1847,Z6134,Z1847,Z1847⟩,(R u84 Z2664 84)⟩,⟨⟨(R Z351 u103 103),Z4374,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1254,(R Z5167 u103 103),Z1254,Z1254⟩,⟨Z2144,Z6543,Z2144,Z2144⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z522,(R Z4592 u103 103),Z522,Z522⟩,⟨(R u60 Z1420 60),Z5466,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2249,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2249,Z2249⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3978,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z724,(R Z4851 u103 103),Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5753 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2493 49)⟩,⟨⟨Z261,Z4171,Z261,Z261⟩,⟨(R u93 Z1076 93),(R Z5030 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z6258,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2783 u120 120)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4427,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1329,Z5228,Z1329,Z1329⟩,⟨Z2176,(R Z6630 u52 52),Z2176,Z2176⟩,(R u127 Z3300 127)⟩,⟨⟨Z550,Z4656,Z550,Z550⟩,⟨(R u84 Z1456 84),Z5523,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2279,(R (R (R Z7406 u16 16) u54 54) u80 80),Z2279,Z2279⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4904,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R Z5970 u16 16) u80 80),Z1756,Z1756⟩,(R u113 Z2518 113)⟩,⟨⟨Z287,Z4220,Z287,Z287⟩,⟨(R Z1143 u88 88),Z5092,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1976 u104 104),(R (R (R Z6331 u16 16) u54 54) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 Z2990 126)⟩,⟨⟨Z471,Z4487,Z471,Z471⟩,⟨Z1357,Z5272,Z1357,Z1357⟩,⟨Z2199,(R (R (R Z6789 u16 16) u55 55) u80 80),Z2199,Z2199⟩,Z3366⟩,⟨⟨Z569,Z4751,Z569,Z569⟩,⟨(R u93 Z1491 93),(R Z5559 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z611,Z4800,Z611,Z611⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5633,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R (R Z7478 u16 16) u52 52) u64 64) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u84 Z173 84),Z4084,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z960 u20 20),Z4960,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,Z6066,Z1818,Z1818⟩,(R u49 Z2591 49)⟩,⟨⟨Z323,Z4334,Z323,Z323⟩,⟨Z1200,(R Z5140 u103 103),Z1200,Z1200⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z6426 u52 52),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z503,Z4553,Z503,Z503⟩,⟨Z1404,Z5438,Z1404,Z1404⟩,⟨Z2235,(R (R Z7071 u16 16) u80 80),Z2235,Z2235⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z692 u16 16),Z4821,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5709 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u109 Z2421 109)⟩,⟨⟨Z194,Z4140,Z194,Z194⟩,⟨(R u84 Z1030 84),Z5003,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1854,Z6178,Z1854,Z1854⟩,(R u113 Z2708 113)⟩,⟨⟨(R u24 Z356 24),Z4381,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1286 93),Z5208,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z6558,Z2156,Z2156⟩,(R u127 Z3243 127)⟩,⟨⟨Z531,Z4602,Z531,Z531⟩,⟨(R u60 Z1429 60),Z5476,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2254 60),(R (R Z7298 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z748 u16 16),Z4859,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5769,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2506 113)⟩,⟨⟨Z267,Z4198,Z267,Z267⟩,⟨Z1091,Z5042,Z1091,Z1091⟩,⟨(R u40 Z1937 40),(R (R Z6299 u16 16) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u113 Z2921 113)⟩,⟨⟨Z406,(R Z4438 u103 103),Z406,Z406⟩,⟨Z1336,Z5238,Z1336,Z1336⟩,⟨Z2182,(R (R Z6658 u52 52) u55 55),Z2182,Z2182⟩,Z3321⟩,⟨⟨Z556,Z4734,Z556,Z556⟩,⟨(R u29 Z1471 29),Z5527,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2291 u124 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4027,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z883,Z4910,Z883,Z883⟩,⟨Z1762,Z5990,Z1762,Z1762⟩,(R u49 Z2530 49)⟩,⟨⟨Z291,Z4227,Z291,Z291⟩,⟨(R Z1147 u88 88),Z5096,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2003 u55 55),(R (R Z6342 u16 16) u80 80),(R Z2003 u55 55),(R Z2003 u55 55)⟩,Z2999⟩,⟨⟨Z477,Z4515,Z477,Z477⟩,⟨Z1362,Z5280,Z1362,Z1362⟩,⟨Z2212,Z6809,Z2212,Z2212⟩,Z3382⟩,⟨⟨Z579,Z4756,Z579,Z579⟩,⟨(R (R u93 Z1499 93) u125 125),Z5567,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2319 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z615,Z4804,Z615,Z615⟩,⟨(R u29 Z1556 29),Z5656,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7486 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u84 Z177 84),Z4099,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z970 84),Z4970,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u40 Z1823 40),Z6090,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u113 Z2605 113)⟩,⟨⟨Z332,Z4342,Z332,Z332⟩,⟨(R u24 Z1209 24),Z5148,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2110 109),(R Z6446 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u126 Z3195 126)⟩,⟨⟨Z507,(R Z4559 u103 103),Z507,Z507⟩,⟨Z1410,Z5448,Z1410,Z1410⟩,⟨Z2239,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2239,Z2239⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z696,Z4831,Z696,Z696⟩,⟨(R (R Z1653 u80 80) u88 88),Z5719,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨(R u65 Z226 65),Z4152,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5007,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1864,Z6198,Z1864,Z1864⟩,(R u113 Z2720 113)⟩,⟨⟨(R u40 (R u24 Z363 24) 40),(R Z4392 u103 103),(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨(R u93 Z1299 93),(R Z5214 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2160,(R Z6567 u64 64),Z2160,Z2160⟩,(R u127 Z3247 127)⟩,⟨⟨Z541,(R Z4624 u103 103),Z541,Z541⟩,⟨(R u84 Z1441 84),Z5488,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2259 60),(R (R Z7304 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3996,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z771 u80 80),Z4869,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1734,(R Z5791 u103 103),Z1734,Z1734⟩,(R u113 Z2510 113)⟩,⟨⟨Z276,Z4204,Z276,Z276⟩,⟨Z1101,Z5063,Z1101,Z1101⟩,⟨Z1960,(R (R Z6311 u16 16) u80 80),Z1960,Z1960⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z434 65),Z4451,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z5253,Z1347,Z1347⟩,⟨Z2186,(R (R Z6716 u16 16) u80 80),Z2186,Z2186⟩,Z3339⟩,⟨⟨Z560,Z4739,Z560,Z560⟩,⟨(R u29 Z1476 29),Z5535,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2298 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4052,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z920 84),Z4916,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1782,Z6018,Z1782,Z1782⟩,(R u113 Z2550 113)⟩,⟨⟨Z295,Z4235,Z295,Z295⟩,⟨Z1160,Z5106,Z1160,Z1160⟩,⟨(R u40 Z2034 40),Z6358,(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u127 Z3037 127)⟩,⟨⟨Z488,Z4519,Z488,Z488⟩,⟨Z1370,Z5293,Z1370,Z1370⟩,⟨Z2217,Z6907,Z2217,Z2217⟩,Z3413⟩,⟨⟨(R Z587 u16 16),(R Z4760 u103 103),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1505 29),Z5589,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z7455 u16 16) u52 52) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3715,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z594,Z4772,Z594,Z594⟩,⟨(R u93 Z1529 93),Z5603,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z7468 u16 16) u52 52) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z162 u20 20),Z4072,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z926,Z4932,Z926,Z926⟩,⟨Z1799,Z6038,Z1799,Z1799⟩,(R u113 Z2555 113)⟩,⟨⟨Z300,Z4318,Z300,Z300⟩,⟨Z1192,(R Z5119 u103 103),Z1192,Z1192⟩,⟨(R u56 (R u40 Z2040 40) 56),(R Z6386 u55 55),(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,(R Z3049 u124 124)⟩,⟨⟨Z496,Z4529,Z496,Z496⟩,⟨Z1389,Z5424,Z1389,Z1389⟩,⟨Z2223,(R (R Z6936 u16 16) u80 80),Z2223,Z2223⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4814,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1581 93),Z5673,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2393 45),(R Z7748 u52 52),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z182,Z4123,Z182,Z182⟩,⟨Z982,Z4980,Z982,Z982⟩,⟨Z1833,Z6118,Z1833,Z1833⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z348 u103 103),Z4371,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5160,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u109 Z2128 109),Z6534,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u126 Z3202 126)⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨Z1416,Z5458,Z1416,Z1416⟩,⟨(R u60 Z2245 60),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z720 u80 80),Z4842,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5732,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R (R Z2486 u80 80) u104 104)⟩,⟨⟨Z247,Z4164,Z247,Z247⟩,⟨Z1042,Z5023,Z1042,Z1042⟩,⟨(R Z1870 u104 104),(R (R Z6235 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u126 Z2777 126)⟩,⟨⟨Z380,Z4404,Z380,Z380⟩,⟨Z1322,Z5224,Z1322,Z1322⟩,⟨Z2171,Z6594,Z2171,Z2171⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z546,(R Z4632 u103 103),Z546,Z546⟩,⟨(R u84 Z1450 84),Z5516,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2273,(R Z7382 u64 64),Z2273,Z2273⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4007,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4878 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1752,Z5838,Z1752,Z1752⟩,(R u113 Z2515 113)⟩,⟨⟨Z284,Z4212,Z284,Z284⟩,⟨Z1139,Z5088,Z1139,Z1139⟩,⟨(R Z1973 u104 104),(R (R (R Z6326 u16 16) u52 52) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z2979 126)⟩,⟨⟨Z459,Z4472,Z459,Z459⟩,⟨Z1354,Z5262,Z1354,Z1354⟩,⟨Z2194,(R (R Z6780 u16 16) u80 80),Z2194,Z2194⟩,Z3355⟩,⟨⟨Z565,Z4744,Z565,Z565⟩,⟨(R u93 Z1487 93),Z5552,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2307 45),(R (R (R Z7439 u16 16) u54 54) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z605,Z4777,Z605,Z605⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5619,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7472 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z166 u20 20),Z4079,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z936,Z4957,Z936,Z936⟩,⟨(R Z1814 u103 103),Z6050,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2575⟩,⟨⟨Z314,Z4330,Z314,Z314⟩,⟨(R Z1197 u88 88),(R Z5130 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2045 40),Z6410,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u60 Z3068 60)⟩,⟨⟨Z500,Z4534,Z500,Z500⟩,⟨Z1396,Z5434,Z1396,Z1396⟩,⟨Z2230,(R (R Z6944 u16 16) u80 80),Z2230,Z2230⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4818 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),Z5688,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u127 (R u109 Z2411 109) 127)⟩,⟨⟨(R u84 Z186 84),Z4134,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1024 84),(R Z4994 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1848,(R Z6146 u52 52),Z1848,Z1848⟩,(R u84 Z2670 84)⟩,⟨⟨(R Z352 u103 103),Z4375,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),Z5172,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,(R Z6546 u52 52),Z2150,Z2150⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z524,Z4595,Z524,Z524⟩,⟨(R u60 Z1423 60),(R Z5473 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2251,(R Z7277 u64 64),Z2251,Z2251⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z745 u16 16),Z4852,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5761 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2497 49)⟩,⟨⟨Z262,Z4172,Z262,Z262⟩,⟨(R u93 Z1077 93),(R Z5031 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),Z6266,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u127 Z2828 127)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4428,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1330,Z5229,Z1330,Z1330⟩,⟨Z2177,(R Z6631 u52 52),Z2177,Z2177⟩,Z3317⟩,⟨⟨Z551,Z4675,Z551,Z551⟩,⟨(R Z1462 u124 124),(R Z5524 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2283,(R (R (R Z7407 u16 16) u55 55) u80 80),Z2283,Z2283⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4016,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4906,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,(R (R Z5971 u16 16) u80 80),Z1759,Z1759⟩,(R u113 Z2519 113)⟩,⟨⟨Z288,(R Z4222 u103 103),Z288,Z288⟩,⟨(R Z1144 u88 88),Z5093,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z1978 40),(R (R (R Z6334 u16 16) u55 55) u80 80),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u126 Z2991 126)⟩,⟨⟨Z472,Z4491,Z472,Z472⟩,⟨Z1358,(R Z5277 u103 103),Z1358,Z1358⟩,⟨Z2209,(R (R Z6790 u16 16) u80 80),Z2209,Z2209⟩,Z3372⟩,⟨⟨Z573,Z4753,Z573,Z573⟩,⟨(R u93 Z1493 93),(R Z5560 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z612 u80 80),Z4801,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1553,Z5638,Z1553,Z1553⟩,⟨(R u109 Z2362 109),(R (R (R Z7481 u16 16) u54 54) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z174,(R Z4091 u103 103),Z174,Z174⟩,⟨(R u84 Z967 84),Z4961,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u40 Z1819 40),Z6074,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u113 Z2602 113)⟩,⟨⟨Z328,Z4336,Z328,Z328⟩,⟨(R u24 Z1203 24),Z5141,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u56 (R u40 Z2050 40) 56),(R Z6434 u55 55),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,⟨⟨Z504,Z4555,Z504,Z504⟩,⟨Z1407,Z5443,Z1407,Z1407⟩,⟨Z2236,(R (R (R Z7078 u16 16) u55 55) u80 80),Z2236,Z2236⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3857,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z693 u16 16),Z4827,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5712,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u127 (R u109 Z2424 109) 127)⟩,⟨⟨(R u1 Z195 1),Z4144,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1031 84),(R Z5004 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1858,Z6182,Z1858,Z1858⟩,(R u113 Z2713 113)⟩,⟨⟨(R u40 Z357 40),Z4382,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u93 Z1287 93),Z5210,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,Z6562,Z2157,Z2157⟩,(R u127 Z3244 127)⟩,⟨⟨Z533,Z4603,Z533,Z533⟩,⟨(R u60 Z1432 60),(R Z5481 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2255,(R (R Z7300 u16 16) u80 80),Z2255,Z2255⟩,Z3506⟩⟩,⟨⟨⟨Z87,Z3991,Z87,Z87⟩,⟨Z750,(R Z4860 u103 103),Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5774,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2507 113)⟩,⟨⟨Z269,Z4199,Z269,Z269⟩,⟨Z1095,Z5058,Z1095,Z1095⟩,⟨(R Z1949 u54 54),(R (R Z6306 u16 16) u80 80),(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u1 Z408 1),(R Z4439 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1337,Z5242,Z1337,Z1337⟩,⟨Z2183,(R Z6662 u52 52),Z2183,Z2183⟩,Z3325⟩,⟨⟨Z557,Z4736,Z557,Z557⟩,⟨(R u29 Z1472 29),Z5532,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2293 u124 124),(R (R Z7416 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4028,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z904 u20 20),Z4912,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1763,Z6002,Z1763,Z1763⟩,(R u49 Z2531 49)⟩,⟨⟨Z292,Z4231,Z292,Z292⟩,⟨Z1148,Z5097,Z1148,Z1148⟩,⟨(R u40 Z2031 40),(R (R Z6343 u16 16) u80 80),(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u60 Z3007 60)⟩,⟨⟨Z478,Z4516,Z478,Z478⟩,⟨Z1363,(R Z5285 u103 103),Z1363,Z1363⟩,⟨Z2213,(R Z6842 u52 52),Z2213,Z2213⟩,Z3385⟩,⟨⟨Z580,Z4757,Z580,Z580⟩,⟨(R u29 Z1501 29),Z5572,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z616 u80 80),(R Z4805 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1564 29),Z5657,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z178,Z4100,Z178,Z178⟩,⟨(R u84 Z971 84),(R Z4971 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u40 Z1825 40),Z6094,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u113 Z2612 113)⟩,⟨⟨Z334,Z4343,Z334,Z334⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5149 u103 103),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u109 Z2115 109),Z6494,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u126 Z3196 126)⟩,⟨⟨Z508,(R Z4560 u103 103),Z508,Z508⟩,⟨Z1411,Z5449,Z1411,Z1411⟩,⟨Z2240,Z7082,Z2240,Z2240⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z714,Z4833,Z714,Z714⟩,⟨(R Z1654 u88 88),Z5720,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2467⟩,⟨⟨(R u65 Z227 65),Z4156,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5013 u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1866 u104 104),Z6206,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u24 Z365 24),Z4399,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1304,Z5215,Z1304,Z1304⟩,⟨Z2161,Z6575,Z2161,Z2161⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z542,(R Z4627 u103 103),Z542,Z542⟩,⟨Z1442,Z5489,Z1442,Z1442⟩,⟨(R u60 Z2261 60),(R (R Z7305 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3999,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z772 u80 80),Z4870,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1735,Z5796,Z1735,Z1735⟩,(R u113 Z2511 113)⟩,⟨⟨Z277,Z4206,Z277,Z277⟩,⟨(R u24 Z1107 24),Z5064,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1967,(R (R Z6314 u16 16) u80 80),Z1967,Z1967⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z440 65),Z4452,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z5258,Z1348,Z1348⟩,⟨Z2187,Z6729,Z2187,Z2187⟩,Z3341⟩,⟨⟨Z561,Z4740,Z561,Z561⟩,⟨(R u29 Z1483 29),Z5536,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2300 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z921 84),Z4922,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1783,Z6019,Z1783,Z1783⟩,(R u113 Z2551 113)⟩,⟨⟨Z296,Z4236,Z296,Z296⟩,⟨(R Z1174 u55 55),(R Z5107 u103 103),(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨(R u40 Z2035 40),Z6362,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u127 Z3038 127)⟩,⟨⟨Z489,(R Z4523 u103 103),Z489,Z489⟩,⟨Z1380,Z5298,Z1380,Z1380⟩,⟨Z2218,Z6925,Z2218,Z2218⟩,Z3417⟩,⟨⟨(R Z588 u16 16),Z4761,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5590 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z7457 u16 16) u55 55) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26519 ok26519)
