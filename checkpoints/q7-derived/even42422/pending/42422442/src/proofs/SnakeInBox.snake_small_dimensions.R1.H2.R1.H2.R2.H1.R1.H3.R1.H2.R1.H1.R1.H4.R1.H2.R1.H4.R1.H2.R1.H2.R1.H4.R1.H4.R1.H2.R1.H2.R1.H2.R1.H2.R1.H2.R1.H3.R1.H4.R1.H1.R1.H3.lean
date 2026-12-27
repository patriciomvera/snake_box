import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s38801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 1044925280483147812) (lf 57349)) (node (lf 30239724199943) (lf 963875879145463872) (lf 30239724199943) (lf 30239724199943)) (node (lf 118210990497927) (lf 9371810776238875213870) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 17181925456) (lf 6912794663) (lf 6912794663))) (node (node (lf 13355901063) (lf 3408225) (lf 1044926379995037734) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 900803493189894168) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 129756131049612) (lf 7896107289032050409536) (lf 129756131049612) (lf 129756131049612)) (node (lf 13503584177088541540398) (lf 8781532959386884407304) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 9530605704) (lf 878307490654584856) (lf 8781532985775163473976) (lf 9530605704)) (node (lf 135802102669479) (lf 8855401009271242670104) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 1130538755527983112) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 747675608838094862) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48929945346057) (lf 918828892922937388) (lf 8707908146763358076998) (lf 48929945346057)) (node (lf 16980091061) (lf 1144026463994478622) (lf 16980091061) (lf 16980091061)) (node (lf 6510338129) (lf 1130504672680280102) (lf 6510338129) (lf 6510338129)) (node (lf 141304359002337) (lf 6125057705276382412822) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335431) (lf 3277113) (lf 8560172045895129923620) (lf 1335431)) (node (lf 12416508041) (lf 1008916278633300040) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874309) (lf 7379517383576880857140) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145189) (lf 140753326931995) (lf 16175145189) (lf 16175145189))) (node (node (lf 1122437) (lf 3162479) (lf 1062950674377408560) (lf 1122437)) (node (lf 1369155862660497452) (lf 9297933715856727310360) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62127843418185) (lf 9371954901322555981888) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 140746615816200) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182836929063844724740) (lf 1134996726496591896) (lf 8707908139066776682552) (lf 10182836929063844724740)) (node (lf 4362543159) (lf 1008900880973791262) (lf 4362543159) (lf 4362543159)) (node (lf 5973286937) (lf 137998239399950) (lf 5973286937) (lf 5973286937)) (node (lf 7986815033) (lf 1044913185855504398) (lf 7986815033) (lf 7986815033))) (node (node (lf 119307280507017) (lf 810743601377476654) (lf 1108013059601662032) (lf 119307280507017)) (node (lf 12953575599) (lf 7527082324569524437036) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 138003205521456) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 891795194289455126) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 8560262117887677497380) (lf 2483200005)) (node (lf 15772000427) (lf 1135019267223158860) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 8265105214304626065460) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 6124994647185017716744) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217674763) (lf 3506553) (lf 1062958370958917680) (lf 42334217674763)) (node (lf 64324987412501) (lf 7896017195049270280216) (lf 64324987412501) (lf 64324987412501)) (node (lf 14161584277) (lf 8855401037858544992332) (lf 14161584277) (lf 14161584277)) (node (lf 141303419363565) (lf 7305649320498383061004) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1482901) (lf 107215269134366) (lf 9076689904751377694788) (lf 1482901)) (node (lf 12953526425) (lf 900818886352863262) (lf 12953526425) (lf 12953526425)) (node (lf 761883) (lf 1130537656821645332) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 7969732111551181389844) (lf 2056435) (lf 2056435))) (node (node (lf 12617678988) (lf 918833290969448500) (lf 9076861061328427384936) (lf 12617678988)) (node (lf 140750441922744) (lf 9298023798844391161900) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 1130533261190987832) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 8560172038198548529174) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 1098969576328527910) (lf 2617319431)) (node (lf 130303739125901) (lf 1135030264486920288) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 7896107283534492270646) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 828737101985349640) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11610988677) (lf 3506559) (lf 1108013059601662000) (lf 11610988677)) (node (lf 9002857885867424759956) (lf 8265006119719660945432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 9372081028500401651824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679221) (lf 7305577264003856629774) (lf 7852679221) (lf 7852679221))) (node (node (lf 118209782145159) (lf 138546787147806) (lf 9076843027138708570180) (lf 118209782145159)) (node (lf 2056371) (lf 918839882200645662) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 140754333909014) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 8707745989688981749780) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 963870381587324982) (lf 1368227) (lf 1368227)) (node (lf 11953940561512599404548) (lf 9371954890327439704108) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676933) (lf 140750642249755) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 1153056754604359702) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548869) (lf 3244337) (lf 1107975676205858852) (lf 548869)) (node (lf 10847144907794593103878) (lf 1080969474624847936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 8855337970971087274030) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1130537661385048152) (lf 15638257831) (lf 15638257831))) (node (node (lf 1188963496369373188) (lf 3514795) (lf 140748629082150) (lf 1188963496369373188)) (node (lf 855780147877691534) (lf 1080947480969068568) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040681615) (lf 9371846814931498893376) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735783) (lf 7969885227341442498568) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1147016) (lf 900827138058944536) (lf 8560181064089500958776) (lf 1147016)) (node (lf 135801968320663) (lf 9298167903037351002136) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1130511268005314572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323383) (lf 828740402130911246) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972893717) (lf 963864884029186092) (lf 9003074066341757288518) (lf 5972893717)) (node (lf 1564735) (lf 1144031961552699422) (lf 1564735) (lf 1564735)) (node (lf 140752589668568) (lf 1130522264866586662) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304358772929) (lf 7305649325995941199894) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1597579) (lf 3522875) (lf 7969885242734605287460) (lf 1597579)) (node (lf 15637880997) (lf 1135017065582231619) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 7379562419573154644020) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 1130538762373087342) (lf 1925227) (lf 1925227))) (node (node (lf 13490135177) (lf 3375473) (lf 140749836845104) (lf 13490135177)) (node (lf 3691421747) (lf 7084333434206809341976) (lf 3691421747) (lf 3691421747)) (node (lf 1513271052884082760) (lf 8265060189303468556360) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856913457) (lf 8707908112678497615880) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268876947) (lf 1143997876692082712) (lf 9003074058645175894072) (lf 10268876947)) (node (lf 3825639449) (lf 810743593928343582) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 1130534357884059662) (lf 14564384921) (lf 14564384921)) (node (lf 7852466233) (lf 1107963581578215438) (lf 7852466233) (lf 7852466233))) (node (node (lf 119309428007061) (lf 900815593925050414) (lf 1108015258624950352) (lf 119309428007061)) (node (lf 17114325167) (lf 9297969755648862617644) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 138004547862576) (lf 1876163) (lf 1876163)) (node (lf 3449251) (lf 1107967979624464406) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 8781695104366632828964) (lf 10000343173)) (node (lf 1417261) (lf 1144026468625399884) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 9298167918430513791028) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 110016824881924623630630956) (lf 8559964864919107715080) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155211) (lf 3375485) (lf 118753162035248) (lf 1155211)) (node (lf 64324987297813) (lf 9371756720948718764056) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449493) (lf 9371954907919625748556) (lf 16443449493) (lf 16443449493)) (node (lf 140753663541484) (lf 7231952416195958210572) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 47832447000599) (lf 112161125400606) (lf 1062957271447371844) (lf 47832447000599)) (node (lf 516139) (lf 1080962874132037662) (lf 516139) (lf 516139)) (node (lf 1007699) (lf 1130494776001740822) (lf 1007699) (lf 1007699)) (node (lf 14020088513050675347516) (lf 8560036929110215540756) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12617678988) (lf 1008905283517022260) (lf 1153052362329145452) (lf 12617678988)) (node (lf 614467) (lf 8855337969871575646252) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1130538758749208632) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 891795194960723990) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 7305793449980110340134) (lf 4764852231)) (node (lf 1062944631225090188) (lf 1135039058432458864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 8265060179407863906358) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 972852292208689160) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 25840603750411) (lf 107212584501272) (lf 1108015258624950320) (lf 25840603750411)) (node (lf 31339772698647) (lf 7527172385566955733016) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1130493675550572552) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662517) (lf 6125057700878335901710) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026202252887867526) (lf 139651063988254) (lf 1153056757691367492) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 1135012667535654942) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 1130511269615927332) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544365527102) (lf 9002902902068126203924) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29140078338053) (lf 1008913531129298998) (lf 29140078338053) (lf 29140078338053)) (node (lf 13758931077) (lf 7527082325669036064814) (lf 13758931077) (lf 13758931077)) (node (lf 15369543845) (lf 1130531063107223622) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 7305658340891777351716) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 828752496758816804) (lf 286739)) (node (lf 12282290311) (lf 1135014321366990912) (lf 12282290311) (lf 12282290311)) (node (lf 40136939708425) (lf 9298077843139431333934) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1130534363923857512) (lf 16577781959) (lf 16577781959))) (node (node (lf 1188989885655097350) (lf 3178857) (lf 9076861025044543668262) (lf 1188989885655097350)) (node (lf 1071961176664227982) (lf 6641602569237720039448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845455) (lf 9298077853035035983936) (lf 16040845455) (lf 16040845455)) (node (lf 140203907735727) (lf 9076689871766028861448) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5570224147) (lf 963853888912908312) (lf 972878680488017976) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 9372080980121890029592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 1130531059214909452) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280234678) (lf 8707745986390446866446) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 5972893705) (lf 1080958479508570156) (lf 1044953867785797712) (lf 5972893705)) (node (lf 8523358271) (lf 1135039055815114782) (lf 8523358271) (lf 8523358271)) (node (lf 17181712600) (lf 1130537658029604902) (lf 17181712600) (lf 17181712600)) (node (lf 141303419248833) (lf 8707601875600417259542) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1089541) (lf 3473729) (lf 9076689887159191650340) (lf 1089541)) (node (lf 127555698213028) (lf 963882481382768716) (lf 127555698213028) (lf 127555698213028)) (node (lf 57730333745161) (lf 8855301945472603127860) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 140754334695542) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3506545) (lf 1044942872669356080) (lf 9597722763)) (node (lf 12282388627) (lf 8264925054926368129048) (lf 12282388627) (lf 12282388627)) (node (lf 1761491) (lf 8265105225299742343240) (lf 1761491) (lf 1761491)) (node (lf 62129722499121) (lf 9003074032256896827400) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220755) (lf 107213926793246) (lf 1153055657374416952) (lf 1220755)) (node (lf 12416639157) (lf 918829986595848222) (lf 12416639157) (lf 12416639157)) (node (lf 15101272265) (lf 1130485979774369812) (lf 15101272265) (lf 15101272265)) (node (lf 1693418338862694456) (lf 9003074035555431710734) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 972878684850667668) (lf 1008901980485607470) (lf 140753863868496) (lf 972878684850667668)) (node (lf 4362575929) (lf 8264961094718503436332) (lf 4362575929) (lf 4362575929)) (node (lf 1892547) (lf 138005219033136) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 7969822184643240591382) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 9076861023945032040484) (lf 11074117765)) (node (lf 26941055082509) (lf 1135024764781297750) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296242312) (lf 7379562420672666271798) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057873069) (lf 7305649318299359805448) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13758472331) (lf 3473789) (lf 134148203872304) (lf 13758472331)) (node (lf 134702322573461) (lf 7896026202248525037592) (lf 134702322573461) (lf 134702322573461)) (node (lf 134154915823764) (lf 8855446079352376918102) (lf 134154915823764) (lf 134154915823764)) (node (lf 7986913395) (lf 8560172032700990390284) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546404981246148614) (lf 117653516083230) (lf 140750642348100) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 900819985864507422) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1130511268676403222) (lf 1827019) (lf 1827019)) (node (lf 141304224719085) (lf 1044916484390125588) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509813785) (lf 1135006073083625524) (lf 9076897093423981297774) (lf 6509813785)) (node (lf 1663171) (lf 8265060173910305767468) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 972885277557686299) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 1044917583902015510) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3211609) (lf 8707745999584586399782) (lf 9597689991)) (node (lf 61026184060971) (lf 1144052854756982908) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947084) (lf 8855401025763917086774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 7231952413996934955016) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 783715955561054232) (lf 1108019656671526960) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 9298059816646293913624) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881943) (lf 1130511267736879112) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980596) (lf 7305649321597894688782) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1677910037) (lf 810742495423397932) (lf 1071965570347958342) (lf 1677910037)) (node (lf 8389107765) (lf 1008916274136809502) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 1130522264732368932) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953151) (lf 1071938082557263892) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10773348927598900822020) (lf 1144021519950659638) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736550504451858498) (lf 8264961095818015064110) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986815079) (lf 1130538759688732742) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 8781397866791225835556) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 9076626836764408348708) (lf 1204357)) (node (lf 8486322024707295297670) (lf 918844286085726280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 8855446057362144362542) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161865) (lf 1130534364192292972) (lf 7584161865) (lf 7584161865))) (node (node (lf 13490004103) (lf 3342697) (lf 882806686598234160) (lf 13490004103)) (node (lf 62126769446959) (lf 7527046284777389129752) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783528078) (lf 9298122889031309770816) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718439) (lf 1062924286098538504) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 1008913529116033048) (lf 1098979471933440056) (lf 12013723795)) (node (lf 35737953558581) (lf 864785690750451742) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106505241) (lf 1130538755796418572) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986913385) (lf 8560181040999756775438) (lf 7986913385) (lf 7986913385))) (node (node (lf 84122774184073) (lf 1135014320024813612) (lf 140751984590928) (lf 84122774184073)) (node (lf 4228243487) (lf 8264925065921484406828) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 138001057775664) (lf 827427) (lf 827427)) (node (lf 9482770506746634698944) (lf 747680004737122326) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 1071946878650286116) (lf 4630585349)) (node (lf 1400875) (lf 1008918479804039244) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 7896125296833490157620) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 7305577260705321746440) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3408249) (lf 140750642249776) (lf 13624270987)) (node (lf 31339638579237) (lf 6715425574329711493144) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 9371954905720602493000) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510795824) (lf 1153056753664835592) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876933) (lf 98960543219742) (lf 8560181070686570725444) (lf 10268876933)) (node (lf 12416639129) (lf 1135002771930857502) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905540248) (lf 1130512368053829652) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 738671705970737172) (lf 1040507) (lf 1040507))) (node (node (lf 253979) (lf 819754099167117364) (lf 9076861052532334362712) (lf 253979)) (node (lf 141300197744825) (lf 7527136367765052981292) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 101160438923291) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 1153022669743390742) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 882796790993518630) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 1080987063388209219) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 8855301946572114755638) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 7231871349203642138632) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472325) (lf 3383707) (lf 140751984590896) (lf 13758472325)) (node (lf 134702859460757) (lf 9371765728147973521432) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254343) (lf 9372026971011221946454) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 8707754992490189996044) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834823) (lf 123158389325854) (lf 9002983993249698086980) (lf 100615582834823)) (node (lf 1564851) (lf 1080963973643681822) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 1130533258909286422) (lf 2056395) (lf 2056395)) (node (lf 1153060609606975724) (lf 8560117993903508357140) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 158336117375000) (lf 864791194952532022) (lf 158336117375000) (lf 158336117375000)) (node (lf 11953940561512800755778) (lf 8855401020266358947884) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443580645) (lf 1130533261996294212) (lf 16443580645) (lf 16443580645)) (node (lf 3211553) (lf 8781623039076013375510) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 8560181054193896308774) (lf 10134610055)) (node (lf 61026184060943) (lf 783709901133430808) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 9371954895824997842998) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584177088541573222) (lf 882780299124572168) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1433743) (lf 819744752580083736) (lf 882806687403638840) (lf 1433743)) (node (lf 93696104730989123407757334) (lf 8855355973274968883224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 1130531058946473992) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800663) (lf 8781388847497343172622) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910025) (lf 878307491996762156) (lf 8560262136579375169606) (lf 1677910025)) (node (lf 1581245) (lf 963882476215304222) (lf 1581245) (lf 1581245)) (node (lf 17114587351) (lf 1130537657895387172) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 9003056024455457079316) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15369347237) (lf 918839888039215168) (lf 15369347237) (lf 15369347237)) (node (lf 12027736550504384708614) (lf 7527136368864564609070) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 138004547862608) (lf 7449927751) (lf 7449927751)) (node (lf 3440941) (lf 882795691481890852) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 1062939679261065252) (lf 90117)) (node (lf 56628540203047) (lf 1008911880586788928) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503909063) (lf 7527172397661583638574) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 1130531064315183192) (lf 16040927463) (lf 16040927463))) (node (node (lf 13356032135) (lf 3440993) (lf 1062940778772955174) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 918817891967811608) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 129756131000460) (lf 8265042170506912530496) (lf 129756131000460) (lf 129756131000460)) (node (lf 140203907735787) (lf 9002893888271801679880) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9530605704) (lf 900803493189935128) (lf 9002893914660080746552) (lf 9530605704)) (node (lf 135802102669463) (lf 9298122867041077215256) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 140754333794312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421687) (lf 828740400520232974) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48932092846103) (lf 918828887084392492) (lf 9003056051943247773766) (lf 48932092846103)) (node (lf 1548461) (lf 1008923970718318622) (lf 1548461) (lf 1548461)) (node (lf 6510288977) (lf 1130511269750145062) (lf 6510288977) (lf 6510288977)) (node (lf 141304359002305) (lf 738672805482364950) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597575) (lf 3359035) (lf 8707745998485074772004) (lf 1597575)) (node (lf 15637880999) (lf 1008916274136809539) (lf 15637880999) (lf 15637880999)) (node (lf 44535120437257) (lf 7896026217641687826484) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 140753327054956) (lf 15638241481) (lf 15638241481))) (node (node (lf 1253513) (lf 3244399) (lf 1071957873766367280) (lf 1253513)) (node (lf 1369155863667154990) (lf 9371720692151699734552) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 62128917192781) (lf 9298239982621621616704) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 8560262102494514708488) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243006692703223812) (lf 1134990677303123992) (lf 9003056044246666379320) (lf 1243006692703223812)) (node (lf 3825655833) (lf 1080958476085461022) (lf 3825655833) (lf 3825655833)) (node (lf 12691792317210438467608) (lf 1130522263255973902) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986683961) (lf 1062927584633421838) (lf 7986683961) (lf 7986683961))) (node (node (lf 119309428007063) (lf 819750800632234030) (lf 140753058463824) (lf 119309428007063)) (node (lf 17114341567) (lf 7896017206044386557996) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 138004279394352) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 82468741185558) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 8707836070477622345764) (lf 4630683653)) (node (lf 11745452171) (lf 1135019264605519939) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 8855401024664405458996) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 7231799291609604079624) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217674757) (lf 3539321) (lf 1098987168514752560) (lf 42334217674757)) (node (lf 31339638464533) (lf 8264952076524132401176) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443400341) (lf 9298122895628379537484) (lf 16443400341) (lf 16443400341)) (node (lf 141303419363561) (lf 738667310071709708) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1237015) (lf 109962102112286) (lf 1153030369411907652) (lf 1237015)) (node (lf 864792845495992472) (lf 918833285130780702) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778315) (lf 1130538756333289492) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 8560027921910960783380) (lf 2056427) (lf 2056427))) (node (node (lf 1212556) (lf 918833285130903604) (lf 1153051262549065832) (lf 1212556)) (node (lf 140750441906360) (lf 7527172396562072010796) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315726437) (lf 1130534360702631992) (lf 7315726437) (lf 7315726437)) (node (lf 3244303) (lf 8707745990788493377558) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3293521) (lf 1107976775717486630) (lf 4764803079)) (node (lf 130303739076749) (lf 1144037461594194016) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 8265042165009354391606) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 882780298319101960) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13758472325) (lf 3539327) (lf 140753058463792) (lf 13758472325)) (node (lf 9002839869819446395028) (lf 8855301930079440338968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103366625961301253300994070) (lf 1130480481410842632) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566517) (lf 666610815545278478) (lf 8389566517) (lf 8389566517))) (node (node (lf 819738705199775878) (lf 138551552344094) (lf 9003074065242245660740) (lf 819738705199775878)) (node (lf 2056363) (lf 963875879145439262) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 891794095449096212) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1400995) (lf 963877534855512118) (lf 1400995) (lf 1400995)) (node (lf 13758963909) (lf 9372026947921477763116) (lf 13758963909) (lf 13758963909)) (node (lf 15906676901) (lf 140754334285892) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 747687701318516772) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 90119) (lf 3309873) (lf 140748494602276) (lf 90119)) (node (lf 10847144912192639614982) (lf 1080969471201927232) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 9298059828740921819182) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 1130538760896692312) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740205143286557491204) (lf 3195235) (lf 8707908129171172032550) (lf 9740205143286557491204)) (node (lf 1071961176664260774) (lf 1134990677302820888) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040845511) (lf 7896125303430559924288) (lf 16040845511) (lf 16040845511)) (node (lf 16175194343) (lf 8560181037701221892104) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 918817891968114712) (lf 8707755016679445807160) (lf 1204243)) (node (lf 7010591510958326464662) (lf 9371954879332323426328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 1130512367516958732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310192311) (lf 7305793436785970806798) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31337759285257) (lf 1008900885470511148) (lf 9076861042636729712710) (lf 31337759285257)) (node (lf 4362592311) (lf 1080987063388209182) (lf 4362592311) (lf 4362592311)) (node (lf 15101313240) (lf 1130531060959739942) (lf 15101313240) (lf 15101313240)) (node (lf 141304224686305) (lf 738672807629848598) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1335443) (lf 3350935) (lf 8560181053094384680996) (lf 1335443)) (node (lf 15637717129) (lf 1144024267454660680) (lf 15637717129) (lf 15637717129)) (node (lf 57730333810761) (lf 7527136372163099492404) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 140754334629998) (lf 7449976939) (lf 7449976939))) (node (node (lf 1138699) (lf 3408241) (lf 891820483057057840) (lf 1138699)) (node (lf 12282405043) (lf 7379481339386699038744) (lf 12282405043) (lf 12282405043)) (node (lf 1513271053890756684) (lf 8855355999663247949896) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856716849) (lf 9003056017858387312648) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190675) (lf 1144021517937393688) (lf 9076861034940148318264) (lf 99516071190675)) (node (lf 4362543129) (lf 819750793317302302) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509769) (lf 1130537656418992142) (lf 123709622509769) (lf 123709622509769)) (node (lf 7047159865) (lf 8707908115977032499214) (lf 7047159865) (lf 7047159865))) (node (node (lf 119309428007049) (lf 900827139535339566) (lf 140753326932048) (lf 119309428007049)) (node (lf 1144019871287656622) (lf 9371756731943835041836) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876131) (lf 138004682096688) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 140747555078166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 9003056033251550101540) (lf 11074084997)) (node (lf 26941055131685) (lf 1008923970718318659) (lf 26941055131685) (lf 26941055131685)) (node (lf 972888033719779464) (lf 9371954894725486215220) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016382146554406048989228) (lf 8707538817509052563464) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11610988683) (lf 3391869) (lf 127550328799280) (lf 11610988683)) (node (lf 93089501971846011145191444) (lf 7084369463003828371480) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443285653) (lf 9298239989218691383372) (lf 16443285653) (lf 16443285653)) (node (lf 140753663541480) (lf 828739302619283468) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 47832447049751) (lf 112155286855710) (lf 1071964470836330564) (lf 47832447049751)) (node (lf 516123) (lf 1135006070465789982) (lf 516123) (lf 516123)) (node (lf 614427) (lf 82471626866710) (lf 614427) (lf 614427)) (node (lf 14020088513050675216444) (lf 882786895388868628) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2080563215) (lf 1008905279020490804) (lf 9076897092324469669996) (lf 2080563215)) (node (lf 680003) (lf 9298059827641410191404) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 140754334187576) (lf 7852630117) (lf 7852630117)) (node (lf 3162391) (lf 8560181045397803286550) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 882796791798988838) (lf 2617434119)) (node (lf 1062952877763674252) (lf 1135039060579942512) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947140) (lf 8855355989767643299894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368015970476) (lf 1062924286098276360) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1215997189164187654) (lf 774708756306296856) (lf 140753326932016) (lf 1215997189164187654)) (node (lf 65424767508519) (lf 7896107267041817853976) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 1130494775062216712) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 738668407435853838) (lf 16980549861) (lf 16980549861))) (node (node (lf 963870386017198214) (lf 783720904101576748) (lf 972886377069412422) (lf 963870386017198214)) (node (lf 4362575917) (lf 1144019866924613662) (lf 4362575917) (lf 4362575917)) (node (lf 8523604055) (lf 1130512369127571492) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 9076689878363098628116) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528894341157) (lf 1080963977066709046) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 8264952088618760306734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 1130533262130511942) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 747687703466000420) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3473717) (lf 7969822192339821985828) (lf 548883)) (node (lf 15503515783) (lf 1144019869408149568) (lf 15503515783) (lf 15503515783)) (node (lf 48933703852103) (lf 8265105211006091182126) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 1130537662458789992) (lf 16577781927) (lf 16577781927))) (node (node (lf 1188989885655097348) (lf 3211625) (lf 1153051258119880742) (lf 1188989885655097348)) (node (lf 8781505959233624260750) (lf 6715389545532692463640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130856783528134) (lf 9371864829330008408128) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175194287) (lf 1153030365385375752) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 963877532842246168) (lf 1044936275599687736) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 783720896249823262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288983) (lf 1130533258238197772) (lf 6510288983) (lf 6510288983)) (node (lf 1112522164304265398) (lf 8781532962685419290638) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5973155865) (lf 1080971124496269356) (lf 1062968266563715152) (lf 5973155865)) (node (lf 4228309039) (lf 1144046255204073502) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1130538757541249062) (lf 843877) (lf 843877)) (node (lf 1157564759124345056) (lf 8781388851895389683734) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 872488965) (lf 3506497) (lf 972867685371740196) (lf 872488965)) (node (lf 127554490237064) (lf 963882476215304259) (lf 127554490237064) (lf 127554490237064)) (node (lf 99135754527527676485877828) (lf 9298023803242437673012) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 630578719991365640) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3391859) (lf 1062957271447273520) (lf 11476770955)) (node (lf 16308953267) (lf 8855220865286147522584) (lf 16308953267) (lf 16308953267)) (node (lf 1990867) (lf 8855401035659521736776) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 9076861008551869251592) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876933) (lf 95668450738206) (lf 1153056756886061112) (lf 10268876933)) (node (lf 101717107974297) (lf 963865983540641822) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272217) (lf 1130494775867523092) (lf 15101272217) (lf 15101272217)) (node (lf 1693418338057388088) (lf 9076861011850404134926) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 7969822186296669536392) (lf 1080959579020197934) (lf 140753998102608) (lf 7969822186296669536392)) (node (lf 4362575921) (lf 8855256905078282829868) (lf 4362575921) (lf 4362575921)) (node (lf 1892515) (lf 17181925424) (lf 1892515) (lf 1892515)) (node (lf 3227913) (lf 8707691947592964833302) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 1153051257985663012) (lf 13221601413)) (node (lf 59926672416805) (lf 1135024762163740739) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 738665111048454152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835723) (lf 3506557) (lf 135247849717808) (lf 112711552835723)) (node (lf 101716973625493) (lf 8264961083723387158552) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154513055892) (lf 9298167937122211463254) (lf 134154513055892) (lf 134154513055892)) (node (lf 111830139851395719213236274) (lf 9002893890470824935436) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 84023517546408279848181766) (lf 117660831105054) (lf 8560262135479863541828) (lf 84023517546408279848181766)) (node (lf 1548467) (lf 918834384642424862) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1130512368188047382) (lf 2056415) (lf 2056415)) (node (lf 141304224719037) (lf 140747420860436) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6510092319) (lf 1135006070465912884) (lf 1153055660998295662) (lf 6510092319)) (node (lf 1728707) (lf 8855355984270085161004) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 972885279906660420) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 1062931982679932950) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 9002893904764476096550) (lf 10134560903)) (node (lf 26941189316623) (lf 1144052852273938499) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 9371909859828724056118) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826572574827) (lf 7305739390291907379208) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1171595) (lf 810731499300347928) (lf 140753863868464) (lf 1171595)) (node (lf 93696104730989123407855654) (lf 9371846792941266337816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1130512367248523272) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 738668409583337486) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 819749701120606252) (lf 1098987168514834502) (lf 13745439023113)) (node (lf 8389107757) (lf 1080973869248479262) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 1130531060825522212) (lf 1843423) (lf 1843423)) (node (lf 141304358887615) (lf 1107966880113098772) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274414894044026257412) (lf 900825489529700416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664485213765386246) (lf 8855256906177794457646) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274567) (lf 140754334302278) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 9002758795676143108132) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 7305793448880598712356) (lf 1335429)) (node (lf 12416508069) (lf 918844288233209928) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964745) (lf 9298167915131978907694) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040712) (lf 1130537662727225452) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10268778631) (lf 3457387) (lf 891813885987192880) (lf 10268778631)) (node (lf 62126769446957) (lf 7895981166252251250712) (lf 62126769446957) (lf 62126769446957)) (node (lf 130856783495310) (lf 9371909865326282195008) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718383) (lf 1071931485487497224) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 1080953530968047640) (lf 1107986671322398776) (lf 14161207443)) (node (lf 31339772813337) (lf 900814488306286622) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401625) (lf 137998239137806) (lf 5973401625) (lf 5973401625)) (node (lf 7986913369) (lf 8707754993589701623822) (lf 7986913369) (lf 7986913369))) (node (node (lf 101715094462613) (lf 1144008874291871788) (lf 1062977062656868432) (lf 101715094462613)) (node (lf 8523341871) (lf 8855220876281263800364) (lf 8523341871) (lf 8523341871)) (node (lf 876647) (lf 138001863180336) (lf 876647) (lf 876647)) (node (lf 1157564758318907584) (lf 7305658333195195957270) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1098968476817162276) (lf 1409392645)) (node (lf 3154485291) (lf 1080976071694614604) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 8265060178308352278580) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 666607517010395144) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3424633) (lf 108857020432432) (lf 13624500363)) (node (lf 64325255864371) (lf 7084360455804573614104) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564352197) (lf 9298239987019668127816) (lf 14564352197) (lf 14564352197)) (node (lf 13577312605488242360368) (lf 7231790286609372577804) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147957909) (lf 100066497314846) (lf 8707755023276515573828) (lf 12147957909)) (node (lf 12953526453) (lf 1144009971319816222) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 1130522263658627092) (lf 778333) (lf 778333)) (node (lf 1007723) (lf 6789140490831622602772) (lf 1007723) (lf 1007723))) (node (node (lf 221203) (lf 864790095440904244) (lf 1153051261475323992) (lf 221203)) (node (lf 106115624304824) (lf 7896071249239915102252) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 138001057972280) (lf 1990851) (lf 1990851)) (node (lf 3522827) (lf 7305793441184017317910) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1105927) (lf 3539277) (lf 91264834207782) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 1080987068958376032) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 9298023804341949300790) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 7305658325498614562824) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1417357) (lf 3408255) (lf 1062977062656868400) (lf 1417357)) (node (lf 134702322458773) (lf 7379562404179991855128) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 9298240000213807661152) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 1044912086343876620) (lf 16577880243) (lf 16577880243))) (node (node (lf 118207768879239) (lf 131948912074782) (lf 9076770969544670511172) (lf 118207768879239)) (node (lf 1564843) (lf 1135007169977434142) (lf 1564843) (lf 1564843)) (node (lf 137453853360330) (lf 1130534358420930582) (lf 137453853360330) (lf 137453853360330)) (node (lf 1153060609606975676) (lf 7305793440084505690132) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 303139) (lf 900819991971561526) (lf 303139) (lf 303139)) (node (lf 11953832472922519257092) (lf 9298122878036193493036) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241477) (lf 1130534361507938372) (lf 15638241477) (lf 15638241477)) (node (lf 3244321) (lf 8707908120375079010326) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 8707755006783841157158) (lf 11208351879)) (node (lf 61026049810471) (lf 810731499300306968) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 9298239977124063477814) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332567834670) (lf 7969876220142187741192) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11745222791) (lf 819738699561877528) (lf 7969876246530466807864) (lf 11745222791)) (node (lf 135802102669491) (lf 9298077831044803428376) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 1130533257969762312) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 9002749776382260445198) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410071) (lf 900814494413422636) (lf 8707836089169320017990) (lf 3825410071)) (node (lf 16980123837) (lf 1008918473160097822) (lf 16980123837) (lf 16980123837)) (node (lf 2089183) (lf 1130538757407031332) (lf 2089183) (lf 2089183)) (node (lf 9445881521099197104318) (lf 9076843000750429503508) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15369412773) (lf 918839882200670272) (lf 15369412773) (lf 15369412773)) (node (lf 14430052551) (lf 7896071250339426730030) (lf 14430052551) (lf 14430052551)) (node (lf 7449927719) (lf 138004682096720) (lf 7449927719) (lf 7449927719)) (node (lf 3457325) (lf 891802890870849572) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 1071946878650023972) (lf 155653)) (node (lf 10846928735012479320070) (lf 1008911876090257472) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430036103) (lf 7896107279136445759534) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 1130533263338471512) (lf 16577798375) (lf 16577798375))) (node (node (lf 1122313) (lf 3473761) (lf 1071947978161913894) (lf 1122313)) (node (lf 131403384971407) (lf 963853888912605208) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681671) (lf 8855337980866691924032) (lf 16040681671) (lf 16040681671)) (node (lf 16175194347) (lf 1153029265873731592) (lf 16175194347) (lf 16175194347))) (node (node (lf 1163404) (lf 900809545872900120) (lf 891813886658396216) (lf 1163404)) (node (lf 135801968418983) (lf 9371909843336049639448) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 1130493675819008012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 78070694674446) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1677893641) (lf 918841537910636588) (lf 9076843028238220197958) (lf 1677893641)) (node (lf 16980091053) (lf 1080981565829988382) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 1130512369261789222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904033) (lf 6789140491931134230550) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1204363) (lf 3391803) (lf 1153029267752779812) (lf 1204363)) (node (lf 15637733513) (lf 1008916280780783688) (lf 15637733513) (lf 15637733513)) (node (lf 57730333745221) (lf 8264961099116549947444) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145161) (lf 140754334613612) (lf 16175145161) (lf 16175145161))) (node (node (lf 13490135177) (lf 3285391) (lf 1098979471933243440) (lf 13490135177)) (node (lf 1369155863667154988) (lf 6641611576436974796824) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62128917192777) (lf 9372026958916594040896) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 8707836055084459556872) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182836929063844724740) (lf 1135014318682636312) (lf 9076843020541638803512) (lf 10182836929063844724740)) (node (lf 35737953542169) (lf 1135001672419213342) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272279) (lf 1130531059349127182) (lf 15101272279) (lf 15101272279)) (node (lf 7852597337) (lf 1071934784022380558) (lf 7852597337) (lf 7852597337))) (node (node (lf 101715094446217) (lf 819750794189783086) (lf 1071986461069115472) (lf 101715094446217)) (node (lf 12819292335) (lf 8264952087519248678956) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 129749620228123) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 972859988790083606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 9076770951952484466724) (lf 4630814725)) (node (lf 15772016811) (lf 1135019269370642508) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 9298122882434240004148) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 7305586267904576503816) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9887797121270128132100) (lf 3187075) (lf 1107994367903711280) (lf 9887797121270128132100)) (node (lf 64325255864357) (lf 8855247886883911794712) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443449541) (lf 8855446073854818779212) (lf 16443449541) (lf 16443449541)) (node (lf 141303419347177) (lf 7969732107153134878732) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 30238650343447) (lf 109955995164702) (lf 972885277557784644) (lf 30238650343447)) (node (lf 499763) (lf 963869282075574302) (lf 499763) (lf 499763)) (node (lf 778267) (lf 140754333892628) (lf 778267) (lf 778267)) (node (lf 2072701) (lf 7305658332095684329492) (lf 2072701) (lf 2072701))) (node (node (lf 1540244) (lf 963869287243235380) (lf 1153056760107286632) (lf 1540244)) (node (lf 565315) (lf 7896107278036934131756) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1130537659237564472) (lf 7852597349) (lf 7852597349)) (node (lf 3326223) (lf 9002893895968383074326) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543626759) (lf 3342673) (lf 7231952430489609371686) (lf 1543626759)) (node (lf 846771849111306380) (lf 1144037459110920259) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388872717) (lf 9298059833138968330294) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167116) (lf 891787497708060680) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758734477) (lf 89620398456856) (lf 1071986461069115440) (lf 13758734477)) (node (lf 9002857885867424645268) (lf 9298023787849274884120) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 1130484879457419272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 8559955861018387841038) (lf 7852564533) (lf 7852564533))) (node (node (lf 963853893275631750) (lf 139648916504606) (lf 9076861041537218084932) (lf 963853893275631750)) (node (lf 1126004373065187498) (lf 1008911876090232862) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510338135) (lf 137999715532836) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902529086) (lf 8560181044298291658772) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1466531) (lf 1008906383028650038) (lf 1466531) (lf 1466531)) (node (lf 15369576645) (lf 9372080991117006307372) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 138001997496390) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 6789149506826970382372) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 7231952429390097743908) (lf 155655)) (node (lf 12282355879) (lf 1135012670153392192) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964805) (lf 9371846805035894243374) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 140754334449752) (lf 16040911047) (lf 16040911047))) (node (node (lf 1188989884648439812) (lf 3309923) (lf 9003056034351061729318) (lf 1188989884648439812)) (node (lf 1071952929991475342) (lf 1143997876691779608) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14966907023) (lf 8265060184905422045248) (lf 14966907023) (lf 14966907023)) (node (lf 132507192058031) (lf 8707754990291166740488) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 918841536568459288) (lf 9002902921859335503928) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 9298239960631389061144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 137998105182220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280365782) (lf 882783597659455502) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 48929945329673) (lf 1008900880973979692) (lf 9076897071433748742214) (lf 48929945329673)) (node (lf 4362592303) (lf 1135030259721961502) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668568) (lf 1130533259983028262) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304224686273) (lf 7969732112650693017622) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1597587) (lf 3375425) (lf 8707755005684329529380) (lf 1597587)) (node (lf 15637880969) (lf 1144024264971190339) (lf 15637880969) (lf 15637880969)) (node (lf 48933703852041) (lf 7896071253637961613364) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261412394) (lf 1130538762775740532) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1006739467) (lf 3457393) (lf 107757508788272) (lf 1006739467)) (node (lf 12148170899) (lf 7527055291976643887128) (lf 12148170899) (lf 12148170899)) (node (lf 1513271053890756680) (lf 9298077857433082495048) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722695761) (lf 9076842994153359736840) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268876947) (lf 94568939094046) (lf 1153051259327840312) (lf 10268876947)) (node (lf 11511056563710617616408) (lf 864786790262095902) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 123709622509721) (lf 1130538755930636302) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693418338862825560) (lf 9003056021156922195982) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 828746454143238280) (lf 963865988708352046) (lf 1108016358136594512) (lf 828746454143238280)) (node (lf 1581121) (lf 7379517379178834346028) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 138005084799024) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 7231952421693516349462) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 9076843009546522525732) (lf 13221568645)) (node (lf 59926672416811) (lf 1008923977362178134) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044945627757707400) (lf 9298239976024551850036) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091627) (lf 738665108900970504) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13758472331) (lf 3416479) (lf 129749620490288) (lf 13758472331)) (node (lf 93091568025198314593337380) (lf 7379517368183718068248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134154915823812) (lf 9372026965513663807564) (lf 134154915823812) (lf 134154915823812)) (node (lf 140753663525096) (lf 8707691942095406694412) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 84022336846697872777953286) (lf 112163272884254) (lf 1098986069003206724) (lf 84022336846697872777953286)) (node (lf 417835) (lf 1144013269854748702) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 137998776008726) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 891794094777827348) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 86441664369572064459407374) (lf 1008913530995081268) (lf 1153055660864077932) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 9371846803936382615596) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1130512371275055172) (lf 7315693637) (lf 7315693637)) (node (lf 3277079) (lf 8707754997987748134934) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 7969876236634862157862) (lf 4764917767)) (node (lf 1062952877763625100) (lf 1144046257687216240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344237589254090412032012) (lf 9298077847537477845046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 1071931485487235080) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1215997190170861578) (lf 774702703288090648) (lf 1108016358136594480) (lf 1215997190170861578)) (node (lf 65424767508503) (lf 8265042148516679974936) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 137997836484616) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 6789140487533087719438) (lf 16980549813) (lf 16980549813))) (node (node (lf 963870385950048390) (lf 783720897659125804) (lf 1044943972181082182) (lf 963870385950048390)) (node (lf 8389140541) (lf 918844280247222302) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 90168208523300) (lf 6376054815) (lf 6376054815)) (node (lf 141304358953199) (lf 1044916484390387732) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10773348927599370608674) (lf 1135007172595253302) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630279) (lf 7084369475098456277038) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 7969741127546529169444) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 8560118002699601379364) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1144019866924638272) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 8855401021365870575662) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 1130538761970434152) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268778631) (lf 3228009) (lf 9076897053841562697766) (lf 10268778631)) (node (lf 35737416622125) (lf 7084324427007554584600) (lf 35737416622125) (lf 35737416622125)) (node (lf 122059348295822) (lf 8265105220901695832128) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114718443) (lf 972852292208951304) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013707411) (lf 1008895936929988632) (lf 1062950674377605176) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 810742494416699422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 1130534357749841932) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050110474928310) (lf 9002893891570336563214) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 48932092846089) (lf 1135001675037114412) (lf 1071975465952673872) (lf 48932092846089)) (node (lf 4228309023) (lf 1144052852273938462) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 140754334040102) (lf 876645) (lf 876645)) (node (lf 1157564759124345024) (lf 9002749780780306956310) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1044925280483409956) (lf 1409359877)) (node (lf 127555698213000) (lf 1008918477656555596) (lf 127555698213000) (lf 127555698213000)) (node (lf 119310502125765) (lf 8265042163909842763828) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 8707502788712033533960) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3252619) (lf 1071964470836232240) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 9297942723055982067736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728659) (lf 8855446071655795523656) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 1153051256106614792) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147957909) (lf 107214061027358) (lf 891820483728162884) (lf 12147957909)) (node (lf 12953526455) (lf 1008901980485435422) (lf 12953526455) (lf 12953526455)) (node (lf 14564270233) (lf 137998641790996) (lf 14564270233) (lf 14564270233)) (node (lf 1693417238545760312) (lf 8707538824106122330132) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 972878684850667656) (lf 1135002774548742190) (lf 8707908156658962727000) (lf 972878684850667656)) (node (lf 4362543153) (lf 9297978762848117375020) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 1130511270958104632) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 9002839852772854530070) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 1153055656032239652) (lf 11074183301)) (node (lf 59926672416781) (lf 1144031961552699459) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167996939) (lf 7896071254737473241142) (lf 5167996939) (lf 5167996939)) (node (lf 130307900154029) (lf 8560027915313891016712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155205) (lf 3539325) (lf 17180524592) (lf 1155205)) (node (lf 134702591025317) (lf 8855256894083166552088) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154915709076) (lf 9371954913417183887446) (lf 134154915709076) (lf 134154915709076)) (node (lf 16577896691) (lf 891789697402585100) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834835) (lf 123156241842206) (lf 8707836088069808390212) (lf 100615582834835)) (node (lf 1548459) (lf 963870381587218462) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 137998776270870) (lf 1728715) (lf 1728715)) (node (lf 141304224653501) (lf 7305739396888977145876) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6510092313) (lf 1144013272338382900) (lf 1153056760509939822) (lf 6510092313)) (node (lf 1613893) (lf 9371864818334892130348) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1130522266879852612) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 1107967979624726550) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 891803991053746214) (lf 11208302727)) (node (lf 61026184060967) (lf 1144052856904466556) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 8855446061760190873654) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574767) (lf 828737103596027912) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222791) (lf 810737553325326360) (lf 140753998102576) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 7896125281440327368728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 137997836746760) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800691) (lf 7969732108252646506510) (lf 8523800691) (lf 8523800691))) (node (node (lf 31337759301653) (lf 864785697394393132) (lf 1107994367903793222) (lf 31337759301653)) (node (lf 12953559221) (lf 1135017065582231582) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 1130533259848810532) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106334) (lf 8707836061681529323540) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12148121765) (lf 900825483422752832) (lf 12148121765) (lf 12148121765)) (node (lf 12027736542807803314182) (lf 9371765740242601426990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 138003205521488) (lf 7047274535) (lf 7047274535)) (node (lf 3375405) (lf 9076545771971115532324) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 882795692287361060) (lf 1597573)) (node (lf 11208532105) (lf 963880277192015939) (lf 11208532105) (lf 11208532105)) (node (lf 57729259986953) (lf 9371954891426951331886) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145191) (lf 1108015258624950299) (lf 16175145191) (lf 16175145191))) (node (node (lf 13490004103) (lf 3195245) (lf 101160438923312) (lf 13490004103)) (node (lf 1369129474381430828) (lf 8264916047727113371672) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1071978770662473870) (lf 8855446067257749012544) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9372026984762366017710) (lf 1098953083654373384) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 945853788350218387) (lf 1080947480969371672) (lf 140749837041720) (lf 945853788350218387)) (node (lf 3825655861) (lf 918828887084204062) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 1130504671069667342) (lf 6510288969) (lf 6510288969)) (node (lf 7986913337) (lf 9002902898769591320590) (lf 7986913337) (lf 7986913337))) (node (node (lf 119307280507029) (lf 1144008871808360492) (lf 1071984262045827152) (lf 119307280507029)) (node (lf 8523341855) (lf 7084360466799689891884) (lf 8523341855) (lf 8523341855)) (node (lf 843843) (lf 138001997414448) (lf 843843) (lf 843843)) (node (lf 1157563658807279808) (lf 828744798566744086) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 1107975676206120996) (lf 2483134469)) (node (lf 11745468587) (lf 1080976068271767619) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 8855355988668131672116) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 8559955857719852957704) (lf 1941613) (lf 1941613))) (node (node (lf 909820592747806859) (lf 3449251) (lf 972886377069330480) (lf 909820592747806859)) (node (lf 29140480991253) (lf 7379508360984463310872) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449555) (lf 9372026963314640552008) (lf 16443449555) (lf 16443449555)) (node (lf 13577312604388730732592) (lf 7231799293808627335180) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147925125) (lf 105564055535646) (lf 8781541999571487998020) (lf 12147925125)) (node (lf 106115288703129) (lf 819754091852234782) (lf 106115288703129) (lf 106115288703129)) (node (lf 761939) (lf 1130531059751780372) (lf 761939) (lf 761939)) (node (lf 2072827) (lf 7305649324896429572116) (lf 2072827) (lf 2072827))) (node (node (lf 221195) (lf 864790088998453300) (lf 8781713156148537688168) (lf 221195)) (node (lf 1153027620231151800) (lf 8265006130714777223212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 1130522266074546232) (lf 1990819) (lf 1990819)) (node (lf 3195149) (lf 882787995705966614) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 1044926379994775590) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 1135030262339436640) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1925323) (lf 9371810780636921724982) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 747672310303211528) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1679501) (lf 3441023) (lf 1071984262045827120) (lf 1679501)) (node (lf 6936804533563976614036) (lf 7527136356769936703512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 9372026976508780085344) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 9076861010750892507148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 131954482479134) (lf 1153040265016705092) (lf 118209782161559)) (node (lf 2056383) (lf 1144014369366392862) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1130537656955863062) (lf 6510321741) (lf 6510321741)) (node (lf 1153060609606910140) (lf 882786896194338836) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 319523) (lf 900819985864613942) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 8855446056262632734764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1130537660042870852) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 8781713111068560949270) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 9002902911963730853926) (lf 13355835527)) (node (lf 61026049777679) (lf 819738698689265688) (lf 61026049777679) (lf 61026049777679)) (node (lf 129756131049668) (lf 9372026953419035902006) (lf 129756131049668) (lf 129756131049668)) (node (lf 13503521126143666995246) (lf 8560172030501967134728) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9597722761) (lf 864780748853870616) (lf 8560172056890246201400) (lf 9597722761)) (node (lf 105015777091735) (lf 9371864807339775852568) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 1130534357481406472) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 9076536752677232869390) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893719) (lf 900814488306475052) (lf 8781623065464292442182) (lf 5972893719)) (node (lf 12685058221) (lf 1080976068271767582) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 140754334023716) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 9076861015148939018260) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113556504708) (lf 918841539252813888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 8265006131814288850990) (lf 15503794375) (lf 15503794375)) (node (lf 7986798663) (lf 138005084799056) (lf 7986798663) (lf 7986798663)) (node (lf 3506477) (lf 90165322580004) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 1098968476816900132) (lf 286725)) (node (lf 10847144912193109418018) (lf 1008913531800387648) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8486466154191170060422) (lf 8265042160611307880494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 1130534362850115672) (lf 15638257863) (lf 15638257863))) (node (node (lf 40133852209159) (lf 3490145) (lf 1098969576328790054) (lf 40133852209159)) (node (lf 131403384938639) (lf 1008889885857398808) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 9298059838636526469184) (lf 13624729743) (lf 13624729743)) (node (lf 132507192090799) (lf 891787498379329544) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1163400) (lf 900803493190197272) (lf 7969885253729721565240) (lf 1163400)) (node (lf 135802505322663) (lf 8855446045267516456984) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 1130504670935449612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 7231952417295469838350) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3825410069) (lf 963864889196724268) (lf 1153049061244076102) (lf 3825410069)) (node (lf 2072765) (lf 1135024762163740702) (lf 2072765) (lf 2072765)) (node (lf 141302345490649) (lf 137999850012710) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358904001) (lf 7231862349700968775702) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1335435) (lf 3506491) (lf 891802891542118436) (lf 1335435)) (node (lf 12416491657) (lf 1080973874818842696) (lf 12416491657) (lf 12416491657)) (node (lf 48933166948361) (lf 8855256909476329340980) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461640) (lf 1130537662861443182) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1646729) (lf 3342703) (lf 1107986671322202160) (lf 1646729)) (node (lf 1466419) (lf 6715398552731947221016) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078755400) (lf 9372081002112122585152) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913489) (lf 1153040260990173192) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243022085866012676) (lf 1144003925751349272) (lf 8781713129760258621496) (lf 1243022085866012676)) (node (lf 4362543157) (lf 1144008871808172062) (lf 4362543157) (lf 4362543157)) (node (lf 14564384969) (lf 1130533258372415502) (lf 14564384969) (lf 14564384969)) (node (lf 7852597305) (lf 1098956382189256718) (lf 7852597305) (lf 7852597305))) (node (node (lf 119307280490633) (lf 864786796906020910) (lf 1099008059235991632) (lf 119307280490633)) (node (lf 17114325175) (lf 8855247897879028072492) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 129750627352624) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1098960780235505686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 8707908128071660404772) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1144026466477916236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 8855446060660679245876) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 675614716265152520) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1207006484530044932) (lf 3219847) (lf 140750776483888) (lf 1207006484530044932)) (node (lf 64325255864341) (lf 9297969744653746339864) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564237461) (lf 9298167931624653324364) (lf 14564237461) (lf 14564237461)) (node (lf 132507124990184) (lf 891789696731316236) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 47830836387863) (lf 109964249595934) (lf 1044942872669454404) (lf 47830836387863)) (node (lf 516147) (lf 1008905279020367902) (lf 516147) (lf 516147)) (node (lf 680011) (lf 1130493676490096662) (lf 680011) (lf 680011)) (node (lf 14020088513050675347548) (lf 747678907372978196) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1540236) (lf 963869282075697204) (lf 9076870070726705397868) (lf 1540236)) (node (lf 581699) (lf 8265042159511796252716) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1107986671322202139) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 9076680872263355498518) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 828753596270444582) (lf 2617368583)) (node (lf 1062952877763674276) (lf 1144037463741677664) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162573) (lf 9371846809433940754486) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 74772159791112) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 83567380250648) (lf 1099008059235991600) (lf 1171471)) (node (lf 1499191) (lf 9371810764144247308312) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 1130485978969063432) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549875) (lf 6051207674188580175886) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870386017198226) (lf 139646432993310) (lf 1153051260133146692) (lf 963870386017198226)) (node (lf 1548349) (lf 1080969471201902622) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 1130504672546062372) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902398014) (lf 8707754996888236507156) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 1008906378532118582) (lf 1351717) (lf 1351717)) (node (lf 13490495621) (lf 7084360467899201519662) (lf 13490495621) (lf 13490495621)) (node (lf 16443547813) (lf 1130522267014070342) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 7231871364596804927524) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 7305739405685070168100) (lf 155659)) (node (lf 11745419399) (lf 1135012667535679552) (lf 11745419399) (lf 11745419399)) (node (lf 57729259987013) (lf 8265060175009817395246) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1130533264412213352) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205143286557491204) (lf 3342691) (lf 9076843010646034153510) (lf 9740205143286557491204)) (node (lf 1071961176664260750) (lf 6420241640352802766872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040648847) (lf 8855355995265201438784) (lf 16040648847) (lf 16040648847)) (node (lf 17114734831) (lf 9002902895471056437256) (lf 17114734831) (lf 17114734831))) (node (node (lf 3422740499) (lf 963859940656201752) (lf 9076689898154307928120) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 9372026936926361485336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1130522263121756172) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365750) (lf 8560172033800502018062) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3825410057) (lf 1008913530458210348) (lf 1153056757825585222) (lf 3825410057)) (node (lf 4362592287) (lf 1144037459110920222) (lf 4362592287) (lf 4362592287)) (node (lf 17181712606) (lf 1130534359494672422) (lf 17181712606) (lf 17181712606)) (node (lf 141304224555201) (lf 8560027923010472411158) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 9002902910864219226148) (lf 7158066364012550996100)) (node (lf 101166211170440) (lf 1144024269602144328) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874249) (lf 8265006135112823734324) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 140754334679156) (lf 16040960235) (lf 16040960235))) (node (node (lf 80396297311661228071944203) (lf 3482023) (lf 972885277557686320) (lf 80396297311661228071944203)) (node (lf 16308936883) (lf 7895990173451506008088) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 9371864833728054919240) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 8781713103371979554824) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12147925139) (lf 94562496643102) (lf 9076897063737167347768) (lf 12147925139)) (node (lf 106115288719541) (lf 900815587817930782) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441666201) (lf 140754333843470) (lf 119311441666201) (lf 119311441666201)) (node (lf 1693418338862825528) (lf 9076842997451894620174) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 972861642219094152) (lf 1008901984982138926) (lf 1108019656671526992) (lf 972861642219094152)) (node (lf 4362592305) (lf 7527091331768779194412) (lf 4362592305) (lf 4362592305)) (node (lf 1990887) (lf 135247849455643) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 828744800177422358) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 1153049058962374692) (lf 10000375941)) (node (lf 24741897609229) (lf 1080981565829988419) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258696) (lf 9372026952319524274228) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057873101) (lf 7231862342004387381256) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11610988683) (lf 3441021) (lf 130849266335792) (lf 11610988683)) (node (lf 93091568025198314593337364) (lf 7527091320773662916632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118761350267028) (lf 9372081008709192351820) (lf 118761350267028) (lf 118761350267028)) (node (lf 1990771) (lf 7305793435686459179020) (lf 1990771) (lf 1990771))) (node (node (lf 84023517438318590189256710) (lf 117658683621406) (lf 1107993268392165444) (lf 84023517438318590189256710)) (node (lf 94905178124558540946620442) (lf 864791188308672542) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 1130504671606538262) (lf 1827027) (lf 1827027)) (node (lf 114852565098911132447113276) (lf 81369229557780) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4362330137) (lf 1080962877555081268) (lf 1153056760375722092) (lf 4362330137)) (node (lf 1630403) (lf 7896125292435443646508) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 138001863278660) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 9076689879462610255894) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 8560172046994641551398) (lf 4765048839)) (node (lf 1433647) (lf 1144046255204073539) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 8265105215404137693238) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007367613317292) (lf 140746615554056) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1215997190170861574) (lf 878296495538143256) (lf 140753461166128) (lf 1215997190170861574)) (node (lf 65424633159703) (lf 8855337958876459368472) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653084887) (lf 1130504670667014152) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443547829) (lf 7231862345302922264590) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 810742501865848876) (lf 1062958370958999622) (lf 1253401)) (node (lf 4094074925) (lf 963880277192015902) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 137999715794980) (lf 8523603999) (lf 8523603999)) (node (lf 141304358953183) (lf 1062930883168305172) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10773348923200854310916) (lf 1144014371850010678) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47833655336967) (lf 7896026214343152943150) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449944167) (lf 1130537660177088582) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 8560036937906308562980) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 9002839860469435924516) (lf 1106053)) (node (lf 127005875364007) (lf 1144021520621748288) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 9371909855430677545006) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 140754334580840) (lf 1908841) (lf 1908841))) (node (node (lf 1122439) (lf 3309929) (lf 1153055656166457382) (lf 1122439)) (node (lf 62125695688749) (lf 7379472332187444281368) (lf 62125695688749) (lf 62125695688749)) (node (lf 130855441318030) (lf 8855401031261475225664) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203773485231) (lf 1044909887320621064) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 1008889885857701912) (lf 1071957873766563896) (lf 14161191059)) (node (lf 1515577) (lf 819749693805658142) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 1130537656284774412) (lf 5973401673) (lf 5973401673)) (node (lf 9372058511608756486326) (lf 891790796914212878) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84628054252196339615170568) (lf 1135001672419401772) (lf 1108004263508508752) (lf 84628054252196339615170568)) (node (lf 8523341879) (lf 7379481350381815316524) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 101163324604464) (lf 827459) (lf 827459)) (node (lf 1157564759124213952) (lf 9076536757075279380502) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 1062939679261327396) (lf 2483101701)) (node (lf 127555698196616) (lf 1008918473160097859) (lf 127555698196616) (lf 127555698196616)) (node (lf 128106595147973) (lf 9371846808334429126708) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 7231790284410349322248) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3375481) (lf 1098986069003108400) (lf 11476787339)) (node (lf 1482805) (lf 9371729699350954491928) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 9298167929425630068808) (lf 16309215443) (lf 16309215443)) (node (lf 13577312605488510992432) (lf 1153055654153191432) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253525) (lf 98966985670686) (lf 7969885260326791331908) (lf 1253525)) (node (lf 106115288719513) (lf 1080959575597105182) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622395033) (lf 1130511268542185492) (lf 123709622395033) (lf 123709622395033)) (node (lf 1024123) (lf 6125057704176870785044) (lf 1024123) (lf 1024123))) (node (node (lf 972878684850651272) (lf 1144009973803499566) (lf 9076843038133824847960) (lf 972878684850651272)) (node (lf 11806208975238779568176) (lf 7379562415175108132908) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 1130512370469748792) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 9076626829067826954262) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 828753594659766310) (lf 13221666949)) (node (lf 59926403915789) (lf 1080987066810892384) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679563) (lf 8265006136212335362102) (lf 1679563) (lf 1679563)) (node (lf 139104396091621) (lf 8707601867903835865096) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11610988677) (lf 3359103) (lf 1108004263508508720) (lf 11610988677)) (node (lf 134702591025301) (lf 9297978751853001097240) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 9298239994716249522262) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 8560181039900245147660) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 123151745310750) (lf 8781623064364780814404) (lf 118207768879251)) (node (lf 2056381) (lf 1008906378532012062) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 1130531059885998102) (lf 2056403) (lf 2056403)) (node (lf 139104664527037) (lf 828743700665794580) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1297089473536049176) (lf 1144013269854871604) (lf 1153056760912593012) (lf 1297089473536049176)) (node (lf 42336097181701) (lf 8265105209906579554348) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906709733) (lf 1130531062973005892) (lf 15906709733) (lf 15906709733)) (node (lf 3178785) (lf 8707836062781040951318) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 7969885243834116915238) (lf 13355786375)) (node (lf 61027123601455) (lf 774702701744472088) (lf 61027123601455) (lf 61027123601455)) (node (lf 130305886871749) (lf 9298167919530025418806) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291503) (lf 7305793433487435923464) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171591) (lf 810731500307120152) (lf 7305793459875714990136) (lf 1171591)) (node (lf 93696104703966975552176150) (lf 8265060162915189489688) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 1130522262853320712) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800679) (lf 8560027918612425900046) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945346069) (lf 864785690951942188) (lf 140750776565830) (lf 48929945346069)) (node (lf 12953559213) (lf 1144024264971190302) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 1130534359360454692) (lf 1827031) (lf 1827031)) (node (lf 9445881521099734106302) (lf 8707908119275567382548) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11611185285) (lf 900827140743299136) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 7379562416274619760686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 138004279394384) (lf 7986864231) (lf 7986864231)) (node (lf 3391789) (lf 828752495148138532) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 7969876235535350530084) (lf 1204359)) (node (lf 15637733541) (lf 963880284506996808) (lf 15637733541) (lf 15637733541)) (node (lf 48933703852101) (lf 7084369478396991160372) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257865) (lf 1130538762238869612) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268778629) (lf 3244397) (lf 1044936275599491120) (lf 10268778629)) (node (lf 11216124835161333678124) (lf 8855211858086892765208) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53331750395977) (lf 9298167925027583557696) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 1107960283043332104) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 1080971123154092056) (lf 1153040264211398712) (lf 1220629)) (node (lf 35737953558553) (lf 963864884028997662) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 1130511268139532302) (lf 6510288921) (lf 6510288921)) (node (lf 7986815065) (lf 972855590743834638) (lf 7986815065) (lf 7986815065))) (node (node (lf 101715094462601) (lf 1144021519279570988) (lf 1099005860212703312) (lf 101715094462601)) (node (lf 12953575607) (lf 7379508371979579588652) (lf 12953575607) (lf 12953575607)) (node (lf 876579) (lf 16844980272) (lf 876579) (lf 876579)) (node (lf 3187075) (lf 882787994900496406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 140748494864420) (lf 4630618117)) (node (lf 11611234443) (lf 1080976073842098252) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 9298077846437966217268) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 8707529810309797806088) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1155085) (lf 3473785) (lf 1044943972181000240) (lf 1155085)) (node (lf 64324987412517) (lf 7527082313574408159256) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564352149) (lf 9372081006510169096264) (lf 14564352149) (lf 14564352149)) (node (lf 132507192107241) (lf 7231862344203410636812) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220741) (lf 105557613084702) (lf 9002902928456405270596) (lf 1220741)) (node (lf 12416622745) (lf 864790088797028382) (lf 12416622745) (lf 12416622745)) (node (lf 761931) (lf 1130534358286712852) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 738671708118220820) (lf 2089211) (lf 2089211))) (node (node (lf 12684796045) (lf 900827139937992756) (lf 9003074085033454960744) (lf 12684796045)) (node (lf 140750441922748) (lf 8855301941074556616748) (lf 140750441922748) (lf 140750441922748)) (node (lf 8929278100447367282850) (lf 1130531062167699512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 7969876227838769135638) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3211601) (lf 1062940778772693030) (lf 1543577607)) (node (lf 90673421238059478307602444) (lf 1135030259721961539) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663115) (lf 7527172402059630149686) (lf 1663115) (lf 1663115)) (node (lf 132507057627309) (lf 8707610875103090622472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13758734477) (lf 3473791) (lf 1099005860212703280) (lf 13758734477)) (node (lf 9002857885867424759972) (lf 7896071238244798824472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 9372081019704308629600) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 6051198666989325418510) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 138549404860446) (lf 8707908145663846449220) (lf 118209782145171)) (node (lf 1466539) (lf 900825483422728222) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 1130538756467507222) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703804) (lf 8560172037099036901396) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351843) (lf 900827140072210486) (lf 1351843) (lf 1351843)) (node (lf 11953940559313576148996) (lf 9298167914032467279916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 1130538759554515012) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 9076861016248450646038) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 972868784883367974) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 864774695634059288) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 112713499443340) (lf 7527172407557188288576) (lf 112713499443340) (lf 112713499443340)) (node (lf 13503584177088541573166) (lf 8707745983091911983112) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 9530605704) (lf 864774695835664408) (lf 8707746009480191049784) (lf 9530605704)) (node (lf 101717107859607) (lf 8265105198911463276568) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 1130537656016338952) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975031351) (lf 7231871352502177021966) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759301641) (lf 900827139401121836) (lf 1153040265150922822) (lf 31337759301641)) (node (lf 1548469) (lf 1135019264605519902) (lf 1548469) (lf 1548469)) (node (lf 6510338137) (lf 137999849750566) (lf 6510338137) (lf 6510338137)) (node (lf 141304359002353) (lf 1153051256911921172) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1368103) (lf 963875884313002048) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 9298023799943902789678) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 138005219033168) (lf 7986798631) (lf 7986798631)) (node (lf 3522861) (lf 972867685371478052) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p38801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d3410482e7207a09bc305876d25d216d434e44f180fe3fac04090270c0201cc729841b00b6064496d44eb89e213ac2ad5363914e19f2004d28b1121001e03f8feb0102409c30080791de60004003800904e608243f9882b109e0fdc26b84d9003e0c0c81e53618072407422090330812167e0c880908b37167c2cd935f84ea08229aec66b08c20f6a9adc3c50ba20f7a285ce53081210dc22090272066018c0ca850b207217e496d53599056213c9625357858e0492285ce532066065403183cd03c202443dc882b109e394c03183c707e640cc26c903d0a161b549aac7292075142e38786970b7d1426284854f0a154d4e2949264a6a31b542f285bea69f05e4047534d85de4ce29a5c03700663b0a9a4c2e510954d1e0c084db15d54d162fe84df07ed4d0e44b808f268321f43db43138c2201dc203431186220d64189533f80ca072c0a7533d80ca02b400a527d83b649f299dc0770c1a13b4203533983ba4cba99bc7ed266b22d43e145af8b7616bc999c4f5080d4cc60ee82092576023a997c5f500d6082a996c1dd021a05d4174820b26570544994c7ef05cb22943e642e385ca0d4c17153278aee0fec28153258ae2162a991c13709a14c862b9858ea63f15ec3478774a47f0ea491f416b82ce30cc1b98b9c82cf0db41b4836b1751007e0b5801f02cd4c7622b84948cdf14c42c5466b8cde1694335531b84b64c6646887fb915e1fea3ffc8370ffd4c5e2f481fca62b0c241818230a62713042ad53118daa1bc2987c6d50bca1bc2986ca7f14f60c6453e530b874a0c2a984c11302c94c1e2d185a50d394c162a98494a3e70a0c39c91f2a60720ac44c53018bc248923cfc79f11214bfe36a92e8a5fb050417052fb8aee156a38ac73f0e7a1e5a388c7110b5e1c52350d0cd219e1a84865529785520d3c94b88c8a5f304c40e252f783c24bd63098218a5e7088414552f191c620a61a7883710514bbe17a92ed91ba206e45e881aa5d71bf437c8ad8a5d3182c3b6870ea5cf132c0e252e58d1e1e5a971c70f0e1a0c2428247738ee64b861d0869ca5bf078c11f802ea5bb1db434e52dba58a4aa404852d980c64aaa96bc2eb04154b561d083baa5a703dc08352d180c600dc95552cf8f5e1e7e3cf92cd908a4b12965c4b30db94b2601085bea58f1804962c3c707e94b0e1e3806f07ed4b061558364a57f078430785bea57b07740bc82ef0112082c95dd1f70f5d4ae625a855aa56f02343efc7df256b231c3d84809916a2022959c61b04124ac68fb889090c721f443152af918a2012953d29d254e0232956d28b10b94aae1e383f5011a4aa642292a7918a1eba952cdad0e3236c2951c7191bfd4a86217841519e54a7e2df87410db2156a94ec3c703ba1fa4422820b0dfa0fda94dc4410c4d4a66191832b18a14a5e46c882283e7076c91781f2a52b0e341db5293919e22ee39887a98f5222ea948c36d0e914a3e2af8746a51b0f141ee43f1878e0fc2945c8c510894a266428b73039e2bba0f7c1db03dd1d2639b8748a50f12f42ad528580e201dc24a47478e6e1d1a941c73706e21d22940c3c50b8e10841ee527f8ae6162a93ec2c30b9201040f8527b8dda1d6a93cc3e308fd49de39f85790e161de293ac6eb0dce16fa939c7390df21d8a938c3730c8e1d3229fc57524e111d611e828e88df11bc29f8474a3db158432091eca4e31cfc3c4875d87461dea1e1c73d0eb61d7436a85df0b7d0f061e1835107811e8e00a87a30f4149be8f4887e8f9f22f43e7526d8a024982935c3a90ef949a62e481eea4cf0e9c3bb52658962141a931c4f3080d4986184924ca4bf184492ec6d506061c4a92dc2b306c9496641d83dea4af044c0b4477d8e7e1df2410c8a5104149561e681df00b200ba929c8c70f8d228646288a0a4a317a402c83ea908321f4420524f918e1f7a926c6d50e251f9e08a83648f4f1e9c3f34873914a21ca925c45708fd49260f08218a48f04640b152458226058a921c38323b9490609f8131005d04e60968139005d48fe39f857b0d361dea91ec1e10c2a086291dc379077d1efe45a87be913f0dec1df483f907e1f2645287c8902b22d444f47ad8f5a205291cc73d0eb948de463883a90cf236443347f7919a1fda436c88910d948d63d4886aa46721b4444881ca4630de40e3522f908221f43f2522d86ee4852438c83b118e21c23bbc73f0eed48ae41d88c7112548a61c381c6a44f1b8c1b8874aa44b18bc33348a991521ae2911c811117a233a910c23d0515487e3028626a43b176437885af0c4d235e2d1870e915b182c38748a991ae236445447ab8f5622b290dd1e9119148661bb83baa3cb0cf48f2521783c607941b25215847a09aa909d207076d48460fa837d04c9203e466880ea41f0f441e9855aa41b0aa4167520b8c86096a904c737064e1b8c1db8749240f232c417520586560c9c55e520395022d04900c37f026a07128ffc2a905e947f619c81b4a3f704ec0db51f98fba47de46287e8a3eb238c1db88358f5a20d28f9c76911be200e45788029003236440051f1822600ba8f7c4b109a147b635c874d1156232e46688ca8fa323643e851eb91c21f5644487d4a3d3236446b51e7867647961ba83baa3c7235c46c882ca3c30d2412d40e581ca0e0c0e351df870e477609b81c4a3b702a40db445988b211f28ecc45d0925) (ReplayFast.packedGroup 6 0x4d2c23d936107d54a9e2c992ce8433018c01c85d1011a086481d467f8b264e7a27fc5c10b32164c81b85cb0b9a40ec80e92a7098a40cc33f903d09fe01849dc8fea89ff13fc3db887d0fe24ee49d98feaa773088c39190108cff181c1e68437080e131481985770c4e40dc6b786d50a0213e47c5805f09fe1ee43db882b10fa229c3f893b71fd6082c173870f0cfe3ff29dbc3cd03c24d4422e855aa54f164c8138063276e18243028feb207a167c9c792a6a76f018c81b85cd203a172c81d84c520664e143dc882b109e4dd481e82198daa08629c2c191012108662cb85930f721edc415887d109e1fc41fb938509ae136c10c8feaa75f231c44585a0a4b3231c92c53a9800603aa95ac4c52075166e0c28f3e802340d400892b5275240cc2cd903d275e40441118feb03ba01842ff93b589fe1edc43e87f1276708249d38ffca763077403092d78bfe4b5a9d7d3a92066166c9d6c72320794e8e31786688123024400080928b374ea481986070bae4e8c7f5806109fe1ec43dc87b7118e20ac43e883b114e1fc46b6901d086e189c34f86bf20723ff42fd859b04ea19f29d5c4370c4d4e8e9c193a9206606549d1800100be024c7c587b10a020c24463883b0c514e8e9d4903309fe1ec4463883b0c0e175c81f86c52746189a9d4c6070876175c9bb53a18336495a95ad035256a00429bbc5f70c4d4ad68138063256a40441118feb03ba18049bb938b04120b9c9cb938f0b3e181481f86c527024e829cbc60125b14dde03183c70fe61fa441588c5109e1ebc1fb8091011a146c9c79032a56b018c9bb9033271e02343dc882b109e142c031937720664e3c04687b1118e20ec304938f078e175c2fb929b272d17de362903e84331c4c1848f8a802340d481b82190bee40cc0088feb00c24ad427f53a7916609d481c52b58f6e21f43f887b1118e20ec95a93a3886e35b480e52b58c0e4ad29d0d03904ea3ff295ac06103ba35b480e85db0c4e3ff481f86c3207217ec9af467f8d3e1d8434790390c5609d433f4d6d878a004a27fc607079e35bc048808d030200c401c934b1f16407421b85db07d6101c258847909fe156a459c48f1de609cc7fe47538a023e2a369c1dd0c0e082c2fd90390d861db431384c387f61c32008d38303c240dc00884c3247918e607c81068c53181c1e784070e2610dc36a901d022240ea261d0370bee40cc30383cf1ade1c8c394903f207a40ec2ec86d525d216fc122845d0c750b66247810682a74ad441d411180724d6a009c03907bd004617385f7206606540f08607079e1c8c394903f207a40ec1848305060e176436a8f8b0b7e017c7fe80910f621ee43d788c710562314445883b114e1f2c008859d0026054426b93a3080e00e49d040138daa35bc0868f3f002613e427e855b0c720d9416c87530de1004e36a870d0ede1174261855a802318a481e903b0daa40fc3038d6f274e135c27c84fd02a605440088111021e156c31a903900261a946b685a10da622cc46688db0cfa19e413b856f0ecd4e9e38687610eda40e49d2c6a50cf14e8e30383cf09ae101c1ef93a1886e40722fbc607079e10ec20384f509e63e2c81e805f27221ec43dc87b70f5e231c415887d118a222c45387f10f9617dc7f5939583ba17fc177820a8bef181c1e7843b080e13cc81e84f51f1617dc17693828bef181c1e7843b080e13cc81e84f51f16135c2fb9383844640422fbc05f02fe1c740a8903b207e004c00885d90c4e1a7c36190390c5617dc33c86f50b41086681b9035204e4e0c81a8063271e02343db887d0fe20864173938b1fd618243dc882b109e0f1c9ca8f8b268a40f49cf85f9207240fc3b686c3041a0f1c34e85b507e6135c386539fa71e4b62196c3b506594e56031938f011a1edc43e87f104320b9c9c58feb0f7220ac4539393207a17f496c538b83ba1804105421980c64e3c04687b91056229c42783c7010a08647c59345207a4e5428542198f6e21f440587b91056229c3d888c71076222c3d788c5043240449be938a8a174b1c7f54219878e4e7c81e85fd253a1c747f5903b0bb23ff41da860903c23ff410c826f05460a7434f86450c4e142c1ee901ca73f0f1c302939309ee3fac388871303ba180436785a10c564e7681c939b8eda40fa9ccc4c7272f0f7c80e53958c1207841e3821904de3ff481f93950bf240e43b6871109ae0fca9cac3c707ee135c38887610eda40e431586a50cf54e4e30481e1061213dc10c871104de1d847fe903f0eda40e431586a50bf219ea9c7c039006a4e3a9c8c091011a05cc01c938f9e7e4e36263901ca707409c819937720224e0c9c5c2231fd54e0e8199383204d4e26361903ea70f09cc104537780c60f1c0ca87230e52024481f903d20761ee43db86050daa20ac43e884f0fe24e147f5938706124ddc7c55387878e1c4c97484d7207217e41fb5385878e0774300820b07ee0b9c26b8712a707018c0c8937e8b3f409c8198063207a4dd442288c50f5e167a9c0c76d0c0207741e392e90e2216d426b869d07ee09bc426936904114dfe048937d8f724dee415884f258d4de68139033078e4dde26d83f2a6eb0f1c2fe84d907ed4dce9ac9364a6e312c4286536fa49a40ea9b6d237108d4d669ac87f2a6d7043479f453f8e221c4c305853ea6d321f43f853678aa211f29b2c1dd0416)) (q (ReplayFast.packedGroup 6 0x40e2953c57b241d17de042822e843340d42fb90330432018c9ab45f7800e40d420d93568023404400880068433404410c85f7254e40f29bac5d927a94a9e81a8007044a394c20892a72039208e46c8823069d4a9e95390108bef40d43048007081213dc18487130b4e08943138e5308224e3c80e85f70112062c2638f3e8bef1ee441588a7272617da9abc2251ca54a9e26293d4843340d41128f8b2022001c729801188224e3c0bf901d01121ec446387c7098e131479f903b021a4d5a003d0350022001c03e8ef300ee394c0408f8b01063fac02d8ffd043240cc0c080910f621edc463887d10761fc448185930bf635b481c901d2712060a10ccffd08760774303827327221edc43e87f1120608142ff85fb05ce40f481c84f30e221c4c34785a70c4d060e30392a6813b0774139809125760812003c011206a02741168006829f0e8c3c383be800f40d4008809d1ca6053c7f590270c02060c10c8ffd00f23bcc02d89030fd223143d7808d271e001c819530ba07218ac81b490383ba4e1a10cce531f1605e40a78f8b204e3fac3008e5300b6086481984db078e167c1fb42199ca64e3c02d808f0f7220ac42782188a171b54386421980b6409c0a7850a830705bc8138e53013a016c0c181a302b605640cd90331e7e00d404587b91056213c9ba821909e340f481c939b0e21060e813814f1fd6180472983c700b63e2c0c1903309b60fdc42288c50f5e05bc048418382de4e3c9be414f844602760a7809b00ea40440398f8b00e2240c8198183013a13c2481c09b00ea01c40398f8b2022111c0bd84f19fd640447c582e91de62b347fe827326162aaa0a7d011204e016c729937f029e40cc4818feb26f23e2c2789032a6f3136c9ec4903a04e394c9bf814f206601fc7c584db00f63bcc80881951206001499f87cd114a1ed40484903a04e394c9bf814f206601fc7c59011032a016c04587b91056213c9bc414fa022016c0a7807f1fd64e3c0c7937c829f4e3c808805b1f16240c0a78fea920705fc9f5414fa0223e2c0bf938f078e016c04587b1029e231c41d86292731053e1e3805b0f621ee43d788c71056231441d87a1109e1f2c9a2903d029e110480e83df0b264b121f9c3c707e5053e79f810d00f63bcc304805b12064f8c00a86d50422083c3898aab09ae03a40a7537fa04e016c9f4807f1fd6394c0b7937ea7b30f1c9ec53e9a7d2409a9f5c08f25764f9a9f4d3e903694f6630093d927cd4fa602d90111f1605bc729938f011e1edc43e87f127ce4f147f553e785d24e2a9e2c07b020d4f0e1d191e6a6f701bc9bd938a802300447299035278a4f0c1169010a787181c1e7843f080e4f9c280903d26664f0a9f3c22d1f16181c1e7843f1ade404405193e72066060c48287290e4640ec81e903f0bb21b5431385bf044a1b14361845d1fd63ff481c863b04ea091455553e7814610fc3188f8b202240f41768225062205ec56653638fe640e441585fb04ea4d8a9bdd37b0fe54f96078802ea7c73cfc808903b05c60b1c55e53c58022394c81a822d27894f860b88f3ea7a70fdc26b801ea78b409c9e993c4a7bf1afc81b53dd830e3cfa9e9c2251fd64f4c7fe53db832640ca9ecd36907ed4f4e80893d3030e064c79f862920654f4e037816f02f63e2c9e98ec3030e064c79f903302264f64931d38b25ae0b9c931903ca7b30f1c3f588c710764e64263803f20394f4e300806f03ba05bc1e380fd1de6061c1398f3f04121fcc415884f07ee135c98453c5a04e029c9e293d31f154f5e2aa85510a054f5638e903aa7a73ff480880a3076a2b6c9e9835906a20e7c5669245063a0b7455e53d3a0223ff41da8adb27a30de41dd53cf8c0a4eb2985d30b074a0d7c14453cda5160fda9e5c3f724b2211a9e2c06d028640441e382251fd6077430082e904161fcc415884f07ee136c81984471ffa40440518acd278a0ed456d53c98e3a40f29e3c20905464abe95787e8a78b0e7c185835307754f0e3919032a7834e2481c53bf918a1f2a9dec5550a054d861e6805326c118a626384c90c5240729ddc4f70606007a9bed37d011d4ee622b8498a5af077496b44c189824d2a3a9c2eb05d21d4c81e53b582fe06547c5933320654ece315864aa757135c388539f821a05429c1c04f23e14cce30383cf2665130630383cf1ade00c401c8035203a3cfc2ed843707d611e420384c125f54cce21d9332a5730f3c02992b9005d4dde1e382ef268a4e2c9b4d36910994d8623d83eaa6bb11e42ad52a78bb64eaa931c4f702d119fe30083c705ce0c0c9c58f8b0fe6136c415884f07ed004e04787b1118e20ec0094631879e181421d9262843317e49624011a06a086400845f78bee40da314c5d12075167e954809089ff018c962430780c64dd210cc5c10b32164c27f82190b3e40cc3148307207a170427f82190b3e4ee481943078b26170427f82190b3e40cc2cc83070c533fac03093b4860f4e0c2e084ff0432167c8198195012217dc3d888c7107607842e084ff0432181c1e78d6f0c4e10dc80e80390ba240ec36a85bf0c6218cc33f83070c521d5e27c84fd0ab50c1e182830706c919fe2e085970eae1bc41be935c8b3f181c21d93768433164c81382190c0a4e7c2cf4219a04e086433f859e8433409c27f867f2066086480e83cd00c61704953808d0062) (q (ReplayFast.packedGroup 6 0x3bcc13982050fd223143d781790111222e25f855a8b97001c81a80050bb6407421390330da601840ee80110c6240f42ff88b304150016369806103ba40d40088607079e001c2048d6f113a40f42ff820b0fd223143d785cb2066109c80e80051f16020420384c10aee13ec95c8f3f031a0222002c6d303ba01842ff820b0fde22943e687e9118a1ebc26e818102a2001404446d1891a156a2e5c6d303ba018444e903d0bfe082c3f488c50f5e1fac463888b000e102481a80110c0e189c9c7930b01023e2c04481731e7e1324263903b203a1b442e883c50b954c2e36981dd00c2227481e85ff041640d400893331f1622ce0bc938f0fd223143d786d300c2022244ec007081240d400886070c4e1a7c369806103ba4d547c5930b2066109c0c0901d113a01f47798273040a1fa43f687ef118a22d445287af0f861f34996489d800e102400890350c0e4d547c586d303ba22743e688a50fde082c10285fb116640e2985c6d300c2077400890350c621d4c03e930b04094d561e780810a02101a996c007084e407436980610022060444e807d1de609cc9d48088913b40d40088607079e001c2048d6f080e135c2bb84f902a24ae49b547538fda22d43e187e9118a20143d786d300c240d40088631271e01f47798273054602240e780ee8da740d47f5822309351b3e035932c89374d5c819901109364d52007c06b03ba09cc10287ed0fde22d445287c30f9a054400780ea89374d5c8199011275a40d42ec86d5207e1b3c7f58011206a181c0038409079e227403b84070a023e2c0358ffd0c4e1a7c80887530da61b0c24d9362a6af40d4008889d00ee18c481e901127aa1b3c7f590350022227403b93331f1601ac318903d0c0e001c20490110bb2189c96b8ffd0fd22314402937f26ae4c2e1398ef2a573015c24b83ea913b1b3c11747c1a5723b0a367d035044a404472986cf1ca640cc9d6903300220f3c81a8007084e40742048d6f0c0e020c203857709f24edc9aa46cf9ffa40d40088083202218c481e9375000e102481a80110c0e189c808808326663e2c02f8631207a0bb426093b5079e101c26b86cf1de602243d788c50f821f2c0a8800f01d609e49e046cf800e102481a80110c0e020c1e7840709d215dc6b7864b890e156a2fbc7ed116a1f0c9c44119829603ba008c1190022025c72945cb8b4240fc24dc6c30d8a4c2a008c11900b6409c003903508361044819901d271e131c79f80110bda18243018feb207207749ef8ffc8023409c0038411203a106c8198119206a131c79f938f00b600441118ffd1fd6180424d903d27b23e2c03c8ef327ba240a24dc11900b6001c813841b2066104480e90350812176c31380111ffa088c7f586010046005c25d83eb098a40ec1e3849b207d13be463889c8937077434f84611ade1b0c3629039206e09d431585cb04121fac3f988c71056227444588a70c96168433d82550d9e1d84761870d08f213bc2ad4011800e409c20d90330232016c2fb807f00223e2a24bc4570ab5086624b8551093504668138007206a046410c903308364fae1168e52a7d303ac9f1c8c50f81228e45a88a2843340d41168ffd000e40d4729806308224e3c80e84c71e7e08642f686090c063fac81c81dd27bf09d410493dd8fd223143d7818501114f660318173021a4caa10ccffd1ca640d40038409082240742ed82231fd618040ee8627098e3cfc9c78063030a08629e7d2af05414eee0d193baa6570bbc26f932b2715086604487b710fa1fc49ec82088233409c08c9011206640d49e78007081240d4819840d203a176c31382191fd6180403793dca793180403781dd04ea4f229eed0111ffa0ed434f93c727b309d49e053c783ba4f1a08cc119204d4f26315820926f319f43f9882b114d498e3f488c50f5e022208cc2191fd6180403781dd20220f1c81a8ffd0bee394c9bc81190b5216ac2eb903724c63bcc13982090fd61fa43f688c7118a22d441d88050f864f249ec8f3f0226012401780ab01d54f662ed901d0b82010c1f053c9876a0a7432282a2a4c740d408c85d7206e176c80e85ab0b5208642fb8e5326f206847f590111ffa4f24089804924c600bc07e87eb01563b0c463803f04aa11a43de80c4a79340d408c85d92076176c9bc82190bee394c80893c9034213dc26984b502c9046610c85f71ca64de40d08feb20223ff4300806f03ba0f1c0038409206a4f64779827304121fcc3f4882b118a213c402937f0c4e18141fc84d7003e059408c830d073e0e941da8aa926124f729ecc2190bee394c9bc81a11fd640447fe8007081240d46b793d90226012493187e9118a20149ab86270b6216cc01780b909d64c22931c06f24c54f6610c85f7270e394a9ccc4d707f14e4e3c293918aea163a9c3c0fd03854de610c85f71ca63fac8088ffd00de0f1c81a8f8b27ce1fac3f688c7116a20ec3e193790b82176c2eb901d206e4e1c77982732713072c077538781fa3b0c01f846907c14de610c8feb00de40447c593e70fe620ac4278601078e4de481e84df07f14de610c8feb00de40447fe8f8b27ce1fa44628805000e102481a86050c4e4de4779827326ff1a7c9bec3b505454de60038409206a181431382191fd601bc8088ffd1f164f9c3f488c5100a17dc72993578d3e03f476183b505460a9413a825527be) (ReplayFast.packedGroup 6 0x3bcc07e8ec30076048208cc3c702320fe295cc4d725714d96008804d079a0774002820904ea09cc81c8ef326ca4ba436085a707d603f49cdc4570901496699c8ad50fde22943e6815109ae1c443c2853889e3082c81993a71fd63cfc81384f124b23e2a985c60b2615496600285f3078e4ddc7fe903d24b240ec2e292b3207e40e43b683f510561fcc99c936505ce1a7c388861b09ae4f344485259a6ee40f400285f3098a1b5480e85c70086496417392b320724ba481f52b383ba4aca92cc0050b8e0f1c99c92590fd513c679f903303ba00142f98ffd09e240ec2e28719207a0c0c27b8711273640e4959c2750d524aca9dad2b10c3513c681980050be60f1c262901d0b8e010c9e58ffd03ba00142f984d7276a4e2c10482e70dfa09d427853b5800a4eb62f99358a74f082c9bfc22100214d5e99a80eea62b17cc3cf420b84164d5a966c72b2065166e00285f32599082e8088005204e082c207859b2039082e8088005204e17cc9bf8f8b262a3fac0ee8721207a4d6410582e709ee00449c7c1a1003d4c569bf8f8b202200142cfc83b000a185c27b93150c26167a9bfc01126fe4e3c77981cb014e2a02004c0090c354e3e9c38010a6ff028c00853758aaa14329b7c2ff003d4dae22b8492a6c7132c80e5303878e4c0a9afc613060249329abc75720654d2e0ee827d04114d1e262901c87bf0f141ef534583ba082a008c0111ff94cf62648f3ea65b17cc967530b8eda1c3297ac18f01214ae63b087109ca701fc0f0830925e9167e002872726dd0fd64278005012717cc9624011a572394c008809309ae167c81380050c2e08cc1fa8f8b0a024c2c00243f5800a10c40c08091000a4c2c26b859f204e020c00284310f7220ac1fa923d04de229c44c8615000a1c9481d903f0daa4ba438790390ec217bc354867b256b165430d43f587ea00123abd2b50009167e0028431078e17cc03183f70322167a1fac3012615024e95c83f5000a394c00884310c2e08cc041932d1f160bfc3ab882b0f724e8479f8035031a024a999c035031a023a3abc75700094cb604180050862060404887b910561d5e3ab930b8e3e40f23abc8a70ead0fd60028e530022143c30b9027089e4ae41198063000a17cc1e3843126163cfc0c683f4a6170014218930b268e3e2c03f82ff24ad4c2e03180050be60f1c218816f0336167c7c5930389b60fda95cc00500224ad63959010a06b18543068feb207222ce0ee935e90f30f142e383de90d713842a6886b117a21e2422c5f5120520ee390903c9017171c2f786a90c35004600890328f974eec81e459b8e4e4ad2009c035030a023a008c0050c2e08dc11980111f16068c17f801309ea007a009c0050c2e08dc0088f8b0466394c009902687eb167c1fa401380c6001420e85f3078e0bfc03f80130b36135c1fb8845118a1ebc0c28f3f011a00e49c6459b834605a4089859a8027018c002841d0be60f1c17f81a30b3e4f4a008ce5302f2394c02f80050c2e08dc11980110812004c0418435203a0f142e38039011e1ec43dc88c7105620ec44c88a707ba11843e5903d09e61d5a3e5c005086a40742e384090be2186c38c869f0d5e1aa481f903b206e40e43dbc5df0c5e1d44332475783c2001418092f50e2209bc34d8761207217bc3548680802700442048e5300be001430b82370466409c1e385f30b3e4d141fb903d09ae184c18080128b971ee4981861a8023394c0028617046e08cc00882e70eae409c1e780830c2a48f4203857709ae13cc81e87a10b963cfc01a810d0f6e10a480e8005098a1c6481d47c1a6061ee23dbc05f011e1ebc46287cb267e03e477945cb800a06a42e586fb15e51e8634d926a8eaf017c00283c70be610742cf934507ee40f426b861300274934388903b0b8a004c79f8035011e1ee4415903f11321db430d86a92071167e002841d0b3d1d4e357861a8027001420e83c7098e18a480e803900251b4e0a9808e8023017c0088f3f006a04343699027079e020c30a840709ae05443e688a50f6a0222369c0111e7e043401a805f000a107404787b10983231c3e38122802306a40089027010618541e7840709e6130481e45cb88524e32260c00509371c64055c4c92075004602f8005078e10745668301207a167c9a24007821a05dc0a84005a06a126c9f586d300c2077481a80110c0e0f3c00384091ade00147c5808126aa101c2609333207a15dc27d90330bfe109c80e85db25723cfc7fe818d0ea6498c1044005800a0b9c3698061206a004430383cf000e10246b782ef207a172c8198427030240742ed81830d3e3ff4055801700fa0fac77982730f421d5c1e78713249a1c4436c84d10af64ae23d0c47908ee3b0c9a59037011209543db82a110fa202a055d0350022001c00286d305de40f42e59033084e40747fe81830bb60604173806103ba181c1e784091ade101c260857709f24ae479f810d0ea602243d887b7118e21f43d087f1041216742fd8015207202ac247868f090a3bcc387933d0b7a1f023a9c6d3274e00422e5c00505ce1b4c03081dd206a00443038007081218c4279807d0e261c4477985a70c4e1a7c3478ffd0ea640e413985fb041100160088007206a3ff400285db203a109c81985cb1f16227604093328b9740d47fe80050bb6407401c86d300c2077400885cb00fa)))) (q (q (ReplayFast.packedGroup 6 0x1cdc93848278e7a49ea412c56b24e5207e2ed929a8e9f1cdc3a741ed83b607b20f8c1db03e10f661e283d887b70f141ed43e1878a0f820e6c1b9039908160ee820487ef0f1c1fb420983ba0822103c1dd040d1d9639c87648ed71ce43b547678e721d9a3b1c7390ec5205e39b92268e971cdc3a543f9878e0fe23a6c7370e991da639c87689023109417d40af906e02ba3f9c837103d1de644487788fd3222444347db911221623e2c82b0f891ee641587b8802b21f400a47cd90fa2132316c8af0c591f2e45788568f8f22bc42847c3917a20423bac8cd0ee91d7e466875e8f7b233442a454d91b215323ddc8d9102d1ede45a88608f4b22d43ed47a1918e1ef2316c89b0c59168644785a08ef722342d0454d90ea15323bcc87b0a991dd643b854c869f209c1a7475f904a0d3a057c7bb015d00563d280148ebb16d4333475b8a4a4c922d7c0810b5d1d66037938a86270f3c189430788360c1a3abc1df262d1b763a092ca8d031cfc98f467f80de4b1a325c73f0eb918ee3a086dc848f078c12345f78e7e1dd22cfc73f0ef113f639f877a83fb077c0fe44c38e8618ea25ec73d0eb5126e39e8758880f0f3c20342b583ca0ad21fac73d0ebd0fae1e683ea87bb15ec3d0426d8c224d52105c3a724ed0696041923c80770f34928401180d201bc774400786be0d6c1864005800a409c01d806f1fd6001c008822104164042002c011000e01cc0028d6f079e09b40b781a5206602ac21e84f50a7240f41ee84070ae617c438c8feb0c1a40ec0ee9039097a156c2438ef300ce09f47fe86a904124f1c3f681cf26ad0f7600880070442404430a826d079e01cc20384f527b509b61e78011000e01cc00286171ade09b40d29033034202ac27a8539207a101c2b985f10e32168c2d686150c1a40fc81d8feb207212f42ad848708ae3bcc033827d1ffa1aa481a87f30fd220ac46288a7100a19fc1508b0104921b1c3c5866c84db004421e9033034b001c002872b0e3e1c94808903d20760546280925e800f001c80880111f1600140d2806d02a2409a134c26906aa09b20d2c03b0022001c808800502a305441fa903282a3001c3ab400f8d261b1a003c01104423e2c7f5849b206605f47c58feb0b3e126c819806b007600142fa8011000e102421c901d0b8e3ff495990390c1a1c7c392903d207640fc36a876d0985001e24d9033002201ac01d83cf000a17d46b783dd001e069479f810d1ffa0544779800705de40f418984fd09f2192a003c06b03ba001c994932e82a301ac0ee8273267e4ca4104400f802201ac01d83cf1ade003c177903d062613f427c8ffd02a2192c7794151800a01ac2fa81dd04e617dc104400f80d600ec24d903307ba004403b83cf000a4ce47fe87ef114a1f3400381511e7e042c024800f1de6123c07980f9207200bc13a88f089370044002806b007602ac81e849b0e3240ec0b8933c89370044035803b015640f417780051ffa4ce43f987ef1056229445387cd0cfe0544086849b1e7d19fe0028011015640f421e8077079e17d426b84070c1a40e435482750df21a022cfc0052022167c96643dd879e0f74008459f9f163fac808800500d600ec00883f5815620ea1eec4d709ba0c4c81e42fb808621e2090c43d023301dc1e7860d2676101c27484850ab502ae21e83cf09e60c4a01dc005204e02ac01d8419081e40cc80e84c520761c9c38c87cb202100ee05590270022001401d9011024240cc38f8725207a40ec81f822106061b5408c8fea82433ff4055803b20220bec79f8121000a409c2f983c707ea40f438c903f2076131480e80430b3e3fac959929d2072231441c889107ba1d4c30d8461206e1a7c3db459f807619fa1fac121007640440558005204e17cc008822109ee0c0c7f5871125664e7201dc0ab0076001481385f30646082c7f593592715082e002872b0b3e40ca055c03b1f164f847fe9027000a02ac20c840f271a40ca055cf8b000a02ac7f5820b0b8a171c9b1903a8417409c002803b0be60f1c1fa882b0fe64e2c0a483f7109a21f444b87c3207d02ae008820b000a1cac05590328cff4dfc80846298bc24d822cdc8090545048600285c50b8e4d1c81d403ba04e0044002803b20661064395871f0e4a404481e903b207e088436a8feb0cfe046201dc03b204e0014090840f2719048601d8629204e04847f580ab20220bec7c5903f0b3623144488ffd0f8700142f992b30c3640e434f93728cf720ac3f944f18eda1c4217dc011000a01cc264903b0e3240f418184f7274104860088121041708848084121807602ae0028727015500ee00290271e7e082c9d38feb0076106438f8725207a40ec81f86d50232001420c85f3078e0b9c1818f8b09b6001c9a483f68233001497490391ffa07742f983c70d5209d495982090b2a1fcc415884f114e0fdc95c867a80774e9c7f5820b204e001481984f10812103c80e86191ffa001400884c5207640fc38c903d009a0f340d58f3f1ade4eec7c5810d00760b9c17d93390fde22943e68151029a135c29c84bb0b0e156c08e81cb1de601c405c802f0b7a16cc48d87850e1900ee79f810d002206ac00285f3078e49649b287eb0fe61fa43f688c71056231445a87c7109e20143e1803b04ea40e43b693990e2100ee79f810d002206ac00285f305460eb41a182b70232) (ReplayFast.packedGroup 6 0x410c77a927308263bc2446c0751112089444640ad815a001400890132579219613986b101de12ac3e28864a02701dc443840724a640fc2f690390faf072c81e40ad800a0044051901324e249a496580970fae104c05647d7876a072c0bd806524ee3fa40eb82e904e61f5c8fb8204a02701dc18988870622494c81f901305d205ec0e58a7ca6634c7c776532f86f20712992c069264a3e02995c5c107d53e367c68f850e563e3a994cf8100ce3e24992cec31f054c7e174937aa5c7072c9715317800a18a41f586c708f2033424c802f0a9e15ec08e82b103962dbc5a88b7316ee40ec37f9008a5c73e347c7871f1f2d4b363618626a5973ffc2098ffa8a1718142855013a02a10ac80952c78562047295ec22d11193e1e7c4840b1f0d4ae67c784211f0d4ace9b683f6a56315442c5529d8f6e20f294dc1cb0b062dc293dcf85201e404c2c184db196149de2c19028a4e701dc4435271a01e104c80952699f1a104c7c4525f9ad6156a92ccf8f082a3e22929cf8d08563e3a928c1cb1f0148f60e58f84a44f119494651ed80e60592827cef108163bba80fc60120790046008801900e6059404f80109ffb48ac9054f43a562482a466d20b0b8e010c44988a5a46e0f7a431d02b1de23fa47fd88cd0bea21148fb88910c36482c2e1901b0c5240b2423c355038900460398011110e211c0028225045a3f947768ff7201e019c76184130816404c80681a10bb60fac98e85af8ae614e217dc5130a3e2baa008c84700e6001445281a102ca044c7a181050b5e00441108eed202a3fdc7fe900e8023001429c857d05f6004477b8ef11dd21acc79d867e8023218c256885d23ee4a2c008902b0cfe3fba008c8451fd20044049484580ce2112457c5f50411218e46686b31fde22bc9bd42fb9fc63fec33f82fb1e7516be0b2811b0226001420388890b5e41142f685a30a7215f42b9849908ae163c1f584d3203e3bac77b8eef2076482c2568863112d407e2be8231209e40ec25687b7112a47b4905901f1fdd482e2e3861aa3db407c7f3504fa0023f8c80280670d4e09f425682090cf62192822c60d080d3d0e03988a503420594089810b108e001408290451e860884825d015082a403a7a1c005205e40848248f43046140be77b84151de13d0e817841500223fbc7a18601207a09cc10493c70fd61fb40e79253266a4ea4091502fa056108480d84c5277640bc38c9030a043412446686b31fd6102c3149020a0933fec20a9000a08b059408d8113000a101c44485af0bda168c30682310a7215cc24c84570b1e0fac2698f3f207640dc80f90419dee108477750379fde10847f3501f80ce09cc81e93c7039e007c17e833105221bc43c58ab29e7f40042108ff8914b211c81b88a49e7b17cc35992c51e774ab425648a580e6028c0b28113000a3cf479f82212026229479d4f3d800a40a44528f3c9e7f0014446901f1e7e22962c18189114940de4238073000a101c13688890bda183493f9037033e05940899045209640ec82790411dea412476f504f9fda412479b504b9ffe3ce4824c58303122bb2822d039207640fc82090439dea10ac77b504180ce09cc81e93c7039e074c00f8ab105fa0a4281fcfed08563fba81ec06704e6082499b80eea0771acc3559048a0733ffc2159000a06f404c80c871f202940d69b48758a0674cdc102502788ca4a0280fc0111dea3ffc7618feca03b01a47614d6f9ade19fa808c5e107d53ff6034891b8be61acc48d4feb8d661ac48234f8b8a9e155424a4f41819200ba79fc0111e723b7c7618f369de709cc9e34ec58f220f02056c3171ffe3bd41da80ac81d703ac99b8208911b2234814841520813b0e33f860104e635be427867b0411229e35893c6911f223c814840b203d223e20f84132035211e039800501460594089811b114e041444782251112211c0c38f411e723b7c7a18f3d00d21acc2f9841512374b1442487b711b312b4463c57d0a71211e03988890432183c112816502260c5c00288c715d6211c347869315e6394c46c8adb07821e4429c86f9208923661da90010e424022423c31715de233417d83b50d661ac456d8f43209e411c31787730776479c1bb8755157a199c16385df20950bee79c8eeb200201a435685f3258a400c4238629246e0bec7fc48cd9ff61acc81548c7800a231c3498e53119a10542059041209a4084262871d2095233681587212061231e18b88cd082a102c8008f432082408431484c5208e0b8c82586b1118d233618b90291ff640ac79e86b30842406c26282e3205e231e1638ac4911f0c5c11888870432180c44788c50c4e207c2ec84d2918b1b0c45ed3210a7122d62b9931c911f0c5c44783b51ffd22be173801e914f00142c181930a1e49fc57f851715d92296287800524fe223457640ad9ffe08c47f6888704e6019c8148601278e082435887ed0fe2410c99a87cd01d64b14056840b1d8a18a480f489b914619f2447cfff1dea00141188fed110e09cc03382192052180c30093c70d3e1ac482185d70c4d223621584132055222630a8406910f181c20340e981d21e8a43ec60b270121ee30992e290f3017c95e487780c24cc243ac73723d921862fa92b28ea7170c3a9485980de4caa42bc37324152156030890290a30f349a8484d80de4dda41dc06f27cd20de0ed92689057)) (q (ReplayFast.packedGroup 6 0x1ac17493449f1307642e38bc58b8a459426291ca90bb055c08e41d983b2404c82845099f1246e20ecd1b921d2079c0ec885d01fa46a476e8269007a09445e2918b0826142422291c10b921acc41b85f31f1f493c449861a8a1346e442e91a903b203f40f3826921d23b741288bc52316104c2c180710a122f1c7ef80a3208206247be875b26112f1621c848f207e43a48d491c70d564704363842b179121768d48ff51fbe3ccc0ec91b90b0646e442e80671fd921765e2807310ba412c8e0485da37243a421586b3095a21748fb88451f1d412e8dc90e91c3e229c22b9049110e462c209901d2029412625892fa9feb3ccc0ec91b9028601948d48583178a41248e0904b0826462c7fa9272a09749fc94d504983b23ccc03291a92372160c5e281cb02fa10ac0518a80978b43a42048439088a462c79e91c08a13050c8dc918b0a12136c2098bc4a08346a454b842b238240fe9cd88a69fd3153c2c547d9a2ca079c8748edd04d2120c1288465153107668b291b921d23fa476e80fd1e6646a420f8583207e44ac82087d903b1410e42187a703e1410602285d5114940fe8b291b92352107c81f8221212140fe87485af207308b48e041d9876a064c0ec4fe9a1d201142ea825103de1f9442083df1fd246e281bc06f0c0222ca809d013237140ce03382730bea4f1a817c6b323513e3e7c79090a057486c3b44f8f84423e3a813c4b502393fb68488221044a3fb2810c4db08260fda80fc60325993e4613a8f91231540561129090a027089c1158fec824b1f8c3e48124a01f17540f7922f07bd3fd62bb92649fe715dc9dc4ff1a49e0c740f84fef898e45927f6cf8f238120fe41f83de9fd3107c8d44fe58992472a7cbc72b23713e4e1bf81c49f23123c8e34f8f8e5644aa7c6c04507bd16be2fa85ae9f131c948e54efd85fe3bf40d24f87881210bc44391c09f0b1d7c7c0c81905e9003e30b91a9034a09bc1ee90e9001e1acc15184ad075a15f43cd4f4380c24cca79fc79d0f260ee43be48a38c0201bc13a8d6e909317cc20a92c510924a2c3db889111450a1e143860f24913bf6106801e807f3ff401f414d821a05d40a64efb80da4c0a77cc61324c10986130863301653bde1cf83bc9deb1acc35390049de30acc36e40ef848a16fa076c0ef001603b20cfc19f26dd3bb613c867c816702cc1234ee980ca4e22773c72b1fed3b7e1da8ef29d87118c940491ba53a12a246cc3a706c9226e0399308913315cc3374011814e00423e2c8c7200916be42286b31e85002696286a700110c4e945867e815b1b6438940118b5e001405180ad06260044773807511123bc411282211dee3bac3598eeb1dda05ec1da8aeb15de2b6c26d8ec50a723bd22d7c313044a001400880a3015a0c4c2d780751112088446c800500ca226c3e2889902f6246c80a489b91363fda46cc89b201d00fe01f9026918f1b5498545af9f1e01d44448f890be601a496288490f6e08847c68f830d662362189c5af062649cc7788ee900223b9c056822d266116be18980ad014600442d748c582f63fda2d7c22d118a4c94463822d1fca49442d748c780d23b0c98f8ff6918b08b4939900f1f12226e0e585af82f62a02189c5af06263ba2431d34526d20fda189cef71dd6001400880ad0d6617d477380a1012e0c4c778867f10924a2c3db88910952482c30d846126563bba189c5f500d60c4c8228efd1df24d3413a88610fda165444d45af8b5e02b4051801110c5228e254861b08c24caa431c0052652019408281cb10c62a041188b6f02924dec5a88fef1fc60cd42f986b316be4b140ea8f3a9133001493f817b24f521667ff84dd20111f160e58a808b5f001400880ad00ee411420385ed0b5e0194189885911463fbc7f892511fce3f8c353827901de482c3e2889891471f5c0329009200a0bbc13e81cb118d21660028011015a216403b9045080e17b42d781050142168c2d98313079e131c98b4859802202b403b84070bda0c4c051927f25c62a045b78b710a2a3fb481e8ffe8b5f3e3c7c08f9300ce09f435382090fda47dc4518891256a19f2056c0050b5e02b477480751112089481740ad802216bc7738005014602b477d9273209e131c76f810d1de208b4776817510b23bf43028219118a207a77dd02f1dee410418984c51dfa1c6477d45af8b5e08942d78075015a028c0088221000a2224824904b24b204140bd81cb076a408429c8a891d8a29fa79bc3510629229e02688658bb60faa2d7c005002216bc79f822d014602b408288a710ca3fa47f29251081605ec7f384c5098e3fcc1718f37058e29ea432cf3f045a16bc0088865201e3fdc91e901e90cb001400885af1e7e08b405180ad020a229c05082e900ca072c43288c704e63fec2058ff8918f40cc0774865839605ec17480650bb6131c31483eb08c22194300883b207a1fbc79c82e5021a0532453cf891f0a3e1c7c08f8300d218043148273076a229c7c8486580ca3fec463902d039621927cac5510b1d3cfe2d780051e7e004492c90490fae17d4300902a9e7f3fa420a8fee81d709cc07545af800a004405680770626221c82284070bda3e542d185af206e3fbc7fa84c50e323fca2d7c0ad000a16bc3eb8f3e8b5f028c02683eb08ae16bc24c4f95a5723e3c7cb84c50e323e52446c887046102b6002888d015a) (q (ReplayFast.packedGroup 6 0x43a213bc1d923821cac138403f8cf23f7c2cb80af1dba471c0ec91c10bde0484759827700b6018403190910122462c8d486a7007e459491e84f5086a222213bc59704ed2f16019808c8cf3165c0908eb3015e3b74019805f269e1ebc8fb867920a20484759805f238e07648e08bc523721cac895821b21d222cc8484bc5a682225c0ec91c1238e16543d1c597238e07648e085ef0c36482c5e2467da58a462a33cc1211d66017c2cb80af1dba471c0ec91c10b9246a401985ef0d4e172e2e5808c8b33048422a8eb28b2f048475981d908aa4702276c4ed09d2156a057c1d92382048475980af08ab10bc8d44125824a07c2057d1c703b247042f781211d6602bc82885c908aa43a4354861b112e4d04048445583b2470405790510b92471c2f7845504ee4d0444b861b0b2b1aa4874445582de3ba48c581211d66017c0308fdf212206440c791b9225613d477e42779f2204840468eb2815f3e440908eb3015e3ccc02e808d015e3ccc8e381d9238217bc3d793411142225c87486a90c36165477640af80a23ba48c583cf03be01f4058802f01ce49dc7c880bf02423acc70f91a921d202bc02f8fdf02361b42057d1c703b2470435385ef02423acc7be818501224d0444b861b0b32165c2ca87b30f6e1ebc45087b10216387405787a284e3086c89540af8cfa12a4256867904ee09c422a85810ece02bc471527780a2077c7c88ee923160f3c8e381d9238217bc0908eb324ee3ccc058807d005e044c7ef805f011a4d0444b91a90d4e482c30d91650b8a4a7626591caa4ef01447c890e902423acc02e91c703b247042f786a904f202343d993411012225c150920b0c3609248b285c50eae0b6c8e54fe584fa22ba7c8d1a903b247040908eb3006e414401c9165006a3df426591cb0b8a3ba48c591c70bde1a9c30d88950f6e12a42568461007610d42c191b89dd3471c0ec91c10bde048475983ed00c64b640188039006a45947be91a90d4e002442485c51fca113a284c4cb0a1100262f7800883b33ba48c581d91f21489e111912a9f23471c774918b21d23e4445190909f23471c774918b0bf20484759821f25a241427c3c03925b13ba677481211d6646a47c3800100be01847ef9091113a3e448dc842d01221ec494e923722ca4ad48d481211d6622748dc842d03c201f41e7922725563b747be80b127053e1e77491a900fa04847598e1f24ee3e1c21691b9257313a43685277a38e43a40908eb324ee3df401a901d01121ebc8fb88b321221ec491b8ee9253a459495592b5843e4142955c1211d6600d42ea83dea53b01f470f8437110e121c82452779dd246a403e81211d66387c7f79277006e00e4019905122ca3b7421b803b110e11e48244fef82423acc21684231fde46e293bd0e9238e46a435581211d6602343d887af0f6648dc8fb87b7253a49dc76e529da53a015402b9051244e459294ec4a908c211948b2927d8bb616ba93bd1c721d222cc84881e11dd201f41e780b1009e00bc08b8e1f0da3121c36848b38bf622ca774d0e9238e04847598f3324ee44ac77491f724fa088c84852818f6e1eca774d27722564a040908eb300ba1ebc046808902423acc0ec918b203a3df47749165098e4a6c8dc4ee983b2462c0908eb3084e46e444e8ee8a503048475980370452414293bc1211d6643a48e39277000600e401a91651efa131c8dc819525021ebc048929b885a46a2940c1211d6609e402e93e8a4fb17ec42a5259858a496293dc5d90c4d49de87491c704f20484759805d24e21ecc404937d0d5646a2938c1211d660234044819502fe062c8dc8fdf1efa2274263918b08224592934c5d52519498609092ab1d6549662e981f0a44f175491352538bf200cc96c525185560c3a91ec191237140fe2fd806104fa023481cd2bb041140be7c4808ea03b04847598173031a3f7c44e91b89f2304847598223113a44ac0ca91b89f1322943d84ee982f23f7a2d7c43707d507660908eb30357105c8d4412183b216bc7c8918b00ee048489581ab235208b48e090e9205e088484885f51f1203f4799884523ee224430d842122ca13148e587ed266a1fac927806704e6089c82880eb1dd2000c7ef81f109ea0b249848f7c9f23048489590390b5e048489590e9044203f484891a91e66105480e47d98d66105430d45af9dba048489590e9044e08b41109051238242442e482510bea41043ee87e1249e47dc4048893108a3ccc8d486b30c360a8420a8f90824346a42d790e90456089405190512122048479980fd1dba09a412883b5207e459424187d908ca2ee4191832917422ebc915c39f23cd40fe0ec84c7038504868d481d90b5e0484874806704e640f41da81cb278e3f7c81f889d0bb6462c8b2840b2039413e0e58b4ea0974cd477445afa38216bc8d45015a51a48ac30d45afa02a41442d7821d212116be87481d90e4e472c262916502421084359803f1dba16bc07e8f32a02b048487481d90e4e472c262916508421acc9058893249e49f42648f7c8243076470f9015238217bc2f991c70242462a80ac1d921d2405411290910c0217ec8c591c7113a123c7ef8f3300d60ba41398204a02b1fb499a901503b243a430085fb2316471c44e848f1fbe3ccc1398ee8a08300f412881eea07f076422390e90d56471c809d01f239d3fd626b83f89fdb) (ReplayFast.packedGroup 6 0x196e00a877a8ca3196c32885bea6c315ac967535b8df24d661c88766a6af2d449aac39f077d4d4619d83c0a69f0cd45a8534d916e1cca9a4c0f905114d1e19d8b40a67f1b8c97d52778f2249da99ec33507754cee8f493378ace3e22998cc89073a4b3a06bc0d726614cd611e80f90d360ea414753338cea1da2998c0cb005d4cae07980bca65307d411753258b22162c2ba8794a427484c3a5531f8ade3e22720c3b7240e1d32235ce4108d54c5e17a92ed0ecd4c0e06f8108a5f70aa495ec37125791f4e1ca856d02961bf40e682f510361f4a971c5e507d54b462b78f7c8e5f1bec3b390130e5d4b3e37c8766a59b27dc0e98a24a597232440b52bd859e1f0c467874aa56b07d416f52ab8962141294ec0db24514a6e06d81c0a4ef14cc2c8527381ce49c60518106a4c3028c084523d8a5a49fa919c53324fd489e33a88a8a447234c8f8c7e90b09473e32f80df04d5472e37d82f4915322a43b451c7899212f28e0c79126411e8e1c187a2a3734c6412c4fdf8e721bfc1548fdea3530e6c1ce8b2e9d671be4759518ba4460b3a8b2c8db2257232c40b50e987760d6c133509187461e241df505182820712820d21b0e95407639890138f5223727f7d21b1f113f7e978876a9f370e841df4f978dfe1d9a7c8c14905e93e261cb8f7d8df61d9a2c6c54f099915c62b8858c9e670d041e04efd8f123bb61d1923a8b1b14942c64edd883a065a759d21b0ecd396e43688e09c831f6c4694e1f8dc6387646787a90e69218e46887cb08e11e8e06d81c68483090433246d7841a0a22369c6d30dae01bc0368e408daf1b4c72d806b1c891b4e02f806100c63e6a248c5d5208106660cc9308891710fc939412180ba022201fc07923e1003e007803f02423acc70f84910912122c01c803522ca4c4c7be448b8da600fc007848f2316048475991a9082e122c04646d3807e003c247918b02423acc8d484170912124424585091c3e1ec43d7924f251619fc96290910b26078403d821f044643a4828912b208200dc0f88edd058602c47be804f241e156c08b802e8b5f01e408992548b3b1804104448b807e003c090848b1d651426007803f02423acc284848b80c6122a284c00f007e142424542b5822a0ad2284c1211d66167401c9165006a3df48e084c70a1116760908eb3238210742f992608b3316541b2428780f60a1a27dc60125a1122e247918a88ab1b4c9ad41ab80a20422086c4d705ce218a074c82300af2034167400f82423acc0748f3300ba015c8b28039011a1ec491b83df01d204847598f3300ba015c8b28039011a1ebc8fb800f2122164c08640e982423acc02b9165084646a202bc0e900ae131c8dc414d90461fd412d405781d246a47f7805702424e14759405780ae06ac8e040578f5e4a2c0a68edd01d2015c0079091007e387c2ed91a91fde19fc8c585af08f2122c98941ab81d21c9494e414d81d205348e084cb239606ac39291b88357131c074414d82423acc01980e9001e424426391b9029a462c300841b25b105362ed80e900ae16bc22b80e90bb6015c2d780bf090103a6007909102423acc799805d007e387c7be8035035644ac0c580890f6203a491b8fdf029a164c30085f523164704040889d237211548b28437208a122c24284fb0ab5115601a8598829b3ccc0908eb300ba003c8488f7d006a06ac895818b01121ebc8fb810d920643a2074c7af277e47dc3d881dd1fda0ba4086859d040a03a40a641ab9efa06ac8e0845521d119f691984e488ab003c84881211d6600d4799805d108a1fc49a08455011906ae0908eb3006a003c8488f3300ba19f480e918b0c0243a448187f1268206ac046467d82423acc01a8f3300ba0224007909102423acc1149051006a3ccc02e87b10f5e48dc8fb90e9120619e42c986012396462c2ec86d723724a6c33e46d7807e10ec809467d82423acc01a803f07be459421b9012831b10241ef400f801e47040c692268cf3174c164808904e31f7c0f8418d82423acc0c7800f23820484759867920a200dc799805d24e21ec492792592396176491b818d007e183c13882c31efa189c20484cb22ca17547c64679801e087c8e04599884e0f7a260c6d7056909c60908eb3006e017404487b1249e49648e585d90f5e4a2c0f885930baa459431381211d66017421b84090cf9003e2cc81211d663ccc02e800f0f464592007c03f04e2462c04181211d663ccc02e8e1f001d09c60908eb3083a17cc13891b90cf213048b246798be60484759841d1f0d09c60908eb3083a17cc799805d259e09c20c6c1211d663ccc02e869f0cf238740c6918b0c6e414410d912b1f2e048475985f3083a13060908eb3098e3df401a92d8831b387401f8e1f0106003e00791b9086a22242429048801f38742cc81211d6609c43d887b310121edc3958725239e44ac8e5821b20a200dc2658f7d031a13040868fdf05fe003a138c1211d6602340488037032a09c48284ee98b92410270ec1211d66459421487a38072171c7c4808c8cf300fc8e086c3239d18de2f9841d006e17242e54597848e0d922cac637048d076601b808c815f00e4047403fa38e07648e080af1dba165c01f905121d209de2e485ef0d523e3c820403fa38e07648e0859504ee46e401f9341112e1e8a13bc03f0f5e47dc8e381211d6609dc84880611166))))) (q (q (q (ReplayFast.packedGroup 6 0xeec18b83350676319c99f8c3696ef0de40e3938d195232e45e38379017e0e8c5bb9385196d2dde1d183730ac21d3446488d10f761fec9c18c0707760f7434d80f9062e1bcc14881ff0602318c1ca814505f12c6e1bc8a9716362bb42b4938d15d21914251855d19662bc41b9874d11a2234c3e587e90b0a0bec0e381c5017e047c2388b7708a62bcc39f904899674e3457484a3152e19141bc9229038a047c5bb938915e52dde2b48a9703721ce41ce8b6f15560e841dd831716ee0cd419d8acd157a3df41b782a911b6238c414880f0597092c1654b77952e2dbc55583a107760c5c05f88a90ce203e41478291047207fc5bb833515992dde7be86fb11b623743fb881b04b60d141794b6f852e489a58dca9706f2071458d8b6f15e11b6e36d82b496370de49c68ae90ac24244579856f16352dce39890130ecd2d468f581cc965f1e8c0918b2f06f207145a88b6f8f1e4db25a8d38d23822f246558cbb0c8e15845a88efd19792d4665d8373073a15bc3a688c923d21d9c37c875b19652cbe5978cb515da2f1c1bc938d029e32a465c856f16a232dc1b986470ac21d3446491e91f1222ec6314b5186f2053c65c839d0e7206e43c684bd1f360f041df81c5180e0c5c16b839f047630d4631836f0df605141548f84965f06e42b481d1152e2bbc1bc814f15e61ce41ce938d15d2157458d8af10f1a12f47cd83c1077e071455582d7073e08ec55e8acd06de3df415492f09637191c1b983790e9a23248f48f89159a22ee1cf933c8ef7208c3fa82588ae318f4321864524720374656412382462d7c5978b730ae20c5c3bd4571965e2dcc0918b5f0ae22a0458d8b7106822dbc3c38b770ace22ec46491e91f122d445bac39f27a122ee5978b7302462d7c45d8b750ae22c6c5b8855f102e480a5b7c12316be15c49b74b1ba4ee2a022b8cb2f16e6048c5af85710ef71dec7628b708ef72cbc5b987a3163622ec5ba837302462d7c2af939116da0de4323814f07762ddc1cf85670e9a3fbc5a8457182462d7c9a7812316be2cbc5b985710f462c6c45d8b7506e62dbc9a393a30dc60aa43bd4b6f8de61bf437d8b6f16ee15e41d187870b3d15c628f851b16e22dbc3c88570965f1e8c58d88bb16ea048c5af8b2f268e0c5c32183730dc61d2446787c3066a2d44906d20d2747047c99753a188e2150c2c24b2f91762dd43d18b1b0c860dcc0918b5f27460eec1d0839f07462d445bb8b2f11b6232c9d0874c965f1bec59751a981f21b5a597cb2f23524ede33a8764a74f083414553a382460de45af53a18ac2071c06e8b6c968323443fd93829177048c5af87a316360dec45d836f20a22d029cec78d07814e662f385e307e922ee45d939182462d7c9c6c0dd24614e2e37d82a90eca236c46e880f0f520b3c0c487309177048c5b688bb16e22d7c8f0c78f264122ee45d888111b6048c5af837b0f46477482881c5150247845bb938987464e163c183bea3c315741bd856723c22cbc7cd878d16e6147c2518584a3c32d041bd8b1b04de0e6c8f084bd09923df428f832916a20cd488f4f7d8ace3df28f0cb2f0f1a1e0c5b98b770c8a128c14b86750ace46a445448bb8f462c6c9ab812316be1fdc3de91e10f1e1e343c18b7116e62ddc2ae8645094611bc23883d508a6151c9c18b2f11762dc42b3812316be0dec39e91dd20920bec5b785390b0a1be4266887f0a9e03e48f48867104a138433883ed093922ee0918b5f0f1e2dc43c18b770ace0dec39e86df038a04dc824905115020bec5b78b410b0a1be419488bb11054e0e11d829704b54dbe7998a80a3c3048c5af837b097a048c5af837b23c14d5e05f9228a3c31b7c407812316be0f0418b81c5023e0b5c5a082cf05524d5a4a1c6470ac21d3a3d6c38724710ebe2b0882a83d7115c23e41e986d607a441783b706920d1c12d82cf0f861fe20f4c7f7101e4dba091c94316e21eb40b787a316360dac09b91dd2406070c1c38327017e03745ba8b6d0abe205c37186471192233c46887c30ff61f2c8f08295075e2cbc05182cd04ba079c0f481eb02460aa45a8820d107f0ce411741238e6e208c95e854b037611cc41f8122859b0d3412582cca3c30dac8f09208a7030dac14d8857069248229bfc3b7068e0b3a895c69301f212624a1d2330f5b1e8c54081d516e21eb45ba912b12854dbe12d834d059d250e1c381c515024dbc4a153778bbe4e8a4a1cb1b245203745b68b730c8a0e1c06a80c9017e0dac4a3894326421e045bb832b07220edc41787f704b608ec59780f9020e025c9b9d2f9005d4dbe3c5936d897a13242c8512b875a1eb45ba8a8103aa2dc43d18b1b05364a24759c78b26411eb654081d516e21e8c58d87ad16ee0e448958295165e3acc58d536583ce08ca759d365128e250c3ad8b6f0ad64b3c06e8b6d1d6620aa9b2c947128615845b680dd259f070c0848105027e04c404b93e4a2571eb45bb839106d644ac29d856116da1d6c06e8b6f038e0dfc5a08325076e20b48f492cea2571eb45bb839106d64d941bf8b41064a0edc895882ea6cb1eb45bb839106d6071c06e8b6d1056235441a832b076d1eb61b593910f0a2dcc195829b0c861eb43a486e316824d8e1bf90508f5b0dac46788d111aa1f0c3fd8835076e0d241a3825b017e071c0e1837f023e2d0437182ce8ef70b3c39887ad1185) (ReplayFast.packedGroup 6 0xb3c04b834723d516462c785910aa22bb6263847e905713c4091824d095e097c990812309e22bb4644856f073a09343d18bb7095e097c654878b190e158441588c923d21d9c37c875b190132a62788aed0f2a48a406a80c9070e27dc4f992f9005e321607b8c35812e041a576c46115da13c4091824d0f462edc257825f186a1e043c2866b25124d8c3c08c8715b630a4371832924fe1e0464386470ac220ac46787a90a1e1cd48d386b321cd318e95d9344986b048c278824d095e4c8412f4c07870e12f2576d36309e21e8c5db8c2906de1b7c091824d15b612bc12f832915da037463f8c07190e250c3ad88c9190247a42b6851b186a32149c99330986b1b7c63f8c87128623443fd88cf0f521d6c6408647017e4e0c3988bf70de61be41ee8c88980f13c4091824d095e097c5e3c83f1f09218e2b0886312852d461ce8b5095db13c41268123095e097c0e1883f899249fa257c1d103a62b6a12fcc83039e2bb2126c4f102461e8c91992cd095e074c12f9261178e06e41c78cb5240230d436f8a21017e037406480d519524efc41f8cb7070e3e1408f8129049a00ba409c82f076d093604a81b9071e20fc65b832706d64e2463182a9059e204c40787fb105e301c31e92390efe0edc65c824d0ade3032603d347180e03d4083483f864e0dac39b8caf0c8e0aa49048c63052a301c10680a3107d32d693080bf01ba035465a9201186932d65e38cb51952191414d86df056e4efc8488cb71f0a047c9e0c32703d14246322829b06d6250c46888d50ff620d49a383b7180e0c5c18c8c6301460834117425f895e074c5e3838f259a424412f93c1196a48a465b8cb386d60a6c1c78cb2a79715ec2cf425fa79a2f1c65a80dd1952191405f829b06d61d142b0866b0e9a234446a87fb106a097c1db81e7062e0b8c61a82c521cd0b8e09a82e2a123074c5e3926123ba074c05f80dd1952032406a93cb212232dc323836b128623443fd9347180e4f4e1a8835526d94d1e1b58295268d424651083871f0a42441fa811f025230d431e802f012a0c9c08381e901ea0a5460353cb83a64f2c9e6d1df196d4f2e0e991dd06fe1b8c61a53c190fa30d2257c4af18fe4eee06e9260a72318f424144af976e4eec257864727214efe2f381fca7770dcc1b78c87212230a2257c4af2723477c6435389867208441174c518d360a32257cc83176e4b3462884af052303e4938428d85220d6c146536f817e4982257cbf70e6e15742b4882b04760e644f981b911921f442a68823095e0a9c05181070212039c07b80f301aa073401781430252047243ec37f10f9314639b8c830aba15a45db81b908a6477409b835106aa0d5c1bf81c3209230a405f8c81102e1b8c28988c9119e23449a787a90ff6128c642936d17ee0e6411d882304ba0aa40f382b90146314439a83390c2e08da9b6c0f90d260a3a9a7c55d244620aa9a3c23b04b54c5e348912698071c2c6015277826e133a913c20d2407001c14551eb839a039c08051e3874e1c4a893c3a909f9424609a8f849fdf03749144fdd8aea1e042c74f85870e07127bec3b723c61d9a65fc0bf023e070a65ec0dd038532ce3219208995f1b8c32389432412232446788230f860b32656c55f102d31960948c5f89720472610c37b247113c65bb84f098171b8c3984c058cea2eb2601c15d061d2eb61ce856f0ed12dde1bc91dc965f0a9c1cf83649637028c080487d826a0702284c4a3115113c609187a3165e2c6c0e88379195e48c4278863d271a14245e18641179615c63c792388a130de432186450ae21e3c65644f186f21e8c0918b2f163607446578b770ade0e7434f938d26421e3c3358cb30a1e300c1d083bb062e30146058769197e2374470881b0f521f546108617066a2eb437d814505f214240e6806710fa13c49dd84f31f99308618b8cbc98170e8434f866b0ce2308435586a71816436a610c67107421a7c33590cd0d52466c605c22301f20a42602c3171192233c8f487a90ed21d9c37d8c0b219a1aa46024c0b862e1a9c602c735066a0cec63286e31841300e65987a302462cbc58d81d1195e2ddc9c693210f1e15bc1ce8c5f0cea2e5c6058c0306e615843a688c923d21d9c37c85251809317e3d18123165e2c6c0e88caf06f22ddc0e2938d264232cc2c3869f0f1e19ac2b7839d0ed2236c4658cbf18be3df47c2911498bf1d8434f8c5f0d3a1d0c31a888a98bf1a7c335860b18be003a7c2c69f0776428435991210c06407c2d287729efb0c8c1dd839f175932fe59787a302462c6c0e88b77073a15bc3b488dd0f52236c4658379195e07149c693211966143c34f878f0cd6469465f9127031e05ec7578fdd00e649141cf83ba997f1a7c335831721ca1acc65ec73318bf0cd437d8bad98ca2eb462f8373197715843a64cb38f462cbc0918b1b03a249fc657cb77178e4e34654864506f2071c05f8bc70ade0e746578cbb19660d149158c630df61d9c46d87f72706301c1d091e699770c8c65d4cb3996632ee9158c62996715bc1ce86fb028a4c5a657c56f073a30d419488bb18c61bec0a282a9262d30de11d814c981b1ce437d82a925e21d9a5bbcb77181a3bf45e38645271a32a2606cbcd271a19146574b7796ee0de40e2811f24624e3477e91e1197e02fc8488bcd195e0dcc2b0874d11a21fec9c18c0d0742)) (q (ReplayFast.packedGroup 6 0x15ec27e859f0d2a1c0aa45c78d104d52263c983c0a90f1be46375485881e3a1a7d5c2ab06153d4e7a981731f55520e4649481a3d23e5aa3fc61d0b7d51f61fd8577092551ee302870ea8f30e6c9b0547786462b8297bc237046201d497b5475828a0bd2a39c143062951c62bb83a70e1651aaa37c36d0e9551b6385877ca8d71a3c3be54698a8a1d9a9dbc6fb276d515ea2b8764a8bb0e04a2e54678de60f72a32c3a728c71a3ca2c54618efe48faa2fc57b2771517637683f4a4430fec10c4217842e4882a2dc46921f151662bd84fca64714a42589322a8af0d3413d82f2a7cb03ec9f2413b82760b7209ec12f027a00baa2ac57b08ae13e4249545386560c84569545187c6120a97ec37f25f9513e1c6838f1669513605f9346a89708e41b2544986422d5a077c35f06aa03baa23caff02962a1aa22cad318de051c5ab54438f5620c252bca5714b616faa20c64317a150fe156802e8e071c2438146d987c6113227cc73f24d6156c30886d909f21c4a077d21701de0d92a1ec2a706be0bcc0ff8292a8770e3c1c58b56a8730e341c58bf0a86f169c2d18712a7cf0f449f3543587c611f2a19c0b7048d50c61f1853509a950be0a081c88e071c0c2df52778a6a49daa16c7fb268d50ae2aa847c9977190465d53f987fe0862342c6850d1616fa9eac1f5046d1a362bb84988d0f1a1c34685be96df0e6c5b7472f872e1cba33cc0410cf10be620782f89df7180477d53b58bea4fe29c4c41b27a90b361b782cc8013105400447d98be61f6204ec06101394cce1cd9332a703174c9da4c03874e300a95ac09b27112af62588abc986b03d461a5021806a4e021bec37d25693d0e2188f42a01f01b48104fe580c23f92481c045201d0bee28e82fa8e77019c481462d8e7618b2a11c56f28453e5e1cb8f96a85315cc9dc54278ae61622934c04524d11676037859c8223109c088419980e606624a1c3731285482627b8ef889830db490444778bc611da168c2d1098115c61bd8570914f11144534889810622223abc0590ead50960e281c701624902a11c39d0ecd50861c0813b0dda0b827cbc56b1f2d507e06d887ca83b1e7491f4d0f9a1e156aa0dc35b06a2099a959c2992529227e3c6889e8daf0e9436b502f86be0d4c0fa82668eef0ea4348877688ef014413181fc87bf11dc2ad42f98072171c81785f30072171c28d92b307bd0bde17c834705ed130608a84c0915f01844575419891615dc21f88a70962125aa0bc45720913bee77d93691fd932c6290851f0a3632c2a0ac4f30e214ed616481f0914b01144524209a76a0822a09c341045d48be2ea922ea82310840914d6f80de35ba917c045245d503e07e8494a81b01142ea81eea81703e424a52c980464b22917d28d245e07ba6b7c6011add50263598636a80f113c09154058c022152080c04f0201500e204808c9f0f10247c341258ba60b2409248798bfe21e2a00c42902454ffe2088122a7fb175402292b7a56e07ba9fdc17f01214fe62e1861aa7ef05e493153f58ff620c279ec4151e794fce77493f1a6e60a82929c41724a54fbe35293eb84ea4f3c4594491808a17549f58490a7db109409152cd908a1aa495792cca7d748bc94653e9879e12529f3c3cf09254f8605381228f43103c09140c58f4203129efc2650cd5498e030926311654b662fc92d881d7019c07552b1a5621f9265ac055196918de031863690c301bc43053dd80c202329edc06307ed4f6631792bea7ab018c0ca808ea79b102c091539f8b5a19b23d3c7a70b414e4621681228fbf1f7c044538180be05cc044491b92364a322e5c0630d5e170c20e85f30b954dd6247810282a74a340a9808ca6e7493c40347c18f820232998c06111654b3e02f8173273d4b3613c82a0a57709d42fd806105424abc10452b190820f82944c0a7089948160538625089947ae95d808ca12310e421b82329f1f3e3c41b48278702209a828c20d067208d20d9c13b067e06ca327c64f0cb216fa31ac7430c6a156a739d229009e3e1265cc4b10a4e133a65ac2db277d32a6121828e95e70f341e8847c95e3195c32685be95d715942b38c9a95d315542a88506957b14a493b4a978aee4dd424e49f38ace15a45b54591a28e3a5c208916c89e3074c474425f8b6216cc9b9424d8816108c7394123849a048c27884af04be4c842c8824d0f46048c0e78a9706d60e3c27884af04be1d6c575856d13e62bc41c387810f1641445799289240a1be414d8f7c93e7048c2c881cf049a13c4257825f0eb62bac93f850f071e1e8c54b8cb515d227cc1b583af119e1ea46548141157a481437192090e620a5437986f915560f745794ca9849a1e8c0918591039e2a5c27884af04be0e3c65a8ae9075e23443fd89f30386071405f835106aa0dfc9a38ca9157932d61b580dd2452071c0e18af106fe2af465a92090c7a32de2418481098e4ac265ac0dd1212241414a92cf155532a6555938126da4a2263fc20d051930a607b8405043127ce12687a3024616440e78a9709e212bc12f86450c8e4a243c58af090570dfc05f81c68b2313c41268123095e097c4158c7f01ba070c2c88adb038e0dfc61483290eb632040a3927f0eb632042b680dd038604fc09881c706fe30a49148c870dc6047c1ab836713ee27cc2c384c711164e4422d8749005e232446787d10f86) (q (ReplayFast.packedGroup 6 0x566aa6ec65f29b9568603793eaab3f10dc13652c38c024b0aaced105081a43e2acdd151081a45daaccc2c504a607b2acbc2c5229956561ba9561077907ce0f983e0ab271e3c25e51ef8a4a47baa76c2a929d956461e083a30f25563e949946eab1b1eac442558b85360edaac4c86d1181561e34c857b0925561619391f48cc3198437583f4ab070e749b052f18e7208ec9789332ab030e740e644e78df2139a17cc06305f13cf60348f3ca71300dc9c4550b872a542a9c0c041270155fe01b8004995f0dcc6574c0d872e3032abec39b126955ae27a956aa77b15dc9de557b83a22502aabc3cf03c2555aabcce7b08423a8aabbc51f14ed54de0ea88e4a7d3074ca9b42ad87a24fa2095c12b055955d62b385690aca2e22ab9c889043155c62a98559093155be3618218aadb15dc282556b8102101aab4c6150b7d559e02983eaaacb0e041fa55638ace4d62ab0c35906a20b7aaacc1df2ab1557e29a844ea85f154c2ac84928dbb0dfca1742af855e1b72aaec4292289556e09e81c4aab3078c13355578c2a193aaaac5d90bba0b7a729ce530a050ab625a82acaa93077caa44c818a3a3202aa9cb1f170e191c5bc555181b200ba42ec5ab0b7219b2156c2ad10b94e7e2d1939eaa9f01341f546ef8dde0b7a36ec6e90db955361a8877ca8b7516c88a554b814e041aaa4c1e1045d551e8b59191083a3a529ded3bd0925236639f82ab11b13eae03c807b1f55551691b8d6caa87157c2ae8b7eaa830dac1b68994aa7f127c9a7553d8abe1574648543f86fe485ca1f8364aa7715a42a6553981ba071aa9bc1d111f954d64a68931075e258aa99c51f0e6554562b284e090c7191c1b98862aa1715b40a581cca9bb115c06f8480a93f1284a4f51f5872247d49b052eda5da4e0aa64c38d0ade1ce414d836904764ccc46d88e30fee543441a94c905720edaa6cc391071e2e3aa5dd4bb102d4dde60393770f594e2e93a84bca5db53743fa4eed9dda0f0418b833506824bb46238c4b168e2b0c612856f2a1e051437d942311b6237447088cb10361f5417a82f7039a0d149c6837918760efc7cd8cbb06ba2fac6248273180e1eb494e90f529b21c42976c3c1062e0cd41a0938d06f20efc7cd838925da301c3d68f8524524a742ef80c90cd216dc2dc8c8524814bb69c592ed18f2332466f82a90ac21b8c95e811f03894bb62b7950b25da2c1c5848ab115ee0dc4a8a88c919754bb637d92ecaa634ccc90d8cbaaa1731d45f8950b24364cca9c5cb8f17162a1c59a867527154bb6a1192ed28e954be90d874ca88f0aa4a865445a88e5112a96c6190245539e40f84d2a973179c3785447a972511a2ccc02505621662099d36306850386070813303815386a7394e0aa570794015802102ca0c52a94c231045e02a4313552786a212f2893c579224d54960a181ccaa4703ec146552186a24772a8fd4f7075d038e09980e2aa3b47d47cb5207a40e4a52809d0130e65546e371872e9fbf08ec7ef5505a6c62b0a977c14b25dd53662ef9504849f0dbc12782c505725362a84c6432a1151a632184c081c7038c0e15457a3d21ce4a349456aa330db43a6551788c632aaa8ac37129d747a4a7585451f11544e25b855aa53f184494f55118df651d2a87c395073a31e2a86c23b06de1d7aa85cc7718d2158440b55098dc61d229c5cb8f171a2d5c1b886e3271551d6154831b28e9541e2d185e30cb55416824941708ba19a215fc7f70ebe0afc12c54bda44a18bca775441a882331c5ef864519b55106a5e8641288152f6a5e8bdcaa0714d48ed5501870a0d92a3fc62128fd53fe1d3857b29f21a543be54fd86360bd2a7dc55b08f2134aa7cc57b0b7e1c0c34c877ca9ef486c98f54dfa9ee537c61754f7864e0c7462b54f58cba1e3461054eb855253aaa79c371197553c60ef81e1046153be2d1869ca9db052497754eb8e721beca2b438b87160e4463c54e98e160f72a73c32706522b82a72c6d50e1d51b61d3946ca9c7181c2df54e1985e0cac56154df86423092a6ed1e926650a163498c7e816f0a1405b54db866a0f027efc3930cea15ac7ef52ef872e1bfc9778f96a9b320a446a8748a9af0ac41b254d582aa409aa69c5dd04d1534615488db11ba203c40d87a9059e0bd40bb8730a99f459498f54878bb21bc266accd5290e31e266ac6fb0dfa3352a66c79b104d127634d849ca9970e8444f54c986d60962a63d1e926b1407637d901ca98b17240f854c386d6096aa60c7f704b551dea60945328ed515634d9454a983514c62b54bfa48a0712a5ec647198952ee29e84e4a97305240a28b82a96f16d42d68712a96b0f8c26754b38bbe199aa58c7f3118552be0f181e1051513e69f284f8a95b117482454aba6321d22a54c5790ef9529e2d6866689f30a346548215005d127627c849ca927115c93c4595a926301a05bc0b70b293e4637e8f90a94b12c426984d10a4e18a272dce5b09c112e625c855aa5fb1bb497e4a35946a28e401754a3a43651e23a7c37304b64c643a7465b846208dc03a924884071cf4a0b42018406080432d5457872647a43dd9457104552561d194948a8f151c27254a187360a0e33a8282a93f186435e549d8a761da2a4dc6110e1d5266309870ea92f0e641cd8b8ea92b1e1ca31549385ae3e12a48cf8505ae0fd29dbc393276d523e307869ca91b) (ReplayFast.packedGroup 6 0x35bc3018e0a9adf36646c08d6f1c17228c6e14d6f9aa61b0c6e54d538e861cfc34e826f1add353e3a1874103be0f3c6398dbf0bba538a639c04b0c2e08d2426c0610f8102be21480ae8da7131c69e411d86c20d74185804b0aa6155c11a8207109a17b430e86030c0e143408e8d371c610476369835d06c20c2c08e8c731a830d8c1ae828b0e7e36746c28ded05d609d450f4c7386c60d74145873f1a8235246c782ed09be287c639867518e1350639f92d705d61fc43e695a31ab6287c13a8d4c943f2fbc37c8bf4823b0d8c1ae828b06c20c2c6cc8d811a9e36dc6e182ef09be04724f1cde30822340a426c1df06c20d74185804b046a177410387430e82571c2df82350aa6155c1e7850d06c20d74185884d143e35044f18d011be210446ef49e38e7e278c17582ef1a9d35066758d850822360a426c3cf06c20d7418584090c4a213469b8d950aa6155c1e7850d0e7e38c417589e393e21be44f14d3786ae0d7439e873f18bb0eec3ca484d9b02353c6db884d1b91287e2a98557079e14341b0835d06161cfc4ef8a1f145e1bfc6e48d9305d2357a367c6cf19ee379c2088dd48d9f1b3c678841b1b991b3e206842719e5081e3a0873f28f5012e3a0835d0e7e0d8410e822727c23174103830b0096526c36742e185c237542108df48d9f1b3c1b0835d0616154c39f85570a0a1c425f6cdbd083236da367c0ab17da131436780d381a636da367c0ab17da131c26295bf06c20d74185873f082a1c4426b8dbb0e4e36446a086cf1ab92fb6adf836106ba0c2c5f6840f1aa2360c6da873f0e4e1c446ee84d70d9e309e2648d3697db56fc1b0835d061636dc6c28d532686135c3678d390e4e13246f7404b98ba4f84113804b2b722fb46138e0b0e4236da705c40f26f9309e6f8840f1bbd2fb62628bed1b921c9c7164bed8e4256ea069c7271bdd012e10e8227040e31749f084090aa6155c03b804b0a0e411406942e1884a10ac6e7411d84ea2fba069c35706ba0eec1b1835d05160d841858c27085636246d08dbd1c16381c1da82eb04ea2fb2025c077079e081c62e93e10812089c02583630ab20d5c1b0855703be309c210937d0bd20fac26284c705c204740fe802f01a64caa9becddf0e4236d2163cdcb0e4238c2103d3e10812089c10e835d06c2081c136830d2b9a0b1a922d5bd26f90b1e11393e10812081c1368c5d26fa081c9f08409044e09b4ade8c5c840f31749f08227043a081cae895d6840f081c92284f7098e0b1a922c07306ae0d741b095d5034213dc18683bb248a57642078db71b3a36146f895c91a7157661ab835d07760d841868ddf1b0636d46cd8d372b930bacae4420786ba0d84103830d271e56e28e7d1cf082a10846e651cf9bca103c6e742c78812012c1b1835706c217a41f584c505c207f48e782c7082a309e6ff87211b750b1e1ab836105c20d741868db71b3a36146f88d391bde379417582c70d66309aadcd5b92baf379c2158de4ab7310649bed5b91b79081e103937cabab575420784191ba957566f384251b994df69be95d1883210546fa537dabaa36da103d5bf0e7e57446db8d9d1b0a575c3058ded0d5209d438882e7040e1fb4404937cabaf1d0439f870caba31d0439f840f082a1c34025835706c2168c3058d9f2ba2361c6fd8dcf0d52131426393eb05c209240fe55c5876a40ca9a1c73f0e2131769f08227043a08ac39f8dbf1b16368cae28de900de18049a18c5d05ce0bac70a95d70c16384445987f10f9a3fd438855d78e821cfcae395db0e2d31766d18dbf0e820d5c2a9835d0e7a1cfcaeb83bb076a317470b87972bb222b470a858b0df2149462a55d99b46362c1b1835d0516384413a95d8abaf362c6f4860100de0d741b0830d2bba182c7088da31b7e0d5c1ae83bb076a575aaeec7410e7e571c38695db9bae13dc2068e02abaf1cf439f8275278e1a7c3ca8e16a68708ac10e8d8b2b8a37a41138dbf06ba0d841858d5710760ba43f788211b4636fc3a0835706ba1cf41dd83b52686316c15b86e32972384aae2c22b1b4608746c582272bae57146c58dbf1aae0ba41b0835d06160d8caed848f05165762aedcd8b1b7e355c174836106ba0c2c1b195dcabaf08ac10e8d8b044e36fc9f0840906c60d741b0826d1c2a0c3417595d72bb6577614495d99b4636fc1ab835d2bb1576eaeb822b043a362c1138dbf27c210241368e1505d60d841ae830d1b460d8c1ab848f051657661dd83b517d9575e1158da3043a362cae2c2752b8a3842aeac72b1bcd574e3908df0aba3361c0378de48e8f1b7c31e8746ab9f1c8438f8dbcab9b13d49c755cb8d4e36743068daaab930ed40c38acaab8f1d0c3a081df079a17a42df55c584e6123c69255c38ea657063938e1aab7f17cc2fa8d84ab7b1cac38f8dc8ab771c646e255b7ab6e56e63908e0aab6f13143908e2cab6b13146f355b39bd2375c2088cf8ab63171c2e28ddcab5f180439d91f92819564e1bd9592841301bc10455ad84a607baad5c06704e60822ad4c253281a4dce9b982a4a3df17948f755a786f20702ad2c6030c1e08caad1c06d09be0fe2104c5f504110406024810083e717540f9534382f60cb2075c0390be64d0c9054003800603aaacdc6ab27d54abeacd91772286107c8bf429f80de09d445992af053d566eacd915d08164662acdc3ed0826)))) (q (q (ReplayFast.packedGroup 6 0x27401980591b0a154c1e681df0bd21d0c2ac929f1b260b4c1fbc7191b21016602c804b001233ac04e8d7f006608a41f6806307ee113c6c386b3109117163928d9087ef361c1698d910b8a107403187d9112e4d040468035098e34ca009c7410e7e526a004c013112247dc025809d001233b401982d319fe1c643928d0119ee0fdc17383032672339a1fbc7410e7e50544568cf3206e33f2009c04b013a002467680330bea1d0c2ac855303be004c67883cd0bd20fdc1698cff0b8a1c6430d8d01253e24269508cf487ef1acc67a4013809602740048ced006617d40098cff0e4a33dc3a0873f0e32340468183f7081e33cc426c61109e61c321fbc7410e7a1cfc905880b0d3e33f43ca83351159004e169809c801300cc0048013083a01849d64013801247dc44887f1268200cc2fa809d0e821cf4009884d07ee571c2f483cd0e8615642a981df143e17146f78e09253e1c7c716484d85a621322e1c5c71211004e00491f711221fc49a080330bea02740ef82d313e20f342f495c7143e01842e185c5002637bc70d842f178a10d43148d16943f287c217861b0d66572a50fc7430ab2154c6f28dfd253e4a8a4f8c09d05a600248fb88910fe24d04019884dab62213421784291b9d21362fa861b109a366c3598dce921310a46b6400980c200cc004842f083a16be6cf884511660b566fd8de5091e3482009c5c51bf9002604e87410e7a0fdc04e80330026002416a8897268216bc426c03927b916be030809d0066004c0048891116621146ed8d1f091e0c4c6e642d5ab62018445985f5268a0b9c30d86b31bfa1c6416a803927ba55143d842d58e821cfc6ef88ad1bb500262fa8061268a0b9c3a0873f05a636b438c87251b623684387941500123672169c7410e7a0fda009c033013a1d0c2ac87410aa61cf40ef83cd0bd2004c169929f1b621c641fb8dac85a7571c0308d9d001236b499682d28013171438c8db10c1636ac0048d9e85a7132c2628d351e863682009c061006617d404e88b30b5e37ec359801305aa0b4c7138d3f0b8a00d4369c84d0c35004e03088b3108a34a42f483cd0bea4d1417387430ab2154c39f81df0da638a494f8ded12122f140488d1508ee38649da889125164b0c0a48d5b00f2004a484c7af25164eac96146d380c222cc3a0873d0e321b4a009c06108ee02c470c9255276a044c44b8d3f2682004a2d7c033108a571c2fa8061268a02743a0873d0c1624249968bc513e2287c2d78719159a2d4423b94b91a2d2d463a0873d2972386a566c5e90e861cf416a81f51c36345c23d866c943f00cc04e8061262a24224f8c061178a0b9c6968dff1a321acc0468091006a05bc6a182d308ee003c9da889125164b0c26b81491abe01e492b4909ab8e182c30687410e7a37c438c83f71bdd1b4ea5c8e268b5f1abc9da43f785aa52e2156c60d1bd100ce1fb809d0452012c67c8d8b00c2368c3a0873f1bee0ab43698e11091e37a49bd939705ce00e40198035115a375c6888d3d1c2a02c417785af1aad1b4e39e873f0bf609d445986ab278e1fb41d687b7095a15f43cb8e16855b02741148da31b1637dc3a183630ab21d042a9835d0e7a077c1448d252ae2125415682730c1a571c2df8dd70bc6179c0fd8e0f03d6384c2318c110dc62fa21fbc09d0452012c67c83f71bae1b3e2118df687ef0274114804b19f20fdc30f8de887ef571c04e82291b16012c67c8da307ee18343ab8e1105a634f401a818524c5187e20b8df687ef571c3068e11049201846d193eb0d5637da08ecde90096023404495b30836062c3698e02813b02740258234813b287c6a7804b06ae154c1ae83610aae077c2ee93e1013a1874302861f0c060c3408e86cf0a0634dc1de852907ed1b3e1ab835d0e7e34dc1de86cf18ce318443bc6f91c611b3e39f832119121bec71843f7a5322b341908ada823b0d841ae830d03be17749f085530aae04741fb8df11a82382c28143f7882e34dc700411d9a6e278c6f9409d83be17749f08a1f1a9e047402587430e82571c2df83f71b9a00e404e84231bc902766c28d9d02861d0439f86cf0de61c3438784f702ba0b9c6f38195013a24ac47494230ade2d42367cd8500c237c48f593b087ef0d741b083f700721044484830d10ee0d841ae830d0e7e1b3c4f88625145e1bec4ef49f19a6e3652367c2eb13e21be436748779b62364c30088770c4a354c4518e2890ef189c4ef832310ee38c413a86c31c5124261fb84110e820d5c1ae873d0e7e1c3438784d709ee057417386cf1b120654484862518ba3652367d03525850fde3a0873f1b0618041fb8ddf0e1a1c3c26b84f705ce1b3c3ac936927b50fde6c1860106ba0d8437993b105d60c343f887cd0e7e27c403186f907ee105c6e74a1f98e6353c08e804b03be33e42ee93e119e6287cae394e319e1287e675860100de33b41b1835d0e7e0d843028603061a34041458cfd25ae0bac13a87f1143e1f347fa54e387aa4f846798ceb0e821cfca718d01021a1b3cad1c4f70e190436300806f0e821cfc386810d0e1d538e6798ceb05d64dec679840b19e94f863a18741079e538a9bec72b0e4e38229a1c7271bf94cae3938cfe9c17131438e8dee9b031c64ae784c51b89353e6a78db52b8e31cc6df861d1adf34dc6e54d4f809608d40258cef1a9e36dc2088d811b32) (q (ReplayFast.packedGroup 6 0x16c42dd8d410fba47dc459875925ae4654173919718221a3c3874d43a1f6102c8884d4184a65032644c5f9191134fe50f83cf079a44dc6a09077044a34fa6a0c3cf079a44dc50f8d41220e08b469f4d419a860f3c6a090bd062e0f3c81481ff04620f3c1e691370baa01148bf869f0d861b148be917b04ea094c9f895ac9a870f3c1e69137081216c42d4916b0842189c8bc4d41879e0f3489b8a1f045634fe8bc842122d534ee864840b215d223e1e783cd111e001269cc377029d34d669a9145081e464269ac4150816454a694d1950816455a67fc5790ab5287e50f8cfe83e701140f94a578b6e16c42d485bb14ae28e43208a6099ff0f3c1e68cff1cf63a242058e9499ff0f3c1e68cff082e108c89b4cff879e0f348a2841122d533be80e8f88978b0f3c1e68bc499cb15cc9f34c8980de09d49bc88b298e70f3c1e69135084a45b462ec409182316c42d48626943f287c1e783cd1821309e21494849823304473b84131cf1304620f840d1d0d287e2138a1e97d302942254bc5814e112a5a8c3cf079a4812566c68f0925289e39f8575241d287e1e783cd085a106c89a4a1b8d524faa4f8d0d709be3e9248dc62f0c660a3a484c5a30b5a19a2324c05f0c9123360318037256d22b62e4861a8c9300dc0bf808e89df173c277924f0c9207b43a282b70de1225e1bc8f9a8fb30dcc321855f0e991f062ef87512621124623284908f3f1b1c1348bc88ba7174c16283b526e607b23a9c3c107760dec3c946d38b921f62367c62f29de199230fc61110a117a66e5872b1c2d179e1638e168b8b17d435986d289ff33fc38c87251a02213467b42f98c7a0d8c1ab826b1a12119c12a8bd285b71c643928dff109a37d2131c559260901a6034809284371d0439f861306021c3a0cece17032b1c64717418b8e3636b20a9c153082e10446e7415399ea102c678411d99e637b46ce8deb01a701849f74059a54233d420e8de4809737a46eb840b1bed00ce2628e290e32389a004c04b0012087c02c80330c2a571c069811d0d9e33e208ec429084233d2069ccf11bae10bc6e7403380b200cc004821f009633cc6f4842f1bc9016602c80331bca077c00482d30bce016410d821f1bee4d0c6dd409da6fa37143928dbc80b300cc004821b043e077c04e85e705a636dc6f480591b9a571c30995d280b3077c004809d0bce0b4c01980d31bd6087c6f48059043636dc3a1873d023a1184232866d04c6342a08ec5c700724a3442187b9012206540c58de7099234e2069c009043e00cc0ef809d0bce0b4c6f48d9d0d66012c3a185590e8218f4069847d089a37342318a1b19564afc36340d380b2002401981df013a179c1698d9d043e37a410d8db72b8e17b43a98897268202440ca95b4813b0164004821b043e077c04e80d305b6185416995c70b8206740a986ad0c36224c44b9237268204746da93fb1aa1054e6eb8d570072118c02f8152833b020c0ce8357038906762ab84cd09ea067498442db81a618f404e80590066002410d821f1b6e37a46ce82f92b85047601c8ec281a700cc004821b03be047416d85e901a50be644b934125e90b6e08e809d00b2002410d82db0bc637046ec8da92b8622b444942db823a00cc004821b03be034e06982d38e861d041e79568823b00cc004821f0e861d040ef8de91c1e0f3c30a82d2813b016401980090436087c3a1874103be17b4ae3809d023a37a470783cf05a7178c2df411d8012087c10d803300b217b4ae3804b03be027408e87430e8217bc16985e30b7e0f3c2268ded144e1b046f942d3ab82370208ec0330e8615642a981df023a1acc2f88d9d1b6236a41e785e3253d04760198009043e1d046d18de91c1e1aac1e785e327b2384204ec09d0d621ab46d1409d813a36d46eb87271bb902762c9803908c6246a02cc0330012086c10f804b0e861d040ef8cf919de33cc1e78615023a16fa019c0330096027467880590012087c67c85f3043633bc3a0873d0e4e33fc68194b905b634dc672869f119904762f3932a813b00241f687430ab21d042a983cd0bd24afc24940598012087c025803319f20fb448440338012087c02c861f0012087c02c821b1b7e018c1f680332b8e184c70a811d109e1ee404e80351a7a131c3918e02823b00ccae385ed09fd00ce004821f00b2018c1f68dd7007200cc04ec009043e086c08e8dbe8067018c3d7928b006638542fe92c48067018c01984d707e5016600480592b8e184c04e87270e5656da075c6b30d4e36aa04ec00900b2571c309821b1b02372202cc41d0be6018c004821b013a36d40758059241503ae01c87c0813b0274004821b05a60be42e28e0901d605fc6ae87211c5a13dc01940eb883a018c075869f1a6e38ba2e2c0630012171416d879f015e1ec4456d2370b851e7e17c818b02fe34ec69892090e42350a2e2c7410e7a52e2169c09d1bba0b4c0ca818b184e3752169c41d0be6018c96d409d8012086c04e87271b690276004821b083a17cc031879f013900ce3a0873f006502762f9920b0e4e016634f8d6e8067184c3864009813a00cc0048d7f00b2360c1698d85115a224c91b85c4915b171c3ec8d868b8b0024019804b19d601642e18d8285a717146c482d31b22213438c8d92909b1d0439f884c8b8b0f3c3a185590aa6077c38f8d93253e179c2e240598012) (ReplayFast.packedGroup 6 0x7450381d1124a2434251891e924b06a4a444913814a0422477c94d09462572474c3cd079e112c011821901fa48c23b2c009000a094c6cf45b186c628d2016c415085e39da014cce5004716c4011801d2382008c00e8a270052285c492920f00120d8c1ab89130b6219c401686c104ce2bcc4a0897913fa2eb41e9d21b075d00b60148023003a2494907927f079e0f346f18df31c02102c01640298046007451383d30052073c4b4402987a6008c00e8925241e244c3a285b10ce216dc2d48391039e1e8c762858f126219b44a695350d86191c46480291c1e386c8f487190ec90f4e1e98023003a289c338892b11d22eb446d88cb12260f4c3d18ec511de0ebc4864925804615cc00e49138046007493f85b112260e1c3c591c70389244e1e98a11124a073c4b143d3804648cc00e402d8a6227da011c023133e13c2011cec51a9e25fc4cf89df137e159c2d88671079e00b401183cd07a6251c63988e10fd2161462e850f122655b422481630d86536a4a3c5b11d8a353c4ef89bf0ace251c33883a1112e1b0c36089e912fe0f3c1e689930b0a292462e4d4f933e16c448c84f0933f3b144cf91df12fd267e2d8869313be26fc2b3867118e623843f4858518ba143c4cf4c73975a55f43b44c5d8b0a048c287829e93bf16c44ef849f16a2048a4efcec5129a277c0e88b771219244e287899f12252b3619e83c09493143c2244a2f89920b724dfc9bf0b62251c4b48947079a0f4c0e89277125526fe2d889471d8a2924517849f159a16c41e783cd137e1b0c8a8917708223a82566c5b1128e028c49581d112d129d61ba8d5c94d70f341e9813709a529862e380452029296e7fe83d894af0dcc522d52f175926668d58985930a29ac4cc8645148928fe18987dd1a8127a606d810904d2089c9e845b193d216c251ccc0709923e124f4c73f254d16c676285b10b6e1a741e783d113d215cca054a358012099a4f4c5b10b6e1a744f48a39146a03e40918447020d28d651c85b10b6e1a7451a8897147d29360528106947f00741e783cd0246353c2784a35946a1e4a51cca35003a28e462e8793079e0f348a89177081e468a51cc4a5093e28fa51ac9e9140f16dc2d48387253a3e1433484c907e9264e43f888123d2232ca9a8bad132629d24f4cbc518e524061b68cba89e327a4278890093d30754abd49df93fa074c4a649bf879e0f344df8591081e273620e8e78937f0f3c1e69135184e45b24d5c7cb1109263e3bf946492ff157c2ae8a4492b31b8c8984947879e0f442bd8acc9227147c289891292331e3460386df0f5a19741c38f85112e047c44f83c1029e0e241cf83170b2a132414f8b5112fe26ac51789df137e251c1b7823b0e720aa40dc80e8803b29345038b77149a281c00e8a6126c6273448c88cf102e15849c68a38923300745308a4d140e4d8c4e6837112320ca437183791ade1f0c16782a9117627a2014c5a90b764d8c378401d92b22934503878d14b61e0c1bc802d004600740149539253a389c51a898f0c8a295c5268a0714cf0e7c1bc933c94af299c2d885bb13d21c3c512c6fb001d25665268a0712b23e147618c0709920a7c512495994ae24645268a0706f216c401680230b760efc0a78959073e299c38789e902c61bec0a28fe094af29845268a0706f216dc2d485bb2a72199452b9351139a1bc437191cc9b0354e494e8d809adb036c0824a4d875a3b1c48c8137149a35b2763c1cf12b128965a88a249d8b0f441e680dd08fd3b0e3d68e278b6e16a49c6929d0cd11b7606e86dc9c171e0c7764de7a4362eb26e4c3870de135be08f83d3079a134c2d485bb26c635ba6c0c6690f5935be7c286f09adb0f341e984ce9abf0e1c0e44d5d865e3bda6a9c0db0db92936503850f0b520f3c2dd83d31f0a32f45308a390ac235744f4832126c6273437886e3102e563c46786f30dfa1bec3d48a4d14ce1cd42bc8d53034614326aecf8514c232f451c856126c6281c530850f0b5216ec4e686f1064e1b8c40b88cf0f521cd419c8d538c2e0f3c1e6910d2206103c5128d4f814a11326a1c36d24250df6817837c90ef1c3443b4d3ba0863e32694c22d1c2d2fa69378584933f0f3c1e68be8932729241d7899e930b261451f8647132526163208643130927c64f890bc98e70a7c0914c11a1823fec12b8ec6943f0ddc874488f88c20f8214fcc11079e0a7c694840d084a107c8b6429f9a76304450f829f081a107c11680a3079a0f3cace819312020f0463987910a3a246214fca1f01460f3c14f83cd143e08b487b91351a76304420485b10b52160c0c9891912023b14313429f879e0f3495783cd1822104c62e86c522921b0c8a5869f143e42b469d822b044a223c8358253053d34ee6088d43082634ec69483cd079e287c116959d076a42b269fcd3f2155350e1e68d3b079e287c6088d29215608b469fc3b521ed34ee608840d083e0f3c69d83b5217534ee608841f084a103450f83cf22da08b48824d358b9e56b2694c3cf079a34a489c842b226934a620c8413228d304650f83cf079a34fc69a82251a7630448368d43255e1a7c69a86c30d8a34a49e491549a8734fc1e68c5d1a6930461e68d3f1a6a10242d885a90c4e34fc2058c1123260f3469a83cf0d8a4aba608cd3f143e0f3469a8225081641fc037822d1a8608ac4478d3b0812))) (q (ReplayFast.packedGroup 6 0x199c6f682492b3504366ce80091ad61d0c39f8deb04a6047436186030d3a03e41314013858e043470b81951be6004c1168d03082e3802163c10d1c2e004c2c4801d032a37cc0868e17058e1d0c3a0873f0b8638ac3018db30bce16fc51584d70e821cfc43b45e7801235f42ed85d71bc628fc71245c3832a37cc4518db28b13088c6ca42c7821a385c0ca8df3002600246be8223045a365468192c3006e213c3dc93dc821b0b1c0ca8df3021a1054700419d84ea2e6a086c013033a086c6ca80091afa17240ca8df3021a182c71588611b65107620e8122833b38c409181951be6185c207819d1bc50ef620a8122832b00741de8e3100261d0c3a0835d06c2162470685c3032a385c303889d0bb6131c6b08223259216fc6a2822d1b2a0c544438d0305de05cc29488f8833b13140ce41958b1238342e183bd1c6213140ca45c38246378c2e18e17084238022e1cde30b86340c2118e008b8708b40094589877a38c42a9835d06c2155c28785c31bc616246b0850709ba22246ca831505de318421284271c2e122c68145898b86378c1de8e3100261c7c70b8589084e08b46814589803a02041de8e310e3e385c44386070a1e1d0c3a085530bd216fc2c485e68bd3176438d8e2e8b870ef42e186070bd238c22e1c3bd1c62170c2f4c71f1c2d170e00e850f077a38c400987430e82154c2ab85db259216fc20394270a0e179c11685c28bcf1cfc5158a210df6147c4ed815d12090ef6091884d1c1a0ef42e1cd03085a38021dec0131a522134163ce0d024610ac70040138026372c16382071c621c743918e2f12a63832163cdcb00121d041ab873d0e7e0d8470b85e90e4e0b1c7068e2f0e1e168c4a340138b86179c6f988890026385c2f482c709e63832009c5c303c2179c6f982d30c2a004c6e580091afa0ef4681803706ba0d842ec85db1c5e378c92c87e51082044470686312ad60c3a2f3c01d0b8607841de8dcb001235f43a183630e820d5c1b085e71c2e18242df85d90bb6175caaa8e2f13c638946d98267058a094c5cf45e787da170c6e580091afa0ef468180370e82154c1ae873f06c2155c20e85c90bce358418786490f62493c43d888d03e1179e2e18309058d170e1738dcb001235f41de8d03006e0d7439f83611b2a0c34185826d1be61d643f587f1249e4d0492c93891c5e383444684f703e2142c2e48e168027372c0048d7d077a340c01b835d0e7e0d8400982e70b86179c6ca830b02c202046f987590fd61fc4927934124b24e247178e0d0a162234a628e168bcf084400945c386ba0d84186807f061d004e6e583bd1a061d0c3a085530aae004c041807f1be635842e18e310a1a0bb426f8c610426278c20e92c90bb6385a2e1c7410e7e5262009c5e71c62170c0098df28b8736546e583bd1a0618042e187f11fda358403c8d2f10aa36ca2e1cd950c02179c7188dcb001235f41de8d03006e1d0439f934110824e2470685c31c5e49643ee91f70b3a3fb46b0807909ee34bc38b827d0c1638aa2e1c4c5040e378c2e18e168bcf365402d8dcb001235f41de8d03006e0bac96b87eb0fe2493c3e692591c5e25740408df30bce4dea4aecdcb001235f41de8d03006e365402d92d70fe24d046b0894d82fe02222f3cd03060e278c2628e0c877b372c1b1855306ba0d842ab8db3077a01c403a807700e634bc1448d951be63584185827305d2258c718850d09be2fba1dec3bd0bce2534112874106ba1cfc1b0830d06161814ad1495380121d041ab873d06c2254a4a6c5e7077a00241ab87410e7a0d844a68953945e521a4a6c2071c62372c38e8e2e8bcf372c1de888d0bcd251e5179310911b00246be82c5058638bc2648d448bcf385c1de85e7015637cc0048d7d0b9222342628de3008a103c69d488d9c2e372c3938e2e877b0ef46ca82250bd238321dece0d1b960ef46b0888d1be6251c77d488d86ba0d840ff830b002607fc00485530aae141c44643bd9c1a372c1de826d12a50ef66e58db31c1a07fc1ab835d077a0d8c6f9895d129a38ac1458275128e0ed45fb496380121d0439f947b25ed25767068dcb12a71c8c718494d8c1604344a3c4131c0125062d1870c926b108c09140fb88ae15cc34d926b28aa50a424987090e1603ec20349318e7e03744988cbc88f312c429284cc8393072426784d100a6179423c83ea9263115c2bd9313249524ae1d194a8924b0d7c1aa82dc8b7709449f945a98e7a1cfc3ca44f1803a0334aa84101803a03547a04029803a04047a04023803a178c9ec401da6c600742d485bb23ba3724535401d8052007401184f0923f144c2c2432f873e0cba48cc567266524368e8909504ea43c2477d06304fa43b2474c0db04c9192e5f4933680471e8c01143d18f06192a197c32f24a10f3e1cd92f0879b205c2899222853f03e414640239d8a00a41e683d100460f3c249857702460a7c5bb85388b6f4ffc74c43cd879a0f3c94485b7178922ce1d083bc8b6f2d445038b510b5223bc1bc84470b6e19a447484090052008c1e783cd130a1e4c8b791a522923a6486683a30072018c04683bb0f5e088c8fb88b3210523be2db85a916a219a447489990b6e16a43348c2091d300a400e8023079e0f44249947d043215ec07c88e9126a25a44a988ef1232528ca9a48e9879e008c1e884930af623a45a8932f0052) (q (ReplayFast.packedGroup 6 0x33e421193fd119a016c02e805f00c237a46928d571b160bfc30a80f92491062e1b18357001209941248d730baa01141108d8b03de1f748fb81db031637a20edc40b0625062e07e8d2502461cec20f85ff1c06213470a4153811204346eb8df702a6004c1ab873d0e7e048c20584231bd233e40c581db2ae203f40e341db8d8252f20c5c36306ba062c14786c103b5062e1b1835d091e4bca086c153002600240c580051b9e17541038dfb021a002400282071bf60ab46e791cf085233d41638ee91a1a0b5607e9570858f002400285d5008a1d0c39e87e510820b6c6fe85df111e19b2156c6a9001200146e78045049220dc3f0924f1012224c405842919ea08846c382750541081e6e78009000a1d0c39e873f0d82076c67a8429055a092433594bd296611841378dfd24d220e48fb88af040d0ab621486c10012001402287430e7a1cfc917883708c21f74367866523ee09bc2ef88af041337f4103c71905a9076e0ed800906c615641ab873d08fe4f7a0edc36306ba076c07e820683b71cf439f81db2979062e00981532822062a086c10d1015062e35980091ad217240c582511a1208246c182ad19e210bc01b85c4855b360c07e8d1f20660eb42d486c12ae108260ca822119e106562178122831700246b486b3031633c42178037106e1f843f288090f6e4d04152809103aa12b20c5c36306ae00240c582650d6606546ed82211b0603f49668d1e832b0d8c1ab800904ca1b040ed82210329076e39e873f01be1b3a0cacd83001235a42e4836306ba09bc144848f1b9a473c104418b8d661d0c1b1835d0e7e062c6788195239e076c30686c1091e1a74103c2210511076e1108ddb001235a46c18275259a16ec68f80fd1a1106561b1835d17921b041108ddb1b060a2c13a8b96831700246b4842f006e2f2441b86c1249e376c44985ef1159054e044801300120d8c2ac83570e7a1cfc133847d02a6373c6b48dd71bb21acc0ed85cf04a6062c5e58bcd178625f431f84671a1206541198cf1043600dc6ef88370be21bd43d34195844206520c5c18b0b46375c6ec8dcf0d66156423e842f239e0b84678884d2ad6377c6a885f1040e347c24780fd0d8e0be2103c1cb207a08846c1418b9bae00246b48dd904a6173c6e786b30e821cf439f8207085e473c170818b19e2377403b86f1056e07b43f08809054a0eb438a87950a4a41143634207803a375c0048d691bb2094c2e78dcf0d66156423e836306ae099c3a1874117862f244bd84670d8e16fcad28d09257e065607e8d832b56347a0c5d1cf05c2213438c8dde82a7156423e80890012054c0ca85eb040e0ab416380051bfa062c16d91ce858f007415686af00121d0c3a08463084232ac0c58a190d8e35e42df860b0e3235ea156c01d00120d8c1ab82670e861d046b98df704a6118c3588bc317a6260420586c7055a16fa103c01d0ab211f4004836306ae099c3a187410bda16fc1038d731bee094c2318980840f07842f885f5058e361c2318a18832b02240a9855908fa00241b1835704ce081c0ca85f10bea0b1c16a84631786094c6bd821b1ac50b566ff821b1b0d0b1e21091cf05c221346ff42078dbe00241b1835704ce022418b873f1ae637dc12984630d622f0c5e98bd5083e1b1c39a8671116e47a45d68b1c832b173400486af032a103c2108429000a1d9467a8045106e1f743f091f7102a081c2348d0d01fa348439d82211b0d081e3b293b304420b5439d8d86832b1abc2e68009031600142318a5a83171abc2e6804504a63e3a0a9c0091bf235d470786b30baa10840a985f10bea003c10d8d8c82a7482c086c8a511250226111808881a70954682408980261d0c1b1835d0e7e04340698088823b094c9f540d38c0e123c36182890d390226044800906c60d5c2a9835d0e7a1cfc116811d0516099c0c580d319fa381c6fd8e19032a10b4358897b058e2f22069c009040e054c6b88d8919ee034c7024207801200146c38df904a609d4352820682a70024355815319d633a467d827504a6081e5cd896b058d054e004842d02a636346ba82750bf60766030903903b1054e3558559040e4f842ed862108fa545c0a94207801225ec4d4825304ea358a0c5c22d00121cfc6d08d7f1b3e35946d58ced1b5217ec030842d006e18ac2e7903f1a3601f4443820704da36c40c584930e361bec6d68a2b0bb24f82249c1dd268a277463387eb0dea4eba0c5c7410e7a0cc4a43818a840f00246b2803700c236842a985570a0e3534103818105ce318c047408980120d8c1ae884d113a08b414580891afe35946d88d4d0b4233b2044c36106ba227418a8741092616246c38d8f1a9233ac355812300be00dc0bc84230112360c3d885db0306131c92786c51a6636349c0862b04a613bc6c845898b8616247148d01006e4fda2e1c89d1ab635546738123006e108c9318d51030a131c698458983b6162467e85a1806e21e22c4c5ff00d60bbc9a2867b0e7e09d44d289a317ea4f8437a85c10c4216843398bf289270d841ae8315001235dc0028d631af6351c13a86ab05de268c5f982c78c424f820a9c0091b0637646788d691bb6034e12980d2821b004c116810d0ab2154c249901f0bb6054c0914195801235dc1298e18823b1b142c58792821b36143a1873d1bca08b46798d9d00c204342eb86c5203e) (ReplayFast.packedGroup 6 0x16430b809d006213140058d370d3e002413180fd011a03ac20a8db71ad6031c6f740eb801236ec0028dfd018f09442e9405980260004014805d00b2027604e861511120d841ae956b09e60c3c0d2836301f20a3a04ec361111213cc1ae86152ad60c3c0d286931a6d017601480010e86054c0f0805d248a027430f80ea80bb062c0a981e10052000402e8dd501d60b4c063885f1b4237d435984a9013a118c2ef8e04818f00246b880450b92493ca0681f1018e177c70282531b4103ae3a085530e7e155c43d924480bb00a4000800900ba1cac6b3405d82a6062c014800100261d0c39f819d1b6a366402e80eb03b61a7c354948f1b85076e6cc81db040e370c16a82771a0d081e6cc8db500120d8c2ac83570d8236ec6e0826708fa094c2318bc283b71d0c39f948f1812370c13c82771a3a03f468340eb9b320d5c1ae873d0e7e36ec2488d0705aa1a4c075405d8c2e01720cec72b0051062e000802902a6062c36f809c831707840c58dbd17da371421282d30bca36d20c5c72b1c120b8400e81e10e861d042f285bf0c2649120a9c001001200a4086c617046103ae1dd927f0f31034e98784ce818f36f41628e08818b03140638ba10c822e9a063c6470c8630f2062cc3f1752191462640298052000400987430e82031469b801d2a9251fa062c029002600041ae8357077616a439e873f0f2e03143ad848a818b1b0ca17404b8bae012a044cb7f06e62c72025c6c50ccd00a6000805d0052012c69e800906c20d5c16e8da31b7e0d741dd83b5030e028c55d404b8052017400482310096375c6d18dbf076a0d741ab83bb001235cc1b185591bee022407e8d1104ca11fc1288465177102266fb8dd71b7e0d741b08d25024600c420f88891c0613cc27a8e15061e355c176904e8097368c6df83b506ba0d5c1dd80091ae60d840a984cb05be2e740628253009500a60048d731b7e0174a78823100ea0b0c69e80891bae048c1ab835d077600a40d38e03083e37da014cda3076a00246b982c31a7a031407e8d250052044c6ab817b039629fa062c357038d02260048d73058a0b0c70984cb1a7901760048236809718a4707403d8862048a019c0091ac9000609180890002368c00080890066367c2158da08067367c00584211b36213426292a48063473c025400b9b46367c20a8d9c8003022400987430e7a04340a98001009a00c42f086292022199c230869f0d82048c11085590aa6155c0058d111a1a02342158d0f109a131468c87191a2d002e00485590aa6155c019800b000a35cc21584151ae2017492f400b807a09440638d8b04ea4fac150800b018a201a063c251007a3ba43f087bf018d00ce7088dfb085610547038ded109a00ca046cd111a1a10546854031824600042ac8553250a0224086800100620d5c0e385530ab2503a018c03102a60d8c1ae8221011a37dc7078d8b04a61ac4069848f0d8e3844145819c81a737dc70786b10b9e094c6c58d2504e6019c1508807100a493c9f193a903dd0236110808d1b0e10ac6c4884d098a0fdc6c9408d806208840a9874306c60d7439f80d3051255c430690450d3a1a7c04680eb04e634842158d23109a131469687191a5503ae00e87430e8225ac2df85e501d63484695842b1a46213438c8d2c81d74f3c422408d811a094c2158d271c0a09cc42284f50fda412c6ac40d386c60d7424786c7051603f406980eb0d5e37e2069c5590902034c5e98b9b04ea38646fd84671a2900c600485590aa6155c0028d730062497c091842b1ae2017642684c51af61c646bc403180120ef40024001821a054c0448013001201740c581db000200147f58d731aea33a46b580630b9600c4424400180121cfc1038059179a08cc10488931122493c9458837000200dc0498cf2841308246fc8de50d5e17cc45642098d661b4c45686f7043637c2103cdf71c1e33e46f485cf082e23320edc1530e861cf42f086670d8250ba0c5c15300121d0c39e818b0bc218a4333869f0d82076c0028ce91ad634149298d7683b709446888ce30c6e342a0c5c009011a081c0c58d751c1e50246f5418b840e034c029800904a61ac46b98d6b00c6212202ec10d0112004c004818b00ba081c0ed8d7304a6383a103c00919d2094c67d41db80260224086818b00ba0654046c7651bf101761f6800900ba02340028cf5006e076c41b408d8012062c046807d091e1b1c11986150b5203e419a9248811b01740a9818b011a081c0048232840f0074ab887430e824afc2f284fe811b1acc2178bc905b21b1a02ec207031600246b98df71c1e33e435885cf006e07bc3f087e510121edc9a082a505420eb402e8461095615f438a405d803a014c1ab83eb0b560174692807d284901760048d73006e0174139808d1b1610b44448e030a4a1c52103c18b02a6156424080d3040e37dc7078d110d62119c5e993750d8d081e0c580d30ab212040a98009040e082467d8ce308ce0ab44c085e505a608ca104c6b3085e0822156c6b301a60024104842f09fd034e00482ad01a635d2156c25304a2344a104d3750f3d081e1f68009000a33d46868ee903b71f748fb81db1b0e078416985e50411076e03085ae8317054c00487430e821cf42f086670cda555c119415380120d8c1ab82650c5216c2086c089001204346b98df71bae17540a982490316)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ec4998283127625942d985ab0b7a1c3c37886fb21e10a0e154823b06e60d3c472831b05061bec1e742839192250c9c6894880af092c02583a1073e0e8c1c4802100560a0c496895f126e259449d893304760aa41b7835d02c6239418d80570df60d5c1e7c73923d21eec41182f30a8a13ba02bc39f12760c6c1d189650e720aa41c485b30b7a1c3c37d8daf1f52208c0b880568507012c1d1828314e20d3c02583a3074226dc4cd823b13aa0dbc12583cf07460e844db899b052e29b449381d11d66298a1e7c3a3073e27bc493831b028a00ac0108163055206e41c48d4b10460d5e406835686bb16cc2d581e103be0d049ce95288507092c02583a1050625ac4da834f073e0e844d189a105520e24478814506360d7440c91ca86bb0e7c1d089a306360aa41b7880f06af0b3c08f8f84869f028c2d7428386ae1ce40dc804b073e0e24141835d23c20d3a1aed1e113a10a0e14189c903a22ddc47a42838e72012c1cf838905063ccc02583b909fd0d3e4ca944713d90a0e0dc8283288e0d3a1abc04b073e236c1ab89b9266e4edc4e491c1139d0d5e025839f071216e42d5835706ba27b42b88eb3271a19a21aec8db25a10d5e5bb881911b60a0ca88933712290d3e4c581d111d50a0e4f281d111f1092e36f804b073e0e8c1c483510b6616ac0f081df06ba564c125899b12de24b44b9898b0df64cdc46e881b097a51d43c683b92a5223aa125c6df06ba012c1a883f506ba16f402583a3073e16cc387863d0dbe0d4425e83a3073e0e8436f959306ae0e242dc85b303c21e341dc8773049627544f78a6d12ca26dc1b782a9063a0a5c0dc85690476429c82b90a31b2e0d3c13e82ef0faa0732125c7390ace092c4f589b91276268c14b933306de06e411d82bf11b5092e2b381df0df64cdc46f880305060c746e3824a850707844d089cf04760a5c477828284971bec1b7831d181a429c125901886af298c4aa89e5135e0d5c4e4435d8096124c1ae938d10b90d762de83a3073e16cc38783a106ba16a41e786430aad0f3e53889d112be27b44da856f06de0aa40dc83ce86bb0e8c1cf83a106ba171423d85cb0bce17242d045e78f22509c9cd81eb0ae6174e25d935c8b971b8c49b45c983a22ddc24845538b7a16cc38785528b8b16f42d9870f08f6154e2a986470aaf003c37189d50df626e22a9c6e3138111ee53889d112be27b44da835786de06e42b7823b1819012e2d8873d06ae479c2a983bb0b92012c5bb892103a2257a025c5b123ce16ac2de873d0de217141ab83bf0e7e154c3c9869f00961b8c4ea85b123ce16ac2de873d0de217141ab83bf0e7e154c3c9869f00961b8c1dd85c90abe0dcc00085590aae159c2e5885d08f649e22e5c6e306e600042ac85cb0c8e50d44e045cb8dc61d3446491e91f120cd44dc447b83c2078c31e885d0d821d3423d828b119213344d091e90a4e51e44e2404b8002102439e85b903c2077c6bc8d911b5a09441298d171c362174025846108f6384c6ee85f514c117262d585bd0e7a1bc439f85b30b42298c19a870f13ca1bec71645538b6200042a9866e8b8b479c2d585bd0b621cf437885b9092636b471785c50f22199c4c88e1b0d6237f22e2d1e70b5616f42d8873d0de2124c4ca873f133638bc000896f13161e4c2af85670c4a205ca7888c9066a47a47c489728b87170c4ca89910c8226022e1c5c314d2191452045c38c8e190c51d45bf814e189a2ddd0f304a641522d8c379242d16be0f081df282516a64e786e314d116864e486e314b90596010802b02c9162646888d50ff620d4a618349076d141e2dc85ab01ca0e0c332955889ff028caa444fd871e0e444b244f989f20c6c18c88fc89f323d418f89ba89df09d43b544cf8e7a0e1c90b430b8b6607842de81e506160c441d3870c89871e6c91c44a98fc61f24093449392de1b8c4ca449191ea1b8c4904481855253f223ec64d08fa13f42a8923906aa130a23ec351247111d60ce926688531a443be440f8aee0fec98e436182960c7437e839523fd0c3e5ac836118ea0c3c0e98c5887ef0da4ac243c3852a4a521b0d23315aa0c3c62c81cf16b10c3e5bb8ad516b20c3c0e88c74861f2d64187878918fa0e743c78c7b271a1e8c6358bb3075e23248f493610eb631c2187cb5916ee2b540e8830e862701742cf430fa64231d217cc7070e020162176c3fb2ad9008e11e847505124854011826485d315e42fb42e18aea167c02e84fc85bf1b8c193958e85b70bb4174906285b33ea41758f9885ab3e2c9934093882a129c956809285a702c4027801c858f1bb4a52945c80bb182c91c862f00b900fe2bd845d0d2a126200ec01d007d0ab600e955a85430074a1f428f803a4e2a09ec01d027909de00e94f884c70074a7f421b803a13e2104c01d0d09081e00e948c83b700749f240ef803a03ba0cec01d0e05062e00e942482a700743284139803a1a1a086c01d027103ae00e8af081af007432740c7803a490204ec01d01ad023e00e92de811b007495f4069803a49d202ec01d0785016600e85be805f0074017403180be2532014c5f500c200dc014934500620c8c04740318b923fc43d8402980c2172401b87eb0fe2493c9a081f10652023a009c4151e7601a2005c04d00ee10e4203941707d50006000802900160024086400b8246004c000802900ba) (ReplayFast.packedGroup 6 0x6c2de81df005605943bf85e90de2477409b932306a213fc05193bb067208cc38986250d860fac3be854f09a5059602585ab0b7a133c16c879c8057477c2d585bd0bd21bc499184ef23ba0d442d585bd0bd21bc499181370b660784010802b03be54a419c816d0e26167c051854f0466539c0d7413b8276059427f85ab03b204ec0b291df0b7a17a4378804b02de16e40f081e303be0ce418585e7014608cc1ab8493277619b42a9885514190d5e0f081df212e41548798eb70b9600dc93185bb23a61afc8e6430b827605942d591df0b7a0b662f4870c82cb012c23d413b83b2012c2d985ab03c216f40ef85b10462185c362813b03ca13f43c587a302ca1c3c18593630de20b641ab885f0bee1be43e68491225d17de48781cf129d0d5e2d585bd0de2077c4ba8a0d0bee0d5a185c75b03c905963ad8165061504ee02591df02761e5c2d585bd0e1916c602581d90b5616f42d891df067e1e5c386c6f10a6604dc7f484d08b63012c0f285b106a20dfc1a1875b0b6616f4386864e8b63012c099804b03ca1e2c18b833103ca16e42d985ab0b7a1e8ca9c875b0cda1c3432783a50b622174448954110be47d42e582951266073c478485d94a228c432389868b6316cc2de870d09fa003c2d8885d10bf249c0e7896490bb1be452889ad138a261c14a84c08b63284c37c89fe83b3012c2678795009607840ef81d90466028c23dd32103cb217c42e41d98b6616ac31380a7081216ac2dc81e5099e199c0ec90eb0b86092e06e810883b316ac2dc81e5099e199c02585b303c216f40ef85cb04960a0c23d8351074a54e438785c3001e414c8498eb50bfe0762267c5b1099d17de37189ba809717dc02544fd89fa284c1ce893c90bf217c4478954912325d4506864713f1223e42e93e9039e2452446c649068e32fc2c4487b8476528243cc0dd273521de05f931a90c316cc2d5843b0c4d217e9f4953690bb24f49f48a0290ab29740e9895e909b0dcc1d7864723712126347945e908b4104ac14839919e23543e1883526fd0d1e193836d09824a0c1a3918a8bd30dfc2f44815864e350a09dc37f0275202e10795228fdb1b2c31786cc8f9b1be49b0851b20251efe1588c5e8f4f16d4334479f89ae4b3a3b9c5a307d51d9669a825327e11c5e2b98496896712cc24b47038af212c49ae8abc8b43157c3719293102d154619486e31c3a192222ac38707e90e1601c842708a9032e065809d021a5352011c3a5047a0a2410a873d070a008ca6b809c80470e1439e83a5047a496c01144e78ad6139a10dc3a50435141e2a885a083cb079428346f78ace4d6a021c04307c11bd62108c268ddb0c6ca7646d3874a46a223ec77f08f910a61d484288d0f15bcac040ef86b603ba004c00919d10afe1b782be849f095c1274201863a53420eec1dd04011a1639b8cae8cf70d64a1e467383725322328c36f1fbd086ea57821a855b0dfc156464f83c254aa324c36f2a1118fe14d946884ef0e9c13b463b8bae541a31bc3231f210d8e1ca9474840f0e9c10340ef86c603ba30fc57905f2167a2f6c39f113d16a62bc831386f60e8c18942b3856618ea1e8c4b10a4e0bb2189c78306260f42170c78105c107962d481e48b9717dc2e545a9870a16a20f2c1e303ca16c42f645f783be078c2f345ed8e7a54022f5c3a906c917a619f813a8bcf0e0c47445cb8b96012c4ba85e712e624b40e981cf131623ac900896f055249c491e80e70fa6261a2f3c92d009625d40e788eb067213fa2e5c04b076a25d22e4c3a325c1171615492ee8b6317241a885b10b7216ac1d3929d2a7219a42e285be8b934a741a895390b6217243cd85b906a216ac3348bc707e917261a885c88b7f16cc2d585be8b63172c2d985ab0b620ee42dfd4f10b7e55222d8c73d0b61172e1bd85c98b7216ac6c045c5a92247741a145af8df6515a2d4c65d2ab116862aa84850a050b561fd82d48a5714ac93f458d89760f7a2abc5750a8b14cc2c544f98942048a277c5b30b7a1a048f1946288f707840f19349050504ee0f281df02750f3e379932686bb16342c5434f8a361bf439842eb84fa09e482d42dd8ace1da216dc44b045a112216cc4f91372276419288f885070a0c4b589a7053626ca141c24b12ea0a644c8424b852a0a5c504405780ae058c16c8f9c82c70bbc16d905680af429c16d8fa88097015c025835103ca077c19d814105b9015e025839f0742058c4d189b9074627bc4b9828300ae1d1412585b30b5616f437882eb077253c4aa485bf29e20bac0ef86c506ae0ca41a788f886af405c852825322510bae1b981e103be43cc84b85bb04ea379c3a4416380ae1d14125804b07420e7c1d185b30b5616f438786f105d6058c4d0831d0df644bc1dc91d682c70bac2d585bd00ae1d140b186f10496012c2de83a3073e16cc38781e10df6475c48683b90d8653c2175c2830372015c39b824b00960e841d1838913aa266c4db8371055208ec41488d512864e34523416382c6015c3a2824b00960e841cf83a30b7216cc2d585bd0d3a1c3c37882eb133626dc14b8a6c85d716e42d587450cce0bac4b589b30c862892175c1e10df624320b1c0570e8a092c025839f074616cc2d585bd0e1e1bc487881e120c2008401582ef05d63e9c852834102c50a0e02b87450496012c1d0839f07460e24496893712ca)) (q (ReplayFast.packedGroup 6 0x16f62de87748b6303ec48b85650b6216f60dc88e68a3316f40a385190c9e1af60ea893e8c9f051c2b283c507924e344a5855d246202fc1a5896709f6187e2c289ab08d916f628c81d1078e0f2c2b284e310d21ef40ea85bd127e4e344a59229017e3e141c383c70796159427188690f7a0f141e4855d08e618f41fa92e70992374c6e885b08b7b0f141e48961127e157c9c687a32462252c49780bf0b73191c23945718df21f1a28cc0fb0a3229944ab81b9039e15b40a38a0506f20e8c07d9539146e15c49c28a5e8ae31cdc3784557818e070a28cc56b0e7203ec1e389570372051c23d85b089f703ec4ab84a3292a256a270c0fb12ad0d2e327834b0b7103ee07d889909f627d43ad8a010aae23fc28c84e1142a4d8c7ee89bd141e15c49c98a0a8ae30ca437183710c32154439a8977117203944658cbb13f5155e07d84fb09c2155c50a44fb89c215c444c8b7726c64c843c787890b7a29cc4b38929145a275c28b83290c321b8c2b684fb2b121cd22b8c4e10eb63bf452a44e18eb622641e287130d7a138450e8b7726c6244430f89c7065215c452986e319de299c4f04571a4621e3c2b88a390c524572270c7130d7a22645bb936310a2048c28b83cb078e1be435f84e1073a219c4738939116e0ca46054851a46222641e288510f1e15c451c86290cce4572428ca2912c20e7435f471381f61c4c49f47c786521cc2389c75b01f628042b583cb078e22644fa85170df2138491a870f91ba508a378c5610b611af63ad856b0ade2542333c5170245193e39c83cb078e0f242b586f910d519265bb890a88d70f141e4856108d60eba2dec7910f1229ba2d8c3cb078e16c207dd2330bee03ec2de892907221d6c35f89108b7b03ec35e875b0bee14842de45bf997a037457640fb8b7e03ec3248fdd1485192607d85bf0c9e03ec2df87a313064d8c4e186e306da192433386431119199e07d85bf05361e8c4c1464fa72628f2324c0fb0b7e0cac193890b2402270a07dc0fb0867143c93f40fb81f610cc93f40fba4fe192407d832b064e4d8c29988f68c931d142fb864f0c32039432444338a663f7433340fb86da0e3c07285f70c9e18642ba84330dc603ec39986f30de220c43d5870d0536190c35b86710efa0d44a9c470da6c625c2378c38f01ca0be40e78971240223b207dc0e50c9e2264461883525660be407d896c88670db430c83c5078e1cd445c88bf1186232c3e38835252210cc35883b68c9324bc4b09363127219241938e1e8c9f4e4c2ba858b0a66193a35fc5170b7116fe2df927e8c3f145c29089108b7f16fc30f853312521af60e789668b7f4e4c2df46679246073c4b045bf8a6616fc327c91d039e256a30fc5250a1e14cc30f85bd839e16f22e5c56f0a9916f62de89508b7f16fc2e581cf24fe143c29985250c3f16f448845e98f2a4c822e5c5cb0b6617a42df861f039e248a30fc5f70bd2172c2d985bf0c320e3c90089d3064e490c4cb864505360be4a2186bc8bd33f742f486450c3d17a62e583c50c9e22ac3de85e88c9f17dca4f829b0c3f1e8c4ce45f79132048a2f4d35708dd16ce1e283c90b65172e44c84f88b7f22641e283c9128a12842df85b312c1170e8ee88e68b7f0e1c44c894509420f143d181c7125e02fc322829b08de527c3ed88b08b670db42b085b28b7b0e442dc45bb868a18da2dcc3cb078e1be49b0856b1cb516ce320846b197516c6249886909c516ae1d786470b5323443e5847284c70e1c1314553a3be23fa2a7c3fb27ae51f229ec3cf284513fe1e3851b08f613fa29dc70b264d13fe0dc83cb079215b428d877510d213ea27ec0a5035d11ee23d923511ba560a27dc3cb078e051c271400b8c22002a278c57b28d513be7a98e6e899f031c269449387920f2c3ba4491874a489a23dc53d0a761be427044758706036c90a442186420c8c18e8aba86af12c4027888b0a1a02d4041802e862701f4443430b8252040217cc36b2b150b862af9165266d033e01780cf038d0b6694e8fef12121eb2102c57326d5008e13980670409006e00d80228197006c06542d380360c4a156c01b0b510a8600d861e851f006c1694283803611d213bc01b05f1017600d805c84c7006c170410180360402104c01b09e1007600d801c840f006c9f041e580360ab20f1c01b051d04f600d813c83c3006c13b41df8036098a0edc01b0411067600d82068317006c0ed4165803606720a9c01b031504ee00d81528273006c09c410d80360432075c01b01d5035e00d80d6818f006c063409d80360272034c01b10a1016600d80688097006c02c402f803600ba015c06b2729009e1cd91f280431e74875401b809604ec015801b099e4e4c0f2401b8b5616e40f181df0276179c0b293930cce15d401385b303c2162c2df802101ba170c801905f219a006c3138861045a102486084fb1cd5006e2d581e10036077c11990db014e0fac09184212165008609d802b02ca4e4c2ba85bf0b1616ac2dc81e303be179c3338027009616cc0f080210212071c0e1822d014e0dfc263875b0686120c20382e70b86430486d905f219a10549bd416580560592013c02b009604ec01381e483b31a3c365416580960792013c1e303be179c39f804b03c2006c010802727260a0c1d4828b054216fc1a185750b1e1d6c3b6864e805704ec2d985ab03c2) (q (ReplayFast.packedGroup 6 0x6fe0df828f02a601f4038846f82fa0644722446d8962103c22b94b5051e49e21e7cae90d1901763b6805c862b17642eb845484071014ab6400b879e0a0c005851f12462ddc2d9400ba3be0a0c28f83cf08da002c47382830a3a147c48384b10ace1ce428781b9073a080c485855d0926236c18a446d88de147c28991df1221002e236800b23be11be2898a52801711b4287847b157a0f9c005815b02ae00bc23784b10e7e15e42ad80b524c111ee236851d157a4c8c2f28137145228b46af85532acd002e005846fa3be29ca005cabd026e4c8c2f2873f0af24d4c955800b035d11b628f89231252144c48882ad0c9d0f3e14183cf0a3e4d8c2af873707960f2447b88171192239c0dc953a879f157c1e483cb0e6e0a0c2bf846f119215340dc83cf08d911be1e7855f16ee477409b83670e961b7c991846f13f62804a18851113e911be1e781d308db4eec4a543cf8b0615fc2af8737078a0f2c1e483cf0a9a214c23643cf8b060f3c0dc846e88db4dbc236446fa48624ba095c135025621f4080815b012a06ba235c7670ed21bcc338854e804f08ec01343cf8c8e11aa18ac3cf0ecd0a0e141831508de138428c85b108f616e427188ed0c3f0e0c94d44e388f632f42dc890b0abe159c39c83cb07920ebc464854d0372138a2dcccbd0abe159c39c83cb0792138c0dc81d30a9a23248ee836707060de43a689770c8e27ea271ccbd09c511ee23d81370c9d11ee2af85670e720f2c1e4938d08f606e42a688c90c920ebc30f8abd0b71187e26593230b731e8c47645b18b7216c2283c4b10a0d16e60e8847ba71a157c1e283c9246202fc06d847a8b63074435e451992a2074c0e88a0116ee2442270c4e1062a11bc2d885b90ace1ce41e283cb079248a405f861f037207449c6890b0aba14642a6878d10a62474251846c8c3f48a405f85670e720f141e4938d1296157428c878d12b6128c30f4519a45202fc7c283c507960f2460387ad099618f46f085188b731384237892303a225822d8c4e108de16e42d8470da09230a435fc45f018d16e60e981d511cd16c6270846f0b6223fa270c4e1026e3e149978a0e89c311bc0e991df12c111be18a828301f6292c23789170b720cbe50280fb23be297c9dd8a370b56498407d80bf01b6138419745b981f60c541418a4b01f616e4237c0fb08de297c35f8a050f4626344ab873901f60f141e583c9037215bc9c68a370b56191c2a6885308e61c2605f923088df03ec23786618cc22812237d229017e3e1407d83c512ae1e8c9c680c9131a28dc25882c7018e272c38189e702c21c343c6870914b2236c32287bd08de12842028a230a4e55b2386c38726a91c2607d878d28462eb452c86f30ce219d44d880f9080a2a5a381c6fb0de30d8c40d870e8d7f03ec330c1cf12ad16e65bb891689f715344c688530b711386323898c862b0a0c07d831509f6297c5258a6509c203ec1568a05039e194e8ef89168b870ce460145bd9abe529422a459f8e16167ca3642c782820b1c6af45538e7a1c0c09b8d5e89f70a0c18a84fb0aa616ce50781d312c1154e4b081d116ee248a27dc4fb0aa60ab45bb892903a2259a2a9c55303a607541c385c28aa7154c2d8c1d1127d167e242850c8a0f149c26844fb85060c5452a8a53069613ec5004315862a29542838a0101f6292ca4a938d149e28cc32084a308d61e8c4c4450781f6292c27dc1d312a10c5618a84fb12ce074c0e88a1516ee24a227dc3150abe1cdc1e583c909f606e42b481d30ef2234c0e888170a0e4d8c4de4507a71a19241d787a30e1913ee18a85790e7e13ec258855b0a0e256ca0b868f08be30a406384e38abe1e8c0e180bf09c5141e49f873f0b62505c4a544fba71a252c27d949512b6190423587a3125d0d5e2cf877d0d1e1e7218ac0fb14ca1cfc1ab80fb12ae03ec18a8a05071e15e407d93630f46272c4c686e305be0c9c31f8d430de6296414a842913610c5639f831506af505c2d5431581f615e41d183790e7e12c49b192f923ba4cbc918855b1396245c08f80b50dc60ca406392bd054e0aa44f3870b28da058418a83570a0d16c625185b28b530ebc14a9206869715ec169432f878a0f242d4951885070cbc14180fb16ee477c9219261069616ac521855d14bd16ae07d855f0ac228da1a5c0bf01f60f141e583c90696297c51b8957131a1cdc0dc856d0c8e14662a6885308e50d2e05f83cb0792159428c81b90b561cdc0e9854d10a60d2a2d5c1d3141d05660aa8159020114664b080bf01b6138e1e283c908f724bc2d5894a86970f141e489770b7227ea197d3bb0507146447380fb122e0cbc2af892305060f1c23d89290f06138a141c0fb122e0cbc2ae890b0abe248c1c38661078a0f1c3d68c07104e194c37388f70096239c23d892906961bf447d82830c1a45fc2629142869703ec48b83cb078e545443787f306c223ec38482830c1a463a197c0fb122e15941e583c7065e1bcca8a834b12460f241e585b110d10d2e1a5892901f6245c2bd82d30c9d16c639b85bc865f03ec48b832f12460d2c49485b10f06193e47f81d311cd16c607d891711ce4f2c1d184e383a623fa197c32f11f61cdc07d89170aca0f2c1e3864f09c6052c473432f8e6e03ec48b856507960f242d8814311ce06e40e9877911fe234c197881711ed193e1e583c910d2) (ReplayFast.packedGroup 6 0x2da428f934f08d71e8c58c440593e62b745548ae514fe2b9c1cc84050a1e14743d18adb152a0f4c2354405a69e1e8c54a420381661cf49148f85019209ec4f982030a8607445968b6116d615741cd84048a873e1491480c9040609ec4f9873d15ba2aa453f8ae70aba0e64202c58510fe47a41d542038a1e12c4063816104050eae3b486710e1909ee94e9229070e1cf42bb83a70e1651b42cc8101080a05849b840b3875602cc2a181d116d615f4059854303a254f45a78b2d16d20e4c191851f0e6e1b6c3ce868f26c60d0c59f8591222e36e437182a906e2232495e88230f7605c413d82f08db72d845b486db16ce19043d1866b026644b236dc68f0d024664614911d09e60d0c10c80f303c9150e56e8aa915962b9453f81b9109d02ce1d580b303a248a494e8b2d16c22dac05f80c91632147c2ae812b0efe2d9c32282970db616142a1847110b61ef43ff88ab27061ae41b78671167e30a40f246db910222143de87ab08e21ae4a4f84530ce251f45af40b38e7a0eac56e8aa915ce157453f838724523e1494e8569017e2a54095877f15c6191414b885d0b0a143c28e84b1058e1d7456d93270db602cc3b8836490bb220444287bd0f5611c435c949f08a619c4a3e8ada82574a743d68c070bbe04ac42ac75d0cd104ae34087010255214e14b86b8909f1cdc1c987a326c62a543bacabb04760ebc1b9929687570eac2ae871595ba19fe0e88b6087571d842be867f0f2e1c544298acb0c96143c28e8adb09624c9c1d5838724523e14163875d0db60d943d180b28cff15dc4298acb0c96143c28e8adb07a212c41fd877522ee422433f884f0f72029c0488ea090a70744428cb4f102b147c325c5670c951fce37d8aca8f8f2f8c3208be48f7f0c84553405583fa01540288d5e8f4f0dc40b5477d834a1dd4ab6477980be05cc33c4775834a394a3aec74329590dde1bb88ba8e4f0c5431342e987f615dc9108f8b05d11c4e7b48f650e4e3d52387cf1304ea3bfa176c15b05d91af6310804a8d4318041fc468d8e7a4122344c73f19fd1a0e2eb94d28cc715e4a3644d18b4e235a25bc3fb0a4e1342159c4b7056516e60af87be89a315dc10c849527ae117426842b38e0a0aca11ac2350b7208ba330c2332b4a492232acac503a22d22268c60b25b9034e06984d08ca7109c481454f8a9e50d2327c5e30d4118d61d0823d06ee48b4135891b0cc9178e2ac919b0d5246922acc6a50d5e4672297c55f0aba2bea174c6350d3909ae13585e304c909de2ac947d000104ae095827700961a2417442ed8a5e0bb2324c431084a39e22f5c579262d17963088605089d140e13b82e8810312c4281808124c9172e2be941c81f715e407d45b98bba189a2d9c04d202113b624284ec8b631cfc11e85ea8b5701642de459f80e6113a2cbc1610af2167a210c4210afd164659f881716d11086210832b064e2ae22bfc42115960ca460f45538aa62af2283ccb9261e141a2a9d2e32645153e3318655009514362c886f5139a44d2168c6d10a19056e0ad82d08a0b056c2828077035d0b460ab802e8483099413485d704810ad616882b508aa169c3d34025804a04542cb454da77e11dc22a43fd87fa561a29ec32b064e2b0200ac0150fe114ee1d293a68a33336437d8c7089ff169c3ae40e18706038227dd31910ad138e379814089c31e1c98b43c5878a2e22249c6410c862f3a23ec74124b507761c8838f1711002e00581dc802b002c00a447ba6c62d12237c8890519103e25d84968803186439943cba65e2264000857308ae222c93f43c98c4a1b1a15fc8cb0e6e54649488541057d0f1e19485a0878b1bec5aa43578dc62052197cf890df60802149d21b266d0a0e1b6829910e907261d3870b028103be0778292837f1dfca93946282571a0c23e40fb8e1610a2005c00b01f60a0c0958a4b0a36245c5bb832e828315ec1ab412b81f6002c0df8a650e7e0a0c28784b10af2156c0a0813726462af42f2812b078a4c4428183c703920d44242877c878f05049918abd0bca04ac1e2931109620a0c2879326878b477c0a0c00b01f606fc53284b10506143c48b8521144614ec07d800b12ae06e414189170a42288c0df8a650af21cfc258855b0a1e279c1ca814506460f141bc82ad0746297c39b932f023e05044e582a90dc60dc4167880d0f76208c24082390de60d9457485030802491a1e2c00b01f6198448b41bf801603ec4ab800b01f615bc0df8917078e0f1452f43c7801603ec32981bf801603ec0df81cf140906fe07d800b02de0de41e381bf14bd0f1e07d800b06f20a0c2908a230a36292c1e483c7104e272c91492f902021c0c200809913ce058423743c9801603ec1e483cb14950f2607d800b12ae0f2452f873909fe194a1e5c0fb00160f2452f82c7139612c44ab83870e7a0a0c2878e7325f2477448b852114460f2c46e881b209215dc1fd845f264e4aac01786f302c20d8c4f343cb801603ec14183c914be0e1c8ee89170a42288c25889570a1e14f21e4c00b01f6255c07d87610e8a1e5c5bb8379037f03ec0058283122e0f1c9b181c7038a272c0df83cb0b560f2496543cb81f6002c14189170a42288c28d840f149504ae141850f02550f260dc83cb07921ce42e5409b813600ba1e2c1b924c202fc39b80fb00160f141e583c901ba036c51b85ab09f5)))) (q (q (ReplayFast.packedGroup 6 0x1b7c18b859516a62d0c154836f059e16bc406412b816602dc0e8839b0ace550c5bf837926c648c497c8b43020230a440b8671205502de05b812b0eea2ada095c59f016e04ac251815314f20a4c39e8f8524524a7454786450d1a230c42e468d817e0e742b387db11c20eaa149c0b702a6167c09584a3156a19043d1866b1109054e2cf80b7025607440a9929d1626191491480bf0946159c2ae884f0b0a22043de847108a61a320a9c0b703a2167c09584a30ace2ce43d18b13109e4d3a095cab303a22cda05bc59f016e04ac58784a30aba0a4c39e9229253a02fc551864502a622ac3de847108a6412216ac23b052e215c3ec412b8ace167c2ae812b1f0a48a406488cd0946246447087e905aa1612466c12b245203247c280b30e7a02dc2cf855d05aa233447342d58a1e147409180c701ee0b52473c64b115b299c56a412b8ace02dc2ae88ad0946246433a88db11be238446587ab0fd204ac2c287a31542190494787250d6922b61cd8567016e167c54488ad093e048c472886b11921f448f487690ece19c4379827705a1239606d88d7814e0422456c59f016e2c343d1866b153e191c442c57d0f2646aa05bc59f03a202dc05988ad0b3e2e4c94e8b270c8a48a405f84a3110a1f6c4588153825619c40a947db8aba1fa43ed93a0915b07445c98b950f462c9c448823b052e215e46887fb0e12215a05bc0b70ace07442ae929d115a128c48c867511be23843d587e9025655dc2c248ad816602dc39e81d10b3e157445688cd893e048c461c1530a4e412424482d4915b20545338b58816f159c0e8855d016e128c48c867511be23843d587e9025622362c2865d8f4655da05bc59f03a22e441cd85670e7202cc1bc857d0f2622343d1866b1646223c11d864706e64d3c4648e211c4a127c8f4882302464cdc3b482a716b219c41cf80b706c9167e059859f0cba1e3460394f51f0a1b7c08f88c3156e2a3c91d83c1073e0c5c2ca8aa7115a2a92461cf85023e1e3460386df29ea07445898b3b24760f041cf83170b2a2cac59488ad86de0aa4167933b101919762cf80b30cba2ad455b87a3151e0ebc46491e9266e299c553465d83a202cc2cf8b3916761e8c58983af119247a499b8a671655099e3c6837b0cba099c11486cc8b3f078c149c59f0f4602cc533829315462c445468ad904760ebc1b9873703720e6446a882905521b6e9b18ac885270a4c5508a8b15ae06e499b88db0c9a15569b18ac68527155453b829314f9155636d83af119247a42aa8bac85a315dca3e82d124411b6e9b186da816f15dc1fd80b72441167e45681d10f461574059859f172a2d7419188bfa6c64cbc5a6870d823e4cfa2cfc1d10aba1c345ad88a3266e1bec191864b11ba127c3d481232a66185c1fd837924624be429383d10b3e0402386c39b0ace074438688af962e0b849b18b14915b299c059470d875e23248f487690aab19c413b870d265d0b462aa80e72a4a0b423b1c56717d21d8a32bc64719c1076e0ed86c88c9b0e6c39c944684271eb432b94f500aa301c326805906f248a497c81010c3a084c452c097046502de05b91d9286502ee346875d0175228e28f8a8a91232e541d78b26911f2e441d78b22911b147c54448858a3e2a3243dc4770d8d0bae28e851f1501057e0af82eb1e0a09d4780486fa7861e4a435ca9f075e2c32434c6410c8a2a82430c6410c8a2c9242fc6410c8a2ed242ec51f0a3a2aaa42dd307203d213e28f8a788eeb074459d415fa19e42141398f24816702cc0af81d50ee3074c541459796fa12945b6454f88ae153a236c52708d9058e37981628167118405945598d6215622a6c5550b2d0146028854c8e2b0a5c43d44b38e8212ca2e8c23d0dad010e2e880428b5f0e4c2d7424f8e6e093a342c3270d0916261b58588869f0c8c1a7412580820492385c41725b1160635795a885d30e341c78b3083cb149c16a40b38166127c091815f03a60754059858105d229e45458771071a2a340f286710ed2236c4658cad0c174d8c53d41e5a44230a407981e50f461c2a174c0b30946057c0ea81d303c62a2216ad22105d2182c16a4403871a0e441c78b3a82c30e341c78b36817702ec123415f8e2a02cc0af849f0245057e05985830806057c0e88b690962149c9b19327167e1bcc1e3415f8166160c201857d15522b74572868b14fe0e640dc87750f2e213c1e88527159605840af8e0d2092040422f85568eeb2b9439b81c90d1e2b2c9108c290f4603cc54a81e50ee90a4e14983ae90ab0ebc54a440390aa078e1c3875d03c6054e1c38c2902a6100a42ac0b310a71a2c0e88b6109462d9a345cadd09462b8a2dec6412a3116ae06385bc83c71a2c0f180590d821152201c75d0e7a086438684030b551ffe14a8a9e84f71e6c3d68c070bbe2152095c64510a502ce05981d503a62a0c53c812b15161dc4546827b0ace0ebc2d4934f11921c8ca634771951615f40e48a7d064216a413dc7a314ed04ae53c8f85253a29dc0958a8d0ace1cf41c683ab11c620d41e18327058e29ea095ca7904f629f494e8a77052a08ec1b59229017e2a0c09583210efe0f0c544882f0c8a53021e1c36b07851c2e53b8a7b064e16a236dcaa315260b8454845a986da16a22a1c83525651016079813c84070dcc14b8874816715f40598203039227cc20281d116c2) (ReplayFast.packedGroup 6 0x1884336401b8b3e04ec00d80810b5e01745448a7f011215f407d9229253a02fc53b8645053609ac34d84e10fb62a04458949e81f72a2453f8a8b0f3a0db489386710d2e21d411e829b14ed0206044801b0af204ec02e859f14fe02042f580fb08521dfc53e86f30e021c1c545832108ea29dc32383af050a02fc46b82eb0b42182a00dc13b00ba167c53f855d01122a342b38391027207dc54484a3253a29dc322829b115219c427080890afa0bac00d827a83ef04e4546922901923e140fb82eb0fe6031a0fbc0810aba192c0fb413994fe2a341c88567151604e453b83af119223548f488352ac60f3c54484a305f21c8c9a743cf951a159c53f8391151604e453b83af119247a43b486712ac61bcc040934f0a1e4f4c07c80b7079e30a4a5f413994fe159c2ae824902722a2425185bd11a61fa444641398aba0204124865d027209ea142c8d304d61f6a13dc64b14f907de05b8a7c8103127c1428a8080bb07dc0e985690276022413d85790a0e15fc345929d070e3e1491480c90972143c28e80c7095e020402e84e089732b8c54a8645017e15e439f855d0b0a22043de847108a612e434d880b020115fe1bd87831f35141e044827b03ee15f42cf941c84f707dc283859f253a15f413d450783ee04ec2be85070f3215fa346c28d043a03fa2bfc1d315ca2b8c320868b0f4619ac8d5450781120e840fb857d0e2907de0e985690276157404481f70af202ec07d84290bd61a4438087070efe11d45728a95075e234c3f485070d1a1612283c1d315ca2b2c28e9363095e141c55d857f0e1907de0e9813b011207dca658ae70ffa127c14284ae8ffb48a40648f852996074c2ae80b71596192c28e80c7095e1fce07a87338132041a2d8c0c70b6203d460384550d8218d2346c49f09c212ba09fc13f0d1a18d20fbc1d30276167c57387a3152a2b941d788c923d2508c0fb87f28b5f022424f84a30b5e2bba38ac7932475158e19d88b2893b2c8c3238b9088d70e94960413b83aa04ea135c5af05d508f61c180db242a19941c1823d01b609aa105c23d0bcd04ee09d859f03a22d3c2ae80890afa147c191820b16ce128c4288b6b266a50741ee869b09c22c6491486f30246191405f86190fb62304399420b8112167c0e8813b04162d3c191851f0aba11ac428858516d6158c214946126c61bcc5b485a1167d11ae044849f050a2d7a105cb4f0aba21fc44091e90f7a232c99b8b6b0af2082c5b384a308d62da4914929d017e2c64322847108a6085e07c849c841715e421485eb0e021c1c3bf84750e2a2da209dc1d50ffa07442cf80890afa147c09d81f7003504ee2ae857d03ee2d9c3ce84a3041627cc2c24139874a0e0c11e80db242a09ac23e813b0272085a3fec1d5110207442cf87fd0d3e232c044857d08d6006c5b4446b875e11aa3fec1d10b3e022405b8b668e2b0ebc58c46bb827e1a36098818a8d13083c146401b81f253a400d827a88eb04ec23a4635874a0a346548215018d16c606386eb0dce03d410a8139051916be34d84e083ef02dc044411596d24d3c58c40cf874248ec94e879306f208f406d85b10bce18d4ad3811503ee03d4067459f855a0222270c0f924410b561bc923125f20402156c37924624be461a8100850b03e43499220817715e427040b781f20a12059c4a3269d022605980b7055a525405d8089155a2be457d87a305aa2a62044c0b3016e0ab4a4a80bb03a22cc45be8b7f0f462c7404486430fb20b3e46887fb059d0b4e70e8816852756342c240bb816e02cc05d82d305260ab455a4293a92a2acc25184b126c61e8c9188689154a0a4c54742d383a20b4c1568b3885a7525459b84a309624d8c3d192310d122ca45898293817e114c14940bb816e15e405982d30175165e32281e4817702ec2ae80b3016e52542cb8a8b151219049b187a3246229ec53b80bf0dc608ec14b874e8b2f4d8c05980b70176299c1cc81b9292a0e8c2cb8b0d09461e8c3358aa1052e19148664599a93e048a2cbc55d0b2e19043d18599152248c41b987d9017e2d022ccc7a30c8215741b888170dc6233c46887c30ff64f4418b82cf241a2a4a2cbc73715aa2b141b882a9063a205c37192bd1192047c41195a70476036c54f42cf8e124e0a149c6e310c502ee05b80b306964d8c0e880b3016e02ec451949517222d2c3d18861164a0dbc38481e589461f6c3fe9382817702cc05b81d101764d8ca4a855d03ca128c320851f0f460a4c1d788d3058f1c243ed4293962e04ac58a41e596b22d24095c32305521b8c9d192bc8177198c1bc83a30e7e1e8c2cc84b124621a242a68100816f02dc09580bb155a0744598412b816e2bf4074c1d1170102ee059812b016e2a0c0dc839b0ace1ce40f2929d153208ec0748af91232236c54c823b0e7a0de41cd8739058e02ec55f836f181a54345978ace81d34a7454c8f85023e0de43c6889f078212f41cf83170b2a1b7c5678abf05520dbc07441e5825602dc0598afb26c62afc170815394ce2b3a095c0b703a204ac5be891911b6237c465880302a63e14914929d01922c7438a80e7052607942cb42938cea4a7458e823b0736246446f8803052e0a040ff87ab0ace22a435d863d0c2e115465a88a5018d054e5be8b7f0fb21e8c58e412b816e0744059812b0f1a53d47c2889f180e0f0458e811f073e)) (q (ReplayFast.packedGroup 6 0x506c3a3956081772bdc105812b153a053c05d8ac2829f0dd4915814f08ea2b4a05dc3730e6e06e43718943119223548f487bb14ce2b4c1ca931f05520d84585882915fe08ec05d8ab0847b082c0958b090f1a227c1e0835b04ce2c24105812b153a1014105812b06962c2c44f839f15a61beca658ab1150e1e341e08317071206e432682a910320bd40f1944484171e8c5708a8704162c2457b8a9d0c8e0db42b0812b0e9a23243e891e90f7608f416783b5052a2ac41458ad305ee4c7c58542f795a62a1c34891270eee2bfca2286f32a160bdc07381ff05190a2e2b0874d119247a43e883a5041a04f45858a45284619c43798c7f0516039c1af94730d0d08f6105879704162c2457b8a9d15c22a1c1678295156230d409e8ad3047a0eae1c781b905521a12167c20b16122bdc54e864715c22a1c1c784c12a09082e94e820b02561a4c07c828d04320414041810102623e12105ca9d025603ac5858ab1190a2b841058327047b04bc561420b95c20a541c6836b23ea0f0c57f882d23d21cf45438f850ade0eaa095c7a301f704ac15680fa82572a745838ab115ee191407d820b161619d411e8b090ac20dcc095423d950e15bc91480bf160e2bdc32292ed06de5412105cab1153a0d2c5848373160e19141678cba81f703ec2c8838301b64a741059215047a18bc07c868c8a87150c471412b948a2a1a07dcab10b224a745708b0906da2c1c14c8af70256235441a92950ac20e342c88ae128a60d5c07d8ac28b232b845838af7153a191414d85910f36167c33590ea8b3f2c1c57b8a9d0c8a0a6c9148f85180e02fc08f86df278254122c8c591160e2a7457b8645160e2b84543838f07521cfc14d923f07ba03e434d879d0de60e1c91480bf027a2b4ca3b82f9105a20bc3dd87f70cf6512ca614591950e2bdc5588ae1153a0dac58386450b222c2c2b7953125da4d5c5844591960e2b84558838d153a0dac3228591070e48a405f80c927061fdc41782f9062e514c19383a7158604bc46c8fab007e091a2c8cb0715c20e34584863f2a0915fe18984988a8f1be454d4515986a04be1bf8f93025e141e08081c689731d6c57a447b8eb62c0a23ad51f16151016a458ac2879f1f9c08083c781ea1a6c9fc43c5986a031a175c0a70c7109168a39191084e3a5a109c213155108fe3df8aa8842f4d8c5484213864e2a92095cb071612240457040e9a6c604ac074834b0132085a0eac6fd0b4104ae109809903aa07445a98b4316fe550c0958b60842702640ea81d114ce2d82074c09901d20264109821783aa19fa109c0990036299c10b809903a2084a10bc1d116f1084e5a986ed26c62d0a0dfc78d042504e63fd825c81d70e1c3bf868f037e48e434086d501d618143654115966e0a6c589409983aa4d8c3d18139047e48a405f801b03a22d8c28a8565163202642ae8b3f06de04545b388530c8a07942c28b2d11021ef423884530af604f410b41159f0a006c0e88b630a2a02643bf8c070f5a177c0ce81150686132488f423f803607443d1813901324d8c5b18b3f16d214542be83c70de61bf40a083a7169d04e604c93c301320d2c00d8099047e159428a81d1292a04e4122849f058f048c142c13b05a9091628a856503a215742c2934f10fe22045c888670f7a19149188a67017e2d6c2388149050904e62ae8b25162a04e4591423f83a22c7ca4a8b850c8a128c1a58b87075e234c28f82c683ef0aac19892fc827b03e41068c508273128c91194f2822b0ca40e88b3e81f7036c19881f52422249411f813d012e0844994409983aa0262067c3170df2168204cc099022a04e42ae801b0afa55d453380fb094607dc28a858510fe220443387bd1196091406781d116ba2c9c44881490c8a48a405f8471050b1bf42a34245aaea157453380fb094607dc28a85851102232c3fb887f0f761dd40e88b5d07261e8c1228b272452191411d8297017e16ec12d424583a222420fbc1d11711045604c801b03ee04542b3855d050a128c175851503a216145a7948110fd04560fb80990036159c2ae857d050a128c175851503a2161443f91e912322cb407c85d1022a03e42e8879b180e1eb42ef8669048a1b4a1a4c215012e08ba175c1d116c50a160e88b6683ef02640e88a670ace157400d857d05d6128c14285150b0a21fc440888323d21fdc3d489191f2e2cac1d080cf162e19149a78b5b245202fc0fb91e716790a1600d855d05d6128c14242eb861e2e1437693630ca90a1640a8b5483ef0dbc37c9361104a0ca4a9983490d52096a07dc1d11725026600d81d101f62d8c5758b6b0036026407c8693020e0a3410c80a7111102660e885150aba07dc46d88e111961fa42c2849f0246026458c83af16d248a47c280c904d704ec06340998706036c94e8d6d03820264202859081f7006c15681d104d607442ae8a670e22007c07d8b5d02921bf41918fe10f1a22fc5ca40fb81f609ee3c683c10b2a084a07dc1d101f62d6c3769363169503ee0e880fb11b6232c1d787a3115d03ee7cb80fa84d72e2428f8a6716aa0f1499b832311ba1ea439886df04d62e1c3c68c0684d7147c1e3847a813303dc04c810283ef0744a3c8b2c827703dc399413983a22daa07dd4791655006e00d859f01f61dc456e40fb83aa167c00d867e81133e1491480c90b6102063228ca280bb) (q (ReplayFast.packedGroup 6 0xed41d9827f17be0ce419f8561148a2ec45d286a92a3507c60148217017607c460c87a319b651041418bdc83e3490c3b087990e7219aca2081f10372099c900827083e315bc0518339225a0ec40fc832703e254c45f541f990fa04d40fac159035907c660d8bdf189208fc976419d85222ff20abc3912a39032e33a829921dd00a605d81f1194200a410180cb16ca4cd42bd80a318ae327464f86410ac2067418b833f185e0aa437194f3257a232408f87bb06c2325429484b10a0a06bc0ab809d24c106763ce819d225a537c0fa837d27aa176409d419d8f3a327c31d8665027616d40fa94b9185e537c4ac40cb8672028c1d3879d028206740fc9261256a08bc18280ca840707c405d929d005104ee11b813b045d00a665091df0cd650745fe802918ae0e4c5de823b193e0dcc2b08737193a19143ce8e210e9a232446888230ff60aa49c1823f185d00a65de8bfd193a327c5b28399074e08ec14b83730ac219143ce94590e9a213433888c911a2080c40087ab01460ce425082810d6e3ad4014912c83e31e8c10b866b288207c466e879917c20bde14d90ea859f09fc87541f1842e50740f8428b99b61e7487583b5225a0ce419f8c750756311a0f8c1f1171607c45ee8c19042e336ca2080bb050706e411d8295071a158439b836b0b52546442688c911a2208c3fd82b9268e08fc623427f876a44b20f8c217283a085ca20866b03e202ea11fc0bf10f907c63ce8e231c4207c4a1c920129be09c411f8b990c7e306a138cc49174a537c2d48bea84cf50e415b94df047e2e6460d83ab17e108fe1b48299252a20bc4658cbb17be511c63b41f181463ad419c912d064e44b41da83a728b2067433885c1047e07ec829803703e21f949a08091094246aa11fcc49174a2fac141823b09422134048803704e104ee30492490276189a11ec32705f1085e8ef80ba84271b8c1b88844829f15bc97640bb802a014664282d4802b005405d814f00a1082e1e99360829f1d6c53f939315ce0e7456e8eb315ca2b7c3d18a9506e64d8446d88cb029d005602880bb002a2a0c1c7939315fa3acc9b1875b15f62afc57a93610dc60c9c37c88dd0f5210cc39840158f46014400a80ba8183191c06083ae838f02fc46b414f8ac20ebc3a586e3042d043ea4183ae802b4e4c00a814f24fe071c34980f9021d071e53c8a8f156e0ebc46491e92b061d6c557414f9d662ad434980f924fe043e14681070432185421e80750eb6101a060d42d11a100569c9814f24fe143c0e385610426039c07b812f002a0a5411e40158ac20db439c838d04162a4453d88f30c8e08ec2d483af0372291446488d10cee1f4440088230ff61a1c13f93471fda043c03580c301820052109c1c724fe143c9b185612726053c109823d95220b7c3ad85468427191c1d788d10ff65134082420b8ac20e341ab41c7a726053c7598aa10aaa0a541b5832723ea11ea0a7c38d1d662a8c5888647052a130436d40518f460142095c28b27050146028812b15f22b7454c8a830c860a6c1c784c126c62afa095c0510176053c09581c7156504ae05d80510256053c55481c78e8a4c8407c927f059e1e520b0c2eb024504ae0288745017604ac3b085e8825715843a28869029e04ac5518a8f24fe0f7428786f305be085a095c5730ac216f414d812a829f1d1439b8267029e0e6c0b08ae3153e2a24435836d0c8e08ec42685a903722324468882305721fec562882b268d05862b0874510d219d40b08a9514ae29fa0b0c6750e8a21a42b0836d050654c452284a10ad6048c2958a84829f099c1378561029e2b8c54f81610c8e0d5ca8c8ac511a20dfc3fd944d038d053e3a28869029e2a54573857502560eba0a7c74510d215cc2b085bd025704ac46840518176053c1058aad15f62be47ee8afd15ba2a6414d836b264201448fa84b880a303e4028420b8176082c3b085e90176053c109823d1565084e05d814f042608f455440518a2a0142109c14f04262a3c11ec0f9245203247c28107012e031a109c20b029e08f41094051862e48a40288421041a041c118828d014e0c5480f423da4fe48a47c2823d064e0c8428a83170192014455c8349018d08f6322829b06d60e441db88310f56527c2988122842708f411f81f7042508f6322829b06d60e448fa83b7155e08f4418420b829e082c5888ab524fe03e4167c3dd0d360864055810684173e1491480c91fba0f1455b414f829e2be456e8a9915f62a0c1b592291f0a02fc7ee8afd0ade4bb431e883f08a9053e0a7820b161a2b945508a8b10d20dac2b7867325da20ac563420ba6c6082c133c2670ffe2b8a133c299052e2a52105d27f04162a2453f8a7714f61914133420b837215bc91480bf05ee082c29282ce85ef2a7c54a8a91180a0da41938542841708ec105834504b64bb43fb8ae3158a20bc19383c2859f19145718ac516020dacac2428ba7ea0f0a133c36b064e0f0c8fa8831150a08f63d5852b0b31082e1cd8739047605341b5836f1575053e0a78b0f15ce2a8c58882990c8a0dac91480bf27061fdc4558167a93e17da0a7cfdd161a2b943358869053243ac9b18ae5161a0a6456385750f022c34572886902ce0c9c94a883102571eaca4f866f024502ee543820b025608f405d8d3916162bdc2b0837715a64c7c46d88cb102e2b0c0fa833b23ce) (ReplayFast.packedGroup 6 0x9fe42a8adc8487006c289827e819b0e741ca8ad8817b090c078845b019a02f215dc41722f10ad6157804a853f0dd42b141c188ae0702149c73f0af6125a148c68f04310076079801c813f0cf412c409b813e026a145c28f03690a0e11d829709f61f62140c0e915e909fe0748a84804f19d4013427181d22b7a133c4b10aee0fec052844b07ce0bb422f80f3092907460e88299052a2c8a0e8cb67052e2c6209ac1d126c62ca40e98b7717cd03be09a887d02b203ba130c55f0fb2129491142598a52028c8fd41d1a6c62a940e88b28849f2fa4ac14099958a026461e424790f608da11fc457286907ee0fd86ee8423144c64041f9852e07e2101d417000211b41e842018f462a420fcc5670cea191428441f58a3e144c55741f185261ae20f1c2a9072654347c041e181ba04120dec6e30e6222dc45c8867119652ea0ddd261026e07d20cbc23b0c861cdc0cb82b9049e01620cbc7370ef60aeca55825882bb0afc417412d829a04b203dc07b0431053e1a98f36829b05343248244829b107c215842d1cf904ee74b954708323a1a096d5791d2904ae93987d280174a7400540fba4e6542a077c0a30359002e9b1800a81871a4c14f4015856204b4813400ba3be002c0df8014804b0dbc40782cb0ebd005691480c91f0a00541a18055018e025c9e2822e802b002c2f6800b016e53840058055070e54e400a922901923e1401280c317fa0e6c0f18c95018e084404b82330c2e1f32061c00b039e2cd45908b47052a0fdc0f18b82804b00946508b0b039e2e3a012c98f00174d8c095800b193a030c0058c47160e009466e812b193a0dec45d8c750df61bc45c54025801604ac64e8783104e002c0958e0b1939002e005802506f60d041dd83592842002c01280c38682080a005d363004a4e3400582ad004900fe1bd88ba801700fc07d802501de2c845a38b3516f62e3ca4b86750c8a08ec1b7837b11762d5c18d82a9276e1beca7588db11ba237c10087f50c9a206c37086e52706152c0dd81bd05e6030c316800a81df03ec01f802506f622ec0ae814f004a3bb41bd88bb02ba543c0dc8f852452015415a80bf01de04ec22a814d0dbe15bc33a8beb06de0cba0aecba517322f845d893b70df6237440d8362829f00fc07d814f004a03dc16a414fa45202fc7c2802506f622ec15a80552a1e06e477680ef08aa1b7c09d8323029a15bc5d686fb0e5e237430c881b0f52048c1b1834f096e31020a6cc1d1896332414b836f055219146d38058827730945f88c6918f20dbc322814e81df48a41bd88bb0e7a24241308365077218ec32d813b014e1c9a01fce0b004900a60ae8529014647f2012c02502de3fbc014402582560e1ca9c8025007e05340f8890918ae32841c394770f361bec25e859501dd05365708c57185e0c6c65083870f360d0c37d84bd05b203bea72913280b30a5c61b403f807e00941d2922901920e1ca9c8f850f364ddc25e82d90d76031c37586e7042a03ba01fc12b16ca0094650856f177a0e1ca9c8c8d17fa00fca668c2e807f32843229229017e0dbc9764025a6c600940958ae1070e54e402c94770752315c7c28b65177a1cf40fc82b506ca08e401f8c9507ba1a6c37984e106c6320c3dd86190a424d3201fc395037215b401f4059825600945de83872a723234322922917fa0a5c11d936328ee2d9462b8395017e06e45de81f906860dbc1548d97029900fe1b782a9047d00960958b65027a016464a936315c2146c2b68147070e2ef4a9c8c8d17fa0e6414b83a70c8a48a406480bf1f0a047c739873d03f20dbc19493830fea1fe43fb87d10f9e22ac0e68197293e039c0428c83007e091c012847d005e07841ff831507ca113211fc6fd0292146c31b8819103a1d7c436854909c9085e0848c850411080e05180551f0a48a411793c5061507e61a58c2e83e30e0426141e98a2e10020e0c0f301ee00bc10483e908fd062e2bd80f90315022e204808a82570e1ca9c812a833b1aec36b412b833a04ac0e78b7a80b3198c34c86950e7a412402c845f0a9a16aa0cec387075a54e4014418b8d364ee2095c18b1716062c590812b075a1e6c14d864506d61184014819d03161eb460385df0cd218bc1d6816f28ee0e2c1db88310f56527c41691e9171e2d5c5b88157276e2e0c2708b3482570eb4230802903160a6c322836b02de0674a3b873d070e50ec1db882f10621fdc3d5949f16e23e1491480bf0256096c59a823907520f3a0cec18b038206745c541c183162c820cec645033a0eb43cd818b08c200a4195829b0e7a0e1c3d68c071f0a48a436f85df023e02fc334812b03d218cc59a846b168d06760c58b8b03162c84322818b075a11840149229065602fc095813d166904ae1b5812a83170eb423081cf005101561c3939900a9032e35f888a805302ec014821716f6490c065412986da0c6415f8812819732341c78bd1191a3314663863f240230ea014c0cb16ca032c0148c9d0ade085c64f80bb025254c40ce412986e20dcc617941f1779032e0148761042e1e6405d812901962e2c070866b288243ac14d8b20819704a45c5812900521d8410b8799171a190459a87610532032c36790ea825300a410b80bb03e204a4070866b28820a2c5ee412983f203861c180e101b6070458d8129031507e63b087990cd651042b790eb0536))))) (q (q (q (ReplayFast.packedGroup 6 0x53c074802503a62b9c0448ae5004a0e740a780e915ba1574138820b04262a546a98aba811300940a78f85245203240e980e915ba15741388247093e09ac2574025829e006c07480250112033c5418a851512159425187a305aa29dc0ab834b06162a2a0abc0f5029e03a454680e91506157400d8a850486083c37c828d0ce21d8a067c089004a053c0748a83151229fc25187a314ee191414d80cf0cd64332067c14f01d21e8c53b801b150a1594541855d24523e1406486bb018e090c0e486710d110226012814f003603a43058a83150a2a2453c855d0aca128c04483b301d22a0c251855d00362a141a58243151a1be41274089829e03a453c802515122a0c3058a7f0f460e341b4811514ee1914044866b151636940cb85a8811303a45419229048602fc2cb4025804a52540a781b1004a532c0748a8b00362a145469363065e29ec12180ce804b06c40a780e9004a29fc9b181bf14f62a2c121832728ce1682012c1b1029e006c0748a7f15062a1454687a3072229dc1d8936314f61e8c53b8a7f151a0e4439c8a851f0a022408f8a7d261a0d0c38882bf1f2e0aa40ab8dc7004a236a0d8c1b1292a06c40a780e926c6006c3d181bf14fe2a0c53b8a8514f22a2c06082df017e235c09141bf81d2053c4c7877f04860d0c9868a39223d06c6074814f068a06fc0d882c6837f0d140a780e90c164d8c00d8a83150a55d42ae81bf07670f3454543b184162a2a1a2c7a3029e03a400d860b14fe29dc5428a79068a2a320d8c49f150504360d881b5012a0432150d1270d2e0a820a7d243029d0e9624f855d0a3a192a19ec5690a260cf41b042df8aca0b7a138c01b04e10e4e1d29202868f1b8c1a3428180360a021b2c38f06c90cbe1bc92d485ef14bc05d4135826a2faa074c16f01d10b761b488388517128c1e642618946091a127c6750ec5053e5bb814e814b0294aa5414d8a1e0532123c5690a26093a108c0a324c249c40f8c28b036d0296052828b23b5072632284a303e1053e0a781c90422144c28e8bbb04ce2eda108c14f26c607245ce91df178232b446987e9163215a49dd8bb90aba1614251849f177e098409141c9a77608540e4832f029e4d8c108824704c3029409b91dd038614d41a88355035e0564312955f08a21d5c848936d0349091e0a7832f039208443238745277615f4335879d048e160c8d542478e8a15f43ce86470725084617b8123042254fa0e4c32f029e4eec9b18b610392048c12382671915091e05293632776053c61581d518a604dc0e1853502b206ba0e4cc2b195a23248f485690a3a098464782471916072409b82dc839315dc65688c903720dcc3a287370afa07246298395063a0aa42d088230de608ec2148bf885bb324c1ce931f05ba314c33885b918520ba2123c55f185632b428e88cf0f521b8c0ea821318a6324c1d3868f09e21bcc2d0872d062e185c051824724c10cbe1978267065e4eec09b81c301aa154a197c14f26c60cbc05291df16d230cc64c8137038614d4a8181af062e056462d812b855204aa1c9c53523750cbe9b193bb029e0cbc2ae82f70246084424f858510fe1eec8ef8b69186632641b08c5b06ef04dc0e180150202056404a833903590cbe8ef8c9085bf127c16f42f78aca15a45b142df8a224d3a040c6470101053e0e9814f05ee2c7c8ef82df04ce048a16fc14f26c62c545928cad11a61fa49dd8b1d0aba15f424f851d0b0a0b7c2b386f3164e54840a042f7829e4eec58e855d26c62c542be851323be2c940ea82df162e1bcc37c8393164d0ba60809260829f053c12dd3bb042b04dc2948abd0386014c064855302b613f20a7d3bb026e053c8ef821523ba070c1a88355017e074c9b18b87168a554c19383af01821624599829b26da2e1210ac1d3026e070c05f91dd06aa0d442b291df029e15741bb93630afa0ba410a82f70a260c9c12d84e305bd096e2ae836b16720a5411d83c3105e20cc3fb87e904b6161431e849f0d1e0f2409142f7826e070c05f91df029e4eec2be866b0f3a0bdc060838b166d0ba62b28b4b0182144c09a80b326da2d220a7d3bb029e074c5bc414fa3be4eec9b1814f03a60ba4aa18b4316fe0cbc598414fa3be4eec9b181d3029d08561bb83a923ba0d549b691df0b960dda0a7c1372a862d0c5bf851303aa0b7c5a986f323ba070c00a8159020208540a74393874e05021c0c643199d0dde9dd936303a60ddc09b91df23ba070caa1835106aa02fc1c983b116f203041c043b1876203049b6840304162cea1d8cb4317021be428982de87272e545c38b4b07ee0a549b68b3887034db4599437783a64eec2be91df0f3219ac1bb8381119247a41c58b930dee2e121c5c29b0c8643aa1c0c7d906090dde17b8b7e86cb0e741cc8c0083c714d40da4155a336451c2348eda829706e40a581e2802b055400a4363814641421afc2a9063a1f4a1acc36129620d62133c52904cd04560e8811486b30c7437e81e8869f4454129909c86933dbc1298f4e83c70e4c1548565063a144c37e81e305ea152433e4345852a0fda19ed1f11039055e1b48156865f0a541ab41d58a26075218cc29502af0c640ab41d5863a075217bcb9116d2191417b430b81d2090c0598a82852712d414941b3814606ca182c88f16f90bb63e38bd485b30ccc07742cb80a64b8a15fc6fd14f9) (ReplayFast.packedGroup 6 0x4d8c0d74299895e098414c83e8895f0a5c14d820e895b43b435891ac8957002c13844a78ad61be428d81bc83e303f40f843818b46529a0bacfd1222605d47b642ed85da129c3228380894f195c66644a590c22c743218b7e893b12745be4451828e05245ac40e388a2038a250c4a106160c9c16384a38dba02ea250c32b0652127e9b182c0892b0bdc149c2930382212223fc00b0f3911f62ed85e10d9911ee3888797022e3f8223ac5590c9e1aac35991bc88e31b1c97286cc821b14a4086446d86da3902235c6e3058d037e06f865f09051096212881110e20f3a22ec1cf07cd06be0d78b488037006ca27400b8036002a22dc01b289102ee00d80ba8127006c04940138036004a22ac01b2889112e00d94d88867006ca87440580365102201c01b29bd100600d8f3c87ff006c63743fd80362a1a1fdc01b15390fa600d8b9887cf006c59a43e580362ac21eec01b18350f4e00d8cda87a3006c66343cf8036148a1e6c01b09590f2600d8bf0878f006c63443c58036315a1dcc01b18ed0ece00d8bd68763006c5c143a5803632521c9c01b19a10d6600d8cd283af006c0eb434b80362dea1a2c01b168d0cf600d8b64865f006c5c5430b80362b8217dc01b193d0bde00d8c8c85c3006c64e42df80362e92165c01b18750b1e00d8ac28583006c61742bf8036312215cc01b18950ab600d8afe8517006c569428380362c2a140c01b160d09fe00d8b0884f7006c5d8427180362f7a135c01b1641099600d8bd084c3006c5de424f80362f72123c01b0955091600d84a68487006c607421b8036304a109c01b1831083e00d8bfc8403006c66241f9803631d20fac01b171907a600d8ca083cb006c5c741d5803633720e9c01b1991072600d8cde838f006c60e41bf80362f820d7c1c7037e2b120acd261026e005429980c902b2026c0d741c78036311c990801b188e073c6188efd189e0e749c68c3d0f462e9c3c78c4d04161d6c62141bf803648cc62341b1a65e1e520a9c01b193e071c0a985251931017636586c908ba01720a9c1c909ae071c0df81530361072600d9321193d071e00d927f193d054e00d8c9f2726328c5b48c99190e4d8c619835918b6054c09e8bfe82a7006c64f93931946321c3d18bc1052e24c46518c9102a619ac25090cc8363321c64c85170f462f045b481b9194e1e5439c839d2b06236c46e87cf246a1ea40e381b101322b945ff814726c630cc19485712a1a1f341608edc838f006c64f84e7028e14cc57241bf8036226464f41b1803648cc64f41978e821d0c025416180ee101a0add2b9111105363018392825b14cc992409d813a0422071c12d0245034609b932324c214a455e82cb01c606bc0e180d102b504b6096814d02c20914211915282c310bcaae407b834a01ec924408f8706023c04e826482af158497d415399462f043228c90829f1be45d5414b8a66135490e8232822f006c66a40eb8c8619045dc40e980363bb2067c45709660ff42a740cd8c120c42059c15b18ca00ba04cc693018603e4ab94089818603e43498219149a222201fc0dd03c201c4084401b8036009665e81310382078200dc03f029e006c07480cf16060a040668b0101120264012856905aa1e8c9188a9b017e02cc14181f5078e0bea067c03f004a15a4074814f019a033c9b18abf158e2b1428980b30401033e067814f007e03a457d808903aa054a067c0cd029e03a401f82f7004a15a4067828b019e0224074814f03aa22b2067c14f01d200fc17b8089004a2c34251833d14ce2b5a066c099292a022204cc14f01d2006c04c8b05019a4d8c56040cd8112053c00d80e9007e2c0c1708a6715a1026604482ad007e0094074814f26c603ac06780cd01322b245638ab904160e9454888e5024502660a780e9004a00fc17b87a30132045c0ea821315b1045e56b814b154103ae17b8abf15fa084c57d40cf94ce022204ccab704262ad201fc08906960224075814f003603a404c8281160a00fc56882eb074a048a04cc089019e0094074814f26c6299c04c8afd15922c3c56c855d09460cf204cc14f01d202240758025019e299c975936306f64b5418b942311ba1ea404c81e902c1026607480990b8a2b52075c0eb029e00940748117019a033c00d8aaf05022c14580929d03f22a6a075c117029e4d8c0678025037203a494e80eb155a2afc57e8af9159e194454c40eb81d24d8c07580e902ae2b24551814b15b1055e2ae80e928f2091c46e84a3103602641b08ad4822f00fc04440eb8aba2adc1308ab2819f09ec044c0890afa033c075941d029e03a401281d304e24d8c55d8add019e2b8c251855d022e0cf45654117804a053c91480bf01d2074c56e80cf15c6128c07580890f4639cc7c28a950c8a157439f815708e2114c34d857b0ab6045c10d4157829e03a401281d315ba033c5718271094615742b487bd1102247a075c14f01d200940e98add019e2b8c138856926c62aa455d87a3152a0dbc0758ae50a2602ca075c645245202fc28981e4819f053c074802503a609c404480cf07521a44a308ae526c62aec0ea8acb01f24db431a8846819f053c01281d304e203a456e808903724d8c5548abb07321e8c54a836f0476033c572873704fe0b7c32388c911a212bc41187fb05522b2c1d384f10de6144c2d082b9038e0972067c0eb0113)) (q (ReplayFast.packedGroup 6 0x10ac09140cf8af6033a179d03b085d0bc61d3830485c31b0c42d42cd8eda108a15ec06708150ade759800a85130a5c14d8bfa8503107c09141d181e204d208ac1d1022a2cb2133c1af06fa2efa0cec79b0f2e1a7c0ce425993e2136c26c8fa884a33e844f884dd21890316990938d0f463bf4173871102de007c3c787910cd6051437d83230de2003c7db833b0189093e1e580ba849b129424e424788ea193c20a864f0d4e1ab48724243805a123c36542398c0e086e95c84068427028404b802e830306043298fbc82af055c09141ff88ce516a0fcce9b030a3dc20fbc6b108c608020eac6d1020d073604a92d2837b12d426941bb848e4a0481040d181a20f720d2c791112d035e32c80d7032e544a0cfcc11033e3b041298ed8833f094412a902c833b1d1404f415786fe0934738841721ed04f61ef901082770c7c76484631d9500b6226802d024504e625d942a825b14cc05d412b8ada051c28d8329037903ee07d82ff00fe49241108638825347bc1f540fb81f61854309860f2779043609d940681f703ec17f81a505d6222207dc223033e113c0918223044204ea078c0d1041e03c422e83e481e3034410786e301f651bc46487bb01460f9c078821b06c20f2419c81ba81e3034410780fb00360d5c1f381b90dc651bc46787c311920c9c07883710e6e490c1f482cd10460a9c15485c30791034615b8a6701a20f24371938d265e090c08f815681e30f9c0e380f106f24e341218561299e22ec1e440f187ce083c07881cf07c903c607880fb8ac24eec12140f1838e533c1bb83c881df0db41b9826081a30f2418e8134813f002c04f82fb07720c84077827f0146480415f80f101a20d62078c12b03e9034613380d0813f002c1dc80ef04fe027c15f80f106b23ccc18e84110b8a07d2078c00b01de09fc1dc834103ea0e540dc809f057e0c74154924304e20dbc1e084110ade1bec3b38c0d11ba08e411d881b07ba0bcc17a83a103fe050c14480f10219027e56691e508220e240fa856f0df61d9c47087d501f6027c1ac40fb81f607d2077c00b01dd03fe03391f7081503be0fa80e101de04a40dc800b07720e540a29363057e0aa418d83c1112e48eca4a83dd06b607242b7812d05e2206440e864d0faa09c40e680db0bce039c11380fe825b15bc1ee83b9028a0e5437d8481103a206c3ea88dd039a09f43b54129801604a2077c00b01de04a60e7815281df03843c3878d03920ee437d86f126c60afa070c4b3095e03bc0fc812901c20a0418d938d06f20714100811f0ac24cfa094c2e1065e0d34070c0e1067e06bc00583410f3a0b8409c832e81c3002c07082e102de04b419740e181c2043e1d193d081c304f407781f903aa04a41c980e10966043c9c6820081c312cc0ea8129072603bc0fc82e106da03841099243049e0c6490081ae81c30754094839305c215ac07781f90dfe4d6446d88cb01c207dc127412981de07e40ea812904260cbc0ce82e101c2093ca7b81f789660ebc9dd82bc833b04a410983a10ea504a6094800b2486093c14a948905c104f6921824e825304f400582e101de07e40ea839707a6490c127823b04b24eec0d78405025104f609e935101d104f60058792817302e444540ef827a2dd4005813d05c21e7419781cf050203bc0ce413d827a0cd4170413d865e0ccc09e81f705010cce1978333069b073c14042bb86f60fd209dc13b069a0aec1b28e88835702840d544a3895a1a9435190d288a305e471f44318b4e2502217cef52001029629b80a5122510b616f83af0595108e3618792882b436c35190dc882310443c8878919c110460e4878707a5004e84f909b00263c0a205c5fb26950f0e30e86bc871b1c64843437fa1f244142088e7486d70aa402c43678686196a0aec38d047605741e14021801600821b2c34d082a3a8a1a6c13b057610ac2098e8a857710bc21682ba860b0594186413b8276551c218841b22d900b6182850d0dea00b218fd0ff222a119476643058a1a0c14211840b1d150c1673e841722710b76388811723a909761b281cc84034d8c12e80bb05ba08045be8147063d0b7616e8ccd057a323c0d7830504021e3c665825d01760ca4253831f8eb63302182d32104010b7610082bd1dfa323a15ec201057a097405d80550a4a330215ed27f040109769198200825b09741d6812d075a02ec06e8cbd264a131c9254263a402128a12ec281240207de00583ad0f3a06760d7813980160f4c1b6838f03724eec3d1813724c20804202866b049e3dfc05f83af0d0a23441a682bd0271015602a813d839e0cba02ac16f09ae0eb402a830f003e114418f86fd039e4d8c0d783431f6e50dc3888fdd17224c443718fb480ab1e8c1d6832b027a06749148f850192073c5918b9306d60e443e691f50c2e045410681f7018e0154452419d8656146c0e78b9117260e442b586f916e61b8c257413d86561e8c1d38263033a54e40e78b2317222df42d4813d166d0676195851b039e0dfc0d7835506ce0e9c13187a3075a2c8c5c886e3033a047c65e81c3060a127405f88cf11a216243e187a90ff6045416687350dae083412e861701fa4d920cec37f035e0e9c1318b910dc60d543d183ad033a32f418282dd0da604520cec37f035e0e9c1318b910dc60d543d183ad12620c1416e819d022912ce00583d2895f) (q (ReplayFast.packedGroup 6 0x3ffc39284cb200d01960198069088a40040158fff1dce02147c1803300d210e47fd8445200200140158fff015203ec05d8fe308c201bc03287252016401c38f900906064bfa042c03300d210e47fd8445200217cc025800500563ffc0dd900e80d3012c002803300563ffc7fc8069087e4004805872b0b8e1c9438f8ff7200e40240a882211f063f8c2fa80851e720b5c3e0900308c61ab41e783d7112902160bb842480d33fec0158033089201a4025837f109621cc7ff82db1fee064c1e640698c0208947f1405b83123ce2019c02b1ffe00cc7fd831d000900ce002802b1ffe00cc14083051ff25064800404b89ae00ac025900b1ffe400438f90090e4a401c463851b0cce058c05d83e308c23fe42e383a1107a1edc00282f30489012e0158fff0cce135c034805b087e11147fd84d909b640247c18605010a3fdc394900720161b5428585d9118e012c3b791d880d300ac93f405b815e00ac7ff851b0cce135c02d80bb07c601a430280ad1f0602147fb8729200e4934184822e815b016c0158fff0a3602ec230866707c63fe47268039072e210c3dc805f0115021692e8303015a1332034c02b1ffe146c05d86672012216437e86f90e461c6c7c1828b05063fdc805900705fa176411f80cf03be13c43a884fe80b702bc726802b1ffe146c33380691ff610dc7fc80050072016c80488590e463e0c7fb900b01f63f8c030808b0f66002c08387b7091e12341e5869f1e7d016e01580af1c9a135c02d8085036902be726802b1ffe146c33384d720021c7c392872b2012401c7fb935f1fc601840b180bb015e0f8c7fc416380563ffc0b18f8309b63fec308900109ae1c9439590071fee0ce49264163a00205b40b186111ff601a40548e4c82db00ac7ff826d06663fea0b1c4d7200200ac7ff87250e56401c92e8ff6810b01a47fd802b1ffe02147fc843702234e44002408580b63e0c02f80691ff6181c0b7802b1ffe0ce41c2924d200d016e0348ffb04da058c0348ffb2b3e3fe401c826d010a05bc0158fff0336016c04587b1246e04448038ef9045d01a60158fff00d20d3202dc11300b601847f1830902d9058e0348ffb086e3fe401c8607010a05bc0158fff036e497411190071fc6044403082cc80d305bc0158fff00d23e0c26d809380c60dec954809080d305bc0158fff0126066c7fb809100d21ca48034093800a0a34031816f00563ffc79c803501161ebc3da91f710e6058c04983cd09ae1c44805876d0e1640120b1c06302de3ce401a808b0f5e4a2c0158fff1f06136c1bd4069851a00ac04285e502c63fe403487af251647dc0318093296e135c1bd409385ce0c24049428d82de00ac1468ffe82c700e4031816f02c60b3642187b901150a3680484d9060e06ee425818d90e60f320b1c02b1ffe0444803803900c605bc04587af25160c1c804900b07120dec2fc84d70f8902be01c85c7015e02ec3d8846102c5024e3ac8fe280cb3bd4049402b83763fe4032828d1ff610f47268039005640042e382cd112648dc0c642cd859a0a347fd802b200206ec7fc85c7000a01942478ef5200a17bc1e742cd80ca0a347fd843d020d0a360dd802b07da00b40538064837706ec03284431c9a10d401586d9098e02ec0c28f38837714d4032c02b200201947268195000901960159001000a50441de8ff91ff6131405590070e324022015c02b1ff601947268447000a4f347fc84c7197a229a032c00500563fec031832f08823fe401c80650a6e06ec2c986011fc6088c7fb828d0726210c3dc818f01150a36230818f017506ee0158ffb065e11047c38ff882c748dc1c94065a01600ac7fd832f08823fe401c806328061c2c3d7900500164a2c16690090bfa0e22015c005113a3e0c21d816303760a341118fe3082a402401587ef05ca0bbc2ff8e4d126a01947fc8eeb098e0c4c3cf8f38851b39340198ff7045e05fc444852d09d21c5c05d41bb82c6122c296803309d21c5c05d889d1f0608b44624163913a10ec20a828d1dd606ec24583110826058a188c1bb082a4024303843b24f608b4803871d1fed06ee1468eeb000a22747c1843b1c9a105c49a84611ff2131c0c18f390d3e06ea146c43b006609f603e823882c740148048f8301ce3fcc20b822d044a058c1888fe3051a09f41e4441781ce001472689351ff249f40298102882b001444e8f83087602ac3188e4d002e24d47fc84c7030649f479c869f08c206ea209c6c32015019644e8f8300ca10ec9a287f1268208b4726893520423fe42638f388823002c3ce900a881b1e8c047c40d011e02ea206d23304c9102e29b858a811f073c58e40739d56467c1979182809301240898073011d102613f830b01c20b1c65983fa87e72ddc05d43f18c8a16620b3c64502cd0fbe0e780ba85b3002c0fa81cf05b209fa1f4c34b04d616a41f343e5874a4d840f443df821a131401643db839e09aa15accb10cce0ab20b2c16505690f662ed901e87af1edc12243d3809a04a2080c10103850f3e204861a879b10241e743cb88120f321d0c40907b10e5e20483da872710249464091881202421c4c40925890dfe20483f086f710241f9424588120912091c42702450d96290812286b70f5c0914087810e048a1a6c41b02450cce20c8122865f105c091431d8826048a18dc40d02450c661f78122860b) (ReplayFast.packedGroup 6 0x440c83980fd076a18040378ef31e2901ae0978623000217742ed85d70bb2059c051822d044a02f41b2818d091601ac87d81910e3a14048ad406b913a13cc0c990ff213241948068fad04a601ac27693eb2201064e0bd871d1f8d0636881819302f6456444e8fc482cf041c31186210bb2176c097815d81c211e41894143873a1f32097c5db0bae07ac09787450c4613e42eb862100a2050c17b80ad0f3a0e2a0a1c051025e188c27c85db0bae050c3d1808f02ba02ec0518107018a123c189852d03be06343558eae82bb13e430b83650aa2057414d832b2166428449a822d1cd505769b18c2a82870144097862309f2190c3d1808f811e2ee209fd56123cd04be31184f902b204bc00583d0825f05640a186230002176c2eb86210b4a168c642812f01763ccc05183410f120424083863903e21a7411c813e825f188c27c815902861764ac98c8516fe3bf40978a67199e30fc3818c6c82b3176c2eb81ea8287188c27c85db0bae050c00581eb07a1050e0a1831502a5050e2eb85db03d615cc31184f9062a0bcc5bf413f818a1ac435190b5126a39b2062c0c5279a0cbc73f40c5a27624d474640af87f2180472e93ff20d5029664282d5004f031407380a5015e326c5b1856f0f462eec01280f90512009c5fd40c5815e00940528c9b24fe041c06286710cea08645fd843d08dd031605280af19362d8c2b7839d004a031464587a3177619143b488df0f5604fcaa584f8827f2dbc35a8bfb05d654b2062c0dd021202bc7f7938d02a61b7465e80250d3e1e8c992850f034e0572057c0250d3e02941d680af1fde1e549928f950b7d02be05783ad004a1a7c05293210f2a477c05d832b0f460b9401280a503ba0be441887ab0536059a057c3ad004a1a7c05293210f2a2de48ef83ee804b4d8c012823d02b205bc05287a3015e47045dd8c9b185a08ec39c839b06de3acc0a986e3027e23246428b630372208c1538143018a06920a1cc850286069693f85730cde00040659027020104fe3d18bbb075e1d241558c8a818b1e8c5dd823b193609bc5b193090ade32f40e18c8b017e158432383af0e9e291446482790fa20972057c025047a056405281a5015e2fec3c88379077e2ccc1cf80c517dd02be11e80a5004a069415b87a300a200fc5dd8c2d02a62d8c64580af0c8e158452294cf0ce2315409f81c506aa14ea0d2cc9b034a305a012c025047b05641778051192d05669198b01049e009456f40a582b23bf47ee85750f4602940a98b8717b60e3c14d82fd1986073c13180bb188a08f441887ab08160fc217ecfdd014a3bf40a98b870aea037465e858b0212069c0e78b02814b3bf42ba87a3014a037465e86dd0b16042408f850f034e057417e8b1f039e2a6a17ec64305360bf40e7834715810bf61a38b4482bb2eec6168adf0aa2524ca9640a59dfa1e8c05282fd1775029605287a3092648cc05d82e502ba073c5bc42fd814a15d417e923301750bf6337952d06ca15420aec29b12020c942c480bf0386047c1a340a58f46124c77e9363185a2e8c61c8b45053624042b0838f11a211b43d583170a7a02941f84159a72612bc77e9393192e2e147ee8cd70f462f640ac803f04020eac18781cf1602028c19c80a500d1056619387a317b2305414a815d0b5218f443c8200804b4c840ac80250ae60bce2a283ee82b300943c593630f460c0c17e81590a7a2c7c1798b8685fb0bf4181cb330ae619bc04c42fda6c60c0c17e8b8686070c841938c2285fb1e8c58f82f38b522de2177c1cf17090b960e78b1e855f1c1415742db9c7a0ef471c42d7a7fe24d48b8415188420d0c0a842ab8c7a0aaa166cea5065e45ea159d3ff1f910aae65e80dd196d0a3614693cd065e3a12146ce93126a450a042c08522e63a749ff914c8517466c122c9351d5108fea0894011d3107fe0e58fae83f70c3c42f8c6d0c862eba0e8c56f03a1077e49a939122a9076e002957f008a39e2042c085227e0cbc7414085926a021202fc05f0a31074619086fb1ef904ee18f81ff027502060a980eb01022efa0ddc1bb030a05c472541bb88a23cd2040c643010208020dbc435098e04a420341b5a32645bcab58fd28337066c8ae9199126a3a9a0cdc19b22a24e44742419b8502048c75041919f7e05ec87d418d809642bc86489351cd1059615581fb02c905ae0b580e082ef0db4a37874d0dbe18f4159879703b505b60e883dc82d71014335829921d5058e335840521d5054600f8fb88223444c87c87a1220903ee1b2873481c74d8c1a240d1a71a036c12040cf9d424ffc8bb40bd804a02ea01fc0bd197a00fc06340af84920dbc0b540ad881a0bda049c47d2acd022e8a7917527fe3a7a042ce8f279a3a72034c339041a414411a86050c061242032c0d10269017e37e86f918f9016ea1483d9284d012e02593910502398a025ce67024642b201ace6f27224352019c02b1ffe00cc7268111009600cc726802b1ffe064401a404b80663934015805f00c23e0c7f1804b01f63fda025c0331c9a01847f180631ff6185402f8f8300563ffc3948723200e49b480440358066393401a8ffb0096024a01ac035200200cc72684371ff200e4025802b00b63ffa01ac02b1ffe1c948038617009600cc72680e309963ce401a805b811606343da403380ca00ac7ff805b006601a422290010056)))) (q (q (ReplayFast.packedGroup 6 0xc40da415b844a420c8c9815b107600943ac8fd309ae0b9c9c7415b82b645ba09dc62102760c543ca413b86f2175c2ee80230c4217641fa879521d2176c0f582ed027616942d183bb1176172426881fb0df6128a0d3c5d70bb218843c982bb0f3506962348257011d04ee0d2862101c2188c011801d0bba176c2eb81a7000a07ac87c820106b604ec0ed8e75010e22747d781790a6602f20edc22501fa42748338f09035309cc3b241a78c4203842ed85d906b9069631085d90bae176c2ee801d004600140d281af058a4534868812304a60ed49b941a5aaca55848f387948297052c74d419b9e123c9c38e8f2882d305a472e4181a13a42b482d90bb063601bc41d875921924b5c7d182e721a613dca1b4165824607b4acb90f880d701ac85640cf819e4542091c045281a0d3c92c8121a1a2094c8d340af800a076c0429259010f43e488293ff1ce9018631080e1004617742ec85a50b46190c37182df05c60fec25083232b2a0dd413d81650f25012e02283e0808701149588d40806700dc3ef8d34804b01bc35040238066088c116801d0bba176c2eb8623000a076c02581931a6a1f748fb928b00c2048431185db003a08b411180330bba001401180870096176404281db0bae064c69a87dd23ee4a2c03087e510824ffc7b180250085018673c906b226a01843ac82e7015e135ca1b86fd0115012e02580228243008c04385dd003a08b400280330bae176474c8e9d1c76094c164802503e5008e2ee801d045a176c0ed80050066088c2eb86230b4e170409080231d3234d43f288410349008e09081a7024641fc8c98d350fba47dc9989195091e3c7c011873b05ce17fc8cb92e9033504860d39145229239e48358d3504a61f743f291f726824cc48a5848f1e1a1cec09085ff229e09b40c041a7834e451473c834d2269069e0d3812327fe45aa0d3ce8706363a52043c5dd003a08b42ed81db000a00cc11185d70c4617040d4804b02b202ec0c98d350fca21040d3853909ae06940c98d350fba4a2c73c9135010e02ba0d3c04b0bba00740028033045a176c0ed86230bae064c69a87dd23ee000411181a71cf241ac89a9331280a052c78685730912222a0d3c5dd003a0014019822d0bb6076c31185d7032634d43f288410b82069601283e0832707748a44169a0d64ffc83a414b85ae452a025c623000208b43118166806708b400e85dd0bb6175c2ec8623006642b4868804b2192399c035889d1f461de47a781a902f2367c05d93672856125a035ce6727fe42ea012c46102960cfc05d833b0bb2175cab280250c460074035864102a605a40d3414b8c4618842eb801d045a064c11e800b029611840d280011d32048c8c992b9020d08f6005846103ba11a420280db0479064e0c9814b862a052a035c22d1d320774091806a8297052c116801d0bae188c09781dd8b6e45ba0a5c02500a2052c23080bb0c8207740a9423d9c664ffc76a41a788c2069a0eec7a3034f073c252414b80a2069c3118223045a17742ed8621026e052a0d3c01d0bae18843ce91ab08c20696202816981b61a0a097cc85110d044e7e981791d310096116801d0bb6176431086230b4e0384089802508f204ba012c62101c2188c18b85d70bb2185c0b48331067206bc05e802502ba069c0d281dc84730d940a141dd839e2e420d3cca3034b0d942b081438dc60b4a012c621067202f418b8617034a009464b8ca502862d9a012c0e100aa00920d2c0e10327176c2ec847882d3044c31080e10c4608b400e85db0bb205a4268808b08f2017a0b4c62101c215d42a2813282bb1e0424d412f81c20cd477e853f00be022a089c6210c4608b42ed85d902ba041a035c001045a059c8c9401d8bba176c2eb85d90c42188c2d18001025e0564100801d0502118c49a93cd08ca0d6c0358113045a3a940b3c27d020d044e0708463279a11941ad806b0226056e23c848a827f02ac0074113926a0a040008ea5046a056c083406ba18240b406291891db208b411280fd221641ec78d83b524b209cc2cd87e0803b04bc310862302b208042ee85db0bae17640358167003a02f405180c502d2044c197901b215604fc87b4169867e06bc0b48e4f1cee0b2418e8e37035239ea0b4d391065e406c89b82c903523d6a00ec6230bb2175c2ed812f0c420564100806b02ce00042ee801d045a088c062828d020e04240b4832f030a05e47ad828f1f7505a60b780e11c9e39dc7318e5904a60c7403793eb1cf63a042c384890ab611e425a888b1c6e05c41648e43035e01e41988168803b188c2ec85d70bb604bc3108159040201ac0b385dd003a08940628113065e063c87b41139c9e398c09f8e70803b04bc310862302b208042ee822f014217642eb85db00d6059c2e0801d01fa064c08983c122ce42e48128329076a094c133401d8bb6175c082813b030e05ec2ed85d7034a119c75e801d1d7506967b0801d1f85044e11780fd0326044c89d8f11216641c4300806f1dbd064e87b909920ca3c1c0c8c60100de0636139903d039e4f1a089c11320b23f9c09fc3b504a60b14133813f035d044e11780fd02de03840c3817b031a3e7c7a5811308f247b20c6c3b5031a0a8c4038805249e47dc2ce959920350636070826f04e63bbc3878253058a0b8477e826682cf458c85b8085227e119c11682251da6) (q (ReplayFast.packedGroup 6 0x1bcc1ce83e50fa2005418584a10ade054c13b82d106ca127c3718e1d2505005601a8029002a0422014c7a30036098401a81e9067a0e74005815301ba0bdc014820b074900d61bb801b292a4d8c160830b074e00d4a3883a4806b0cf4005815309c604aa00dc075248600d400d808900e900d601a821500e900d69dd8074803700d403a808700f24eec0df81c7052a006c0e9856101820d5c05f887d057101e603a8377001649848ee81372402032406a835302da49c40738079052a0214135827b06be0ecc2bc84b10a521414059407980ea498409b920124e247741a8835301aa032403d8079204e024a03cc075075a002c0d18079028200bc25a80d280f701d41bb9261026e4eec90080a324e20eb420191dd06a6032400582112a06427404d8e610a5201e4197807b110e426a049c1cd0201021e34f8377013d01d61d68035026a128403a800b029207d203ac7a3052602ec0e783e907524db407c80c306aa041c03a8030806b0eb400587610722021c02e879706da00d436586cd0ce218f404984a1015a232446a91e9106a2eb41db80b707ce0a543d1826a81270eb400587610f2e00d405186cd0d96041c084848f0486043429a8628802b017404a801505d100d606b8035075a002c3b0879700ba005431292710146498418980cf0382024a06bc3ad094200d430b839101ae073c3e683b081af0eb42508761010e0db405d82ad0dba03940f08cbd23ea0b1c1fd86bb052a03c2056c3ad010e4a4405681cf01761b7423540ad8dc6038a01ac761015a0eb402e820300520eb401a80ba815b0eb43b0805d01ae00a405640d7875a1d8402e875d055e0f0a056c3ad09421d8402e800b016e05b414a80ad017653741fd40ad875a1d8430b80870c4a02b446787a9039e0d1437180fa815b0eb402e800b016e05b414a80870c42187409d8561015a035c43c413b875a01740058177010d00d6043813506da112c0058797094243541db90a9105a20bc8f488cb027608b4312861d1cde00d41978935218e42e4ab584c709dd04ee00584710d9618f4338949d2a3104d60f281cf050502a605483c4822f11f4aa7405d833a017206bc4570aee035a02ec05d022e080c09a40c5801619ac202912c80bb045c05d84a100ba1e8c062808701de04ec1db882f1196073c13583af0695017608b81350aee02ec043815b01c21e8c09d805d039e04fa0adc7a3017604ec0acc29b07b5045e12d8116827f116c1f4413b810e0f140f4833d05ee547c130405d80161a4c02e912a822f002c3cb81170e2204ec34f91b3277605bc0518eb9027e24d40ca832f22d247148c78145910e005c432413f87964a04048413b822e002c3cb8711248604ec3358405001d04ee07081170e2243d48d9813b0d6605648e240878016054c0fa81c9089604fc15f804b010e027c1dc81cf04fe490c255829b03a1021e005813f057e07240a9814502b6490c01483590112021c1fb415b801607d40a98149839e09fa0a2c00b0f32054c0fa81cf04fe490c9dd866b080a0ce4167413f8016054c16c800b013e1a7c3cc81f502a6073c36e827f283e19ac202833f059d04ee08b871121ea038400586ab0d620b74912800e826b002c22a801f08f5014e0508052824b4f34722412382f639d201ac03521b1033607680cd0c4d03b600e921e819f0a3406740eb865208e2006c679001a0492029c0530211026e0d6902701350316219844b067902be258877c8153051419e408b8152078a043c271052a0f7203dc1090d1e0224238939f08ee01ec1194085826a0a5416f4083803a407a030c25904a1012e1b4837105f50126062819280634be428340258d8e091c0704023804600948c093cd23350096a0887a122dd008e8af913b077a452200ec01d004a4c8200ec0310bba007400280250046175c2ec8621235646c488e800b04a60124250924300c209c2024d59501d100c6012801d21a90096011801d0bba176c2eb85d90c42188c2d185c1000200c402587890106143c00281eb010a089405180bb004a04ec02487dd213a47dc0bd8181113a3e8a012d1152292420c091818702f61f747b78fd3036a4a2c0cc84d7004901260f580a301760894642800502ba04ec12987dd0fc247dc94593e31012021c024889d04fa04bc31884ed0336057c076829d065607fa043c0bb010e419c3ac802505ce052426b801f1f5d021e1da832902a6099c32080eb06fa30aa024c00504a6028c05d910522e60ed40c3817b058a054c1338f631f9201240754085990a00140008107046a03e413e9249032601ac0578085010e0b9c3ee87e3058a2284410808b1d0e063c196408b8ec204fc0a5876d0e3a022a09fc62b0bf24e9209dc12302ca094c85640838bb2176c1ae804b8046188423f80310746012c00e85db0bae176490c813b0016020a09dd115234e1ca48c9404b8c4211fc02580310f06008c2ee85db0bae18840f58a1f0809020e0f58404809700c42ee801d000a143c2bd80230bb6175c2ec86210c46168c2e091152292469c02292590fba1f9494588410096118409d82351d32064c9ff88890106227431881b526a605fc05d413b844a420c09d84d7014614e209dc0250e3a04fc8b74031834e175c00e813b0b46188c01191150bb645242ee80050bb2469c02292590fca4d043ee928b23ee1ca40ad8e9927fe) (ReplayFast.packedGroup 6 0x58410c409d820e03dc36880c3096a02749cf403181661e8c018405da196451c002802d1e4203040e58221222650340bd83b50fc21e940eb403180ba02a4016866b0eaa025c01840cfa1761e8485640cda2ea46843d0914e818b41d43d0906a8183451c8b690cb210256bc790405d80ba009400080c30182041a061c0f70435030600a8160816f3d8c3d08f5c8167014c80840a98d8a017402c40a78152029a056c24d039e0202054c0ad060a02a2056c0ad063a0a0489c40ad815a451a057d24f270102b618d916c8153029c19993ed2269018603f8060814f029c8a29137077a454a053c0a722d61e848c840a7a79a50448bc4007836e001a013c027000d0296052800681470f4c003405b80b6001a04fc12d000d026e0948006812b1c5c00340938cde001a048c205000d022ea13800681131d6c00340878b0e001a042c533000d01fe2b9800680f71e2c00340798f0a001a03ac791000d01a63c4800680cb163c00340618a8a001a02ec7a31211015e9c891b48097001c000927f0052492c01f80fd208a50a201fc007249603f445a4035804a0004014c0070ae6103a012d27f000d00861de841d1d3d007e298800680374c8400340199f7a3f243d08fd0802b1494003c7a3000d002e0b88f6e800f005400580070c7a21e420240078036005400580210f26007c00c8006803f00fc00d4019853e03a2003c00b002a19ac00f800701c2054c19e82f70f3207a4077856121d600648e140218036001c00a800b0d36062c33580248037008400d8007002a0384005938d080a19ac01490db050a54b2014c01501c2002c14b8065010a00d2010c01501c2002c14c80208037002c138801f04c24e34132856100360054070936305be0a14a9680ea803f005400583ad0096007c010c47f004205aa00fc029075a007a025c029075a0054070800b283a0a62014c01b002a03840ac801500160eb43cc8163075a0054005879900430374003801521c6038400588792496435498086a721dd006e01080bb01ca0054005802100360ff405d86dd081100869dd801b000e0054070800b0042490c202866b08fe43ac8e486a923850086921800b002a19ac202801b0042005400d800701c20a641b1869b00b9006e9c683f280331aa452240078032001c111810f0032001c11180288033015c003801d0c12005402e80590032006c2bc8527015d006600a847f0032015c025845502a1006600c8061000e088c025801500161b74202866b094211fc8964061800e088c01a4057800e08345338019002a001c112800b00d201d200cc007043e0062025c0070c1200540258059041a015a02cc01d0c4d015e0258057066e552c489853503e1015e00a80e100ae490c14c4057800e088c00a847f043e028c0b78609082239bc854803701221ec491b924f24b243cc02b90b9103e436402c872321e9016600e804b000e002c18481b32621015e00a800b0baa0e4ca068461049205aa025c007044a0054304801d0c4e088c02586392491012e03f808a803f01a491f401b802a11fc0254019802a002c1c180db01ca0902003c0190456029c1168057002a03b400d8087000e179a00dc01d002a006405386270c0616b407680a3045a015c03d8539056a006c03c805905e1006e22a801f1f62006c250405780320054070800b0146018400e822d014e189c07685ad0c06181c1c08057010e01ec22a801f0a720ad47eb86a51fb1021e00a800b010d015e00a800b00ae01ec043c7930782017203dc0150a0624ac23f4057803e14e402b40618032018403cc015003a08b405380cc80c300640518015001601843c9847f074e007411680a7203e03b4495807880c300640308019002a007411680a70c4e03b40a6406180c20054070800b053205ac9dd84a1045a42a2030c01514ea03a202bc05700c20ffa03cc30d00b30ac48f640198c2e0054070800b003218e403c8085271a0de4114833506760344202866b010e07d4255807b07720afc0dc83991b4e0aa41b7870900b1021e00a938d0016101419d833501c21cdc04385410ac248c4132834b05960f1c05f837307320daa043d38d068202ec19d8317010e0a141b24087802a4e34005840501c2050c16f842d24620a5c11d837310ed0216005833b02d901ee00a80e1001612ac14b83dc80f318e400a800b00d21e8c03ac24b02d501a600a847e80970ea4150402980160054a444019845e00a498180290dba006201ac015001621bc1e04019805217740fe8019042d00a62ee801500161e8c01483c10f260e8c1dd8375035607f2014c7a3002a002c23f80c502d61284175923f00d2017200dc0150016564490c4015a6c600a4a4a801500361a7c04f82c1006a158424a4035803600540149495078a0aa4005804b006a0c2c054833d072a06e4250869f013e1cdc40b933f1192047c3dd88230c3e0d8417a8261074a1bcc11d85790852083a01ac0290d3e005404f8737003652549dd926126c61e8c19e83c501de0bdc8ee80c901aa0b0413081b9072a0ebc1a982a91192235441487bb047649c41b0820f01ea02cc1d24029802a014402e401594ce00d43d1801b0016054c3cb8261002a12841858029116e23241d782f701ba1b7416086e3250618f436694510c2e03ea014c03500161e5c00d81e9067a47a45d686710d921b2c30b863d2846))) (q (ReplayFast.packedGroup 6 0xc643d180ae80ef437c82e8f5100ee1d62057c5fd021e1d640c687eb1dca02bc796410fa11642347a482530592053a080c06107da1a7c01f80bb020203e404e810d0102088405c810f279a0ef483781911e1d043e1f68061007e040407c809d00361b0401180bb021a020411380b90022094c11080c100c20fb401f810101f202ec0868081044e0014110801b00ea02743d085f3018a043c00c80b9004e051c81e8f0c821f03e400d86c10046000404e802501c21a7c0cc80d3016e122402081a91e19043603080c382f6030c00c410187da086405cc001004a038405c401f8062229c24486c68017018405d801f0062002a04cc0a100c200c445383eb00761b1c2d18489020a02d404c821326c64b1c1b340ff80b2024207dc183010503e6361801a81eb007c314409380fe024a039c07301ea10741de8e9c81eb3a3c0ca917281e300c400d40838036020c04840efa2ee461ca089142819b00640b880b6815702ac06640e5a79a38da061c89b01dd006600c80e501863eea077c187016d03360668e44815702ac7e581951f91033e0678fbd0566391a067c0cf065e24d47dd40e5a8224f347e540db9eba38ec9ff8f628187030c00c40cd9c920ef47234057819a036c7b2832f1ed90126024805681b7033406d81951ec502de07280b6819f049472140ab865e10747e8408181560442035c08100d5027604e80ce81af035c0e040ed8036007c07e8489008e00ba075c4bb003e000400381d481d31b1c01740e788ce095404740d1a0464f34816409d813a4f34a0890be815702ac9e694112211027e72c832f20d1022e0739045013e022a065c07903b102ae87e83bd21ed027e01886c68117122c82286ca806f00dc1298d3525761f848348809054a088c69f408181024f3449a8e648103398c19790aa80b706147b6405781a239d202ac0a5265e3e143d18cbd00aa0202024c185031e3d5a01ed1a721ce46248df84011e6100a60148049007a009402d8deb00ad016e01e80250052012402d832f1bf2015a02dc03d005201247468cfb1d320c7416680578036021c084805309764d74432403d805200f47468e99077a3aa201ec03d032a0cbc8c0403da33610748b74029807a00a411f828a807b00a401e8cfb126a37e201ec167004900a601e805b0156027c03f84570052022c02b9049010615fa014c02903d5027e01e809f0157383c6ec85db040d027e055805b2292077c01e915f113a03ac02d9149013e077a055c07f00b600f40559049028a466c2ad9391097646d2055c03b00b600f42438485011222240a2919b272246d426284c7208e3cac8de908b237e3ddc15e8077a3f24e0202bc0572335016e01e8e7f1d52176c02d83eb002e0224443405b99f6115c04a84bb20920c4c02d403d807a39fc03b8ea5060a3a6203bc07709ea02ac26381bb013d02ae03b84e919f6025203bccfb0052222472f8cfb0076131c72b8e3f098a12ec03f86d11d62156c71a9381090a1f7407f8eae807b065403b80cb01d203b444480ab0076131c26284bb1ede05cc0ca803d07da37e48418005234e06d436893810c1a3c8c3ee91a523ee3f92076c0cb09ea131c0dd40e9832a00f48c940cb804a065404f80ab9bf200a203bc1952291002e00584c7003e00040748023015601dc03f80ca8157044c05580ea81d3007c00584c7002a03a4097804881d73f0c0bc8e7e81d3002c26380eb01d23f0c0bd822d21fd03ae7e9817b045a4452074c0150916007c9e68fcd02f608b4885400b837603a479a817d1eea007c00a800b01d63ddc24588a71ece4f347b040eba8220ef47b080071ecd03a6074801f01d206ec0c381711f6608b47ed8fd328220ef47e180071f9903a60c481711fad002e0058fd2800f01dc026800681cf01dc02540e581ca0ef4a088f5a81cb3d949e68f5e819b0b6c71d400f801e03740669411077a450206ec025001e131c072801501ba13140b78171030e03a41de918d1f9e443c11391ed01ce40c2074c4c5223646bc7ea8227000a47b4073c2c900824e0408584a881cb3dac1de8f7281bb003c010c0211d2206548ba400f86ca46dc8c2800f1d5a4ffc8b0818501b9003e8c28e1506ca46dc00791a1279a45842d9858d01c3021c00d400f801e461206ec4c71ef5003e1b291b723424f348b0800f21c21ac42638f7b21c2003c08f8187224a0884113908f209a01043b28273270e3cba067c0cf2195036e20e83bd1c75035e25a809480b3180c02c40ad8f4602b2058c47d07d502aea088244808f042408380b11f0a131c25f84c9005a01f426740078ee6001a017c0d70432041c03b80870932041405a8047005e02ac09880dc81af00c43d180d701b6021405d80e101ca008c99780ac81cb00c412380bb00a6026c9978f93014a037402a81af0de62d9c095815281c7014c43240e181ae03b406e40db81ae000406a80da81bb021c0d8954d0389036e07b810081af03cc07b804f01fa155a027c0f301ee04240278131005d035625a86d081a706842ad84eb023647b2068c1871c7502a67b68187222500c601280150061027685690b1077a42aa03dc56108e61f2c46887a70e9900c6059803100f61b1401280010152027401640a980020094043803100f61b0405480b981fa01c603880b8816f02dc7b640c3877a3f0205cc1c30172155a054c7a3273e) (q (ReplayFast.packedGroup 6 0x2ec00c805301360fac21880eb001d000e0018021004a00d4263801900a602cc04d83eb048e168c2d280510d3a30d42038012800f00d401d8019000e08dc0018021004a131c02980470136006c3ca833500bd001e0018025006a131c00c80a3000e4cbc0094003804200d401d8025098a131c03080bb003201fc34f800b0036013405185b3000e0fac00184bb000210c4007855b003e004401382210045009e013802d217e1c64861402d808200b48c08f19035241e2016c5f10e3241f401f8f1c804f3b847b28f4d1e8a019c2f8818c8047002c0128019006a131c05184c5000e000c389806100160134012801b006a131c05184c5097601d4000807f0ab602648f6810b0076007c00883eb0b82000c00385b30176008c0c3910b04a6426a011c04103de1f8c3e4812705920b0c886400b806a006403f8025001600c400081070d8e12ec244855a801700d401284c500321fb400540218032032c39f8023004a00d426380610176006403f8021002a12ec01480550ab6041c2448246804700d40594021804a005401a80190036001c03480128033006400d86c3004a014c4328015025e024200cc0fb01c5005e72889352035004e0068053010a006c05e80e10002131c26284bb07aa1e8c65e93631f0a070c2ad813d07d606c405f84530b4e00bc076930b0d36037404280bd015a00f4009811521b643341de90c08027143c0e7815300f608040478c2b0e321542006c0270002029c0438085005a02740108031004600cc0408221044e00340cc91ed016e06f49438017000a094c0098041226a451c83586af00de4fbc3b2914b04e612247864017814e009c042802d001a066401080310046005c05e809d0d620152006c027004200c40118017014e021405e809d0002021c01680cd00321ac40fb820108ce012407e800d077a3b42024c097020a222c05a80c68033029c04280bd004e033400c802d006602041138221004200c4011809d0002021c0028253002644d48a3906b111601b42f98a1b229612243eb8f0c8067029c04280bd018600b2009c0a7004e02740108031004600b404280870002005c02480fd03ee004c3d080bd03ce094c060805d044200640cc80a88027004c016916d0d5e015c002858100660ed4110808080af00b4113821d01025714062404980460274053802d0092003423482010d5e1ac48b64049820a173404280bd0f424f340aa82010086178c0028489044e222c0698174802f008401380310046029c04280bb00121a7c016809d021a005c04080130442089c00885cf0066012489c804b88c6010a024d41120d217d401fc067031900ce89a9075008a06a2013c0a7010a22f2010c03f0059005e0168001001203bc01f802d014e021c03080bb00621b1c244888b01a60332009cf191e2e5044785400d9daa3b5ca088ece801700ec11982370d9611f4058808d0d26005c33083011de10026012800307da002c01684bb01c200340108009004e0ef40098004804f00240098e54804300341f6800b0006079c11b823300420ef4013830105fe3ab405584df0149009e0168025004e1b2c366828701ea040a013c06100ea04ca010c3ed0016000c1ef807303ce08cc11b800d1d2e1c640108ea1060201e4388400d87da002c0018025005a131c02b84bb07be01cc070832f083a37dc009800500b60032009c03b26ba0422005c00300c200941f6801d002601ac005802700c6006c3628109005201dc02480bb0066037c09c845909a603640254077800604240838013004e0fb4030828f019e05e404180ba804f004c00183ed00d6002c0138077003601261f6869f0d861b140fc8049005208a4111800502d2094cad04077804e002c00180131cf20fb40358061004a007430e819701c202ec23080df00361b14084802902721164a7d80d90b9a010c025c3c30dd207f4002402780c2009400e861d032e038425f8027092e02ea013c0030026002c00d83ed00d61a7c36186c5020e04240a58029051e033c091806d0452088c002811d02d1002e1f68003002601ac03080250d3e4f34197802701f23a0410c80f70176012c98480cf0036002c0bd862b02ae32241118e588097009c07c83ed00260cbc00193cd1c6e3a0403593cd07da1a7c07881870052055c31582231912027a013c02501c20fb407c936a80270074009805307d5004e012801d0c3a065c07085d30212000e01280e1020212ec001801d0c3a229c0cb84968007009408084bb0142038400180010279000e04b804b00c20094070810109761b34000855b00f2009c00984c7098a02841f680bb07d600ec00f85c10862004406e93630006088438c87212231000e36680750be60184118834305ce01dc05783491e8e3b8c7a78003106d02be02081ef2702048203bc7dd23ee1d641c64027802601840128101098e12ec05080e10d3e3db405c8df721963c8409e919b020a174c05d803b01520044110804103524202009c02502020fb41de80b9004e004c07a810480270184012821d0022131426382210976038434f86cd00f20004082855b0ba6559c05a80bb0862084c06e810b00263d6438e8f788027061c02091210026448c69a82c90951009e03080250202131c26280a101c20fb434f8291263a02ec2d983eb0076045c2188231002201d406e936306860b9c1de8077004e) (ReplayFast.packedGroup 4 0x4980250006001c00d80a1012e00040048213096a046404a8089025e022c0b08005005d00260038001004a000c03f80f308be046424c40078006041c03e81090002001c06a8208800f001c0018107091e0094023801b006203a2003c003011204ba002d229070e032412f4003800a000c00380590432002407e92288013001400180590432001c0278f84800f001c01280050006016403f802f00c9001e00280ff000700940018006800b000c0028025000f0054006400580fe009400e861d032e001408280710211001600280890012006c36286c30d3e002c003800300d600a42e7804b1cee00dc89e400b800a018430e801d032e000c0098107002208a40ab800b01ae02ea002c0890012006c36286c30d3e000c89a90bb22de45c400b800f000a004c114821f020e3a1c0ab81690072002c931400f800644d42e690bb00c20114021876508c209e413a80bb1e2e41d407e800e802f006c3628089001245bc001913500ea04242418ed50456004c13481a4802708ac00d80750d8a000c012802b000a0344ab780fd0026120c134808f01ce118c75f401381a209540cf93cd1d7d004600b832f279a393a007c22302ae002e0c7817b030e033c1478e3901ca036a003c0fd2add000e00180070042009401a84c700c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38801 : (runProg 6 (evenMask 217) (s38801,get4 s38801 0) p38801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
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
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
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
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h64 h72 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R Z7506 u88 88),(R u1 Z3 1)⟩,⟨Z953,Z4531,Z953,Z953⟩,⟨Z1800,Z5541,Z1800,Z1800⟩,⟨(R u49 Z2591 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3759,(R Z7606 u104 104),(R u65 Z129 65)⟩,⟨Z1170,(R Z4927 u79 79),Z1170,Z1170⟩,⟨(R (R Z1974 u104 104) u110 110),Z5711,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2812 u39 39),Z6844,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4080,Z7693,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1395,Z5043,Z1395,Z1395⟩,⟨Z2235,Z6024,Z2235,Z2235⟩,⟨Z3037,(R Z7099 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z574,Z4334,Z7782,Z574⟩,⟨(R u93 Z1533 93),(R Z5284 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u16 Z2444 16),Z6408,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3293,Z7307,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3585,Z7525,(R u65 Z26 65)⟩,⟨(R u84 Z1023 84),Z4570,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1830,Z5588,Z1830,Z1830⟩,⟨(R u84 Z2667 84),(R Z6685 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3818,(R Z7638 u88 88),(R u84 (R u72 Z179 72) 84)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4964,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2042,Z5746,Z2042,Z2042⟩,⟨Z2841,(R (R Z6862 u64 64) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z480 u14 14),Z4114,Z7718,(R Z480 u14 14)⟩,⟨(R u60 Z1420 60),(R Z5217 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2262 60),(R Z6140 u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3061 60),(R Z7146 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z600,Z4370,(R Z7806 u104 104),Z600⟩,⟨(R u93 Z1581 93),Z5434,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),(R Z6468 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,(R Z7334 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,Z7546,(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),Z4614,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,Z5638,Z1858,Z1858⟩,⟨Z2748,Z6766,Z2748,Z2748⟩⟩,⟨⟨Z257,Z3863,(R Z7655 u88 88),Z257⟩,⟨Z1317,Z4985,Z1317,Z1317⟩,⟨(R u106 Z2171 106),Z5803,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2868,Z6950,Z2868,Z2868⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4212 u79 79),Z7739,(R u106 (R u78 Z504 78) 106)⟩,⟨(R u84 Z1456 84),(R Z5237 u79 79),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2301 45),Z6224,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7208,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4434,Z7835,(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5462,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2522,Z6516,Z2522,Z2522⟩,⟨Z3382,Z7356,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R Z7575 u88 88),(R u1 Z91 1)⟩,⟨Z1131,Z4704,Z1131,Z1131⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨Z2777,(R Z6818 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u78 Z290 78),Z3885,(R Z7676 u88 88),(R u78 Z290 78)⟩,⟨Z1356,Z5007,Z1356,Z1356⟩,⟨Z2210,Z5871,Z2210,Z2210⟩,⟨(R u60 Z2950 60),Z7044,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z558,(R Z4247 u79 79),Z7757,Z558⟩,⟨(R u93 Z1495 93),(R Z5259 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),(R Z6292 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,Z7252,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4491,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1737 u42 42),Z5502,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2554 113),(R Z6565 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3491,(R Z7397 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R Z7510 u88 88),(R u1 Z7 1)⟩,⟨(R Z959 u20 20),Z4538,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,Z5547,Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6644,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3763,(R (R Z7611 u64 64) u104 104),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1195 u88 88),(R Z4933 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2019 103),Z5716,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2818,Z6849,Z2818,Z2818⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z4084,Z7699,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1406,Z5049,Z1406,Z1406⟩,⟨Z2239,Z6064,Z2239,Z2239⟩,⟨Z3043,(R Z7120 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u16 Z578 16),Z4347,Z7788,(R u16 Z578 16)⟩,⟨Z1553,(R Z5302 u79 79),Z1553,Z1553⟩,⟨(R (R Z2482 u104 104) u110 110),Z6424,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3300,Z7311,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,Z7532,(R u65 Z30 65)⟩,⟨(R u84 Z1030 84),Z4583,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1834,Z5598,Z1834,Z1834⟩,⟨Z2681,Z6696,Z2681,Z2681⟩⟩,⟨⟨(R u84 Z187 84),Z3826,(R (R Z7642 u64 64) u88 88),(R u84 Z187 84)⟩,⟨(R u29 Z1255 29),Z4968,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5756,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2847,Z6869,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z486 78),Z4119,Z7724,(R u78 Z486 78)⟩,⟨(R u60 Z1429 60),(R Z5222 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2272 106),Z6156,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u60 Z3068 60),(R Z7150 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z607,Z4382,(R Z7810 u104 104),Z607⟩,⟨(R u93 Z1594 93),Z5441,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),(R Z6476 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3333,(R Z7341 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,Z7553,(R u65 Z63 65)⟩,⟨Z1095,Z4620,Z1095,Z1095⟩,⟨(R Z1865 u104 104),Z5645,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2756,Z6773,Z2756,Z2756⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3873,(R (R Z7660 u88 88) u104 104),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1327,Z4990,Z1327,Z1327⟩,⟨(R u106 Z2178 106),Z5810,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6982,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z522,(R Z4218 u79 79),(R Z7743 u104 104),Z522⟩,⟨(R u29 Z1474 29),(R Z5243 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2307 45),Z6244,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3180 u64 64),Z7221,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4450,(R Z7845 u64 64),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5469,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z6528,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3417,(R Z7362 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,Z7588,(R u1 Z101 1)⟩,⟨(R Z1144 u88 88),Z4714,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,Z5675,Z1943,Z1943⟩,⟨Z2783,(R Z6822 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z314,(R Z4056 u79 79),(R Z7680 u88 88),Z314⟩,⟨Z1368,Z5012,Z1368,Z1368⟩,⟨Z2217,Z5976,Z2217,Z2217⟩,⟨(R u106 Z2982 106),Z7082,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z562,(R Z4252 u79 79),(R Z7768 u64 64),Z562⟩,⟨(R u29 Z1501 29),(R Z5266 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z6364,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3235 u64 64),Z7262,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z900,Z4496,Z900,Z900⟩,⟨(R u106 Z1756 106),Z5512,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2558 113),Z6580,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,Z7492,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R Z7514 u104 104),(R u1 Z15 1)⟩,⟨(R u84 Z970 84),Z4548,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1822,Z5557,Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6660,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3793,Z7625,(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1199 u88 88),Z4953,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2023 103),Z5723,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2822,Z6854,Z2822,Z2822⟩⟩,⟨⟨(R u1 Z421 1),Z4099,(R Z7705 u104 104),(R u1 Z421 1)⟩,⟨Z1410,Z5056,Z1410,Z1410⟩,⟨Z2247,Z6080,Z2247,Z2247⟩,⟨(R Z3048 u124 124),Z7132,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4354,(R Z7797 u104 104),(R u16 Z583 16)⟩,⟨(R u29 Z1557 29),(R Z5308 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),Z6440,(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,⟨Z3310,Z7315,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z35,Z3617,Z7537,Z35⟩,⟨(R (R u84 Z1037 84) u88 88),Z4598,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1838,Z5604,Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R Z6712 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R Z7646 u88 88),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),Z4974,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5774,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2856,Z6875,Z2856,Z2856⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4196 u79 79),(R Z7731 u64 64),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u84 Z1441 84),(R Z5226 u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u106 Z2279 106),Z6172,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7164,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4403,(R (R Z7816 u64 64) u104 104),(R Z614 u80 80)⟩,⟨(R u16 Z1618 16),Z5449,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2513 113),(R Z6488 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3352,Z7346,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,Z7559,(R u65 Z67 65)⟩,⟨Z1107,Z4686,Z1107,Z1107⟩,⟨(R Z1870 u104 104),Z5653,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2764,Z6797,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z282 78),Z3877,(R (R Z7664 u88 88) u104 104),(R u78 Z282 78)⟩,⟨Z1343,Z4996,Z1343,Z1343⟩,⟨(R (R u106 Z2185 106) u110 110),Z5853,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u49 Z2895 49),Z6995,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z536,(R Z4231 u79 79),(R (R Z7747 u64 64) u104 104),Z536⟩,⟨(R u93 Z1484 93),(R Z5248 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6256,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3195,(R Z7232 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z784 16),Z4462,Z7849,(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5476,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6541,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,(R Z7371 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,Z7592,(R u65 Z115 65)⟩,⟨Z1152,Z4730,Z1152,Z1152⟩,⟨Z1948,Z5694,Z1948,Z1948⟩,⟨Z2787,Z6829,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z329 72),Z4066,(R Z7685 u88 88),(R u72 Z329 72)⟩,⟨Z1381,Z5019,Z1381,Z1381⟩,⟨Z2222,Z5992,Z2222,Z2222⟩,⟨(R Z2994 u124 124),Z7086,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4319,(R Z7772 u104 104),(R u16 Z566 16)⟩,⟨(R u29 Z1507 29),(R Z5272 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),Z6376,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3244,(R Z7268 u104 104),Z3244,Z3244⟩⟩,⟨⟨(R Z907 u20 20),Z4512,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1786 u39 39),Z5527,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2577 49),Z6596,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3505,Z7497,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,Z7520,(R u65 Z21 65)⟩,⟨Z988,Z4554,Z988,Z988⟩,⟨Z1826,Z5577,Z1826,Z1826⟩,⟨(R u60 Z2645 60),Z6676,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u72 Z174 72),Z3800,(R Z7633 u88 88),(R u72 Z174 72)⟩,⟨Z1210,Z4957,Z1210,Z1210⟩,⟨(R (R u103 Z2027 103) u104 104),Z5741,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2830 103),(R Z6858 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4104,(R Z7709 u104 104),(R u65 Z446 65)⟩,⟨Z1414,(R Z5211 u79 79),Z1414,Z1414⟩,⟨Z2251,Z6096,Z2251,Z2251⟩,⟨(R u60 Z3054 60),Z7139,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z593,Z4364,(R (R Z7802 u64 64) u104 104),Z593⟩,⟨(R u29 Z1567 29),Z5426,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),(R Z6452 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3314,(R Z7320 u88 88),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z7542 u104 104),(R u1 Z39 1)⟩,⟨Z1042,Z4604,Z1042,Z1042⟩,⟨Z1848,Z5619,Z1848,Z1848⟩,⟨(R u113 Z2726 113),Z6755,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,(R (R Z7651 u64 64) u88 88),(R u65 Z233 65)⟩,⟨Z1309,Z4979,Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z5782,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2864 u64 64),(R Z6883 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4203 u79 79),Z7735,(R u106 Z500 106)⟩,⟨(R u84 Z1447 84),(R Z5233 u79 79),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2293 u124 124),Z6200,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7203 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4422,Z7825,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1639,Z5455,Z1639,Z1639⟩,⟨(R u113 Z2517 113),(R Z6501 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3359,(R Z7352 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R Z7568 u88 88),(R u65 Z71 65)⟩,⟨Z1117,Z4695,Z1117,Z1117⟩,⟨(R u109 Z1905 109),Z5659,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,Z6808,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z286 72),Z3881,(R (R Z7672 u64 64) u88 88),(R u72 Z286 72)⟩,⟨Z1352,Z5001,Z1352,Z1352⟩,⟨Z2197,Z5859,Z2197,Z2197⟩,⟨(R u113 Z2933 113),Z7004,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z546,(R Z4236 u79 79),Z7751,Z546⟩,⟨(R u93 Z1489 93),(R Z5254 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6276,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3205 u110 110),Z7242,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4470,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R Z1733 u42 42),Z5495,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2550 113),Z6552,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3470,Z7379,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,Z7599,(R u65 Z125 65)⟩,⟨Z1158,(R Z4923 u79 79),Z1158,Z1158⟩,⟨Z1957,Z5701,Z1957,Z1957⟩,⟨(R Z2808 u39 39),(R Z6840 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4074,(R Z7689 u104 104),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1385,Z5025,Z1385,Z1385⟩,⟨Z2229,Z6008,Z2229,Z2229⟩,⟨(R u60 Z3005 60),Z7091,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4328,Z7776,(R u16 Z570 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5279 u79 79),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2420 109),Z6392,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3260,Z7280,Z3260,Z3260⟩⟩,⟨⟨(R u84 Z922 84),Z4518,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1791 u39 39),Z5533,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6612 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3530,(R Z7502 u88 88),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R Z7507 u88 88),(R u1 Z4 1)⟩,⟨Z954,Z4534,Z954,Z954⟩,⟨(R u103 Z1808 103),Z5542,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2602 113),Z6632,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3760,(R Z7607 u104 104),(R u65 Z130 65)⟩,⟨Z1172,(R Z4928 u79 79),Z1172,Z1172⟩,⟨(R (R Z1976 u104 104) u110 110),Z5712,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2815,Z6845,Z2815,Z2815⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4081,Z7694,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1396,Z5045,Z1396,Z1396⟩,⟨Z2236,(R Z6028 u64 64),Z2236,Z2236⟩,⟨Z3038,(R Z7107 u88 88),Z3038,Z3038⟩⟩,⟨⟨Z575,Z4335,Z7784,Z575⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5298 u79 79),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u16 Z2453 16),Z6412,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3294,(R Z7308 u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,Z7526,(R u65 Z27 65)⟩,⟨(R u84 Z1024 84),Z4571,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1831,Z5592,Z1831,Z1831⟩,⟨(R u84 Z2670 84),(R Z6687 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3821,(R Z7639 u88 88),(R u84 (R u72 Z184 72) 84)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4965,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2044,Z5748,Z2044,Z2044⟩,⟨Z2843,Z6863,Z2843,Z2843⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4115,Z7720,(R (R Z481 u14 14) u42 42)⟩,⟨(R u60 Z1423 60),(R Z5218 u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2264 u42 42),Z6144,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u60 Z3062 60),(R Z7147 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z601,Z4374,(R (R Z7807 u64 64) u104 104),Z601⟩,⟨(R u93 Z1583 93),Z5437,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),(R Z6472 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,(R (R Z7335 u88 88) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7547,(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z4615,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,Z5639,Z1859,Z1859⟩,⟨Z2749,Z6769,Z2749,Z2749⟩⟩,⟨⟨Z266,Z3864,(R Z7657 u88 88),Z266⟩,⟨Z1321,Z4986,Z1321,Z1321⟩,⟨(R u106 Z2172 106),Z5805,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2871,(R Z6951 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z512,(R Z4214 u79 79),(R Z7740 u64 64),Z512⟩,⟨(R Z1462 u124 124),(R Z5238 u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2303 45),Z6228,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7209,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4435,(R Z7836 u64 64),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5464,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6520,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3385,Z7357,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R Z7576 u88 88),(R u1 Z92 1)⟩,⟨Z1140,Z4706,Z1140,Z1140⟩,⟨Z1936,Z5667,Z1936,Z1936⟩,⟨Z2779,(R Z6819 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u78 Z291 78),Z3886,(R (R Z7677 u64 64) u88 88),(R u78 Z291 78)⟩,⟨Z1357,Z5008,Z1357,Z1357⟩,⟨Z2211,Z5956,Z2211,Z2211⟩,⟨(R u60 Z2959 60),(R Z7045 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4248 u79 79),Z7760,(R Z559 u79 79)⟩,⟨(R u93 Z1497 93),(R Z5262 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z6352,Z2382,Z2382⟩,⟨(R Z3232 u64 64),(R Z7257 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4492,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u106 Z1749 106),Z5505,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2555 113),(R Z6568 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,(R Z7489 u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R (R Z7511 u64 64) u88 88),(R u1 Z8 1)⟩,⟨(R Z960 u20 20),Z4539,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1819,Z5549,Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z6648,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3767,Z7618,(R Z163 u8 8)⟩,⟨(R Z1196 u88 88),(R Z4935 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2020 103),Z5719,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2819 103),Z6850,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z406,Z4087,Z7700,Z406⟩,⟨Z1407,Z5050,Z1407,Z1407⟩,⟨Z2240,Z6068,Z2240,Z2240⟩,⟨Z3044,Z7128,Z3044,Z3044⟩⟩,⟨⟨Z579,Z4350,Z7789,Z579⟩,⟨(R u29 Z1554 29),(R Z5303 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z6428,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,⟨Z3304,(R Z7312 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7533,(R u65 Z31 65)⟩,⟨(R u84 Z1031 84),Z4586,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1835,Z5599,Z1835,Z1835⟩,⟨(R u49 Z2682 49),(R Z6700 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z194,Z3827,(R Z7643 u88 88),Z194⟩,⟨(R u93 Z1281 93),Z4969,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5757,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2850,Z6871,Z2850,Z2850⟩⟩,⟨⟨Z488,Z4120,Z7725,Z488⟩,⟨(R u60 Z1432 60),(R Z5223 u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2273,Z6160,Z2273,Z2273⟩,⟨(R u60 Z3072 60),Z7158,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z611,Z4384,(R (R Z7811 u64 64) u104 104),Z611⟩,⟨(R Z1604 u79 79),Z5442,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2510 113),(R Z6480 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3335,(R (R Z7342 u64 64) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,Z7554,(R u65 Z64 65)⟩,⟨Z1096,Z4675,Z1096,Z1096⟩,⟨(R Z1866 u104 104),Z5646,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2757,Z6774,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z276 72),Z3874,(R (R Z7661 u88 88) u104 104),(R u72 Z276 72)⟩,⟨Z1328,Z4991,Z1328,Z1328⟩,⟨(R u106 Z2182 106),Z5812,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6984 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z531,(R Z4219 u79 79),(R Z7744 u104 104),Z531⟩,⟨(R u29 Z1475 29),(R Z5245 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2310 45),(R Z6247 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3181 u64 64),(R Z7228 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4451,Z7846,(R u16 Z729 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5471,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6532 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3422,Z7364,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R Z7589 u104 104),(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),Z4716,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1945,Z5676,Z1945,Z1945⟩,⟨Z2784,(R Z6824 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4062,(R (R Z7681 u64 64) u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨Z1369,Z5015,Z1369,Z1369⟩,⟨Z2219,Z5980,Z2219,Z2219⟩,⟨(R u106 Z2989 106),(R Z7083 u88 88),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z563 u79 79),Z4314,(R Z7769 u104 104),(R Z563 u79 79)⟩,⟨(R u29 Z1502 29),(R Z5267 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2394 45),Z6368,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3237,Z7263,Z3237,Z3237⟩⟩,⟨⟨Z901,Z4498,Z901,Z901⟩,⟨Z1761,Z5516,Z1761,Z1761⟩,⟨Z2574,Z6584,Z2574,Z2574⟩,⟨Z3500,(R Z7493 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,Z7515,(R u1 Z16 1)⟩,⟨(R u84 Z972 84),Z4550,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1823,Z5572,Z1823,Z1823⟩,⟨(R u113 Z2616 113),Z6664,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3794,(R Z7626 u64 64),(R (R Z167 u8 8) u20 20)⟩,⟨Z1200,Z4954,Z1200,Z1200⟩,⟨(R (R u103 Z2024 103) u104 104),Z5724,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2823 103),(R Z6855 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R Z7706 u104 104),(R u65 Z434 65)⟩,⟨Z1411,(R Z5208 u79 79),Z1411,Z1411⟩,⟨(R u60 Z2248 60),Z6084,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3049 u124 124),Z7133,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4356,(R Z7798 u104 104),(R u16 Z584 16)⟩,⟨(R u29 Z1564 29),(R Z5309 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6444,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3311 u124 124),Z7316,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7539 u104 104),(R u1 Z36 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4599,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1839,Z5606,Z1839,Z1839⟩,⟨(R u113 Z2714 113),(R Z6723 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3835,(R Z7647 u88 88),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z4975,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5775,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2859,Z6876,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z496 78),(R Z4198 u79 79),(R Z7732 u64 64),(R u78 Z496 78)⟩,⟨Z1442,(R Z5229 u79 79),Z1442,Z1442⟩,⟨(R u106 Z2281 106),Z6184,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7165,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z615,Z4406,(R (R Z7817 u64 64) u104 104),Z615⟩,⟨(R u16 Z1620 16),Z5450,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2514 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3353,Z7348,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R Z7560 u64 64),(R u65 Z68 65)⟩,⟨Z1108,Z4687,Z1108,Z1108⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨Z2768,(R Z6798 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z283,Z3878,(R (R Z7665 u88 88) u104 104),Z283⟩,⟨Z1347,Z4997,Z1347,Z1347⟩,⟨(R (R u106 Z2187 106) u110 110),Z5855,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z2916,Z6998,Z2916,Z2916⟩⟩,⟨⟨Z537,(R Z4232 u79 79),Z7748,Z537⟩,⟨(R u93 Z1485 93),(R Z5249 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6260,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3197,(R (R Z7237 u64 64) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z787 16),Z4463,(R Z7850 u64 64),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5477,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z6543,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3463,(R Z7372 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,Z7594,(R u65 Z116 65)⟩,⟨Z1154,Z4731,Z1154,Z1154⟩,⟨Z1949,Z5697,Z1949,Z1949⟩,⟨Z2789,Z6830,Z2789,Z2789⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4069,(R (R Z7686 u64 64) u88 88),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1382,Z5020,Z1382,Z1382⟩,⟨Z2223,Z5996,Z2223,Z2223⟩,⟨Z2999,(R Z7087 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z567,Z4322,(R Z7773 u104 104),Z567⟩,⟨(R u29 Z1509 29),(R Z5273 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6380,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3246,(R Z7270 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z908,Z4514,Z908,Z908⟩,⟨(R Z1787 u39 39),Z5528,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6600 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3506,Z7498,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7522,(R u65 Z22 65)⟩,⟨(R u84 Z1017 84),Z4556,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1827,Z5579,Z1827,Z1827⟩,⟨(R Z2651 u20 20),Z6680,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u84 Z175 84),Z3806,(R Z7634 u88 88),(R u84 Z175 84)⟩,⟨Z1216,Z4960,Z1216,Z1216⟩,⟨(R (R u103 Z2028 103) u104 104),Z5742,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z6859 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4106,(R Z7710 u104 104),(R u65 Z447 65)⟩,⟨Z1416,(R Z5212 u79 79),Z1416,Z1416⟩,⟨(R u60 Z2252 60),(R Z6124 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3055 60),Z7140,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z594,Z4366,(R Z7803 u104 104),Z594⟩,⟨(R u29 Z1568 29),Z5427,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2495 49),(R Z6456 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3315 u124 124),Z7323,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R Z7543 u104 104),(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),Z4606,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,Z5620,Z1852,Z1852⟩,⟨Z2731,(R Z6756 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R (R Z7652 u88 88) u104 104),(R u65 Z239 65)⟩,⟨Z1311,Z4980,Z1311,Z1311⟩,⟨(R u106 Z2164 106),Z5784,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2865 u64 64),Z6907,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4206 u79 79),Z7736,(R u106 Z501 106)⟩,⟨(R u84 Z1450 84),(R Z5234 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2297 45),Z6208,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7204,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4426,(R Z7826 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5458,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6504 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3370,Z7353,Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z88,Z3679,(R (R Z7570 u88 88) u104 104),Z88⟩,⟨Z1119,Z4696,Z1119,Z1119⟩,⟨(R u109 Z1906 109),Z5661,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,Z6809,Z2773,Z2773⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3882,(R Z7673 u88 88),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1353,Z5002,Z1353,Z1353⟩,⟨Z2198,Z5864,Z2198,Z2198⟩,⟨(R u113 Z2934 113),(R Z7010 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z547,(R Z4239 u79 79),Z7752,Z547⟩,⟨(R u93 Z1490 93),(R Z5256 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6280,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R Z3207 u110 110),Z7248,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4474,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1734 u42 42),Z5497,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2551 113),Z6556,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3471,Z7383,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7600,(R u65 Z126 65)⟩,⟨Z1161,(R Z4924 u79 79),Z1161,Z1161⟩,⟨Z1969,Z5703,Z1969,Z1969⟩,⟨Z2809,Z6841,Z2809,Z2809⟩⟩,⟨⟨(R u103 Z345 103),Z4075,Z7690,(R u103 Z345 103)⟩,⟨Z1390,Z5027,Z1390,Z1390⟩,⟨Z2230,Z6012,Z2230,Z2230⟩,⟨(R u60 Z3006 60),Z7092,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4330,Z7777,(R u16 Z571 16)⟩,⟨(R u93 Z1530 93),(R Z5280 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6396,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3261,Z7281,Z3261,Z3261⟩⟩,⟨⟨(R u84 Z924 84),Z4519,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u103 Z1796 103),Z5536,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2588 49),(R Z6616 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3531,(R Z7503 u88 88),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R Z7508 u88 88),(R u1 Z5 1)⟩,⟨(R Z957 u20 20),Z4535,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1809 103),Z5545,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2603 113),Z6636,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z141,Z3761,(R Z7608 u104 104),Z141⟩,⟨Z1190,(R Z4931 u79 79),Z1190,Z1190⟩,⟨(R u103 Z2015 103),Z5713,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2816 103),(R Z6847 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4082,(R Z7697 u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1401,Z5046,Z1401,Z1401⟩,⟨Z2237,Z6048,Z2237,Z2237⟩,⟨Z3041,(R (R Z7110 u88 88) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u16 Z576 16),Z4336,Z7785,(R u16 Z576 16)⟩,⟨(R u93 Z1535 93),(R Z5299 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2456 u64 64),Z6416,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3298,Z7309,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R Z7530 u64 64),(R u65 Z28 65)⟩,⟨(R u84 Z1025 84),Z4572,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1832,Z5593,Z1832,Z1832⟩,⟨(R u84 Z2673 84),(R Z6688 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u72 Z185 72),Z3823,(R Z7640 u88 88),(R u72 Z185 72)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4966,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2047,Z5749,Z2047,Z2047⟩,⟨Z2844,Z6864,Z2844,Z2844⟩⟩,⟨⟨(R Z483 u42 42),Z4116,Z7721,(R Z483 u42 42)⟩,⟨Z1425,(R Z5220 u79 79),Z1425,Z1425⟩,⟨(R u106 Z2269 106),Z6148,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3066 60),(R Z7148 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z605,Z4375,(R Z7808 u104 104),Z605⟩,⟨(R u93 Z1590 93),Z5438,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R Z6473 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R Z7336 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,Z7550,(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z4616,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,Z5641,Z1860,Z1860⟩,⟨Z2750,Z6770,Z2750,Z2750⟩⟩,⟨⟨(R Z270 u8 8),Z3866,(R Z7658 u88 88),(R Z270 u8 8)⟩,⟨Z1322,Z4987,Z1322,Z1322⟩,⟨(R u106 Z2176 106),Z5807,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2877,Z6952,Z2877,Z2877⟩⟩,⟨⟨Z518,(R Z4215 u79 79),(R Z7741 u104 104),Z518⟩,⟨(R u29 Z1469 29),(R Z5241 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2305 45),(R Z6232 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3158,Z7218,Z3158,Z3158⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4446,(R Z7842 u64 64),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5467,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z6524,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3390,Z7359,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3696,Z7578,(R u1 Z99 1)⟩,⟨(R Z1142 u88 88),Z4707,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1937,Z5670,Z1937,Z1937⟩,⟨Z2781,(R Z6820 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u78 Z293 78),(R Z4054 u79 79),(R Z7678 u88 88),(R u78 Z293 78)⟩,⟨Z1359,Z5010,Z1359,Z1359⟩,⟨Z2212,Z5964,Z2212,Z2212⟩,⟨(R u60 Z2961 60),Z7047,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4250 u79 79),Z7761,(R Z560 u79 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5263 u79 79),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2383 45),(R Z6356 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3233 u64 64),Z7259,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4494,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 Z1752 106),Z5508,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2556 113),(R Z6572 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,Z7490,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,Z7512,(R u1 Z9 1)⟩,⟨(R u84 Z967 84),Z4546,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1820,Z5550,Z1820,Z1820⟩,⟨(R u113 Z2613 113),(R Z6652 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3773,Z7620,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1197 u88 88),(R Z4936 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2021 103),Z5720,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2820,Z6851,Z2820,Z2820⟩⟩,⟨⟨(R u1 Z408 1),Z4088,Z7702,(R u1 Z408 1)⟩,⟨Z1408,Z5052,Z1408,Z1408⟩,⟨Z2241,(R Z6072 u104 104),Z2241,Z2241⟩,⟨(R Z3046 u124 124),(R Z7129 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z580,Z4351,Z7794,Z580⟩,⟨(R u29 Z1555 29),(R Z5305 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6432,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3305,Z7313,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,Z7534,(R u65 Z32 65)⟩,⟨(R u84 Z1035 84),Z4587,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1836,Z5602,Z1836,Z1836⟩,⟨Z2705,Z6704,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R (R Z7644 u88 88) u104 104),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z4970,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5759,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2852,Z6872,Z2852,Z2852⟩⟩,⟨⟨(R u106 Z489 106),(R Z4194 u79 79),(R Z7726 u64 64),(R u106 Z489 106)⟩,⟨(R Z1434 u20 20),(R Z5224 u79 79),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2275,Z6164,Z2275,Z2275⟩,⟨(R (R u60 Z3073 60) u64 64),Z7160,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4398,(R Z7813 u104 104),(R Z612 u80 80)⟩,⟨Z1606,Z5444,Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R Z6484 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,Z7343,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,Z7555,(R u65 Z65 65)⟩,⟨Z1099,Z4676,Z1099,Z1099⟩,⟨(R Z1867 u104 104),Z5648,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2762,(R Z6794 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z277 72),Z3875,(R (R Z7662 u88 88) u104 104),(R u72 Z277 72)⟩,⟨Z1329,Z4992,Z1329,Z1329⟩,⟨(R (R u106 Z2183 106) u110 110),Z5813,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6987,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z533,(R Z4220 u79 79),(R Z7745 u104 104),Z533⟩,⟨(R u29 Z1477 29),(R Z5246 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),(R Z6248 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),(R Z7229 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z750,Z4452,(R Z7847 u64 64),Z750⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5472,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z6536,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3427,Z7365,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,Z7590,(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),Z4718,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1946,Z5678,Z1946,Z1946⟩,⟨Z2785,(R Z6825 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4063,(R Z7683 u88 88),(R (R Z324 u8 8) u39 39)⟩,⟨Z1370,Z5016,Z1370,Z1370⟩,⟨Z2220,(R Z5984 u88 88),Z2220,Z2220⟩,⟨(R u106 Z2991 106),Z7084,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z564 u79 79),Z4315,(R Z7770 u104 104),(R Z564 u79 79)⟩,⟨(R u29 Z1504 29),(R Z5268 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),(R Z6371 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3242,(R Z7266 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R Z905 u20 20),Z4506,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1765,Z5521,Z1765,Z1765⟩,⟨Z2575,Z6588,Z2575,Z2575⟩,⟨Z3501,Z7494,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z7516,(R u1 Z18 1)⟩,⟨Z979,Z4551,Z979,Z979⟩,⟨Z1824,Z5573,Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z6668,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3795,Z7630,(R u72 Z172 72)⟩,⟨Z1203,Z4955,Z1203,Z1203⟩,⟨(R (R u103 Z2025 103) u104 104),Z5738,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2827 103),(R Z6856 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4102,(R Z7707 u104 104),(R u65 Z440 65)⟩,⟨Z1412,(R Z5209 u79 79),Z1412,Z1412⟩,⟨Z2249,Z6088,Z2249,Z2249⟩,⟨(R Z3050 u124 124),Z7134,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z585,Z4362,(R Z7799 u104 104),Z585⟩,⟨(R u29 Z1565 29),(R Z5312 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),(R Z6448 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3312 u124 124),Z7317,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7540 u104 104),(R u1 Z37 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4602,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1846,Z5612,Z1846,Z1846⟩,⟨(R u113 Z2719 113),Z6743,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R Z7648 u88 88),(R u65 Z227 65)⟩,⟨Z1304,Z4977,Z1304,Z1304⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5779,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2861 u64 64),(R Z6877 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4200 u79 79),(R Z7733 u104 104),(R u78 Z497 78)⟩,⟨(R u84 Z1444 84),(R Z5230 u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u106 Z2283 106),(R Z6188 u88 88),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7183,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4414,Z7818,(R Z616 u80 80)⟩,⟨(R u16 Z1623 16),Z5452,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2515 113),Z6496,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3355,Z7350,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R Z7565 u64 64),(R u65 Z69 65)⟩,⟨Z1111,Z4691,Z1111,Z1111⟩,⟨(R u45 Z1880 45),Z5657,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2770,Z6800,Z2770,Z2770⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3879,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1348,Z4998,Z1348,Z1348⟩,⟨(R (R u106 Z2188 106) u110 110),Z5856,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u113 Z2921 113),(R Z7001 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z541,(R Z4234 u79 79),Z7749,Z541⟩,⟨(R u93 Z1486 93),(R Z5252 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R Z6264 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3199,Z7239,Z3199,Z3199⟩⟩,⟨⟨(R u16 Z796 16),Z4466,(R Z7851 u64 64),(R u16 Z796 16)⟩,⟨Z1712,Z5480,Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6544,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,(R Z7375 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z7597 u104 104),(R u65 Z117 65)⟩,⟨Z1155,Z4732,Z1155,Z1155⟩,⟨Z1950,Z5698,Z1950,Z1950⟩,⟨Z2796,(R Z6831 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z332 72),Z4070,(R (R Z7687 u64 64) u88 88),(R u72 Z332 72)⟩,⟨Z1383,Z5023,Z1383,Z1383⟩,⟨Z2224,(R Z6000 u104 104),Z2224,Z2224⟩,⟨(R u60 Z3000 60),Z7088,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z568,Z4326,(R Z7774 u104 104),Z568⟩,⟨(R u93 Z1527 93),(R Z5275 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),Z6384,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3258,Z7273,Z3258,Z3258⟩⟩,⟨⟨(R u84 Z920 84),Z4515,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1788 u39 39),Z5531,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2579 49),(R Z6604 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3527,Z7499,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R Z7523 u104 104),(R u65 Z23 65)⟩,⟨(R u84 Z1018 84),Z4567,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1828,Z5580,Z1828,Z1828⟩,⟨(R u84 Z2661 84),Z6681,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u84 Z177 84),Z3811,(R (R Z7635 u88 88) u104 104),(R u84 Z177 84)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4961,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 Z2029 103),Z5743,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2835,(R Z6860 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R Z455 u77 77),Z4107,(R (R Z7711 u64 64) u104 104),(R Z455 u77 77)⟩,⟨(R u60 Z1417 60),(R Z5213 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2259 60),Z6128,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3056 60),Z7142,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z595,Z4367,(R Z7804 u104 104),Z595⟩,⟨(R u29 Z1569 29),Z5432,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2497 49),(R Z6460 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3316 u124 124),(R Z7332 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R Z7544 u104 104),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z4607,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z5621,Z1853,Z1853⟩,⟨Z2734,Z6758,Z2734,Z2734⟩⟩,⟨⟨(R Z244 u77 77),Z3861,(R Z7653 u88 88),(R Z244 u77 77)⟩,⟨Z1315,Z4981,Z1315,Z1315⟩,⟨(R u106 Z2165 106),Z5785,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2866 u64 64),Z6922,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4210 u79 79),Z7737,(R u78 Z502 78)⟩,⟨Z1451,(R Z5235 u79 79),Z1451,Z1451⟩,⟨(R u45 Z2298 45),Z6212,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7206,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4427,Z7833,(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1654 u88 88),Z5459,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2519 113),Z6508,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3373,(R Z7354 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R Z7572 u88 88),(R u1 Z89 1)⟩,⟨Z1120,Z4702,Z1120,Z1120⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5662,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,(R Z6810 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3883,(R Z7674 u88 88),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1354,Z5003,Z1354,Z1354⟩,⟨Z2199,Z5865,Z2199,Z2199⟩,⟨Z2942,Z7029,Z2942,Z2942⟩⟩,⟨⟨Z548,(R Z4240 u79 79),(R Z7753 u64 64),Z548⟩,⟨(R u93 Z1492 93),(R Z5257 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6284,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3208 u110 110),(R Z7249 u104 104),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4475,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,Z5499,Z1735,Z1735⟩,⟨(R u113 Z2552 113),Z6560,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,Z7388,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7602,(R u65 Z127 65)⟩,⟨Z1167,(R Z4925 u79 79),Z1167,Z1167⟩,⟨(R (R Z1971 u104 104) u110 110),Z5704,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z2810 u39 39),Z6842,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 Z380 72),Z4078,Z7691,(R u72 Z380 72)⟩,⟨Z1392,Z5028,Z1392,Z1392⟩,⟨Z2232,Z6016,Z2232,Z2232⟩,⟨(R u60 Z3009 60),Z7093,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4331,Z7778,(R u16 Z572 16)⟩,⟨(R u93 Z1531 93),(R Z5281 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R Z6400 u64 64),Z2435,Z2435⟩,⟨Z3263,Z7285,Z3263,Z3263⟩⟩,⟨⟨Z934,Z4520,Z934,Z934⟩,⟨(R u103 Z1797 103),Z5537,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2589 49),(R Z6620 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3533,(R (R Z7504 u88 88) u104 104),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R Z7509 u88 88),(R u1 Z6 1)⟩,⟨(R Z958 u20 20),Z4536,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1815,Z5546,Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z6640,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z150,Z3762,(R Z7609 u104 104),Z150⟩,⟨Z1193,(R Z4932 u79 79),Z1193,Z1193⟩,⟨(R u103 Z2016 103),Z5715,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2817,(R Z6848 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4083,Z7698,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1404,Z5047,Z1404,Z1404⟩,⟨Z2238,Z6060,Z2238,Z2238⟩,⟨Z3042,Z7118,Z3042,Z3042⟩⟩,⟨⟨(R u16 Z577 16),Z4346,(R Z7786 u64 64),(R u16 Z577 16)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5301 u79 79),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2467,(R Z6420 u104 104),Z2467,Z2467⟩,⟨Z3299,Z7310,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,(R Z7531 u104 104),(R u65 Z29 65)⟩,⟨(R u84 Z1029 84),Z4576,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1833,Z5594,Z1833,Z1833⟩,⟨(R Z2675 u124 124),Z6692,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3825,(R Z7641 u88 88),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1254,Z4967,Z1254,Z1254⟩,⟨(R Z2051 u39 39),Z5752,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2846,(R Z6868 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4118,Z7723,(R (R Z484 u14 14) u42 42)⟩,⟨(R u60 Z1426 60),(R Z5221 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2270 106),Z6152,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3067 60),(R Z7149 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z606,Z4378,(R Z7809 u104 104),Z606⟩,⟨(R u93 Z1592 93),Z5439,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),(R Z6475 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R Z7340 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7552,(R u65 Z62 65)⟩,⟨Z1091,Z4618,Z1091,Z1091⟩,⟨Z1864,Z5643,Z1864,Z1864⟩,⟨Z2754,(R Z6771 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3868,(R (R Z7659 u64 64) u88 88),(R (R Z273 u8 8) u14 14)⟩,⟨Z1323,Z4989,Z1323,Z1323⟩,⟨(R u106 Z2177 106),Z5809,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6973 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z519,(R Z4216 u79 79),(R Z7742 u104 104),Z519⟩,⟨(R u29 Z1473 29),(R Z5242 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),Z6240,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3179 u64 64),(R Z7219 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4447,Z7844,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5468,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z6525,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3413,Z7360,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R Z7580 u104 104),(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),Z4708,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1940,Z5671,Z1940,Z1940⟩,⟨Z2782,(R (R Z6821 u88 88) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z300,(R Z4055 u79 79),(R Z7679 u88 88),Z300⟩,⟨Z1360,Z5011,Z1360,Z1360⟩,⟨Z2214,Z5968,Z2214,Z2214⟩,⟨(R u106 Z2978 106),Z7054,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4251 u79 79),(R Z7762 u64 64),(R Z561 u79 79)⟩,⟨Z1500,(R Z5264 u79 79),Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z6360,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3234 u64 64),Z7260,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z883,Z4495,Z883,Z883⟩,⟨(R u106 Z1753 106),Z5510,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2557 113),Z6576,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,Z7491,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,Z7513,(R u1 Z12 1)⟩,⟨(R u84 Z968 84),Z4547,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1821,Z5554,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6656,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3774,Z7621,(R Z165 u20 20)⟩,⟨(R Z1198 u88 88),Z4952,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2022 103),Z5721,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2821 103),Z6853,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u1 Z420 1),Z4098,Z7703,(R u1 Z420 1)⟩,⟨Z1409,Z5053,Z1409,Z1409⟩,⟨Z2242,Z6076,Z2242,Z2242⟩,⟨(R Z3047 u124 124),Z7131,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4352,(R Z7796 u64 64),(R u16 Z582 16)⟩,⟨(R u29 Z1556 29),(R Z5306 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),Z6436,(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,⟨Z3306,Z7314,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z7536,(R u65 Z34 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4588,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1837,Z5603,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R Z6708 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z218,Z3830,(R Z7645 u88 88),Z218⟩,⟨(R u93 Z1287 93),Z4973,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z5760,Z2083,Z2083⟩,⟨Z2853,Z6874,Z2853,Z2853⟩⟩,⟨⟨(R u78 Z491 78),(R Z4195 u79 79),Z7730,(R u78 Z491 78)⟩,⟨Z1440,(R Z5225 u79 79),Z1440,Z1440⟩,⟨Z2277,(R Z6168 u64 64),Z2277,Z2277⟩,⟨(R (R u60 Z3074 60) u64 64),Z7161,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4402,(R Z7815 u104 104),(R Z613 u80 80)⟩,⟨(R u16 Z1614 16),Z5445,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u113 Z2512 113),(R Z6485 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3351,(R Z7345 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R Z7556 u64 64),(R u65 Z66 65)⟩,⟨Z1101,Z4679,Z1101,Z1101⟩,⟨(R Z1869 u104 104),Z5649,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2763,Z6796,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z281 78),Z3876,(R (R Z7663 u88 88) u104 104),(R u78 Z281 78)⟩,⟨Z1330,Z4993,Z1330,Z1330⟩,⟨(R (R u106 Z2184 106) u110 110),Z5816,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2893,Z6992,Z2893,Z2893⟩⟩,⟨⟨Z534,(R Z4230 u79 79),(R Z7746 u104 104),Z534⟩,⟨(R u29 Z1483 29),(R Z5247 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6252,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3183,(R (R Z7230 u88 88) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z783 16),Z4454,(R Z7848 u64 64),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5475,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6540 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,Z7368,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,Z7591,(R u1 Z104 1)⟩,⟨Z1148,Z4719,Z1148,Z1148⟩,⟨Z1947,Z5693,Z1947,Z1947⟩,⟨Z2786,(R (R Z6828 u64 64) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4064,(R (R Z7684 u64 64) u88 88),(R (R Z325 u8 8) u39 39)⟩,⟨Z1380,Z5017,Z1380,Z1380⟩,⟨Z2221,Z5988,Z2221,Z2221⟩,⟨(R u106 Z2992 106),Z7085,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z565,Z4318,(R Z7771 u104 104),Z565⟩,⟨(R u29 Z1505 29),(R Z5271 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),(R Z6372 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3243,(R Z7267 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R Z906 u20 20),Z4510,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1774,Z5526,Z1774,Z1774⟩,⟨(R u49 Z2576 49),Z6592,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3503,Z7495,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z7519,(R u65 Z19 65)⟩,⟨Z980,Z4552,Z980,Z980⟩,⟨Z1825,Z5576,Z1825,Z1825⟩,⟨Z2628,(R Z6672 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3799,(R Z7631 u64 64),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1205,Z4956,Z1205,Z1205⟩,⟨(R (R u103 Z2026 103) u104 104),Z5739,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2828,(R Z6857 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z441 65),Z4103,(R Z7708 u104 104),(R u65 Z441 65)⟩,⟨Z1413,(R Z5210 u79 79),Z1413,Z1413⟩,⟨(R u60 Z2250 60),Z6092,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3051,(R Z7137 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z589,Z4363,(R Z7801 u104 104),Z589⟩,⟨(R u29 Z1566 29),Z5421,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),(R Z6451 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3313 u124 124),Z7318,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7541 u104 104),(R u1 Z38 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4603,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1847,Z5616,Z1847,Z1847⟩,⟨(R u113 Z2720 113),Z6754,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R Z7649 u88 88),(R u65 Z232 65)⟩,⟨Z1307,Z4978,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z5781,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2862 u64 64),(R Z6882 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z4202 u79 79),Z7734,(R u106 (R u78 Z498 78) 106)⟩,⟨Z1445,(R Z5231 u79 79),Z1445,Z1445⟩,⟨Z2286,Z6196,Z2286,Z2286⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7202,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z617 u80 80),Z4418,Z7821,(R Z617 u80 80)⟩,⟨(R Z1628 u64 64),Z5454,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2516 113),Z6500,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3357,Z7351,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R Z7567 u88 88),(R u65 Z70 65)⟩,⟨Z1114,Z4694,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5658,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2771,Z6801,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z285 72),Z3880,(R Z7671 u88 88),(R u72 Z285 72)⟩,⟨Z1349,Z5000,Z1349,Z1349⟩,⟨Z2189,Z5858,Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z7003,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,(R Z4235 u79 79),Z7750,Z542⟩,⟨(R u93 Z1488 93),(R Z5253 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6272,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3202,(R Z7240 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4467,(R Z7852 u64 64),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1725,Z5494,Z1725,Z1725⟩,⟨(R u113 Z2549 113),Z6548,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3469,Z7378,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7598,(R u65 Z118 65)⟩,⟨Z1157,(R Z4922 u79 79),Z1157,Z1157⟩,⟨Z1956,Z5700,Z1956,Z1956⟩,⟨Z2805,Z6839,Z2805,Z2805⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4071,Z7688,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1384,Z5024,Z1384,Z1384⟩,⟨Z2225,Z6004,Z2225,Z2225⟩,⟨(R u60 Z3004 60),Z7089,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z569,Z4327,(R (R Z7775 u64 64) u104 104),Z569⟩,⟨(R u93 Z1528 93),(R Z5276 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6388,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3259,Z7278,Z3259,Z3259⟩⟩,⟨⟨(R u84 Z921 84),Z4516,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1789,Z5532,Z1789,Z1789⟩,⟨(R u49 Z2586 49),(R Z6608 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3528,(R Z7501 u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,Z7524,(R u65 Z25 65)⟩,⟨(R u84 Z1019 84),Z4568,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1829,Z5587,Z1829,Z1829⟩,⟨(R u84 Z2664 84),Z6684,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u72 Z178 72),Z3813,(R Z7637 u88 88),(R u72 Z178 72)⟩,⟨(R Z1223 u20 20),Z4962,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2041,Z5745,Z2041,Z2041⟩,⟨Z2840,(R Z6861 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z459,Z4108,(R Z7717 u64 64),Z459⟩,⟨Z1419,(R Z5216 u79 79),Z1419,Z1419⟩,⟨(R u60 Z2261 60),Z6132,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3060 60),(R Z7145 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z599,Z4368,(R Z7805 u104 104),Z599⟩,⟨(R u93 Z1580 93),Z5433,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2501 49),(R (R Z6464 u88 88) u104 104),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3318,(R Z7333 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R (R Z7545 u64 64) u104 104),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z4608,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z5623,Z1854,Z1854⟩,⟨Z2742,Z6759,Z2742,Z2742⟩⟩,⟨⟨Z247,Z3862,(R Z7654 u88 88),Z247⟩,⟨Z1316,Z4982,Z1316,Z1316⟩,⟨(R u106 Z2166 106),Z5788,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2867,Z6949,Z2867,Z2867⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4211 u79 79),Z7738,(R u106 (R u78 Z503 78) 106)⟩,⟨(R u84 Z1453 84),(R Z5236 u79 79),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2299 45),Z6220,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7207 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u78 Z714 78),Z4432,Z7834,(R u78 Z714 78)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5460,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6512,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,Z7355,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R Z7573 u88 88),(R u1 Z90 1)⟩,⟨Z1121,Z4703,Z1121,Z1121⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5663,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2776,Z6813,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z289 72),Z3884,(R Z7675 u88 88),(R u72 Z289 72)⟩,⟨Z1355,Z5006,Z1355,Z1355⟩,⟨Z2209,Z5868,Z2209,Z2209⟩,⟨Z2946,Z7039,Z2946,Z2946⟩⟩,⟨⟨Z554,(R Z4246 u79 79),Z7754,Z554⟩,⟨(R u93 Z1493 93),(R Z5258 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z6288,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3209 u110 110),Z7251,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4476,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1736 u42 42),Z5501,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2553 113),Z6564,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,Z7390,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z7605 u104 104),(R u65 Z128 65)⟩,⟨Z1169,(R Z4926 u79 79),Z1169,Z1169⟩,⟨(R (R Z1972 u104 104) u110 110),Z5708,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z2811 u39 39),Z6843,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4079,Z7692,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1394,Z5042,Z1394,Z1394⟩,⟨Z2233,Z6020,Z2233,Z2233⟩,⟨Z3018,Z7097,Z3018,Z3018⟩⟩,⟨⟨Z573,Z4332,(R Z7781 u64 64),Z573⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5283 u79 79),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u16 Z2442 16),(R Z6404 u88 88),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3292,(R Z7286 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z936,Z4530,Z936,Z936⟩,⟨(R u103 Z1798 103),Z5540,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2590 49),(R Z6624 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3534,(R Z7505 u88 88),Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38801 ok38801)
