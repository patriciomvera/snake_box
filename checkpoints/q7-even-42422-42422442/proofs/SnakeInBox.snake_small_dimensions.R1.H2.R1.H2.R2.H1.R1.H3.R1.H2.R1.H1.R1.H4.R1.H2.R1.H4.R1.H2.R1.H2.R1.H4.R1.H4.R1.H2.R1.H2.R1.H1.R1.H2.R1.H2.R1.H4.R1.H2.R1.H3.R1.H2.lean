import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s26423 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 794641) (lf 900814493674995736) (lf 794641) (lf 794641)) (node (lf 532543) (lf 882796796832153638) (lf 532543) (lf 532543)) (node (lf 9445746397716005191888) (lf 9003074054247129382960) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 84122371432583) (lf 109964250251288) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055082509) (lf 864790088797028380) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 9002758780282980319240) (lf 119310502109321) (lf 119310502109321)) (lf 16040730801)) (node (node (lf 26939175854093) (lf 954862087988478004) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751783085) (lf 963865983540903982) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206729) (lf 6789149494732342476814) (lf 15101206729) (lf 15101206729)) (lf 1139544861982818492)) (node (node (lf 1237015) (lf 810727101253779472) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 1098963530357309448) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509781) (lf 8707655926492527198244) (lf 123709622509781) (lf 123709622509781)) (lf 3391797))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 9297969744653746339864) (lf 1400995) (lf 1400995)) (node (lf 106115557171377) (lf 1098975076504469552) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990891) (lf 9076897071433748742214) (lf 1990891) (lf 1990891))) (node (node (lf 2885804043) (lf 98966985670684) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577765) (lf 105558351282204) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 1152999579327774732) (lf 44535388921925) (lf 44535388921925)) (lf 2007157)) (node (node (lf 97316511015053) (lf 1008911876090257472) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308936883) (lf 8265006136212335362102) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 6051207677487115059220) (lf 64327135043605) (lf 64327135043605)) (lf 17249050817)) (node (node (lf 963853893275631750) (lf 7084333429808762830864) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 532537) (lf 698140415144149006) (lf 532537) (lf 532537)) (node (lf 12765696389844770111562) (lf 7969876235535350530084) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 79169333723152) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 1135017067461705752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728707) (lf 140750776918086) (lf 1728707) (lf 1728707)) (lf 16577781927)) (node (node (lf 95117487743115) (lf 13086867484) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 963886874261880860) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 6789149493632830849036) (lf 130306960629957) (lf 130306960629957)) (lf 1135041811574325428)) (node (node (lf 5570453523) (lf 1008918479804039244) (lf 5570453523) (lf 5570453523)) (node (lf 101716973625493) (lf 1008911876090347584) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 6493992586751244533782) (lf 65426915254343) (lf 65426915254343)) (lf 3244301)) (node (node (lf 48929945329673) (lf 7896071233846752313360) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104751533025017898) (lf 738675560972320788) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321693) (lf 1153035864822644772) (lf 6510321693) (lf 6510321693)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 1008885487811190800) (lf 4765048839) (lf 4765048839)) (node (lf 3825508361) (lf 819749693805658140) (lf 3825508361) (lf 3825508361)) (node (lf 1468216364241534982) (lf 6051171642093026263048) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 16980484269)) (node (node (lf 3154239499) (lf 109962706837548) (lf 3154239499) (lf 3154239499)) (node (lf 131404458746023) (lf 918828887218683948) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 6051198666989325418510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852466233)) (node (node (lf 83418980732527781374738436) (lf 1135030264486920288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307581975) (lf 9298167937122211463254) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 9076897045045469675542) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522847)) (node (node (lf 972878684850651272) (lf 8265105194513416765456) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389140541) (lf 747687706351681572) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 1153022670817132582) (lf 794719) (lf 794719)) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1106053) (lf 1106053)) (node (lf 6509797401) (lf 7895981166252251250712) (lf 6509797401) (lf 6509797401)) (node (lf 12953575607) (lf 1062940781927301158) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564909264) (lf 1153029269094957112) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110510650499205) (lf 954846689523949592) (lf 110510650499205) (lf 110510650499205)) (node (lf 90671650296583557193433100) (lf 963869282075574300) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 936859236700815496) (lf 9002803816279254106120) (lf 936859236700815496) (lf 936859236700815496)) (lf 17248690353)) (node (node (lf 3288473615) (lf 1135006070465912884) (lf 3288473615) (lf 3288473615)) (node (lf 12953460911) (lf 8264961099116549947444) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 7674638246268285353998) (lf 5839167571) (lf 5839167571)) (lf 140753999085790)) (node (node (lf 47832447000599) (lf 918813493921284112) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 698140415009931276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509721) (lf 1153018272636338212) (lf 123709622509721) (lf 123709622509721)) (lf 3522869))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 900825488791437336) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545776) (lf 936849887965347896) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990819) (lf 9076861052532334362712) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 100060054863900) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 1135012667535654940) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 6493992581253686394892) (lf 59928820162629) (lf 59928820162629)) (lf 68727329169461)) (node (node (lf 97316510998665) (lf 13422411811) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638579221) (lf 8265105215404137693238) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 7231862348601457147924) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3195139)) (node (node (lf 963870385950048390) (lf 7822203192758487072784) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719513) (lf 792718756098211854) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 7674737337554715590692) (lf 1810587) (lf 1810587)) (lf 3473729))) (node (node (node (lf 13221798021) (lf 878296495001272336) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 8265060162915189489688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1459212463387459588) (lf 140751448006736) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16040943819)) (node (node (lf 112711552868493) (lf 117658683621404) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122137102) (lf 1135024762163740700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707800064226900869260) (lf 1153012773467504652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577880247)) (node (node (lf 12013723795) (lf 123156241842254) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 112163608445004) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641372183) (lf 7674584207470803320854) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 101715094462613) (lf 109960827093008) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 972862741596012564) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 9076861023945032040484) (lf 8389369933) (lf 8389369933)) (lf 3375437))) (node (node (node (lf 13355786375) (lf 89620398440472) (lf 13355786375) (lf 13355786375)) (node (lf 401417) (lf 94563234840604) (lf 401417) (lf 401417)) (node (lf 963880284776317062) (lf 6493929528659879837704) (lf 963880284776317062) (lf 963880284776317062)) (lf 1957999)) (node (node (lf 81605370723237347941498886) (lf 94568939372588) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 9298077842039919706156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523155985) (lf 6493992582353198022670) (lf 44535523155985) (lf 44535523155985)) (lf 2072701)) (node (node (lf 117108257235091) (lf 6641512492847125954576) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 698139315229851656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 7305658340891777351716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375405)) (node (node (lf 10478164998020038557708) (lf 783709901133414424) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094009373) (lf 882795697320525860) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 1153035864956862502) (lf 15101321431) (lf 15101321431)) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 4362280977) (lf 7822203197156533583896) (lf 4362280977) (lf 4362280977)) (node (lf 1564855) (lf 140748629434406) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 9002983986652628320312) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 1008889885857701912) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238057828838834188) (lf 109963377033244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 1153052355618258952) (lf 1663051) (lf 1663051)) (lf 1153052362329948336)) (node (node (lf 44531361882121) (lf 109964048228416) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879686289) (lf 954873084245606452) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 1153022669206519822) (lf 14295916691) (lf 14295916691)) (lf 135255903944894)) (node (node (lf 5838921751) (lf 1008885487810871312) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 792718755963994124) (lf 3825655861) (lf 3825655861)) (node (lf 119311307448473) (lf 7969822192339821985828) (lf 119311307448473) (lf 119311307448473)) (lf 3473719))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 7896071238244798824472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620096901296) (lf 891820488761327684) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676901) (lf 1153055660864077932) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217674763) (lf 107215269134364) (lf 42334217674763) (lf 42334217674763)) (node (lf 8707709976289488486540) (lf 117661166649372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 7674584201973245181964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104664461525)) (node (node (lf 792713258540826760) (lf 123158724870211) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93091568025198314593337380) (lf 954873085050912832) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 9002749779680795328532) (lf 134704470204565) (lf 134704470204565)) (lf 3449251)) (node (node (lf 48929945346069) (lf 900818891184701456) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717040857240) (lf 891797947900542990) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728715) (lf 9002902910864219226148) (lf 1728715) (lf 1728715)) (lf 3178821))) (node (node (node (lf 1543577607) (lf 864780748316999696) (lf 1543577607) (lf 1543577607)) (node (lf 319525) (lf 7896161310237346398232) (lf 319525) (lf 319525)) (node (lf 125908377247941) (lf 1099008061853302892) (lf 125908377247941) (lf 125908377247941)) (lf 16980484331)) (node (node (lf 918828891648401546) (lf 123151745310748) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015240155303) (lf 8264952087519248678956) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523139655) (lf 1153018271025725452) (lf 44535523139655) (lf 44535523139655)) (lf 1112522164304265398)) (node (node (lf 46730922074131) (lf 963886874261880899) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002839869819446395028) (lf 963886881912307796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 9002749780780306956310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277079)) (node (node (lf 101715094446217) (lf 1135017066924834832) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 747682760361295894) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1153052357497307172) (lf 15101305037) (lf 15101305037)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 810737553325326360) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 1135001672419213340) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 6789140484234552836104) (lf 114912455614661) (lf 114912455614661)) (lf 1958119)) (node (node (lf 79174434898054) (lf 810743601377476654) (lf 79174434898054) (lf 79174434898054)) (node (lf 3288719405) (lf 9298167914032467279916) (lf 3288719405) (lf 3288719405)) (node (lf 1513262256791076880) (lf 7674584203072756809742) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 14020088513050138345532)) (node (node (lf 117110136316053) (lf 7526956208386795044880) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957911) (lf 792718755695558664) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 9002758795676143108132) (lf 5973401685) (lf 5973401685)) (lf 3506477)) (node (node (lf 237593) (lf 109961363554328) (lf 237593) (lf 237593)) (node (lf 12953559213) (lf 972867689868099620) (lf 12953559213) (lf 12953559213)) (node (lf 6510321753) (lf 9076897053841562697766) (lf 6510321753) (lf 6510321753)) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 810731501045317656) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 936845489918836784) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 9076861041537218084932) (lf 1925351) (lf 1925351))) (node (node (lf 900803498022609028) (lf 94568939094044) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577771) (lf 1008906378532012060) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 6493893502061884063756) (lf 13758980235) (lf 13758980235)) (lf 16443662547)) (node (node (lf 3288473609) (lf 107215269249088) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 8265060178308352278580) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 9076861011850404134926) (lf 64327403610181) (lf 64327403610181)) (lf 2105569)) (node (node (lf 100615582834823) (lf 7527046280379342618640) (lf 100615582834823) (lf 100615582834823)) (node (lf 466999) (lf 936833944040112140) (lf 466999) (lf 466999)) (node (lf 977398781112287384) (lf 9076626836764408348708) (lf 977398781112287384) (lf 977398781112287384)) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 3691372583) (lf 109961363963928) (lf 3691372583) (lf 3691372583)) (node (lf 680003) (lf 140750642700356) (lf 680003) (lf 680003)) (lf 16577847527)) (node (node (lf 42334217805837) (lf 112161125400604) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189349415) (lf 963882476215304220) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871749) (lf 9002749775282748817420) (lf 130305886871749) (lf 130305886871749)) (lf 1135041812513980628)) (node (node (lf 936845489248256136) (lf 112163272900684) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702591025331) (lf 7822338327135587500096) (lf 134702591025331) (lf 134702591025331)) (node (lf 9002984002601856041108) (lf 9002947938064399990804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178761)) (node (node (lf 48932092846103) (lf 9297969740255699828752) (lf 48932092846103) (lf 48932092846103)) (node (lf 499755) (lf 1098963530759962638) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 8707800041680603316260) (lf 1810525) (lf 1810525)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 918813493921603600) (lf 2617368583) (lf 2617368583)) (node (lf 466983) (lf 9298122867041077215256) (lf 466983) (lf 466983)) (node (lf 8412670170696942895236) (lf 6051162634893771505672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16980484325)) (node (node (lf 1140973579) (lf 138551552344092) (lf 1140973579) (lf 1140973579)) (node (lf 96218744414351) (lf 8265006130714777223212) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806735) (lf 8781713105571002810380) (lf 61028331806735) (lf 61028331806735)) (lf 974905)) (node (node (lf 46732801155093) (lf 1135023662652096579) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796951) (lf 1008923970718318670) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415303) (lf 7969822184643240591382) (lf 135804250415303) (lf 135804250415303)) (lf 3359007)) (node (node (lf 828746454143238280) (lf 963849490866487312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 1062934734277804054) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 8707655927592038826022) (lf 16980353229) (lf 16980353229)) (lf 3539279))) (node (node (node (lf 1122313) (lf 864774695835664408) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 109962840096796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 1153011673687425032) (lf 114912455614601) (lf 114912455614601)) (lf 16040960209)) (node (node (lf 95667109314694) (lf 1008901984982138926) (lf 95667109314694) (lf 95667109314694)) (node (lf 3288719377) (lf 8265006131814288850990) (lf 3288719377) (lf 3288719377)) (node (lf 114912724066449) (lf 9002749776382260445198) (lf 114912724066449) (lf 114912724066449)) (lf 1153060609204256988)) (node (node (lf 954862087250813074) (lf 8264825971336519286800) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802505339063) (lf 936833943771676680) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 7231916400593078714404) (lf 6510288981) (lf 6510288981)) (lf 3457327)) (node (node (lf 204817) (lf 963853888912588824) (lf 204817) (lf 204817)) (node (lf 16980091053) (lf 140748495478820) (lf 16980091053) (lf 16980091053)) (node (lf 123710025179345) (lf 8781478938181588418608) (lf 123710025179345) (lf 123710025179345)) (lf 3178841))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 794689) (lf 7527046284777389129752) (lf 794689) (lf 794689)) (node (lf 4228309039) (lf 891803996086911014) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 9076861030542101807152) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110510650499207) (lf 918817891968114712) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416805) (lf 109963242799132) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013001) (lf 1153012773199069192) (lf 119311039013001) (lf 119311039013001)) (lf 17248919761)) (node (node (lf 44531361898509) (lf 1008905279020490804) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524526737) (lf 1008901980485697582) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085524113) (lf 8707610878401625505806) (lf 123709085524113) (lf 123709085524113)) (lf 17249001711)) (node (node (lf 1677910035) (lf 819734300642738192) (lf 1677910035) (lf 1677910035)) (node (lf 135801968320663) (lf 1107970729612066824) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764553) (lf 8781442902787499622436) (lf 119311441764553) (lf 119311441764553)) (lf 3424565))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 7084369463003828371480) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 1107982275759226928) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 9076861048134287851600) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 98960543219740) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 954868679756480540) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921869) (lf 6051198665889813790732) (lf 44535388921869) (lf 44535388921869)) (lf 8389566549)) (node (node (lf 97316511015049) (lf 1008913531800387648) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282388627) (lf 954873084379824182) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 9002686729286012026900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304224555201)) (node (node (lf 963870386017198226) (lf 900815592649768976) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 466969) (lf 738675560569667598) (lf 466969) (lf 466969)) (node (lf 1827037) (lf 8707745998485074772004) (lf 1827037) (lf 1827037)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 107212047613968) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652258) (lf 918817892102406168) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1613893) (lf 1062963871671484496) (lf 1613893) (lf 1613893)) (lf 15503777959)) (node (node (lf 112709673787531) (lf 116559171977244) (lf 112709673787531) (lf 112709673787531)) (node (lf 91276186993368266130636814) (lf 1008922871206674460) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886822541) (lf 7231871351402665394188) (lf 130305886822541) (lf 130305886822541)) (lf 2023543)) (node (node (lf 10134659219) (lf 1135019264605519939) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 8265096213702441074752) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 6789140491931134230550) (lf 48934106488855) (lf 48934106488855)) (lf 3326221)) (node (node (lf 5972893705) (lf 8265006115321614434320) (lf 5972893705) (lf 5972893705)) (node (lf 1564861) (lf 747682760227078164) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 8781623046772594769956) (lf 6241820749) (lf 6241820749)) (lf 3260743))) (node (node (node (lf 9597689991) (lf 1008913528579162128) (lf 9597689991) (lf 9597689991)) (node (lf 466981) (lf 864785690750451740) (lf 466981) (lf 466981)) (node (lf 1468220762288046086) (lf 6789041405042750504968) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 15906480301)) (node (node (lf 5301723147) (lf 918828892922937388) (lf 5301723147) (lf 5301723147)) (node (lf 131403384938639) (lf 7822338316140471222316) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 6051207674188580175886) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 729145)) (node (node (lf 83418980840614172431630340) (lf 684626310076760080) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 129752774959212) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 6494001601647080685604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211559)) (node (node (lf 1269907) (lf 9298122862643030704144) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 792723704772952100) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 7674728331454972461094) (lf 6376054863) (lf 6376054863)) (lf 3375445)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 4362313745) (lf 8264916047727113371672) (lf 4362313745) (lf 4362313745)) (node (lf 12953575599) (lf 1071947981182058534) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214430691536) (lf 9002902921859335503928) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 110511187370117) (lf 954870333587488792) (lf 110511187370117) (lf 110511187370117)) (node (lf 90673421238059478307651620) (lf 1008905279020367900) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 972888033719779464) (lf 1153018270757289992) (lf 972888033719779464) (lf 972888033719779464)) (lf 140753462198480)) (node (node (lf 5435957263) (lf 1008906378532118582) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 900825490670485556) (lf 11879702673) (lf 11879702673)) (node (lf 7718215763) (lf 9002803819577788989454) (lf 7718215763) (lf 7718215763)) (lf 140753999085758)) (node (node (lf 3691175955) (lf 79170071920656) (lf 3691175955) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 738675560435449868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441666201) (lf 7231952429390097743908) (lf 119311441666201) (lf 119311441666201)) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 7527136356769936703512) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151800) (lf 1062950677531951160) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 1153055659521900632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 105557411520540) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 112163608428572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 6789140486433576091660) (lf 44535388872717) (lf 44535388872717)) (lf 139104664576213)) (node (node (lf 114908697043081) (lf 13422411843) (lf 114908697043081) (lf 114908697043081)) (node (lf 29140480991253) (lf 9298167919530025418806) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771141) (lf 7305649324896429572116) (lf 134704738771141) (lf 134704738771141)) (lf 3219847)) (node (node (lf 1253401) (lf 7895990169053459496976) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 828747553117241358) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 7969885242734605287460) (lf 1827027) (lf 1827027)) (lf 3506497))) (node (node (node (lf 7231862348606289805445) (lf 783715955024183312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288653861) (lf 9298077831044803428376) (lf 3288653861) (lf 3288653861)) (node (lf 117111747322053) (lf 1062968269717995608) (lf 117111747322053) (lf 117111747322053)) (lf 1071986469458493610)) (node (node (lf 774698310208405636) (lf 117653516083228) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510375) (lf 1135030259721961500) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 7674638245168773726220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577781975)) (node (node (lf 14161207443) (lf 123151745400899) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 1008918480139583564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 7969732112650693017622) (lf 65426780905495) (lf 65426780905495)) (lf 3195157)) (node (node (lf 101715094462601) (lf 954873081829687312) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 1062934734143586324) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 1153051257985663012) (lf 6241755165) (lf 6241755165)) (lf 3440973))) (node (node (node (lf 10134610055) (lf 83567380234264) (lf 10134610055) (lf 10134610055)) (node (lf 466953) (lf 954857684640038940) (lf 466953) (lf 466953)) (node (lf 1035937878814244998) (lf 9002686722688942260232) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 61030076637231)) (node (node (lf 96216999387275) (lf 107213927071788) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 1008900880974069804) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513262256791076940) (lf 6789140487533087719438) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 14020088513050675347548)) (node (node (lf 117110136283283) (lf 6715299469142098378768) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 698140414741495816) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 7674593222366639472676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391789)) (node (node (lf 188431) (lf 810731499300290584) (lf 188431) (lf 188431)) (node (lf 8389107757) (lf 891802896575283236) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 9076861025044543668262) (lf 1843423) (lf 1843423)) (lf 3539285)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 6509764625) (lf 8264925054926368129048) (lf 6509764625) (lf 6509764625)) (node (lf 1564847) (lf 828759098861748272) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 9076861034940148318264) (lf 1990885) (lf 1990885))) (node (node (lf 900799099506311300) (lf 1008913529116033048) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307602444) (lf 100060793061404) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231115) (lf 1153055654153191432) (lf 5302231115) (lf 5302231115)) (lf 140753461969072)) (node (node (lf 3288473613) (lf 109964250579008) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 963880283500363828) (lf 12953460881) (lf 12953460881)) (node (lf 14430134419) (lf 1153030365788028942) (lf 14430134419) (lf 14430134419)) (lf 2105597)) (node (node (lf 84023517546404981246148614) (lf 1134986279256293392) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 828747552983023628) (lf 3825655861) (lf 3825655861)) (node (lf 123709622395033) (lf 8707691955289546227748) (lf 123709622395033) (lf 123709622395033)) (lf 3506487))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682161262724) (lf 8265006119719660945432) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 936856485035114564) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1153056760375722092) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 13423108124) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 123158724870172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 7969732107153134878732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104664461493)) (node (node (lf 936828446616682632) (lf 123158725681248) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593337364) (lf 963880284305670208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 9002758786880050085908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3482023)) (node (node (lf 1677910025) (lf 7822230214356251344912) (lf 1677910025) (lf 1677910025)) (node (lf 105565532897432) (lf 936833944174329870) (lf 105565532897432) (lf 105565532897432)) (node (lf 1728667) (lf 9076689887159191650340) (lf 1728667) (lf 1728667)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 864770297789153296) (lf 2617319431) (lf 2617319431)) (node (lf 3825606695) (lf 8265096191712208519192) (lf 3825606695) (lf 3825606695)) (node (lf 117111747289221) (lf 1108015261108060268) (lf 117111747289221) (lf 117111747289221)) (lf 15906726093)) (node (node (lf 918828891447050372) (lf 123158389325852) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524477583) (lf 9297969755648862617644) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028331806795) (lf 1153022669072302092) (lf 61028331806795) (lf 61028331806795)) (lf 974965)) (node (node (lf 46732801122323) (lf 1008922871206674499) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857884217955877012) (lf 1135023667752697940) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 9076536757075279380502) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3440925)) (node (node (lf 119307280490633) (lf 918813494055895056) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466523) (lf 792718756635082774) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 1153055656032239652) (lf 16980386013) (lf 16980386013)) (lf 3408207))) (node (node (node (lf 13355901063) (lf 810731500307120152) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 810743593928343580) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 7674584199774221926408) (lf 119310502125765) (lf 119310502125765)) (lf 1958063)) (node (node (lf 783705509597364358) (lf 864786796906020910) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416622125) (lf 8264952088618760306734) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513262256791060496) (lf 7969732108252646506510) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 114852565098911132447113276)) (node (node (lf 117110136283269) (lf 684626313432203280) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669491) (lf 828747552714588168) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603545) (lf 9076545771971115532324) (lf 48934106603545) (lf 48934106603545)) (lf 3522861)) (node (node (lf 237585) (lf 918817891967795224) (lf 237585) (lf 237585)) (node (lf 16980123837) (lf 1062939682415673380) (lf 16980123837) (lf 16980123837)) (node (lf 6510321745) (lf 1153055656166457382) (lf 6510321745) (lf 6510321745)) (lf 3473751)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 7822230218754297856024) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 972874286937866288) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 1153055658179723332) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 107213926793244) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 1135007169977434140) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 7674485122781442850828) (lf 15772246155) (lf 15772246155)) (lf 16577880275)) (node (node (lf 5435957257) (lf 954868679756505152) (lf 5435957257) (lf 5435957257)) (node (lf 3691405331) (lf 8265096207105371308084) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 1153051256509267982) (lf 48933972254741) (lf 48933972254741)) (lf 2105537)) (node (node (lf 118207768879239) (lf 774698305979777040) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543157) (lf 1062934733606715404) (lf 4362543157) (lf 4362543157)) (node (lf 1008925627905540248) (lf 1153022670682914852) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3440955))) (node (node (node (lf 11074084997) (lf 684626312694005776) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 954873082366558232) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1614019) (lf 936857584546742342) (lf 1614019) (lf 1614019)) (lf 16040911047)) (node (node (lf 81000833945388945089052676) (lf 112163272884252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 1008918473160097820) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 9076536751577721241612) (lf 130306155323589) (lf 130306155323589)) (lf 1135041812513980596)) (node (node (lf 936845489248239752) (lf 954875276826345539) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103916265447589) (lf 8265060184905422045248) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 9002983966861419020308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211529)) (node (node (lf 1677893641) (lf 900819990696345616) (lf 1677893641) (lf 1677893641)) (node (lf 516147) (lf 140747891392526) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 8781587017975575740452) (lf 6510321749) (lf 6510321749)) (lf 3342661))) (node (node (node (lf 4764852231) (lf 918841536031588368) (lf 4764852231) (lf 4764852231)) (node (lf 319497) (lf 9298167903037351002136) (lf 319497) (lf 319497)) (node (lf 8412670172895966150788) (lf 6493884492663606050824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676941)) (node (node (lf 3154255887) (lf 783720904101576748) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971431) (lf 918844286689706028) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 9076861010750892507148) (lf 61028197523471) (lf 61028197523471)) (lf 7986683961)) (node (node (lf 46732801187861) (lf 1008923970718318659) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 1135030259721961550) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 9076626829067826954262) (lf 119311441649815) (lf 119311441649815)) (lf 3408159)) (node (node (lf 972861642219094152) (lf 1008885487811280912) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575925) (lf 1071941933532561430) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 9002803832771928522790) (lf 1826911) (lf 1826911)) (lf 3178833))) (node (node (node (lf 1140924421) (lf 878307490654584856) (lf 1140924421) (lf 1140924421)) (node (lf 1417261) (lf 963865983540641820) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 6494001586253917896712) (lf 119310502125705) (lf 119310502125705)) (lf 16040960177)) (node (node (lf 1187857) (lf 1008913530592428078) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 109962840358958) (lf 4362477613) (lf 4362477613)) (node (lf 15101206733) (lf 9076536752677232869390) (lf 15101206733) (lf 15101206733)) (lf 1153060609204256956)) (node (node (lf 7822230218758660702340) (lf 9297843639466133225488) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 972862740790706184) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 7305703376888051138596) (lf 5973385241) (lf 5973385241)) (lf 3506479)) (node (node (lf 532505) (lf 1008889885857382424) (lf 532505) (lf 532505)) (node (lf 1135012671898681516) (lf 140748495216676) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 123709890961617) (lf 9002839867066505691184) (lf 123709890961617) (lf 123709890961617)) (lf 3211609))))) (node (node (node (node (node (lf 90119) (lf 3473755) (lf 90119) (lf 90119)) (node (lf 1946361873) (lf 774702704026288152) (lf 1946361873) (lf 1946361873)) (node (lf 516151) (lf 936839992360697894) (lf 516151) (lf 516151)) (node (lf 1153045214564942040) (lf 9076897059339120836656) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110511187370119) (lf 918841536568459288) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416781) (lf 918833285130780700) (lf 59926672416781) (lf 59926672416781)) (node (lf 972891882211819716) (lf 6789194527430081380360) (lf 972891882211819716) (lf 972891882211819716)) (lf 17248919729)) (node (node (lf 1140973577) (lf 1008913530995081268) (lf 1140973577) (lf 1140973577)) (node (lf 11879702701) (lf 9298167915131978907694) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 1153012773601722382) (lf 14027399313) (lf 14027399313)) (lf 17249001695)) (node (node (lf 3691192343) (lf 864770297587531792) (lf 3691192343) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 140747891343368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764505) (lf 9002803831672416895012) (lf 119311441764505) (lf 119311441764505)) (lf 3473717))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 900819991233216536) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 140749300785200) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925283) (lf 1153052360450097232) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 100059182293020) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 963875879145439260) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 6051207673089068548108) (lf 59928551710789) (lf 59928551710789)) (lf 8389566517)) (node (node (lf 114908697059465) (lf 1135012667535679552) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308953267) (lf 1008916279908368438) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 6125057704176870785044) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248821441)) (node (node (lf 7896026202252887867526) (lf 7527055287578597376016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 738668412469018638) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 9002893903664964468772) (lf 1810643) (lf 1810643)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 774708755769425936) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 7822338305145354944536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1459212463857246274) (lf 1071971070926241872) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 16040960235)) (node (node (lf 95117487743109) (lf 116553870237724) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169894) (lf 1135023662652096540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 7674593209172499939340) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986667575)) (node (node (lf 12013707411) (lf 117653516173347) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 8265105220901695832128) (lf 134702591025301) (lf 134702591025301)) (node (lf 47834326425623) (lf 7231862349700968775702) (lf 47834326425623) (lf 47834326425623)) (lf 3162383)) (node (node (lf 5973155865) (lf 9298023783451228373008) (lf 5973155865) (lf 5973155865)) (node (lf 1548467) (lf 792718756500865044) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 9076770951952484466724) (lf 8389369941) (lf 8389369941)) (lf 3293511))) (node (node (node (lf 10134560903) (lf 1134996725959720976) (lf 10134560903) (lf 10134560903)) (node (lf 303113) (lf 109962705862684) (lf 303113) (lf 303113)) (node (lf 127008023060679) (lf 9002650693891923230728) (lf 127008023060679) (lf 127008023060679)) (lf 139104127393965)) (node (node (lf 43433863536651) (lf 918828887084392492) (lf 43433863536651) (lf 43433863536651)) (node (lf 7010555477762724118670) (lf 7896125292435443646508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 9002686725987477143566) (lf 1712209) (lf 1712209)) (lf 1693418338862694456)) (node (node (lf 83418980840616371656237060) (lf 6346364587667236257808) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93694038668630720082395158) (lf 698134917183275016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 6789149506826970382372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309863)) (node (node (lf 1269899) (lf 9298167898639304491024) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 828752501791981604) (lf 4094074909) (lf 4094074909)) (node (lf 778327) (lf 8707745999584586399782) (lf 778327) (lf 778327)) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 6509797393) (lf 9297933715856727310360) (lf 6509797393) (lf 6509797393)) (node (lf 1581247) (lf 1098969578946330662) (lf 1581247) (lf 1581247)) (node (lf 1594336947366019106) (lf 9002947957855609290808) (lf 1594336947366019106) (lf 1594336947366019106))) (node (node (lf 110511187435657) (lf 963853888912908312) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421184014633310388236) (lf 1135006070465789980) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 972891882211819656) (lf 1153035862943596552) (lf 972891882211819656) (lf 972891882211819656)) (lf 140753462198448)) (node (node (lf 44533509398543) (lf 1008913531129298998) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751766673) (lf 8265006135112823734324) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 1153018271159943182) (lf 14430150867) (lf 14430150867)) (lf 140753998954686)) (node (node (lf 3691175943) (lf 954842291477118992) (lf 3691175943) (lf 3691175943)) (node (lf 1515577) (lf 738667312957390860) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 7305739405685070168100) (lf 123709622493385) (lf 123709622493385)) (lf 3408183))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 810742502000967812) (lf 864774696573861912) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1153027620231151792) (lf 1071957876786708536) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443613413) (lf 9076870070726705397868) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 105564055535644) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 13422411804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 7231862344203410636812) (lf 59928820162573) (lf 59928820162573)) (lf 139104664576181)) (node (node (lf 114910844559501) (lf 116561655005251) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325255864341) (lf 918844288031883328) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 7674584206371291693076) (lf 119311307415701) (lf 119311307415701)) (lf 3260675)) (node (node (lf 1677910037) (lf 8264925050528321617936) (lf 1677910037) (lf 1677910037)) (node (lf 105565532897460) (lf 828740405016592398) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827019) (lf 8707755005684329529380) (lf 1827019) (lf 1827019)) (lf 3522881))) (node (node (node (lf 1105927) (lf 810737552788455440) (lf 1105927) (lf 1105927)) (node (lf 3825524773) (lf 954846689524039704) (lf 3825524773) (lf 3825524773)) (node (lf 112713432342661) (lf 140751984877656) (lf 112713432342661) (lf 112713432342661)) (lf 1941613)) (node (node (lf 918813498284261508) (lf 117660831105052) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510351) (lf 8264925065921484406828) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 8707655913298387664908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 138546787237955) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 117661166649422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 8707601875600417259542) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277077)) (node (node (lf 119307280507017) (lf 963880281084444688) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 1098963531162615828) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 9003083054849314373668) (lf 8389369885) (lf 8389369885)) (lf 3457357))) (node (node (node (lf 11208351879) (lf 107212584484888) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 963864884028997660) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 6125057697579801018376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 201218077605934)) (node (node (lf 96216999387271) (lf 1008913530458210348) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715618958) (lf 8265096202707324796972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396644407632502292496) (lf 7231862345302922264590) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 14020088513050675347516)) (node (node (lf 99516071190661) (lf 7084234350616960499728) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 738675560167014408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 7969741127546529169444) (lf 1777753) (lf 1777753)) (lf 3440941)) (node (node (lf 516119) (lf 819738698689249304) (lf 516119) (lf 516119)) (node (lf 8389107741) (lf 936838892849070116) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 1153051258119880742) (lf 1827031) (lf 1827031)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 6510092313) (lf 900818891721572376) (lf 6510092313) (lf 6510092313)) (node (lf 1581121) (lf 882802294390292528) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 9076897063737167347768) (lf 1876163) (lf 1876163))) (node (node (lf 900803497552822404) (lf 1134996726496591896) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292645) (lf 954863182198259740) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214667) (lf 6051171644292049518604) (lf 5302214667) (lf 5302214667)) (lf 140753327751344)) (node (node (lf 5435957261) (lf 918841539252813888) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 1008916279774150708) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 1153035863346249742) (lf 1744981) (lf 1744981)) (lf 17249050849)) (node (node (lf 100615582834835) (lf 6420241635954756255760) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543159) (lf 882790748511567884) (lf 4362543159) (lf 4362543159)) (node (lf 1008925627905638600) (lf 8781478931584518651940) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3522871))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 9298023787849274884120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1062957274601717828) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 9076897093423981297774) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 13422321692) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 138551887888412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 8707601870102859120652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 139104664330421)) (node (node (lf 7674638247921714299016) (lf 138551887888451) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93091568025198314593222676) (lf 1008916280579457088) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117540287063797563540) (lf 9002803822876323872788) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3514795)) (node (node (lf 5972893719) (lf 7896017190651223769104) (lf 5972893719) (lf 5972893719)) (node (lf 105565532881048) (lf 1062934733740933134) (lf 105565532881048) (lf 105565532881048)) (node (lf 1663131) (lf 1153030367264423972) (lf 1663131) (lf 1663131)) (lf 3227973))) (node (node (node (lf 4764803079) (lf 878307490117713936) (lf 4764803079) (lf 4764803079)) (node (lf 3288653833) (lf 9298113859841822457880) (lf 3288653833) (lf 3288653833)) (node (lf 7822338331541218279556) (lf 140753461534830) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726061)) (node (node (lf 918828891648401540) (lf 138549404860444) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131403519221927) (lf 900819992575393836) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028331806791) (lf 8707800028486463782924) (lf 61028331806791) (lf 61028331806791)) (lf 7986913369)) (node (node (lf 29139004497941) (lf 1008922877850550356) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 1135030264822464608) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 1153011674626949142) (lf 119311441748119) (lf 119311441748119)) (lf 3490077)) (node (node (lf 119309428007061) (lf 7896125277042280857616) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400987) (lf 828747553654112278) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 6789194543922755797030) (lf 14832804045) (lf 14832804045)) (lf 3457359))) (node (node (node (lf 13356032135) (lf 819738699561877528) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 819750793317302300) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 8707601867903835865096) (lf 110514274869385) (lf 110514274869385)) (lf 16040911023)) (node (node (lf 95667176464522) (lf 95668451000366) (lf 95667176464522) (lf 95667176464522)) (node (lf 26941189365777) (lf 8264961095818015064110) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085556937) (lf 8707601871202370748430) (lf 123709085556937) (lf 123709085556937)) (lf 141304224719085)) (node (node (lf 810731505810817156) (lf 7822104113566684741648) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 882790748243132424) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288983) (lf 1153012775078117412) (lf 6510288983) (lf 6510288983)) (lf 3359023)) (node (node (lf 532509) (lf 83568118431768) (lf 532509) (lf 532509)) (node (lf 12685058221) (lf 1071946881670430756) (lf 12685058221) (lf 12685058221)) (node (lf 6510288977) (lf 7305739412282139934768) (lf 6510288977) (lf 6510288977)) (lf 3490135)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 7896017195049270280216) (lf 1351843) (lf 1351843)) (node (lf 106115691389105) (lf 1062946279485440048) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892547) (lf 9076861042636729712710) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 95668450738204) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 109964048203804) (lf 103915728511141) (lf 103915728511141)) (node (lf 1053954476615417994) (lf 8707502790911056789516) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16577880243)) (node (node (lf 5436219409) (lf 963875879145463872) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 9298167918430513791028) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 1153052356020912142) (lf 64327403610133) (lf 64327403610133)) (lf 17248821441)) (node (node (lf 118209782161559) (lf 7895981161854204739600) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543157) (lf 1071941932861472780) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 7305793448880598712356) (lf 778333) (lf 778333)) (lf 3473723))) (node (node (node (lf 13221568645) (lf 79167186239504) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 963880281621315608) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 1062958374113345606) (lf 1630403) (lf 1630403)) (lf 16040911015)) (node (node (lf 81000834017446539126980612) (lf 10939383836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 117653516173340) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724033677) (lf 1153011673955860492) (lf 114912724033677) (lf 114912724033677)) (lf 1135041812513849524)) (node (node (lf 1204243) (lf 954875284275494988) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 9298077853035035983936) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834291348) (lf 9076861015148939018260) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326217)) (node (node (lf 3825410069) (lf 8264961079325340647440) (lf 3825410069) (lf 3825410069)) (node (lf 417835) (lf 140747018821646) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 9002947946860493013028) (lf 6510321741) (lf 6510321741)) (lf 3162439))) (node (node (node (lf 2617434119) (lf 107212048023568) (lf 2617434119) (lf 2617434119)) (node (lf 3288637449) (lf 783720896249823260) (lf 3288637449) (lf 3288637449)) (node (lf 1630279) (lf 7674476113383164837896) (lf 1630279) (lf 1630279)) (lf 15906676909)) (node (node (lf 5301739535) (lf 878297596391964716) (lf 5301739535) (lf 5301739535)) (node (lf 131403384971407) (lf 963880282963492908) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 1153051256375050252) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 958553)) (node (node (lf 46732801122309) (lf 1135024762163740739) (lf 46732801122309) (lf 46732801122309)) (node (lf 30239992635415) (lf 8265105231896812109908) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 1153022669743390742) (lf 135804250415255) (lf 135804250415255)) (lf 3440927)) (node (node (lf 972878684850667668) (lf 8265096187314162008080) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575917) (lf 140747555692566) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1153018272770555942) (lf 6510338135) (lf 6510338135)) (lf 3211601))) (node (node (node (lf 1677860873) (lf 109962102767640) (lf 1677860873) (lf 1677860873)) (node (lf 26941055131685) (lf 1008901980485435420) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013061) (lf 6789149491433807593480) (lf 119311039013061) (lf 119311039013061)) (lf 17248936145)) (node (node (lf 9346855575561) (lf 1135002774548742190) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288702993) (lf 1008916279371497518) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556881) (lf 1153011674090078222) (lf 123709085556881) (lf 123709085556881)) (lf 1153060609204125884)) (node (node (lf 954862087049461892) (lf 774698303697944592) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 1062934733338279944) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288921) (lf 7674638258362913259556) (lf 6510288921) (lf 6510288921)) (lf 3522863)) (node (node (lf 794649) (lf 1134990677302804504) (lf 794649) (lf 794649)) (node (lf 4362592311) (lf 792724804284579878) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474265) (lf 8707800048277673082928) (lf 141302345474265) (lf 141302345474265)) (lf 3277145))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362313753) (lf 7822194189957278826520) (lf 4362313753) (lf 4362313753)) (node (lf 516143) (lf 972868789379727398) (lf 516143) (lf 516143)) (node (lf 1153045214564942032) (lf 1153055656837546032) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 84122371432581) (lf 954852741401444376) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403915789) (lf 954862082686615580) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 7674638242969750470664) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906513073)) (node (node (lf 44531361898505) (lf 1135006073083625524) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751783057) (lf 900819993112264756) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101206673) (lf 6789194530728616263694) (lf 15101206673) (lf 15101206673)) (lf 16577847487)) (node (node (lf 5838675991) (lf 109960826683408) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 698136016963354636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 9076590807967389319204) (lf 123709622509769) (lf 123709622509769)) (lf 3506485))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 3557138469) (lf 8264961083723387158552) (lf 3557138469) (lf 3557138469)) (node (lf 869299194305118384) (lf 891813891691561016) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990851) (lf 1153055658985029712) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 100066497314844) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 1008911876090232860) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 6125057699778824273932) (lf 42336231399437) (lf 42336231399437)) (lf 7852433461)) (node (node (lf 114910844559503) (lf 112163609403468) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482805) (lf 8265096208204882935862) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 6493992585651732906004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162371)) (node (node (lf 963870386017198214) (lf 783705505234534416) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107974297) (lf 747682759824424974) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 9076680879959936892964) (lf 1810635) (lf 1810635)) (lf 3440961))) (node (node (node (lf 13221666949) (lf 774698305241579536) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 7896125281440327368728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1459208065340948484) (lf 140751448268880) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 15906726059)) (node (node (lf 112709673787525) (lf 116561319460892) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122169870) (lf 1008923970718318620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 8707610877302113878028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577880279)) (node (node (lf 14161191059) (lf 117653516173379) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 9298167925027583557696) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003799) (lf 7305649325995941199894) (lf 65426781003799) (lf 65426781003799)) (lf 3211535)) (node (node (lf 84122774184073) (lf 918844284810657808) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 936833944576983060) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 1153040262869221412) (lf 6241820701) (lf 6241820701)) (lf 3342663))) (node (node (node (lf 11208302727) (lf 1135014318145765392) (lf 11208302727) (lf 11208302727)) (node (lf 466993) (lf 918828887084204060) (lf 466993) (lf 466993)) (node (lf 118210990497927) (lf 6051207670890045292552) (lf 118210990497927) (lf 118210990497927)) (lf 9298226494919463764140)) (node (node (lf 5301985295) (lf 918841537910636588) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959783715651750) (lf 8265060173910305767468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 6125057700878335901710) (lf 53331750412365) (lf 53331750412365)) (lf 1024123)) (node (node (lf 99516071190675) (lf 6420151563962208682000) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 698136016694919176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 7231871364596804927524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326247)) (node (node (lf 1946329101) (lf 774702701744455704) (lf 1946329101) (lf 1946329101)) (node (lf 8389107765) (lf 828752499644497956) (lf 8389107765) (lf 8389107765)) (node (lf 778319) (lf 1153030367398641702) (lf 778319) (lf 778319)) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 6510092317) (lf 7084333434206809341976) (lf 6510092317) (lf 6510092317)) (node (lf 12819292335) (lf 140748629696550) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1153035866164822072) (lf 1892581) (lf 1892581))) (node (node (lf 684626317392527492) (lf 1008895936929988632) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421238059478307651596) (lf 864791188308672540) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 972891882211803272) (lf 9076861008551869251592) (lf 972891882211803272) (lf 972891882211803272)) (lf 130857723101360)) (node (node (lf 1140957193) (lf 109964049014848) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 109963243012148) (lf 12953460909) (lf 12953460909)) (node (lf 16309199059) (lf 9002839848374808018958) (lf 16309199059) (lf 16309199059)) (lf 140753462083774)) (node (node (lf 5838659591) (lf 963849490866077712) (lf 5838659591) (lf 5838659591)) (node (lf 35737953558581) (lf 747682759690207244) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493337) (lf 7674674287159932289060) (lf 123709622493337) (lf 123709622493337)) (lf 3424567))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631049378) (lf 7822284261949826400280) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231119024) (lf 1098979474550980664) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676933) (lf 9076897092324469669996) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932939) (lf 105557613084700) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707655931444491223180) (lf 116561655005212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 7305649320498383061004) (lf 59928551661581) (lf 59928551661581)) (lf 134706483601589)) (node (node (lf 114910844559497) (lf 117661166649411) (lf 114910844559497) (lf 114910844559497)) (node (lf 93089501971846011145191444) (lf 109964048318528) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771093) (lf 7969732111551181389844) (lf 134704738771093) (lf 134704738771093)) (lf 3326211)) (node (node (lf 13745439023113) (lf 9297942718657935556624) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495992472) (lf 882790748645785614) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 8781541981979301953572) (lf 1826971) (lf 1826971)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 819744752043212816) (lf 1006706695) (lf 1006706695)) (node (lf 2617548809) (lf 963853888912998424) (lf 2617548809) (lf 2617548809)) (node (lf 117111478853765) (lf 1071986464089030764) (lf 117111478853765) (lf 117111478853765)) (lf 68726792233005)) (node (node (lf 7527046280383705464964) (lf 123156241842204) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221931) (lf 900818893063749676) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898083468) (lf 9002803818478277361676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577650871)) (node (node (lf 1220629) (lf 963886874261880867) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 123158724870222) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 8781388851895389683734) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3162391)) (node (node (lf 119309428007063) (lf 1008916277358231568) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564827) (lf 738675561106538518) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 9076870031144286797860) (lf 15101305045) (lf 15101305045)) (lf 3490125))) (node (node (node (lf 13355835527) (lf 774708756306296856) (lf 13355835527) (lf 13355835527)) (node (lf 3154485291) (lf 1008900880973791260) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 6493992579054663139336) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1958123)) (node (node (lf 783705509597364358) (lf 1135001675037114412) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1450033) (lf 8265105209906579554348) (lf 1450033) (lf 1450033)) (node (lf 1513254010252525584) (lf 7305649321597894688782) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 14020088513050675216444)) (node (node (lf 117108257235077) (lf 900803498021683216) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 747682759421771784) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 8707610890496253411364) (lf 53332287348821) (lf 53332287348821)) (lf 3457325)) (node (node (lf 1288081174635397134) (lf 864774695634042904) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12953559221) (lf 936838890701586468) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 1153052357631524902) (lf 1843297) (lf 1843297)) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 6510092305) (lf 7527082313574408159256) (lf 6510092305) (lf 6510092305)) (node (lf 4362575921) (lf 891809493645049904) (lf 4362575921) (lf 4362575921)) (node (lf 1876131) (lf 1153055657374416952) (lf 1876131) (lf 1876131))) (node (node (lf 900803498022609030) (lf 1134990677303123992) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292621) (lf 963870381587218460) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 6124958620587021942796) (lf 15772262603) (lf 15772262603)) (lf 16577896691)) (node (node (lf 44533509398541) (lf 105564055650368) (lf 44533509398541) (lf 44533509398541)) (node (lf 1466419) (lf 1135017069340753972) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1153040261392826382) (lf 46734814781461) (lf 46734814781461)) (lf 17249050817)) (node (node (lf 118207768879251) (lf 900814493138124816) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543159) (lf 891797947766325260) (lf 4362543159) (lf 4362543159)) (node (lf 1008925627905638552) (lf 9002839860469435924516) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 918844285347528728) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 1071964473856475204) (lf 614467) (lf 614467)) (lf 15369543845)) (node (node (lf 42334217707533) (lf 13423370268) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 112155421147164) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 8781388846397831544844) (lf 114912724082885) (lf 114912724082885)) (lf 134705544077493)) (node (node (lf 936845489248256140) (lf 112161125417036) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973740197) (lf 1135017070146060352) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 9002839851673342902292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3547567)) (node (node (lf 48929945346057) (lf 8264952072126085890064) (lf 48929945346057) (lf 48929945346057)) (node (lf 499763) (lf 1071941932995690510) (lf 499763) (lf 499763)) (node (lf 999920077649821850) (lf 7969930278730879074340) (lf 999920077649821850) (lf 999920077649821850)) (lf 3260741))) (node (node (node (lf 1543626759) (lf 918823943845543952) (lf 1543626759) (lf 1543626759)) (node (lf 401447) (lf 8265105198911463276568) (lf 401447) (lf 401447)) (node (lf 8412634141899923931268) (lf 5460866824533992112136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139104127639725)) (node (node (lf 1171471) (lf 138546787147804) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 900825490133614636) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 1153035863212032012) (lf 44535523106831) (lf 44535523106831)) (lf 974937)) (node (node (lf 46731190542357) (lf 1135023665269669972) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 9298167931624653324364) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 9002803823975835500566) (lf 122610110881943) (lf 122610110881943)) (lf 3522845)) (node (node (lf 119309428007049) (lf 8265060158517142978576) (lf 119309428007049) (lf 119309428007049)) (node (lf 855787295240175770) (lf 891797948437413910) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980353237) (lf 7674638259462424887334) (lf 16980353237) (lf 16980353237)) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 864780748853870616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 864786790262095900) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 9002749773083725561864) (lf 119311039013063) (lf 119311039013063)) (lf 17248936173)) (node (node (lf 95667176464518) (lf 107214061289518) (lf 95667176464518) (lf 95667176464518)) (node (lf 4362477615) (lf 900825490267832366) (lf 4362477615) (lf 4362477615)) (node (lf 14027432137) (lf 8781388847497343172622) (lf 14027432137) (lf 14027432137)) (lf 141304224719069)) (node (node (lf 954846693886673028) (lf 7895891089861657165840) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091735) (lf 891797947497889800) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401625) (lf 6789194542823244169252) (lf 5973401625) (lf 5973401625)) (lf 3408175)) (node (node (lf 794653) (lf 954846689523630104) (lf 794653) (lf 794653)) (node (lf 16980091061) (lf 1098968479434702884) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 7674674293757002055728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539287)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 8264952076524132401176) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 1071953478740197424) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 1153052359779008582) (lf 1892515) (lf 1892515))) (node (node (lf 2885787659) (lf 95662008287260) (lf 2885787659) (lf 2885787659)) (node (lf 97318390243469) (lf 918839882200645660) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 9002650696090946486284) (lf 1679437) (lf 1679437)) (lf 1108019665060905138)) (node (node (lf 79724190736521) (lf 1008911880586788928) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170899) (lf 900825490804703286) (lf 12148170899) (lf 12148170899)) (node (lf 51132995510293) (lf 1153055654555844622) (lf 51132995510293) (lf 51132995510293)) (lf 17249050849)) (node (node (lf 819738705199775878) (lf 8264916043329066860560) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 466997) (lf 698139315632504846) (lf 466997) (lf 466997)) (node (lf 1007699) (lf 7674728330355460833316) (lf 1007699) (lf 1007699)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 89619861569552) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 1008916277895102488) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 1071965573368102982) (lf 1663171) (lf 1663171)) (lf 16577781959)) (node (node (lf 81000834017453136398098436) (lf 5235040284) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 61026184060943) (lf 123151745400860) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323533) (lf 6494001588452941152268) (lf 130306155323533) (lf 130306155323533)) (lf 1103514964915290292)) (node (node (lf 1543675923) (lf 1008918477656555596) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 963875879145553984) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 6125057705276382412822) (lf 1761367) (lf 1761367)) (lf 3178765)) (node (node (lf 5972893717) (lf 900825488254566416) (lf 5972893717) (lf 5972893717)) (node (lf 1007659) (lf 698140415546802196) (lf 1007659) (lf 1007659)) (node (lf 8389402717) (lf 9076734923155465437220) (lf 8389402717) (lf 8389402717)) (lf 3211591))) (node (node (node (lf 4764917767) (lf 1008895936393117712) (lf 4764917767) (lf 4764917767)) (node (lf 401445) (lf 810742494416699420) (lf 401445) (lf 401445)) (node (lf 1468220762757849154) (lf 1152998479547695112) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 16980484301)) (node (node (lf 43433863553039) (lf 810742501865848876) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105872015) (lf 1008916279237279788) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 1153052355886694412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 958521)) (node (node (lf 83417800140907063963435012) (lf 1135030259721961539) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424633258007) (lf 9298167936022699835476) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 9076861016248450646038) (lf 135804116066455) (lf 135804116066455)) (lf 3490079)) (node (node (lf 972878684850667656) (lf 9298113855443775946768) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575901) (lf 747687708499165220) (lf 4362575901) (lf 4362575901)) (node (lf 6510338127) (lf 9002839861568947552294) (lf 6510338127) (lf 6510338127)) (lf 3244369))) (node (node (node (lf 9739988966106397196292) (lf 109961363873816) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926403964965) (lf 819754091852234780) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 7674593206973476683784) (lf 114912455598217) (lf 114912455598217)) (lf 17248936113)) (node (node (lf 1140973581) (lf 109963243708468) (lf 1140973581) (lf 1140973581)) (node (lf 4362477585) (lf 8265060175009817395246) (lf 4362477585) (lf 4362477585)) (node (lf 14027432081) (lf 6494001589552452780046) (lf 14027432081) (lf 14027432081)) (lf 1153060608667254972)) (node (node (lf 954862087250813060) (lf 783705503086903312) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802102669463) (lf 1071941932593037320) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438565912) (lf 7969786163542802956324) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3375413)) (node (node (lf 532497) (lf 7084324427007554584600) (lf 532497) (lf 532497)) (node (lf 4362592303) (lf 828753601303609382) (lf 4362592303) (lf 4362592303)) (node (lf 141302345441489) (lf 1153035865627951152) (lf 141302345441489) (lf 141302345441489)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p26423 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x207c40c4f4d839e3d327c1c1d31f0300e404a4f7f8e323df62f586069ef720e43cb83c09ef310343cf4163827e06c428d803302c53dde1fa83529eeb041403f4f73886a118c3e1881b0ea21efc414874b027e064c0f9835702be0c9c1d84f7189b63d447b44f6f80563d9e7b3807e9edb0d5c0d14f6b80da3cca06cc0d9000d3da626d8edc9ecf1cf43d087c71e3b10d4231435b8a960d6c78e4f659ce63d727b1c21f0fd914f601c808e8a7314e42d2853c9ec306b46964f5f832604f40ba4f5d806204fc28d81e702c13d6e0f389869eb334b46588f5783ce27c222cc43b08b13d560308129024632c4678809d09b60b047a9cedd1ea303a478787c09e9f1c6c04c474f8066146c09f844903261ec4413874e9e9b15741bf81a29e970b341eb4f49868a0ed27a3ce7308913d16193833d067e34b46de8521027e058a7a1c61d0c3e00927a0c10519e1205e2f6870e85330b3414c80a704f1183641488170c193cfe10f82469dab3b5403f4f3d8a620d1435f4f2b9e560eca79dc37d048d3a860e48ea08a571a5c2954f398d2e1bd435c4ed59daa1eca2b4c02d0ad114ae35f85150a5611246cf4f37800e026c07180f919e13cd63818dba9e6707ac6784f2d83ae025a151cf2d18e60414678806d04b635aa14bc2a3052e0f5a798ce6f0f7d3cbe297834502f53cb60318cf100ca07ac6a44f2b884a3702794c6d10c723ac22aac5570aaa16da793c4db1b75188631086b88ad310cc28c84488acf159c2d585689e4b161428685649e471a5c319862a9e43146c2244f1f8866017c2a58f1d9e2a3c640c94ec98c6614ac7644e3b887638ea78dc6e30dba363c1a28dbc9e3311ac3e14f17836e150c51e4f158a96118a789c1cd00ca0252788c63f00d211b2787c81f0e913c360068009033d11ae40d875086ab01bc235435186aa0f141a84f0b8b9e17a430147ed80ea1fb2569c3e107b60f745694f098b463c1e208870c834f00dc0478013019d068e0d3801503453c1610e804104591b062e7858d0c051af636086130d793c0e2e985011e031c7c3034eff8dce172405b8eb50c9e0a3c77ec8330edf20743b747738f5e1dca77dc26f058d3be631b82349def028c0654ef58d2e1aea779c6970c661aea778c37906e60f5a777c5eb0c053bb620783849a1318a40124ccb8286068264dc7190c11326664c8ccb1936044c6844eeb8c8a199a774c0a301dd3b9e34b86be8f3f1c6c21642498c820922305c3f1081a10b2109c2010425182630585a30c111e3e1e087af0f3d085e411878e842707e40f989fa8423084410b8213041a27ba772c1ff03f207cc4f74ccb821203fc6654ee383ca0332287c50f0d3d32660858115023a3262139c22104e60092770c96303ee25e276fc0170c553b7621a84609db718f403382449db3025404b8ed780c604da4efc2bb134d26e64ef89b90d4626ca4efc6a50d4e277a76ac8290e753b4e76287da9da31ef441387389d9f135c4e44ecd8a463b2e41887e790461f9a764c43b090200f422c469b8c561a6c2db4ec787fe106a410c8310dca1cc6398882088bf10d422f4ec5904e1ef2761ca9d03f627c2376c6e70dd93b06087811b0232332a75fc1f512d91bae37386ea96d33afc5b581ad16d13afe0dd81b3177d3af621984469d77029c07740d58d6a1bf2068c0d10016035275cc5ed0d9e1c3275bc6b10d5618aa75ac3eb0c9e1bc2759c40d0bd61c74386863907e6174c37f864502fd3ac62f5871d1d5f1034387472b9cd61d72108c21113f6082c5194211840a084455344318bb21bfa0bfc6fd0dfe1a5c316862a82f305e4006817e885f087401d8635068608ca04cc431078610ba04bc0990012025a237c0070e561ca2039c073087a157c31f846e9d5b104c3884eab843e0dec1234ea988221c2a74ac72b1d293a9e31f869706fe1b42752c5d509953a8e18e83869d43050c0d24e9f88e23a4274ec43b043a01240124e9b8c5e130422d4e9990521d2a5dbcbb70b6d3a5e31b804908ad3a563a5815e85a31a5c36840ab83ca02aa165c2d105960f5a73ace7508911ff640d87fc9d2710f42344e91887a11aa747c43d0c8611aa746c641048d3a2e10f8248829305240cf4e898286067a0b7c16902de0092743c5d50a693a1631f8e83887a11ba740c43d0c8611ba73fc21f0c86092273ec5d109ea131a73dc7130e362d1a3a0c81f0e8139e61f9842c9cef1d340b147d190721f4273ac1631ce71edc738c81b0e991e2634b86b88e6f1cdc3c44e6f90521eca3f6c643048d1f5641c87ec8e671ccc3ea476b905e1daa736ce690aa51fd640a87f49cd71cc43f84e698fea20543c947fb8f6620a43fd4e678f06208c3a94e6583ca03c2731c6a507ce1bba730c783104620c272fc27105cd397639a88349cb707cc4e44e5187ca394272cc3ab0ea9395e110822307ad395613882b09c7b1b9c71e4e5380c6024c00580f09ca31b9c2e686a50ddd393e720841a8f0320bc3c04e4d887e11042db4e4b8ae214242934e498a121542723c3e107be2ad2722c27107ea0f5a721c6e7073a1a9420d86ed1c8320b43d24e3f86320da271ec5cd0ddd38ee319845881eb03d400980f68f5b1cdc3d6477d8e6e1df23bcc81d0ef11dd641c87749c73050c0124e378a1a14da416c82f10591d6641c87588ebf20543af475587de109a39ac7350ea9) (q (ReplayFast.packedGroup 6 0x2bc36b86dd1b7e36f46e0838306f2072c12b8d491afa07ac2128cf1075a018c091833f0672118416b8f4a88c303bc18a8ee9014e1a141594383886a0d5c1bf8d490a863e1c78c846286f3095c6be8373884a0eca071c1e7017502be1518db70f7a35ac6968da9086a39d46a480af1b7a1b4c6df8dc101c60b3e12b8d7c81c736f400181d71a5a10941d983b506e60d4c0718d9f0902025c0948f5881c700cc2908f471e8902be00181d717da3b246cf803304ae35f4057835706c608e41d883b31b7e0cfc19c841d07ae038c6dd81911ee607ac7aa8cf1059a259a071c3b30c720b3c168853f06263dcc4b340af80063b246cf8033027e075c10d84351e3e36fc4b5837306f202bc11d87630ece20a43d087290f8e001c230809b01c633c403180e5824603c2057c00303ae086c15b80af1b760b04678806302461d22057c0031d92367c09f8f1f1b7e00cc0eb8435015e039476e87bf10521ecc223852b1cee18b46dc40af827e00cc21a800317da0c9c0728edd0f7e20a43d987290e96111c003815f093e02bc1c140e5856e000c33d8db91cee111c3d888270e4e001c79b80e51d1139de0018bed093e12bc1c1c383196125ae34b83b3062625ac7b9853f1e5208045134e75800636dc0eb8d2d086a01946398d9f006639d46de86d30a4236fc224837f0aba1edc1d881a510360c9c09e8e769ceb34b40018db718e6367c01984351cea118c3df8829000631cc6cf843503ae095c6be8e8d06ee0dc47a08dc09d1b000c0eb8f2a9ceb000c6db8c731b3e00cc03281d7086a14fc74683570d8a0ec41d981a51b7e0c9c09e86971e52165c28a8e749d1b14fc0018db718e6367c019806503ae086c21a8bed1d1a0ddc1b88dc104ae35f421283b5067e0f5c7a088290ec63c9c11d4f4180062fb43d98447093e0e0c65884af1f513c9e15b80030cfe36ec1608cf102463aea746c00300ca0ecc0d28257001a35f4189808e9d13018c6784c73807a120478947bd8546000c0338f3b1b7e3eb400182a303ae019c79d8dbf043e34b46d48bed0da636f47648d9f0aae352409f8f1f06ae09041d883b307de0ce420583d705b23cca2abc00300ce3cec0eb821f06f60904123863d0346155c75647518dc636da151cd8f054609646b542a380060a8c6a480651b1e0d6c7c54749811e002c079438382520a5c0d3435b843e0e0c74642a39b1e34b46d48003027e0d6c6df82591ad6019c15180d98c8203621adc43506b5036610f80d88547363c1338d7c836711bc3df400398e609ac6c7800300aa3e4c6d4400398e609ac6c7825b1ad6000c7c88d491f1a35f410f80750c8603667ba8244800731cc0018db70386000c7cf8d2d1b5210d463980d90a7e118c3e0881f0e921ef4413873904b635ac1358d8f1f1a35f40d9807100da0a8c2b38cf100fe3ebc00082b705aa3c9c07441b3891a31cc6d4825b1ad6087c1358d8f1f1a35f479d856706f63aac0e482410c7a0b4c6dd8cf109b628e2001cf9f1a5a31cc12d8d6b04d6363c0ea80031a9201ee1bd80711d11000e63981b318e6096c6b58f6b1b5210d463980d90a7e118c3e1881b0ea21f0440f874904b635ac10f8f8d1afa3d04000800300f6064c1ab8247048218f415b82d31b7633c426d80e89e8331cc6d4843501b214fc23187bd104e1ce412d8d6b1f1a35f403f80fb1e823eae16980f49f3f31cc015825b1ad6087c1358d8f1f1a35f47cf8d4906f601c412082d319e206ec6d4843518e6036429f8fab08c53e7e639802b1b5210d406c853f08c61ef44138739027e06bc03f82a31b5210d463980d90a7e118c3e1881b0ea2064c1ab825b1ad6087c7c68d7d04823dd61698f3281b331cc6d4825b1ad6087c1358d8f1f1a35f406c837b00e23a841208d2d05a63e7c0158cf10f7a209c39c8fb303563dd27d9cc7304b635ac1358d8f1f630dec0d140d998e6096c6b58d491ed603627d7c21f06fa190412140d99a9231cc12d8d6b04d6363c79d8dbf01b23eb636b8db681b331cc0d980d89edf087c123824506de0b2a06ccc7304d6363c06c8d2d03aa36a421a825b1ad63cec6df8f150f86206c3a8854b043e28f4244852d008e3dbc1208357032604f40bb4f6f9b5231cc12d8d6b1f1a35f416982d519e236ec26d8a4e81b331cc6d4825b1ad600ac0d780d900da33c47b78fad1b7d3dbe63981af0a960a8c7b74fad98e6096c6b5821f04d6363c7c68d7d06fa19041218f9f1f571ef441387391ee9036663981af027e00ac6d4843504b635ac10f826b1b1e3e346be8f3b1b7e3c542a587bf0f7a1f0c414882710361ca439c875100fe064c1ab8247048218f41698dbb19e2136c4a280d89e77087c79d47e5905e1f92790c4331e413ea63428db89f3310d47cc4fa78c820df41684f979f2e36da7d2c2d31dd13e8e03a8e809f431484323c43308910a6632382989f3b0e0c7ce424980e2087c1c182489f3f0b4c16a8cf11ed236ea7cec6df0da21a5c6de4f398c5a3ce27c8c21f1f213e6e36b8dbe9f33150c2314f978dc6363a7cac52d03aa16627c9c0531f26087c6b547ed843e0df43f647f18b421fc441188029f27014c0288d6b1a923e461bd87ec9f1f01bc7414f8d84d231ca79ec6970c663cf279dc6411e753e2e36c8dbe9f13112c2cb4f87827e06c40c94f8183a23e027c2c5d50a6d1d1641387449033) (ReplayFast.packedGroup 6 0x135c6708f5b192920166578f5b1a55200e08581151929200626b84d519ed1ffe2e886068fd315046c347df84b2099c6b147d785aa1f3e31e82448f9b079c1968a828f7b1ef43e2c2591ad91ef62fa8ab304b234940f38ca68f7313c42cdc5ef0b351ece51981f513f51ebe0f98ab285c3190c17047a182160474674474f83621d3a07bc06b01ed1e760df8f5c8f370fac77f42db806e0b6a050c06301411e6621d8f228f2f10d478a47958dce3ad23c5ceb31d611e0e38c8e7a8de71b9c37944458866111211dc21b04751d9e3738e628ddf1b9c37746f18dce1bc23b2c7af0f291d863d787608eaf1ebc3ab4555902a15523b1c81510251d4640a87e88e9b20543eb474b902a1f3a231c7a108c51d0e3d087428e7b1e8439e472f903a1f32396c8230f0514be417852e88db20bc236455b9072156a394c8390f151c9e40f87de88d3209c23445a19012168237bc8030b41157640285a08ab71ffc2d04555900e1682297c8010b410f063cd83c0893b1e741e0446d8f320f02003c72d000d11a6393800688c71cbc003445b80c2135c76e445780b63da222ac5811e15112621e8f1086ab10f41aa4447843a3be21c1c21f1db50de60308edc86ef10ec74d437180e23aaa0a6c1e3029909e61108278848b087c1224243843e090a11ac21d046908ce10e8232845f08741174231843a08c2120c21f04810d8621d845486b710ec22d42e1887a11b2116c21d04590b7e1f68e3c85b310ec22b42cf80e20d6a14cc2210531058e2088eb8829301d473f40af88763a5a02ec05b00c2339a001c2cf02c636a405780611ad6087c02d8cf1000601740328bed05c2363c1bd824105be0b640a483d706bb0ec41f783b285c301740b18da9015e01841c18d6a859f058c6d480af00c235ac02e800303960e0c6c7416380060174032843d02c636dc23d82ce85b704a404742cf8ab611a20b1c05d0dc61b5c36e8d8f1b7e36f40a1c55f1d4d0176001805d00ce35240a1805f1b52190c74881631b1e000c6a4814300be36a423d8750856b019c10f82d30489050e0b18142855f0abc1e382b482c70b3c00181631b6e01740338d4900be0b346d442cf8006058c6db805d00ce02bc166c64302f711ec7484163800601742ab8f9a81b311d4748405d9a9235ac06c82cd1b6e06d46b582cf1a9235ac06c805d1a5a0dc4166817b1b6d0286091808e80bb0174057800305b611d46cf8433059a36dc1c6821b17de04fc28d815100661ee43d887b71016209c40d87650e4e1d34003816302c20b8467880a106ba038411d435d87ca0d741b083c10f2e20e43bf86dd06610b8602e80af00060b346db837100d20b3c001812305c2023a1b8c05d015e000c16d84751b3e10cc1668db700d2086c0e8808d1a5a04fc0a880330f62209c3938007013607ac0788cf0867301a474142e1800600f401b82e11b3e3d9465842e18006009c01e8f211b3d0b6e02e80af059a36dc00180691d2218fc7cd42cd80060174057847b03d633c416781231e5903666c787511a9235ac6c7805d015e000c06c8f8a8287050c7cb415180663c820a1cd49000602bc034847b0286075c0a88d6b04ae35f47968f83025234b40d68f58848f18ec748415188f601a47474143800602bc06c8dbf0db2363a06cc47b087a156478840af85b602bc0d5800308c6363c06c8db70dae36fc6e0855706fe0de46b540d988c6363c16d8da90006091c6be8f4d1b7e03646e08d6b0aba118c6c780af03560b6c1238d7d1e9a36fc3698dbd0006370421283b5067e0ecc1b8837701b235ac10d81431a5a31cc6cf80651b5210d404782cd006e19fc6788cb11b763da404e87bf10520542123c52f1b7e0b8406cc2db08c6363c0a18d2d00061b4c6de8ec91b3e00cc6e08065015e06ac6d4843517da087c06c837b0f7e0ecc1d88241048e20a420f84230672186c30e860f0c321ecc1eb8449088e09d40d18515093e1ae424e86f70aa914be2318d8f0006155c1704463874602ba1c1c6e3070636da16dc0af1a920b6c7b042cd8006018c5f683d7059a3aea230cf311db905ee3718f1b1b1e05ec6e042db85b635f40018039015e06ac6d484631ad609646c784611b7e370429780fb1eaa3cd2297cd490006023c0318f3288c70b6c6be80030072352405781ab00ce023c0918f3285b70b6c170c2571ad50b6e00180af0356099c6c785571b7e1b4c36b8dbd1b6e14bc1a2817882a300cc3d987290892054400342d780ce087c76d863d05b60b8416b40d98006155c6df80af035636a421a84631e2a14fc7d88d48815f36a400180af01b236dc37186d70dba363c6df8dbd1b8207442ab8f3d1ad6121412b80970e9635f22abc0671e750366057800303a600e46d480d91ad6086c12c8d8f08c236fc6e082571afa10941d983570e96023c0318cf10ec61f14405876504760b042ab47639ed23cd23a5c0030abb03ec7aa85578cfe36ea295c7a10ecd11863698dc11b7a095c1a28d7d02f710941da41438006074c01c806502863cbc6de86d31b7e0dfc2ae8ea081b3000c05781d3007236a403384611a9203646c78f3b1f0636fc24086d31b3e36f42978345076205ec1ab813d1e3d03662308d490006019c36c8dbf04ce03646be44618aae363c1c1c6d91b7e19042ae8f9c85af091c151c36f07ad02be6d4800317da34b415187bd1ad6))) (q (q (ReplayFast.packedGroup 6 0x121403486d71d0a369a6a6c09f08ea36c2224c1811a9a11d437186d70dba11246c54d4d8dc61b5c6c68db31b6a072c1b9c37f06e5351e019810b013a12ac0714d298a8627623a1c0650e85332e20883d6827b04a46a28d4d1d7a0a9424f81a681c339bc02c821b0342068c665813d06ae08ec070846f1a5232b40198ca29a531ee40178d289a5f01940e582db196602740d08ccb027a34bc017846297df019466549c985b6329c08185f51ace329c5f789c89a871364741863b1b8534ae3dc84ab194b1ed439384ee962b0d1429947e1886602743dc8031162a1ec23a1c08f001a068205dc4ed01761d0c3f04b4f81f604a42fa8cab169e27225d2c63b1d052c56234813d034128e62408d9c8f7b34fc6b686d70dba35cc7538d70889335146d38ea71b490cb63818cfc819f127c06741ed80e6352204fc32d0006027c0f680670f7a338c1708cef012a00f46768037192a017c65887b90a961ec467d8ec51e763b7467588010fae204a196c1ed00ce0b8404f87bd0006112404a8027007a00dc01c832d147128f665584611b1528e604b80fb1b3a32bc3dc84ab013a1ed43a08d7d0175208e1788d7a903b05ac0a647b98062208a224c06705c2025401e803712510cb626b832d147107b60f68ce70892166e12b8ce8889307b467387bd19c6027c001844919de025c07d8129192a166c370c8010cfe33f22cdc25919d60de43e087270dc206b40da8ce119e6166c27684ab1f2a33b2370ca3d0a861ee4679444980d2112467d86d919d60b6c7c08c9519c206b47ab41ed8f7a07b40f5880883db35ac3de80031b6e07ac0f6432d830e2d320f6c09f012e04a407d8d6b0f7a000c6a38d3f194a016c22d809d0f823c3c39380e90582353c27784ad0cf6353204fc09f065a075c37081ed025220724e6cb1503ee2a0a40ecceb1027099c67441ed865a1b8404f803703da339c405c1d704b233aa370c32d1ad6027c3de81d71b621b84094880783d6201a370c6e100051f7e2fa8519904e116a196cd6b013e00dc0d587bd00060cb43ef8ce319e633bc2a1805f1e3a1f0c3fe85f5102615fc67685190dae1b8c67c8cfb1f4e33aa3efc32d1ad6027c3de80030fbe04a440585571b62135c5a6881d1b5e152c6e2481d9a9615046a9480b8006201c6d48daf1015201e6a182671a810cb66b5809f006e06ac3de8003100e07441968ce319c2339c6798cef00c2150c2fa8f1d0f7e1f0c73787fd02a2204c676432d9ad6027c3de80030fbe04a45f688091b5e0cb2404cd3f04ae35023efc00303d61f7a403c807101233aa403c7bd0a911f7e6a386e182163b3a2a4c80504b233c228fc9bb03222732196cd6d0653095c6bf41ed80ce024a0b0c721085902fe3ef8d6504ae35da04fc1ab0f7a000c19686e103a6075c4018d6b100e2e9464a8ced19c633846758cef00be079c09f84ab006232c441185450a921ec43da87b71d8a1d047388edd017602fc0b0815f09a2027c1f1851f065216840f6878e900f000c3de832d0dc2074c40181eb194a351440e809d006212ac05d87410f6a3af2370c32d0f7a000c4038c9519da338c67986e119de017c2a18cb18062208c7988f1c961f019c3eb4929994a351c6a284d700b6118601884611045201e6b58003065a1ef44018b0f125200e44038daf1b59201e6ce8caf1b32201c01888230f6a1c9c279492980061ef41968d6b10062c3c02b8d2b1b5636846598d2f086a135c0188823013a04fc4948cb09a5736bc6ce8caf1a5600c44118e730f3936be26b854316992c3e6528d4b1a8e35142fa84d709562726018882309da206e39387b48f9b1b646a9432d865a325440d81d303ae3b246708ceb19f20d443e6481b8f7a0cb40018cf319c600f40d586e119de017c2a18f1d0f861ff42fa88138afe1b7428a88128dc3112436b8cfa865b1ef40018d6b0dc2074c0eb8ec906a2206c26b8b0f03d634846a1832d1aa120766d78ca49037206c6c6480b903a3642370cd6b0f7a000c37081d1101618244e48db789ae36c60f58d469393000c40189c9155a04dc21281f5165d35f665781e71a55202e0018d7d09ae202a6d7c1e71a4136b60f58d4a9afb32bc6cc8d2b03ce2aca370c03d0f7a07746be880503d635443708d4a9b5336ac6cfc6e31b1936662fa8daa8f8b1f146c84d8f89b2135c6d74d7d8a6238ea6b5c0691d25352637186d71b3134b624c80aa99ef2fac2db400788d6001a678c1eb1a7d20160f58d428f7b1ef40068065100a0682658c4690f61207e40f8d8c97db35a412b8d7a900b2fb400187bd006e00e4043880497df329c2558d6697db01947494b4f9b1612ac655496b904e115a3dec0651d261ef40018093012a3c4c07d81cb1b2233ac6c688398bea20be02d84d710533b74413ced309e1208e2558ebc900f127c25584ad1b3a36b43f4c62f05b11ef60328e931e261ef40018807169a1f7c167881f04ce1fa46bf481f84ce35ea40ec2671afd1ef60328f13012a071c04981290f79206e1c683511a5632bc3e68db08f7b3a4c00187bd0fae206c4008cef09b236ba40dcaad0dc634bc0f38cb290172d3c2fa8d2f1966079c55647bd8006202c3de86091036135c12c8ce690370e8438e8b2e901709646b448079016201a40ac71d0131204e22c863319f1202e26b88098dc633ca403c6e31b55201640189c9100a) (ReplayFast.packedGroup 6 0x33ec2a586d319f233f419f82d710020e040fe8a4e865b000404f848119da000c02e823b19de0de4033832d100234ac64a826705b633a2224c37b0db233aa222c0010006017411d8cef089233cc1678cfb0db211146754449859e33ec2a085f500ce0e0431e8b0f1e7e33a41bd826719d50e06400882708bd0de604f808d0356000411d8cef06f2338c02f838119e612040eb81d30b2633b46758ce1027e00cc196800310023b744ed839f0f7e07dc74a438180020de4671809f011a08ec677805d00ce000c2a189d9100218f45878f3f19d20d5c1c043838752109a1c0c54300be099c78e8ceb0f8607442358f8719c10de6000805d039a072c1678cf319d61b6c67d4297881210a20f6c2910ede1272070c05b08ae0afc7a840cf863a0d2a04dc3250a1d0006001805d0136038402d84d700ce027c14b848103ae0de4067863d07063cfc15b837b1dba042c02d84d70f7e1f047378f0f03d603a46a28001105207b432340cf8006016c26b8fb103d635046a782bf019e3b721bcc09b052e075c04f848100ba000c070806705b611747d881eb12510a5e04d805d052e07ac6a5837383963ec214bc003021620e407040cf8f822064336409b8136027c02e80e106e61204001810b00b6135c76e87c10e4e0de4067826709de362c6cd84a91b2619dc14b4379859e201a14bc4d700b63b743e08819019e099c6ca82bf0cd9033e6bb86d91b0d026e04f805d01c20dcc24080030216016c26b845d00ce3b743df87c11cde3c3c1bc8641059e091479f82b7081e0e0407481eb013600043ef8929179e3af401b8129052e033a1bcc05b09ae0de416d81cd03d61f3440243799dba1efc7378a3d0db2369c3dc8cba86e70dcc6c886d91b8a0b3c6d643739a920b3c371880486c714c41ad433f867e108c1da40e181c20d8c04f87dd06e601741bc8443090a36c4222c1d71f610de6177881e814b029413c437380ba027c23d82671b223e446d6436380ba08ec6cf86d70aae36ca070c0030216027c07087dd00ba019c001836306e635ec3eb82db1b1e34ac657437380ce11ec6a18d7f05b634ac6594363813e03843ee8443047612140e68db081c3017403380e1013e15b411d84850886112211dc05d00ce3a02070ce811af501760708ce700ba166a070c0e100060d8c04f810b0476016c26b8edd0f7e1f04737872709e217bc2fa8d6d0902359c2cb85150c8e00cc6928bef19e108ee12b809f01c2000c02e810b06c60dcc6bf84811af207ac404845b0f8e14ac3e0872700b6135c11d82c11b0613bc2548d810cee36221b9c0e11b4a000a194c81b0f7104f615d810d00b2027425580e90e8a1f6c27740e1813e03846b4847b027a07ac3de40e180ba027c0708bed08f60ca2070c05d013e15b40708d4d090a01a412b86d71d0a361a070c0e100ba2fb402e82570dae1b746c38ea71b0908ee7b6823a86c7000c085809f011a0d8c26b805b1dba1f043938d7d0c7615221b1c363013e35a43f0847b08ea04f46b381cb0e850d8e07081cb013e02341b18d9d0a910d8e07081d700ba0ca407081cb00ba1d0c6a682571af1038605f805d81c2339c04f800300ba33cc23d848119de33b4405836306e61b84222837886e704a424f84a9034e0a9467a4363992a1ee43d88ec50dc20de2196c6d9065901760708ce7013e000c2b685f5139233bc02e86e319d60d8c1b98ce30a8606d452b8609084a28c40fa89f8865b0cb467d43738dc633ac36b8cfb06e633f21b1c1ab0116072c0e88ce319c2150c78e87c10f861c9c23587fd1f0e15fc1ab83630a2a146c28e8cfb19da33e431982d106b618e424f880109d5272603486d71d0a33ea3e2c10b1b3111163e087270f7e39bc22284eb03db14542f78596827b354c6b640e183da03843e2854919e236b4001810b013e000c22d87bf1cde117426b805b0f823c3c24087df03d624a409e800101d20b046a7867f1aa904f609e84a91d791f7e0f58d448a9336b40eb85488f8b03840f6809f1b5a11ec6d84461994a3af2070c1ed013e000c032863b05b61f7c26b805b0f8a03842308ca681c3110c001843500ca0b6c22d87bf0f8e14ac07047c58f8a35b42408d668f8b016c21a806505b6086c22d87bf0f8e14ac3e2848101c11f1669787c48fbf1f7c3f0cd6908f635b23efc7dd0c76019410d80590fbe11ec3f08cae8fbf016410d87e119651f763ee847b14711f766d584751b4118ee0e681cb0f8907b63ef844903da1d0c001809f0ada110c242806905b6200c31d86d71a563a1465d47438006027c2b68443090a01a43a1863b89b23a0c36b863f0c751d0e001810b0dc6000c2fa84f10fba39bc0a8874303a220123a1c1eb1a4107b604f856d0fbe1124221848500d2000c0f68b4f0e8627225a7c4d91d0601cc36b863b8c76373a3a1c05904360b6c22187430dc61b5c3f08b4f19760dcc65e41ed813e15b43ef8449088612140e581ec8fbf000c26b8d731b521f7c69f85431b5f06d452747df9b3a03ec3ef80029b53000c26b809f011a36a469f810b1a5136a604f808d1b39369608587de9b3b000c22d87c10e4e135c0858d7d800613c42ba89d89ae735f46ce86e30dae35946b983731ae93676001806505b6200c3efc4d70fbd36662fa84f09afb000c0e5810b0bea14646a9c6e31ac9146626b8518889315b404f84491a9a)) (q (ReplayFast.packedGroup 6 0x15e027805680bb001c647805d04ca372202ec007191e02ec709805d04b637aa05dc00704d6323a02ec007191e314c02e82691c05017602e829f04623c143078611066e3dbc1658013048609e41ba83d680af115c019ced100fd001e62980071c06116c7098057006e097c12b8dc91bd6017416b803280bb0cec05d40338066017400384830d1d017602b80370066116c70981d7012a3c4c031833d1abd015e02e8d5f0066116c70981d700ae388c2418097024a0cf202bc00709ca00cc22d8e1303ae015c01e84811db1015e0038e0319b6045c02e8d5f1c3210cc01884ab08d603dc68c809d00ae02f403480671c3a37ac26b813c817b01746af8cdb0066116c70981d7000e380c7c080951a7a00ec09f8dc904320a04234873f017903de019845b1c26075c02e8d5f000e018c7c080951a7a00ec0d680f71b9111ae01980071c0611ec70e825708c237ac26a84d700ce38b40068d1880bb336c22d8e130066001c701806518e63864235847b09063874711811709561ee43da872704ae13bc6f584d509ae0dec716805d1a3111ae01980071c063c4c01d825f1b91116e00382671c0511263f386f6888b18d4119436187ea39520dcc1711c6d064e0cb814c81ef139470c82251c06336c157809f050212ac50140bb854e08b2019ce29000e380c133825f037100be31b8232800f00cc6f58b0f1c5a019c07b8d19000e387402d845709b61efc3e08e6f1e1e1c9c05d8cdb013a00bc711810301d20adc122860f0f7213bc70c849f007a064c16c402f81ee3464097802f1c52120c295402f806637ac033812f05c238642248d3d0176336c01780f71a322c3c71680071c3a115c3df8e6f1e410b8601e847f012502ee07b8d19006637ac5878e2d000e387422b87bf1cde019c2248d3d006e04a404980bb090611fc71481511c3102ee09480331bd6019c01b809301ee34645878e2d000e387422b87c10e4e136c71180bb032712043e28e2882f718dc11840bb800e00cc6f5806705b604a401b8093088a357c0e68484800f00cc6f5806701ee34647b1800719b600dc094809308f638a43718e1306f613b2003c0331bd63d8c1ab8067089234f407b8d19013a00bc05d812f08f20b8404980970a7e00f401d81ab033a38646e48d5f0866086402b813f000e064a05dce23006637ac3218067017617d40bd8e288177112469e81e701ee34647118103006637ac5878e2d09b200bc04e80670176127c2558e19007a11d41b082e108aa2aca171c29f046100ce01982e2865b04fc04e802f034d06ce03281cb011d069e21a81b3047500ce07b8d19089234f4264848108f6120c70c8e1d1c4600cc22d87bf1cde3af43dc849f19b604a423581a703ae0cb2235c29f08d513262248d3d0a9204a412c8e1303ae18ec0d68d5f09923c4a31dcd3d1eae336a2cdc03b0459152607b8d190a57025c0e684ed83d6357a224c4ed1c3a01a401c84491c52074c23d809489db112471480f71a3213b409781291c46336c2a48deb161e14ac22b8e2c8a93112471484ed025e388c07b8d190252336c22d852b8f7e39bc0f58d5f18e61ee470c44ed889238a40e980390a5637ac27680968a57019c04744ed889238a42408e190906388c07b8d1900b6135c76e87bf1cde1ee466d803904b2384c1288dc9053e0d0411644cf8cfe38ca224c039088a357c03281c7011e03dc68c8039088a357c0e384491c3a03ec0978e230bea135c28c8deb161e25ac716444980ca15b404780fb025e04a47118cdb0bea025471180f71a3211d470c87b909560b8c3da8deb0e4e2c3c27684d91c59111607b833d83d63462196c2591c2503de0318123088a386401e8093011e120471480f7065a34f207bc0630246111470c833d19b600f404984751c3a11fc71184811c5203dc6af85670a8604540f3898e81ef018c09184451c3200f404781cb1c2609646f582d301ed11160918063088a384c224808f03a2075c0e58d3d1c52357c26787b71ce21e7419e8cda899f111470980630246112404781d11a7a075c0a88e28889311246f584c9807611ae1288dc888931114709812300c60ad41698643048238741ab837b1abe1d2402f843303a2075c69e8e290a861d3a222c12304b23eac6f541658f6e39c40f3816487030b4c077433d814600dc091833d1b920de614f80ca867b018c09182511f4a37aa196c6e303a2384a171ce2904a209640dccdc91c2610bc36e8e2e82bf1e341b4409f8992169c267405d85c618f4745400d85c61f3a000c05d00ce00040068e8119dd00360dc800100ba027c001800d02be33cc1968801067a338c2a187a10bea2d6437181ff0c1233ac2128b3e867b072c3718cea865b2c3c3d0415f8356019c24081d7039a074c6768ceb19c633843d0805f027e00cc3eb88011dba1efc74c839f03e6057a006c1b901f6000402e80670006023c006803d006e33b464a811719d21f5c40087b90f623b1476e805f19c60b3c0d2844919f508ee02f8f988373000402e8003047633bc1bc844519c6017c1968cf30a8606e42ab8cfb0f2e1f0c235833d100236ba19ecba300ce18f416b8f3f06ae3e1c6708039067a06d47af41b9800208ec677844519c60cb46798543000601741bc8ceb03720e044008a4e870333ac5878812865b000c02e8001047633bc1bc844519c62e8c1968ceb0aae) (ReplayFast.packedGroup 6 0x163c5588aaf1ad2105c20c850718e62ad42e286ef10621cc437286c30d8a2a442f587191e12181a6b4c3f518e62ad472385c50dde20dc3d68d678742106a6afc0c1004912460ff81f510321f743ef84911966261a2fec5ad0995124619381ff03ea261c40c87dd0fbe0edc28a8d550ada162455885e50a120e746b383f9156a1af46af86e70b8a201c70b8aab105620c42ff85fd0192156c3f384910a46110c2634d67873a162455885090bca1454193831118e61af46af8dfb15560bdc06486631caa29e219ec3190679357e2e1839d0ada14541938ab50d7a1b9c70b88070bfe20ac4188e0d0ab61f9c250c4a10a4535560ff81f5130e20646a9cbed0fb9353e31784589a9b155441a4d499a922a42670ce4f0ddd2bde19987e18e6e1faa1dbc819076e1f723a1c6a9149d0ede40c87df15ee07fc0fa87e119c20e3418c8a8307ea261c1db8c73156a2fb42b685890b1e2ac455786c50d46171437287430ddd35260ff81f51a92261a6a5c41b1c821bc2670caf70fc20e3467081f51a932fb419ec4050ada16242c78ab1155e17940c886c50a120cf26a2c5d31a7933ee0f584e099c3338457b4c69892612c257bc81915ee33ec63487dc99f70fd41fc8b0b0d4a2cda634c81915ee20245148cfb153a07cc63489be99f7163c59886a319f531a640c8af7101228a43f08c690d420d5c1d68d2f166e350e38a86fc9a5f31a435086a3166205c429b85ab1a5d31a62e785d316621a8c59b4af79032202451487e10fba350c54e8af71a92174c6a24af7880a0e342c481cf03ae34fc59987f703221b143b2836d0472095c12d8c69060a2bda6a4cd3d1a8b0b7c59b4d43953a20ac3ea8d3f03e62fb44df4d3f8ada16242c78b33166217940c886c51c9134f62f587150c0934be28386029a57053c0c081da9a430fe46394d198632293a67dcc73166d293e1f38a4e99e310142f281910d8a07bc1b482170eb931ce2e98c7299db18f412147498bd61d22671c67308260b9c03682ea8fc3206467187e1137e07cc54e4ce38fc233860fa8c8f83fe261a3f0c3110fc12fbe31c817e96b31c5430447e190321f7464787e116b20fe459b83f516161a9454e83d905be20c43968bef166e2c2c352838d0d7a2cc40ad833504be099469a81d119112d661fc83f503ea10045ac4cb397de2aba652c5eb09fa180a647c8190fba0e343ef8c8f0b5216e42e785d3194a07d42008e4715222abc55a83a715061aa43778831106e1cb43d6841b05ee29e4138840f07ae0c5c12f8330994b2c7c54e8b31166e0e9c58586a90a0e3292647c8190fba1f7c6478b1f074e32cc5854cdb8a22053265dc1e7096532ce54e850718e62cdc35285cd194b326c1f2856d0b12163c0eb8b33166204ec0ad8509015a149c0f48c958eae1faa647c1f508022a441d38b5918e71c7c4094b5996b22fbe2c78bed8a0e326a5accab515061a941ed838d155e1af440388370f5a106c2838c9b03ae09a438c8c928fbb1f7454e820315652d567bd882b0ecd2d3e1b281eb05852cfe2f380e703dd2c962c48eb1081a17ac386863905a1293e199872d10621bba4e7c3f1061e10b23cec79d0f5f08040fb89868f3b1ebc4e7430187e20c043ce4a3d8a1a158a51ccb5503ee2ad24edc6a70dc927660fb85bf0ece2a0a4e4cb2503ee2a424b5c23906cd24a628386089073020407c482989261382164c36503d60b22413c6a30d4a2c4240fc3f10f9d1e463bc879090330fc41878f789027198437f480b906a1d8c2fb480983561f8440287df061a3de2403c5c50ecd20160f881f9130d1f861f887df9d8607d40f88a288fbb07dc0fa8b348fb70f3415647d9815a0aba3e7c40d0e3a10b23e6c5c50d461bba3e2c6a305bd1ef6206842a8f6f1f9c291479d881610b23bec3191ef51d561f185c301721d3e0ad81e88e93173c30247458efa1f623a1c73110611cfe3a588348e7718d411746e18a66011c3f446db88120e943aa466d808a08b231dc6a51a1d15263278cdc8a5710241d4842a89db25cc0738966899f00ec11844c980d638e2235c0a301f1116e163877909390dbe2f5870c801b01b400642198c6e086219ec3691cd2154219dc00904650cde3f7854c85af1c4c35e42cb8c6e01241ad401588ee3a42003c0151c06001c1348c8e853b09e41eb4015899e005214ac34304650866024845881ef0d04119405d863a0e2200ace2d002a009c004800b000e323c12d826b04d209946f58e131c06372402480450082386469e8cdb00ba387402a80f71abe0dec12082b705a6346404e80fd1ee103de0038c8f035e02ec05e8e231a320b4c09380f280bb001c64782651b9209a4701826b1c26096c6f58c5304323e443218d191abe3dbc02780fd035e0a7419d807f045e1cec31a8e6f1f4238ba00ace2d00ba336c0038c8f01ee06ac629825b04d609a41328deb1c26380c6e48295002a01c46af81af1a7a0d040ba429585ae3dbc307823304620cdc14a82cb07ae0dd412040f7800e323c62980f71c3a096c135826904ca37ac7098e031b9201d43218f6f05af0a7419d822c843301bc0038c8f04b609a46f58e0305a604f6321824481ef001c6478c53017a346412d826b04d209946f58e131c06372403682d3048209141b783750c1e08cc118833b052a0f5a05ec02901fa015a05dc0550052135408880331db9)))) (q (q (ReplayFast.packedGroup 6 0x8745554a9187920f541588a7918122a44555c24b17e52a4630a823094f3078c0f2821f004a185453c825f04622fca53cc5a90b6a10ec266825f0c2a10ec53c828511ce12bc1188be894f308c45c54a4184ae2e3a46ec1e303ca237446d802481ab175c1fb80d493b70d0c11749cb8ca6196c31549c9888210f42b1488f8c5e18b429946498c9216da3f9c27505d510fe21d843f09891f7e2de84b28fbb1964328862a8d5b1ab4359862a8773186c30786be85271ccc3f9428d85260ee41464795840216660fb89848ae7080c44743878a1215cc293433d867a1f7c19e83870fb9147e1ee82f313950cd663a825b1add0bb6730833485d318d411a41a78bda1c32058c2ed079a0ba2018c05f006202c40d343e98b7a202c3ca4387867a0e1c2cc81f515ae147c2dc85d1165a174c59b85cf1662193c37380b907d227244158833106a1cbc39a81e9096a2cba4e8c2f1139709bc14744b58bce124c2ad85170969147e404851e939317341f4851f03ea1bbc4e487671a5e2c2a4e4c1f50b1e1f145984599867a0e1c2cc49c78a12156a4dfc719132f19cc4cb49bb8d9e2902440c0d703dd16662cc879d110126c61ce89da932f104c38748818b322a7455a8a6507ba220454e8401074220dc3d688310e6217ac54e8ab514ca0f745f6841b0b1e16241798aaf156229e463986730d863ab2440c7cd1965209e2e985eb1e011e762e988088e930c6406e8cf08e8b17a42c486028b33147c6478a9c8a3f07cc0fa89be867b0e1c2cc87450a3e0f641f983ef0e4a1d241c683a908421e744e88827067a1a9430484fb136207cc4cb89bb1102271a4d8ca6515222aac440c227063235b468c433d904e27441c6858f067a07cc4cb8d5f1395209e54181f313611e761c685070c12163c2c481d503ae073c35e81390276035c78289c90f3a2c4458b8b13160e1a8c0c88d5118d609746ab479d8b12163c11388270f3a0cf2413c6a50d4e2d4a3cecd511a62056c591819116a11d261c385990a3e1d1440a83ef0f3a1c941cf8749104d1e7654181f30f39209e28f83f307de1af41c385990e8a205418989d1104e22041848aad01ea039c687451f8b320e1c3a2851f13b3103438e8d8a939b10346c5451f870e16643a2851f06261f3a4e4cad5159e2b7418c8cf0900b174c402433d867a2a4228fc599070e1d14392852b1a7e10347bc8eb10bd62c946af842b11021a0430389d101a22ab407a86090b9e209c07385891e5a073c35e8c65193e3394087851e91030c2453c81f31101268e3ba82c291030c4c18489a28f3b0c4c4d847458e8a0c4c3ce47458e8a05847bc83d907de28e444089c907523d3a440c9cd0d4a1b9c3ce840507260c644ec8ab3044e1734198877f0e5a3dec418826f1a321bcc4408b4b0c9a19cc27f871b0d21276618c83930d4a34f44ec4d998c82090a6c8c5bf0ecd34f61138d6c82c30fcc20681608f3709bc17a879a939707cc4e589b10eae271a592c71d07e6174c37e8d3d164a0fcc391852a93a327440f98ab4955b396c5564d8f87e61bfa6c5c3ef075610aa57ec06d04812b7e58f8830948306741c447498b1e1d2251dc72d066128de2068a158e2e10aa500c5ed1d5d25be1f18227073e0cd2183c40b060e109a440cafd03ee29e243ec63104611d1656f81f714c90b1e163874509c11d5e1f487550d521d5c41b8d18900b1c8c37f477985de10b22ccc38712de201428383130b3207c4500887d11020fa43c58d5f1ef23dfc5208a3707de16e42e7864f0ef2209c51d86f31cba1d522ccc725100a141c304831314ca22dc459878b1d62357c7bc8f7f156a19cc55583d907de16e42e786e714f2193c3bc88270b32101c13786f302c620ac3be8a149afb208416f4b4f8e3a3df251fc0e719e128967bd8769051527c6318822e92df25bc4f881f7147d25be0f881fd1565201640289f103e625ba50aca2503e22a4224ec23909391de650a81f11505127620283c1093a085c3bc8b4e9ae708e4161432b865607a26b6ce61066135a61898f789abf13ec2e88f7e9aab0ef41984d5386320e4c1984d498ee21cd40f44d458b7615e42fb4d438cbe10c269fc40b061210b268cc64f0b921bca65dc5c90f2909f61de827d066112ce24984b298e715c435186e497df14242b885509667173c4044b1f8fce149a4c3c1810aa1244e11e8eec8cab1b24366865d0caa18aa487c087027520262838f7e870710241c147c98d4a346232bc30f09231c8404c4417861e0ede2068426870f202440c83b7082e28a43ee8a9d03e626fc248856d0b12163c5998b310a12171c1c38b3707f2174c32b87c90fc617ac38a86070dfe1bf427284fd0c9a1a845968b2f0a4e124c65d46579226243c3ea8d3f163e174c1fc85eb0e2a104437f870d0e1e195c5f743878b1e2cc42e38589166614242b686e90d461f1441588310bd61f543f38d3f0a4e2c7c0a7815b08222c2c1fa831d069e0d2c31a86b90d2e1c343888387071217fc00681cd03321f5c09c4491953a07cc6a989be883303146af4417876e20640fa87df0fba105c20c849115061a944c3449183ea1f7420c86a109222abc35189879a8a2ad2248c1f507420fd43ee8171069e0c5c18e8d4888331a842c78aaf0d4e1a8c5418ab507ea174c6a1441783fe07d44c388190fba1f7c200849115060fd46aa856d0b12) (q (ReplayFast.packedGroup 6 0x2b745858117050212ac5fa832911992cb65cc828100052b7656e8b9496472c5c10381b6962f2c5c0fb8922962f234c10188b0962b16d42d785a90b662e5c1408cf695cb078c0f2843b007a009256dcadb0112266256ec28117d129065208aad002923de26b82bb11ed290656e81e503c63a742da85a9098e040400a8ae51481224e44981f111a52b960f281e3043a00ec0128e9d15ca095c6004ae5822e12ac42d88bb124e0234571c1f111092b76602825700292b5e56b889894f319dc6234a03972e13545ce49c9986e2ebc0068c00919b1354277488b9e761c42369c1e3008a0d040ea8174889b2b640fb8a6282030054134800502021a0c5c24101889a2dfc00a86d316ea2d945bc87b90956045c3da872709de13645b3813b1cc9038604e810109b60382226c44d0009221e02d8f528da700540f181e51d3a155e12f8b6c889b19dc5c2434980aa3c72019c34902f9005600a80330dc6304a0dbc86d03ea21ea019c0151722078c0f28033036e1b5c611844d17a6221c445855703a22ff45e281e70da6009421e88cd0a86305a445c015036e0cf42b681e303ca29e421d843d0915221e5c88033002a06dc36b8c23089a15b40f185af03ca272453c46d3843a1b4a226c1ab03c6072c1bf8b71035200a4087853f0abe305c02a8f66836f00542268bfd1e7606da019c01503c600cc0cf837f036d00ce00a81e303ca2f4c01988870876280c012821f17f9221e2b681e30b5216cc0f28c1515aa2f1429a851b0362222c443802495ab078c2d485b302ee2c540ba4a0383c6079474e86d384a22f8a019c015172200cc5fe844d84a2096c5f1803b16e106de36b8c22806700cc60b86430ada16bc2d9805f9e7615947414033804e2f4c2b685af0b6611742a1823b00be158c3df87c71cde1cf40198b71036e3c5c4fc807f0916113405a8a46806700f401c8c1502a22f1200acb9118361b4c00a8c1700662dc401e803b182a2f8c131825115ca304c5fe8c1903ae155c3dc8b1118461ec45e98ec500be1e5a019c02704ca09ac12d805517c6304c5fe80451e762f146118a030356073c5e9810f00661e5a501c055004e043c5888bd30f2e06bc01940158da6009c60d8b9114062dc4132801517c601145e24a038da6306c01d847b17c609447478bfc802b078c0f2826504d6096c5f18c1317fa3a747c880530c8630545e981af002a30643dc81111da91c0611482aa80a701540298051182e2ff47c88bd28da7078c0f28a03004a185460d8701000a2b545728b710b5216cc369826b04ca03dc6098be3052a14ea07bc26b04ca304c07b8be28da7306c380800515ca2dc456e8ae3184209ac12d8c1317fa3cec3694ae589060cf2571c6b90dea309256ec1e303ca189c6844ad58c5e11f4555c4bb05b11c060f181e50e0229e60128a03843a087c48fcad517c51b4e3698c228e0330645c885b50b5210ec60a84c7095622ec3dc87b50e4e12ac08a81f709e514860fa891e81c7078c0f28f4280f71864333400594f22aac0028c15007a2dc4024804b84ca2f8a002caab1722307453c84af00960a1c5f18045178a00ec5b880271d7a1ed43dd87410e7a01ec087807f000a038a03dc045178a00ec0dd8b70809716a42da8443099a2aac5c88c1d095e29e41e483d50562012c01d804516e201ec1358c1280f701ec130c63513b501ee5e284430b5216cc610853b0a41012e2d485b5088613345558b91183a12bc53c802707920f541588be315ba2dc4025826100f605cc1a28ae30e022c8c610426196e22f8c1308c1280f712bc03d81ab03922f4c028810f1daa3af203dc4af140605e41278adb17fa01ec5e98187036e2b942c18c1a95bb299c01c81e71789266608b84ab13312aae5558a7904d22df401d825f17e52aae53c83c907aa0ac42da85a904d22cbc596803d007213345988089162e0a14257899915ba040408b8b9f15562f1a598cb2f050a2c5c2578b30965b29e41348b2f165a12bc58b4b2d84d229e41e483d505622cbc5968285162e2cc62da85a90886133456d4b2d94f209a459785b50b522c5c22184af099a29e413483c907aa0ac45978b2d050a2cc45b3810102622662598ca6703ca03c428181f715cd2cb614283c907aa0ac42da85a909962de4256811716592cbe5b2803b16152cb609d899896471a8c57445218a422b8a58bc25f16272c4c024803d16d92c4e5ba803b17d12c461bd8f0c9617097c5c54add83ce299a567c25d16f92abe55782bf0576302a557c5b50b5e16a42d98ba7057a2eda53cc3c907aa0ac42da81e30b52079453c8c1d17222abc5f18acf099a10ec012821f15ab09445fe4acf97c60a1c0f181e5160e12b42578c19182a10ec012821f0c2e2ff416c847f049e2dc2557c3c907aa0ac4548c1e303ca2c2a53cca9107920f5415881e303ca29e4141828516162e2a53cca9107920f541588a790b6a078c2d481e5159e133456a8b0715ba2aac5578b0b8462087430a8024960f078c0f288e311ce009256ecadd095a12a45ca4add973212bc6194ad783e221ba56ac3d503c60f3c0f282e511ba2b5c01288e915aa238a56bc8eb11ce2b560738baf095e2e1a567c3c907aa0ac453c81e303ca3a745564aaf955e092c12e8b6e955f2f7c12a8b6c955b097c12b8bde955704947324a9187920f541588a7903c607946048a91004a) (ReplayFast.packedGroup 6 0x40e02b8b9b03ca010427285a90b6a078c74e84c501a60a7c10e8025087a30f430a80e3001a08cc6278f3f09aa2304057c6db1229015e0568057176a02bc0818c08815f02bc5be82371405043e0748b7c820701b400280e585a6043a057c057176a02b40f2806301ca001202bc1e303ca015c5be8463181202bc26b8c3d087a01a40818025043a2902081c03b148102be02b8b7d020613942da85a9015a132c1ea83c90b5e16cc165806900ca30f45ec846f186a1d1c48c82b3015e12042b18d2918951d1e041833c88df12ac4e9808316910b2e02b8b7d09ca16d42d480ad0996078c0f2846f186a12ac49b82ca88df02b41ea81e3079207945728e9d117a24dc15980b911d1118e02b8b7d09ca16d42d480ad0996078c0f2821f00ce2b940028c35161e12ac62784d9059724e455b80250072079c5e540578206035c27285b50b5202b426583d5079201e45018057002a0ac409a807514f230f202bc057030709ac615405780ae03a61328bf280af02b404e8103140603a4737802909ca16d42d484cb155e118c627805705961ee461a405789b2013c61e80571ee20adc7d7800703062f64038837b0481060e2d785b30302152c0c1856b128a11ba231c04f0b5e16cc31e82d506e2226c7d78bd90ad630f400384d70f2e152c3e389450e7a118c0c1807e81d3013c3df80e9189e18f416a837111363ebc5ec8c3d0f2e001a074c7bf0e8e013c26c80e9056e226c22b8c3c955f10d42198c3d186a0b2e2d485b3015e012431b82cb08e60a5411983410a6d2aae5488aa103f627d2548c1f503e228b253cc4d7123129061288bf29407096c60447b5822a2152341c00901f1043e0f28794820307940808683021e0b4c3cac06d01f1043e34186850202043c09187951709043e34186870d0a040408785a90b5e181c42a8a03022a1ed45b24a0383ca30145bc806301de0c14194899b84a2000a087c5a90b5e181c42a811b021e2e624a4c1f113211ed60318e648f2b096c60746838f2a040228cc5cd07da1bc215fc50501e904063da85190d0e1a0c08c833d079e0f5417585010a0a040462a8bbb12920afc612494983ea25fa43bc10b13351c7e38f84d909ae30fa2b9c9170406252210ac1e303ca0cf4044808d004a15cc4568869042a233a2b9c57303e221da2b9c2070ae5226e03a813c8f531dbc3d445198a321ed444d49c989b22e724d0c5af0b6601d43218f911d063a442398f3b0ac9266e48c84d918a926661328bf49233262c4cd80b913a523ae475891901fa040c5bc491996ca041c5cc489b8d0a226a475cb67170e04445d9489b879e16bc387471f8b6a16bc2d485b317662edc26a8bb08a331ed42d783d5079e0bac28c8faf0e2114661ea87b5079e0bac08c85190d8204d438f8ba91832307c5fe84d90582269a38fc255155e2e9c605871f1809146608c80150b5e16a428c808103ae180c42a4519802a01a41ea87b5079e0bac08c813710aa17bc28c8aaf134207ec4b347b58cf619e43da81371135233612b8ba68a332ea460c8bfd0a32305a44dc6770cf219ec08c85af0b52181c42ac10103ea080c4c847b58cf61e5600a806d00c61b043a0c25b04d22ff2360c0150d822d9c0368b6f04ae2dc238fc4d9134d1b065b8801509de01c412b8b6e89df07ac5b54119802a04645c8810f01fe2dc40318ba882330464089810916ca018c5c34117908607d442a41018f2a270a070c62f007a11fc5554015802a03840808117007200ec00a825f17162f041e483d5020200ec15580150226079c19e808900b6005400283c9079e25f434182fb085a261208bc101002a078c0f280250c2a13bc04786c105fe045c0f988b08d83023c421861503ea045c42a44ef80b60a06282833c822f038c1e483cf1cb20e0c1198f3f1559038610e821f1559016e02d80e114f2001202dc71f1482038431e8245056e005414081170cd2040410f8ae5046e13bc61889c900b6027426b8f5289df07940f18a41043e13bc012801501c2003414081170b6a16a40808ae5098e12ac09b885a89df1c7c00a8a410202087c57280e1001a0a0408b803b0d8212ac3dc87b50e4e13bc12f8ba309ae2faa38fc0151482040410f8ae501c2003414081e303ca10f4012803b00721b043dc87b50e82097c5d18d4717811b0601d8a908503005452080e1001a2e1c0868101043e078c0f28b0b0076009421e8b9709ae04dc42e40e18202290410f801503c6079438f80e1087a009401d825f0005038638f8c450202290410f8b99002a0a041ea81e30792079461d80e1176603c419e8089011a038c0128f3f0c2a1b0444d886d04ce0aac0fd8c2904660e9445846c183c616bc0f38bc702ee05d436086db16451c7e0808a41043e2b9400281e303ca1c7c318803b0466038c0128f3f087a1b6c47588cd0956280c48c48cd887a233448cc8c1122b07d448c48eb8b6a16a426388bb03ea245238fc0150202290414085b50b52087c57284c7000a0f541e482ab0e3e23ac3218b0b152226640448e9091d716d42d484c711d62b8454884ab16152a4612f8be891d7280c46684ab15b5233661884d5186d1c7e0f181e5004a2c1c30a86230cce23ac34984e70e3e23b2140c27b06520a04596432980762a42140c21f0b5e16cc1948b150c862c2c140826717ca3e4479d8e831d2211ec2b2432995ca))) (q (q (ReplayFast.packedGroup 6 0x9445ff4007800e00b4042833d043e078c0f2808d0116038c0128f3f0752045c09fc1f303fe22c2087c4bf1dc503a60f988ce81c3023419e405b80b62fc2042c02d010a399404ec11f02460052042c02d000e072c19e808b010a00d40278014810b02140708bce810b03a412881eb17a100b600380850679001e0168007013a019c0328bd104ae2f4a04ec007005a005401b80e3009e01341b88bcf04be2f4a027c2a90651001e08680070d0a2fe2003c02d0b6a0f242d785a903ca04fc16d86870d0a19ec0808607013a0c4c1878d3f0426043c003808f006603bc027803d01d2131c43b89c9027904fe016806700ca09445e8413d83e2262a087c5af0b6609445e88f3b0ad60b342b2409d85b6078c0d08b8904a22f445878bdb1d022f5c0878241056e0b4c04e8ba0821f2c3c5ed8bd7067a043c15a824517420adc04ec09d01fe136c443410f97ae2f6c0f280e3047e00e404480ef177e2e840f380ff09b6262a086c03b0069040e7728102805b00b40048037002a043434385af0b521a14303410d867a002401c8089006606b473281eb173d040e75f89628067084c770402d805a00cc16d808f01430c4c0804033805a0284033803301c207ac074c251174d03860f58ba280b70944603404f84a23012016c033009e00cc016808f00b6047c026818103c616bc2d981e5043e3cec012843d0ad6000412f81eb1751015e10f804c809f019c026caad123d00ce01683d5079e18c4119803504620d041548119002a018c03382e5009a013c2768033035a2f12027ced7002901364668ba8806706b412b8bc2805b00b4095812f0e8e0052016c0e1012e023c2418479009a018c0338ad5006600b4318803504620aa410d825717522e4460d8c17065a2f12016c5b30b5214d42d781810ac6013c02b80e9005a09445f840e984a22faa02bc25117d1013e1288bc0806b0a8443e40338b6616a429a85af0302158c6038c0318022f0c016c5430a3606c4528400783962c440d94005867a015c621800716fa11e461e84831896078c00287b11d8a08ec36b8bd918a61b8c0328c2b06fe072c0cf4005867a015c621800716fa120c6258033186a00145f9803503c6191c7908515179600e40bb81d1053d001e0748005806630d419e80571886001c0048027008200ec022800516fa2f2c0168c3d08ee312c0e0815102061eec39e825b00fe3024027813d05a62ed2016c007008a2f2c01d8b7d004e00cc61a8055021a3e843238c510a2a18d408787391d8a00b43cb8c530d2e1afc1a18182805b2d8c0038045179600cc61a802d1896009c08686470a2e3af42e180411736129c01d8b7d021e1ce4762834900aa3b742f1852f0fde14fc00481e317b215440d081cf0db230aa087c103000e00ec5be8055008a2f2c013807f140609ac0d581af18562c445ec410d8206001c01d8b7d00aa01145e580270012078c3d887bb1d8a1cf41a4853f00fe06ac0d781a117b1040e003803b16fa00240208b9b01f603f4087402d800e0cf401d845d006615b4245400780ae310c19e800716fa120c62582b3067a015c621800716fa120c625842f053d001e0038c3d087a02bc5014007806630d40168079067a11742458a0304d209ac60e8c2b0da62f2c0038c4f020631447d087b11d8a115c0728bb4820718d414a4007806630d43eb863d05aa01c41218faf17b20d5c003813f035e3c7a019c33d00ae310c23f8b7d00662e6c081812d04d23072019c05718860cf42388c3d08fe2df402a847d1896078c2d785a90b6607940868bf31d3a012431b80331796280c135806d00e230ac5da8bd90ac60a542a1832d18a214dc28e894e806704345f9804900ae310c19e847d1896078c36e8c510a6200ca159c6dd18a10a7e3718c2a821b015c621833d08fe0432087ce651769040e02184bd1dc501de01b809280af043c02b807717e60a7c572806702050a7e03b8bf3043e040e1288c08815f078c0f2821f00ea009202bc07717e6015c5cd84e50b6a0f541e485a9098a0a7c1568c1d015e040c567429f89ca16a42da84c500ae2e6c0f2810f006e04a4066410f80ee043a086c26516f9040e1ea83c903ca00dc09482ad01a502be2da85a903ca03440658043098901de02b8b9b09ca16d40f185a903ca01040578c0900ee3a742628ee301a60a7c60e8103023e11ba081c0571736079402084e50b5216d40f180771d3a1314069829f183a0874012843d187a02bc60483d5079e2ed417288f680ef015c5cd804108c618dc03b8bd911820b8c60e4077820630f40578c0900ae2e6c1ea83cf03020de45da807709ae245460e82e5021a0acc4ef49158082079414f812901950de602b8b9b0082079448a8c1d02420de248ac06316fa02bc12a8c0888c7015c5cd804109ca16d42d481e5098a034c14f8c1d1182118c5ec48c1815e3024032846f84aa2df2231c0571736079402084e50b5216d426280d3053e30747718103187a02bc604818105662ed408f82cb89120cf2159c3d5079e035c26b82bb00ee0b940418afa820701a45be80af1812015c5cd84e502060a7c12a8c1c815f015c5cd84e5015e019c081829f183a09a45be4103808216d42d481e501a605ec26240af820607940f1821d00ae2e6c02080250b6a10f42728c3d176a135c46085a91d3a1314069829f0c2a038c11980af1e7d) (ReplayFast.packedGroup 6 0x7362e4864f03990c1e0c88a5685c7289c0c38b2885b70c8434f42d5869a0d3c022823085a717242e68aba859b0c7c01241b38baa112c0d98532843705c410d42158d9a085215ac253001200f4741848c854b0b9c15282ea84f3125c24c8278856712247c4848c85430ffc15042a980da3cea152c06d1e7d0a861fe8af4853f0c841eb42958c26183c368427d80860d6a129c48f06721212126c067048108fe22584c4844b029c13c421b8896164429c42158d9218aa0e6c0b709d212ca0d7c64f035d07060c08237071506f63b7851e836716c426241af816e0a3a0bdc74b0ee105961f1827c809b07e4026413f882226ea09ec4e70fbd04661f98a36822f0fac68c410f87c2390a023c633008d0436024817a81fb0fcc40240f78092111a071cd55051102f62f58f068177174427d8600815f1c6c75740a1861a10b204ec7211cf1022e24985c30b4102261f087cc80bf19942184057882619cc3854053897213042db404f86da0eec1b54047808e0d8a026c1f103fa2642025c06b01f100d60fa8b3a8053006476f402783ee27ba003c00712d2055c4c0400782b605644b14005800a009c0038741006a00cc00a8075000e09a40038741006a00cc00a806d00e2305c5d4802909b6135c60f8679183100d6134804a800f001c3608b710066155a014c03517a6305c029826517c63b7431880330f8e005408c8b910e7a0024014807f01ee06bc5e2403584d609a460940338082013a013c0050066001c02680570c6200d415080450082276c0138049045e0c9c02f808916f61b745c040898112096c5c78bc3181a30042b481c10a360592044c25b180d017e0028057009a00d4004811680af01340198007010a015c02f808916f5017e0268007010a015c072803316f6017c5b585af0b6601d45bb85630a861a1c5bb8b6716f2123426b8b4c81133cec36b8b8280af00cc0268007010a017c02b80e280bf078c2d785b300e20b3c1bd8f910ac206a202bc03304ca2fc40038085009a017c0448bc10382015c00480430fae2e2c4cc808b13422faa045c0bb017a000c5d181270365015e028803304ca2fc40038085009a017c0448bc1038200ac21d821f0b6a078c2d785a90b660794057802519ee01b4086823b0f8e1cf403f80fb01fa015c5c540898c5e10ec5f88047015e02246a7835b09761232044c5310dba2fda02fc0850b5e16cc04480750c863e4402f408989160cf2026c0070112022c0264089800e089401a82a100820124343808900121f5c07280a08067001c019808901ca0272044c08916de09645b9409d8d0e027401a80490082002415082250066001c3eb80a1814204f4087826b185104f61358c2c821f04f426c810e827b09ac5d5410f91d616d42d484c704d62e4c0998918814323ac0138b7916262d9c5b28b7f09561364230409d8066001c04e804d809a2dca04ec033011709ac04e40338d0e001c050808b000e078c2d785a90c6200d415080450082002411786850c0e04041d283ab033e2da4019408b8b5e16a404280e5042a1f5c04584250c0e043c09f8999021a06f408384d9027a00ca09fcb7916fe2d9c019821309b204f2087c08501ca08543eb808b084a073c09f8b848117022c0e781cc8117043c4cc810d011606f210ac08500e2073609f84ef16cd04fe08681eb01c5015e0f2805681431a1c00381e5027e002401a83110142021419e80d3098601d424441bd84ca000a09fc13f006a010405041b781f204ca09fc007010a045e3eb85af079e222a087cb7916ce2dfc045c4d9155502160458084821b09945d140e384ca2f3a044c26b011102761328be48117096c1328bde8113096c5ff408596de09445b6404d84c609ac5b64007800e0cf2016c19d03b9001e026810d000e00b404e85af0b52021421e847b08f202bc30180390112022c01981c5037a2f22042c04d161e019c10f809d021a001c071810f027e02140d98116810b16bc2d4812f010906ce0f28380822f098c2da85af03c616a42d981e517e233dc5d18bf5038a136c42e81cd12e5043e02683cf0792001c08740e3961e019c10f848301ca045c07181b7042a084c2c581b2842b078c0f28215004a00e40458033027a06f438f8bc6842b210c0fb8862822f019c0db813f022e215209fc067043e078c0f28ee5027e07360458024836f120c2c381b384c6000204ec04d000e027410f8067161e2b94616833d036606dc6138687090a30a407284d517562aac085808d0b2621520dbc5af0b5210f423d8479015e180c614803701121ed45c941b3879e0f24087c6850855038e03383c9060e02240718244813b001c026810d00590216301811680af0a94065404d800e043c026806300ae2f540f58baa80af0134087806700c602140f58ba704a62ea2027c631055208c2026c10f079e001c1e4842707aa16bc2d483d3002a00dc02780e300ae023c04e812b022e181c0268f3f048a0e2438182ea822f068410a4057802a00dc02781e303ca045c02b8024822f0f3c00383c9084e04fc070811683432c5c0c1c1f50406234a087c3cf000e0f2421381e303ca019400a8037009e013410f82cf15ca009421e8183039a038419e810f0909060e21e806503c616bc2d981a1012a06dc2b0858703fa07ec491408597a2094c1268bd3021a2f3a016c02d04c609645ef402d97ca)) (q (ReplayFast.packedGroup 6 0x14144bc487b8a02326a436c86d10f607c4458486d83f607d44364b5f8e321824280833c8e870c643a14b0b90c607cc46949c386260262449cb2f11250ede1f783b6887f0c4c4d843618ba210fa182c30506c125e6046848692db0fbc21645698bd639321bac5b10ad10a8e1ba82a28deb18b437a8ef49293173c30144498ba62c2a1c3c50908920e1a108c213160e25244bc4207842225b44bc89c3040e26425aec599129e270c0fa89908f67009c3d98b5383f607c455342d989fa0b62585c3f31615024e5a9850709f6034433e8c5f0126141c27d80d116ba19f428384fb01a2095c66440938a02141c27d80d116ba19f4049825f1979024e033803b01252d76340867d19a12d4e28384fb01a21a0433e826919a1236e14382c111b52d463f88552969b16ac3004077898601da5a5c06704892d26064830d055d2c2e39186fc8dd7173c2c08e3688c7208423144a58af21a8c2e486e70a1217746a2880d101e1f9441685230dd612942ad4a798b322c2c53c8b3d87e61c846a14b3988261c2a598c22700052b7e32f87130df1266640386a915bd12e625c89988677090c120860f067515962f285649407101450142d38b7e0b4a1eac3d5000a19341e482b0896b170c25a40e387c6038a597c1f703fa21b2596c3eb0ddd2ca62f781a0964732ec5314ad584062b52009c0130012034a0c9c16703252366643824f1bad231e46386a311b12c5e319835a8987004c00480ca84fb130c13e4b158c9e33520a3c14702ed2c4e125825d18fd0ab610e82ac962316442464b0b8b7e17044c94b078bde2c1a18fc511063d29e62e085bd1311143e190850e84cf099c53c42ad84420ab2584c5bd0b762ce210cc219013d144e32680048327144c0c946218c5a18843334b07842601340fb8962934326847608115023a316a133c26904ae099c63e4afb8c9a1a3a572c2d9001e18aa063c0c70049207618e841107090c7e18f881c95c3185c312866695bb18c42674193863e064a03dc60f00f51abe0fb82030aea2a92287c6af0a1d0f2e1e5850e95b7223c3334ad583ee22b2567c5bf0b8216ec5624ab7840607dc54f4aaf8dce14ba013c20303fa009a13ec62f04f92aae2be85750af22942298c31d19950d060ed834103bd0f4655583d104a209942984aab84d6096429843d198e2096c6b2435387a20f1c1a94a7994f237541358c7a94f3096c12c8c8480d701ac03684c08b3308041018598948316fc2de8b3c859b395c16683d6897b087411186290c2e12f2147c64f051d25ae201896a92db17bc10881fd040625b251dc5dd0a9928de313861d0da1280e2f2819103dd028620683f10141276e17889da93bf02e414749db84de0b12164c7750e520b224e9c10d13e22726782809e937707bc0c0867493630ea404c485d8b522174002491983e2282a475c5d71d6e1bf2171c73b1c2d06160c282e2918323ac4608b1c91d71a9448c43079a2e1b8c688402991d600a43154185830a0c1a4d0cec118ba044c643469b9c9a1a6a077cee70e1900a6014801f01dd12e613584b8933333ac13284b8930f34041288cea8f7b0fc43de49699596082c5a3474f87ca171c3a7494f83fe07cc55349459c823b1a49cc5091a9924de0f98a7c90fb055443e491f8e7627c478280f70ddb19b437649198d462c6a48ac73b13e21bea489c3db066511b613783e308d923de1f386f280bf0fe402f48eb803a005c07748cd8d8a15c43724675877a0c5c33a82c291831a9c5af477d88061df2445c6cf1e49111633084450df5221e18c833090fb056456144e9892613a427047bb82b61eea43bc67305cd0f0651d83c090bb19346c7446188221182412c15b0d4e0cca402c57113611f7e11b80d705c90f4e18c8b2085bb0f5c16e83d28fb718c401d8232865313dc194463d844e18f23a1c5cd02b61d0a01cc03902e901266cc8ced0e2100be024802e8ea71d4c396832e8f8f1f1c584839b16411f1e1c8839516191eee7338332888b0ac4156804108891ed600e800f01991e5e205830901391dc63898d428e970eac08c434d869e01141a64747803e004406546ed8baa13342d8853a8c8f191c01d834a88cb1194246427f84fe1bb23a0c44b1d0d1cfe5a0836316751cf63b288248e3f17b438846478696191c11846d39dfa0a42360c3ef1ef115ee2bd8b5c86bf0d7c3724675846e0e12332c82b0f99191e1a58635069d0a3e1f5828f1dfa1bca146c0b70c9e0a3213cc27907ad18f6059863784de0a222fec40d0ad71c6c6c545698baa13122b2c6c50a1215c40c885508aaf18b4345453198fa098c63644ed89da096c1328d628a3f0664489429b85360d3228ec3a1074628ca28bc7210cc21f6c21444ef991637741278d8889db31bc1288c7a89b700440118176898f097c63c44c1863a0e1225fc037011d12f635c834c89771ae41a9447d88fa320a25ccc6104c6318a259c64100da0912253cced1b321c2a23ec25118f111be16183bd06c9118e1f086ee88c31b3c38843df87be0f74537445782e20d42016c3a70059111e33a8eac8863198c157442f8d86261a1e9c66f04490f3e031806b03b50e061828271082619cc02b82a50c82397a1bcc5a30bf90db6137828a86931ca43ba8239072a0d221b5c1e3063e39121b1ccbb0e7e07321a4c96b06730ef4161432d872e2a62194c44b013d) (ReplayFast.packedGroup 6 0x3ec065821f0442005c0788923022604740848cd5193a024c17380f281e303ec00b801d15c213ec0788c989247185c31486bb001e007407d80cb199a380408a88fb1bfa02dc05984fb1171246635288d48a27003c00b801d01960052156c22104460fc4156851307ad219643286a51099148656a8521119d097612e824b190124360c38d22920f03ec48047b58c3e005c74f405f801e0074065805f0f69241648085030679240648081f503fe20fa480c8ad03e6214247ac2c111e923ee46f86a511dd225643886a5112921be46f886f02aa2262475c9070d4e255a328c6a31201192e32888eb0e1e168c2d686ff078e192a475c3c3079a1bfc2d3864a91cf085475448d98d9621b235ac6730e2106e635a81b891a706441c986c5080a38fa463c1710dd522ee37385c50a5d22de1798ec6868f0d1c38648938d961b1c31548858bd61c74206870c90db17b438448678e2a0fdc37e48638d4a0e7423144eb8a06182201fc4eb1da63b72008c0a3007e004242ec10d15ba027a1a3c6390dfe19140bf42e9813e03dc00142a78ba213f43034199832a0664063404180820a9c1a382e890b714c436844c98e163aa420683ac80230044264484980222b92166c0110599210e00888ea842b004410a4655802219520b7c01102dd1f7600887dc8faf00444e546ad80221ab220cc011083109ce00882728f97004475b478b80221e2a0bfc01102fd18ae008862a804b00440124747861602c206cc06901b11c7e28485c51331136e26d891914dd18f628685810a65189e390885d07ad188e206871e8c2b13a422685fb83ea29ba063c0110186031a01acab7006a2aea274c1f70406298a26dc1f703fa279a008c33d09d2136c00845f98fce1f2a26dc59316bd0046008886c895f10443874231881208c2248ce351be20af4702443b874a04621b0c7171d5d08c61d2805c8307099423e40bf817e033612f826310c5008e3b385751015007e206870a802313a40088eb08033000c58988d88023060c011801109f617441b0864d092100460c18023112617e411888bb08760c4c187885b11ce02cc00885cf0c4d00465af80110b26249a008c85b003e004406688bb0032221449e84db011e01f462b443b912617e411888bb0306008c3928011003e10ec257860b01a512be0c180230e4a02642fc8b5f0276075c571443b912617e4118885b003e004406688bb0306008c3928b5f013226840eb8205110908c60c1802311261c94118830f0c1508c62fd88fb1126188c30a8019002210ec00f80d30cce22dc46387d7046218f405a8747095e12a442147478022185411886230cce007c069843b0e8e335231ec0110c2a08c43118667003e034c21d863d10ce21243278746918f060c01187250d2922de0c180230e4a0c4c34a462783063dfc01145fb8c4e17e60c1802316be004400f85070bf617e434080cd11a5189e48288fb0306008c449872516be189c2c688b68c4f1854313843b0d72231c7188e1b0952389a482c8fb0306008c44986230c2a19ec40f866691f7060c011889301fa0fcc33d8f7891db164c19e48d3803200547264893867a060c0118b5f0b2621b2431c2511ba9210e66182511959204e09180008e8f1d1c1288da3095632d23a3cde50956331a257c0110c2a08c4001843b0e8e0a1c47384af04a2378a3a3c251198918f6421801f00220334433885b0c461854424866701722c5214bc3ef052d18766c4856984ae35d2274c183004512460028568888309c4175c41305d5060e220828116521104597871b087e060a220c2010881037e06f84e8888307dc421443d9ba6381c1258df28307060c19e4235874a10aa0c1c3130e36006400f8979011a04e42c58a3700ae03e2011c1831246008c46942338b8e1a9c72541a187f2204a011c49116d610f40118011087606840ba81d103aa122c49941a1846a18f44498b6b120a068430e861500320044119824508821d1c69a8d33049634c23a3c6150c4e1aec35f85d70e4219846c742358c7a12444498b6b0469110621d84410d421a94353896116ce255211ac615002208d447688fb120a068430e80230032091411382f11ac6349c11c81750752243231ec491112623ec5b589050342187430a802300320044210842506260c3c119824510c61d1c47682270166328c6538175047214ac486449189220bbc5ba8961112623ec5b5890507ca0684189830f167a218c47689410c7a02cc2e58d4889232dd4248896096eb2dac48286a50b9a1d9c418872d1e9e2dd418788ec96eb2dac48281a112dd224e38d840b0612026421683c71126102c30e83a90ce60a92175c67305d5109e1d583ef081a0c4c2134b6b96162daa5b9c72101a906860d0889296170fbc6b44297874a0a5a0d0cb0b03412d9e2eb853a96cb1a8c5b84b0b96ce2d9458583131e9e258430e86150032004431381d707560ea448286bb1e7e08cc3528b6d044e20644764b6d9b0a35c412a8c7696cf0fcc6b48b0a96cb06845b288d3029e1854313843b16ce0c9c0ad89550d7614e25b3c933120a0eac5b64b6591a6053c5b2895502b62d9a5b8c3e119c12dbe1f38e4f100d2d9e49988d316ce2db65b48b6b83e6218a5b4c08d03c12d9e48283ab03412d9621d84410bae14d21f4c4e707d12d8e1fc86610df524f649e8157110925e621e843b1163))))) (q (q (q (ReplayFast.packedGroup 6 0x83469080910629083602f8851041a20fa022c10d008a14e21aacced1b321c221a5c6930c8a1a521a4c47106a90d1e2e484930b410b862df86a510421d9a16cc1e308320f52164c02f013d0af62f682bc850b100c142405b8baa016a0dcc585037108ce0ad8232857b06744454283861e0a0a0e4c31103910aee389864a8573104c35a42ad880e0b22155c3bb0ce90a1617b834885070fe428b41af87d606ba12ec201129d092e2f688930e190276204809c847f0fcc2068717068e0d82107c5110a6905d60ba8850841b083c42f420982ea23ca0e4c0c9086106a60fa883e81d3087c106825f04a2377200ac2ad0029017e02f820101d1017e483805f01fa06a433d8eb08353088410e83f30556005202fc0fb0e2a017a095c3ab025505de05c854882eb07d4010412b844608740ba41138bd602ea010c02103f621a2048c5eb137d008608988a707fa235430b821f0c5208741cb812b0042230c35c85c50d46377c6cb824b16e10086010850d0b0a17b40958113114e0e5c46a86170c52024435d88a112320c641018c2f119e173c37585330b6e053c52785c9117212dc77740918042161420a8171040605dc46740218256044c45383970c3e005c010862911921b4436281a9012104ae46a8113114e0e5c09588c90d8a0824461841503922b5446742098b8a1a8c2b884628393044c45388c90d8a187c31486d1082a185c00b80210b1e06a40c881c902e21aec45089191ac1072600b8021120206a40ed808d116504ae46a84150256073c0e48203119e08242e288c302ef05dc480420991aa0f8408988a707fa0e5c09581810406233c0e481cf0dce105430b821f044218a4480817711861ae404486a3047e20ac5b888a10eb21ca417783191ef60d9415c889d082622f417285e7110105de30b800f0b9e143422a85350a060b62095c12b11aa187c30b80170c5217a42c481770b8a172410488c311721aec0b8850d147a1d0474841778226229c1cb88d507fa05dc11f86a116e20bec17b8899113a1c641c0423f843e088c10e88c711861a8c5b882ef05f603cc44c81d11eed05de08984150759044e46a8617043e0884314821d022623240ce840102ee1aec450839d1232080c467820916e20bbc17d82f705fe0a140798899113a20fc20782e505ce047c33b82ae841316242f485b90b8a230c51e863d0f6a1d120bbc21f044608741d384c1078605d61a581710979044e46a84150c2e18a42008113071a0e9c35d88a11232080c467890102ea2dc41778719050905d646a85b90b8a172446188b90b1e329205dc7190175044e089812b8406233a089c53f0802235420a861f0c2e087c00b8629043a044c35d88a1073a24646ef8d971c2e04ac46185cf0b1e38447418e0b0a82241470a87050c0504ae1ce824b16dd044e46a86170c52087408988c30d72171428480890d4615c41a88831029e2c7a089c4150b1e2fb448040f18b0e1822069c5d915bd02563398746812306446ad4015881a005202dc4f7047d00560078221002e088c00e805b07e60f5c00a8b3d01a5016e30b862901e2044c7a782bb00b60fbc21181770d76003c10e801d01220a0c065812b012902460ba864d001e005c44a825d057a193c34a82e1012213fc283893f041222e2170c47f090614e215ec1f111a905de0898f4f00b60fbc0ba8423057603c432686250c3e185c31481d70d760af412e853902ee212423f8694857b185c31486bb0c9a003c10e801d0506032c095869482ef016c7a78423022603c400b809509fe0b8204ac64d0d29016e7a7811301e2193430b800f0442005c3148223003a0f5c2d985a90b6a005428980d3025613140bb81750d76016c0eb808d1f0a116202dc6170c521aec32685b50a26005c00a812b0b52003c00e80d3098a0af40ba8895043e003c00b821d012a1204556805b037e2f120bbc617001e005c0108629044608741d58095089605dc25d42bb9e9e0aec1d58ad685773d3c0898617043e003c11080170c52088c21e83d7002a144c35d811f05ca237447d8c21181a0aec5dc443d8c2e18a421186bb11f60a120bac00f004207440ba4285843e087421e428385060a1c1428d84850732e41418cce822703c438d879f07de044c10f821d11f613bc1418c7904aa35d215ec021001e05d410e8c21179a2fdc141886e84bb23ac352865081e3001472b80f10e360fbc15e88df043e088412e82f110ee23c215ec11311f6087c11086a504ba0bc443b88fc84bb087c10e84ee8227185c31486bb043e0874079cb6d04ba376c1278c8881e3001472b83ef01e23d3c21180f302260af44778617043e003c01086290d761a94470808d02ea21bc12bcd3304ae34d215ec227041b087c10e861c82270fbc089808d11fd044e1f788a103e221c2079c0f31089042612b8d7081e7213430b8629043a1aec11388651ba503c610f821d01e203cc6c082511bb103ce007801d01f6032c084811501fe03cc089411d84a2375a089c21f1bae08744cd40f3843e088400b821d003a19e417380f319d2094467f4109843e08746548251197d03c60028e5707de03c4007801d01f6032c089811d0212083415e821f04ae331215ec21f0442005c00e867905ce03cc12b8c96841b04740898cd509f6087c0898cc704420b9c66c82bd11f2083444e44fb8cfa3372078c00f003a) (q (ReplayFast.packedGroup 6 0xcdc07e8439086a10dc45d87d309ba251a20ec41d0bca03f42e38293086610e421a8209110a1b0c2a682050fde1b9c3f2843d112e14944ec815b121110762b880fc866f0a4c27283370b722d3a19bc2930e3a02ec20e892f09ca18242b682930412221449a86c30dce13041024293897a107448840fd897a03f445784bd01fa246c2e781f31012214a07ec0fd0b9e02ec21c8435086e17ac7588209110a1c7433486c30c0e1814272856d0b1e112419b85e705261374465895d0fa617345574449911a21ac44b85e50b9a1b9c1024337841202ec4a686e7128e22fc2e68420852710e421a84370bc61374149854c840b10e421a833681fb107449640bb81fa02ec2c0858908fe222207ec419017616242b680fd08fe116444b40fd889208142f485d301fa1394303447f83e21062102c419040a02ec2c4847f03e220ea23fc419017617a422482a70b1207c444144498e3a1312102c0bb0b12107443f8205116903f62e184c5017615b42198439086e03f4224864d0d4211fa262c0bb0b1212f443c81f1115d125e24b80d88177131405d84bd083a135c38e8609116a3ac440c8093016a02cc47244d783e622ba262c5e90176131438e89290c12216442088191d5e211c05c8092898b12f45f68852817717a405d4471887210d423844c18bc624aa25fc16f004a114c29a44bd83ea106620e88b4866f106419b44bb8d4a0e7425bc5c916e112c64158cba88ff12c42fc852288fb1fd43d5413f863a0e9c09f447188321fbc2a741b38d421bc432681b288b3173421984390f8a1a8c76644558e4a273a210c439086e17942bb852f0fde108220ec41d10f510c62ad8664884712640b7441d8ada161c2c68593083a15b4219843908461f940fd843108aa082445785c702ae149222ac4310b1a07ec104891a8863161c2c684230fca10c42f281fb087a16e422c89591236172422a893a88b316e421c84371176170c492894308ab13d45a7443d8bca106437381f111ad10c64a8843d0861108e2c685870ada1fbc211859d0842254421ec5c71195108e2c685870846179c2f2894688471fbc2b6842112a2108c4ae820903f62472218c56d086610e429281571195108e2198439086e1b9c35187b70ded108621c8435030e153a20ec439086a10dc44688890bca10743f7854d0aca1b0c43a80bd110a1c5443c88970dce02242e28d4c883b10742e3886a883b10dc21c88bb112e174c3f284330a461a84353886710e5106621b84390a5d06be17a826f039a05ec0d743d588260c0c72f42d9823e12fa007c00f05b108fe007823e8497003c1254011801e00421ddc00f11cd06660078198874b003c44940c7801e031a1c0c00f0d350c560078842842b003c10a4287801e19520b7c00f02dd0a0e00787dc849f003c3eb4243801e1ab2110c00f0831087e0078798843b003c3e54209801e1e2a0bfc00f02fd0366007862a804b003c012401588261044121400f801e1c6406c400f801e0054290400f801e087c10e80be802b0364007841f0029060e02d85b10e8104ae11380e281d3140430440d9801e03a202cc2f316dd008627c813a803b035c67840178ba6141c780400f80b2003c1858017043a007407c812b030600841288cf480430364010800f06260c2c12789168043003c18980208307003c09580d90616005c00e80f900b20c4c10f8d030702039c104412b81b2003c30b86250622199c1898d5f0a41036600783130f3a148202cc0590e32003c1898520811f08e44d140598c9a003c189821f043a04ac0c1868100be048c0948221000635d467e808f00b203646da84d7122e080c01f40d9843a023c001861f002e3a4406c847b013e18241d28dc68443003c10e821f00be048c09483130622088404f8d5f0ae60364141828709ae09446f4428784a23412141c2511bcd060e326800f062208746e88183025e048c0948e251a3a337c14384ad11d2238c26b809f01b2387a095c00f06220c2c10f83bb025e048c09483d50256345466b88db1bd104ae007812f02460f54094864d062208740958ca1050612b447488e309aa027c06c8d128257003c188821f09b20c5409588e887ab087c10e80031aea0c5467e43bb843e087402f43a58bea24fa18ac00f06160c521c0c00f0626245c010c1f500410c5626c88f48507346c1438cfc849f039c4794021804222b206cc61f01b10886128821f0441088e6f082511b3508866f68de919920a1c25688e28307087c10e8def1ba2093c648412b850e3322047c003197a12b46e5405f830611f412d8d748053173c280858d0c01003e007812b0612088402f86290c2e189430f8029061e07e40f980db10d2226404786170c520874450822712321aec67c422183e62272106c5bf1016201a0bac3a116c904ae483800e81973ca4442408f87de04aa007c05f02ea0c3c42280cb001e2134113884d0c2e18a410e86bb10ca0e7c6cb400f819605d402f821f001e005c10e83ef0256023c1e840cb82ea0c3c007801d01962114184884b043e10742108425041a089c42683a5109e08e472b8005050e2e3a106c21d17f2395a0bac05f02e906a61ce8b7080bf017c10681a910a10836106805f043e003c10e801d06120a0c1f98721167a212c42280cb0856215c41f84090172213c11c8399198108361108223041a0fcc20e8626841b) (ReplayFast.packedGroup 6 0x145e58385170a4307f40fb89e88a2f009c28181fd004e16f42f7805d062620647bc84db07b20fbc13781f7080e27f44f689eb0dce0c645aa4513880608e44ed450b83ee27aa047c08f1055140e1f98d6881431c6c05042498492158227dc7170141135e1ee83e115d108c61ca8230868f1b9c1a344bb8e36135a230c4e708c10b6638984ba80c7018c16c42438e260aec1fb84f90486169437d865905060e9416d44f987ee090c37e43158976186c18a44ef87ee1acc37d44df87ba22da26ec39701fb0f8407e4235881208d2132c2651b11047608e8002807b00f41ad44d78cde098a260c4c11bfd11862ef8828823b097c08e442988120ea42144263881a092a12cc5ed08c10926124856284a337741288d888447088c12c82631ae913162df85bd149513066f48255191912ee15d83a501b219c443644719ada23da0dcc5d7037111be2f6899688d3110c04f44678bbe124c27384de88ab17b415c44498bda112221ec5bf0b822aa20aac5c10b762a8a003c007131a25d40aa89b2887300bc24544378d46149a0cbc19b032d10d60cd856300d2076a219c39912d5065e0cb80248847119c243441d8bbe139c6a243c98bc2039c27384931a8a20343e8855b09c2137c285866b083a1efc78e432983fe1c5c168429d8d86015a0a2c21500ad006e00d81450539060e555857b14ad016e194805b0306130c21142d182ee0b440f98ac885a30b440f9817685a30b4404882d103fe10cc1a485d102ee17ac38e89d90c0a2a2407a83c90b1e1a9435e8d1e88670b440ff8177081a29ec55c879b08aa29b2210c401097507fe0ff84208857163c4a4442182ee07cc55242d182ee0b440f98ac6882f1c6c4cb43f187e2105a0ffc1ff02ed05360a68024803f007c234441d803e18321a4c34902ee07cc4fc43c981b60374580434983f205da19bc31912d50a7e14f885a836706cc37742d1840205da0d4c6a5035105de19b817706920b4459289e085a307dc4c74177866e206419b89e3133a0b444c781f713c23ac438e8d5f0cf62754068817685a30b4419bc9c103ea263a168c3370f9e3ac44428209103e1c741f7863913c6267404c89b506920ea414a82d10d4a089c1178d8501220bc44d54349931e07c44bb4337931e07dc4f0423f845a1cec02242318e521dd41fe82f7047211ba05dc5ed0a1a175c37c86ff0d620f0c1e4824b0c921c3a00fc01f03ee02ea102c5d7043a1be205dc0bb040a257c1188953047e24841f9840d0e2e10ac19b889107560ea4481834912150cde0f8801e846302ec102895f0462256c00f894b0bc608fc49083f30e2e0354481841d121614ac19b441d887210d436281911cda234a20cc591011a112c27c848e877f1c4c06a436188221b243884231817608144af87130176007c1b085ed0e1a1034118436181761b3c48586cb040a257c20c895306c21c0c33783a50692240c1fb82430cb21bea1a4c01f0b8e0f9418c86a70726056c57b834886c302ec2f6820512be0d841df42bb8cde0aea20cc0bb040a257c2f68419077f248411fc1f5003d081600f80bb040a08c60fa8920840b007c2e686e7017608fc4ad820508422242102c0bb047e256c2198861087a242c20e83a9003e173437380bb087210dc2ad882b077e060411886c3040a15b40ef808d126108c600f85cd017608c43b38902877f007c2e6843708721b9c2ad882b07da0efc23886d50ddd10f636285e503220efa219c1f3003d0efe00f85cd0dce10e421a843716a108fe05d823f12950d2600f84330872056c294423f803e02ec11f833783e2224211fc40d003e0fb42e686e7017610e421b81f30bce21842ad882b0f9a0b7c3b389530d42240c2c281710756396429c8457061a043200fc01f066d017638d8162803f007c2f8805c803f22fc02e85f50bbe10e421a8203115e1c6c1a487d30fde10f411f8669015e007c2f686c303d6154c4654349840622bc20684c10e36362c451882d0692227c3cb876711ad0d2610188af0e3601742fa85df086610e421a843701ce0efc2978bbd0cd2310461c8c49003e18fc1a443bf881a10e421b840701ce14bc37383bf11ae0b1c38b83f30ef1130602e857d10d512f60468505027511fe3f5873712dd116633888d887d3177c1f444498d9e0ae211fc435086e177c26e40fd99760bcc4a2405d80ba232c05d88d1086610e421a84370bda178422488af081a08fc07e88d70e2e106438688c503fa21ac22c86f70fce148c6c586a7114511666208559189903f602e88cb0bda1124457823f081a02ec46885e1087210dc3738555106a07f43b380fd10d508fe05d88d10b7216fc11f88d6887b10d421b85df09bd03f62b588a280bb1124457840d087a02ec46885dd01fa10e421b84590302064445483a90232235c37382050ab61b0c415805d0ece228a22cc449115e10f405d88d10bba03f423886e711ae1c5c08c8c4d039e2f7221ec43d115e112605d820311a110f605d88d101fa10e421a8449087a28ea224c0bb11a216fc46b83f301fa1fdc3b2840d0e2e362c29588a311a622a221ec0bb11a216fc46b83f30b721b0c36288a9081a1c5c00f83a90dfe19ec214441d8bc6252a07ec0fd10d510662eb823e866f02ec46842938472013a07ec0bb03fa234205dc41901fa107405d85e7128d03f620e80bb052608244ae8eb10cd2))) (q (q (ReplayFast.packedGroup 6 0x2b40b28f7b0ea22cec2cf85290cbe13fc234421d83ea0bcc200826f05761c4c1f187c715320c6410e82c7158e00d41e5865f09fe034c3b883b90786205c10f86690d2a116c09083ad17590106020814587be2c32020c04102890a2626c8b30828b051453e81f515f101062728713057610440b1855109f2197c27f80d30ee2087c056804103321534334828916860d24553428985e60ffc13783e3044e0a243b487751df60b1406b800104b607ac633454d8aae0eea10fc379013e087c38644f9806a0cb45a18aa702ca0d22272c5030f65026e38982bb0aa2026a229c0c708a504c6782859b0261138e046859103c1133606b838e899715dc0c1447d81ee27c4266446b8b22112c247445984661f84235442f88221dd43ea82c5046e20742178ea288a7027c2658453093200921e5c0e7157d0e3e2b2872b14050cb616c81f506590a1e10a82870c6a1f62196c7130cc20c4419d8694862b1d540ad875285b30cb40fa830b0e2619cc19d869282ff0aec02b89970b4605fa117c2fb044e0a541178d768497000c2568d9281770aec38980bb05b2092c1d286ab07950b1e54c838f05e60aec389821d158e0b1c1e18459158602ec18a445995320e3c10e8ac70e260bcc16383c3157e039c2f383190d4e11643348efb0eee1dec19e87810ebe02342c589131a5607ba22cc5ed05761c4c38488d90d8e0e9414186fb0aae0cee2828ab2858f09bc40b8669157e124c2f380e7058e3bec272877b067a1d34046858b09c61174246421d863228fc55f409b85761c4c102821d0cb2026c141432d8a9a13e419d83df0bf6090c38980d503ea2a641968ac3158e137c23e856484871c4c12143df83ea2a2a19dc4f905420f7c389832703ea185454c82f304de0e3c18c8ec70f463dec11c822718220cec5fd424388b2090a27cc4f90a9b07d453e44f989f20bcc30a44f9880213bc0fa8615157e2a2c073854c89df0aec38984f91e121b34277454d8e26058c56382bb073a137c3d187a70eea1cc477d86691d520eec36186cd0cb220141028ac289bb1b141cc81910aca39a4149446b87ca20921cac3e50e9e1a9c3dd4349968a0a1e3a78c95046508c6118839505ee1e8c76341af810200920b6c1f51595059e0b3816d004902ee2c2850d0175059656c80b9154d026e10a809a812705941438433069206bc3928eb11032155404986090673161c19e41af869206bc2e78eb110320ce45a741af835e0d264b881f313e506be2a683490dd2137440c8091035e07cc23585550a1225cc4b389650bca0d1c327877313a11536104897b03e627f226ec97503e627da219c28702ca10cc1898725013201741ae8f78895304e421bc437027510ce0b2828704121c94494856d0626141c40c8433148e290c52585e5110a20247bc86e70d8627cc2dc85cf07de291450b86bd02f21424351823302b61f8c69c87d50afa13442a6443382ca02440b282870412141c21985cf169d10ce26e85c90dce1c94494856d06263ac44428f790cd21b0c1f784330bca12a45268a071422286c249864f080e039c35288f710561d643e8855b03de151427144a98bca11ac2e486e70a121a8c2b984930afa1bdc2ae87e3105639ac39985230de62fbc2548cfa8ae727d45028757143113761898a59141a27f44048f790b9e0fbc52a8a21046632543aa446b87da0fac4f34437802611aa219ca0913f229443ab8a1c8863142421b42878112040a045c50908610226044816501162fb42c38a28811702240b28a310f3a179451a86e7145602444048a0f0b9e28bc2848433145a039c045876114060a1c51144339012173c51786a30dce28ac4f785cb13fe28b408b84930afa20aa044c08902050ce62aa8092811302240fa89f2811305940448d210866172404888090af6173c1ff83a106721a8c17b8b70867307d44fb4089811205920dec64f037a32ea044c3390f3a10cc04487190122058c2bd84dd0ae502263ce84330b920244404857b0b9e02241d080fc8b030bec6b341bd837a20ca2bec5e3138d0dae2f285710a120daa2bdc1f513d115ce0fa89ec886707d44fe433983ea279a0b2c2110f6615cc40c816485170e6411c8293086607ac19c416594921ecc1898a0b07d61b9c3608a1f0d4a0a2c08b8831106e1cb42bd8a27080a0e4c18c81650f1d15ee25082f114250a2e1f586e70d4a045c41588370e520a2c51384050632234c3c78a5704de1494509428b8d4a0a2c1378a130943102438d86730942015a145c11710661dbc1f5864f044e0a2a2b9c7b30626058452d41af93ce27a44b181af13f90a1e38c83110a0e02f414386948ad71a8c37945638ec20d1a2b0c215017906be0d789f481131b9c4ff8a051412281c24985e3127202220a2c713028915667048cd30956383a2aac555016e02d44f3455592c602e44b245138f22144a2a9c6c505c113e638982bb09f21546307855089df1b2410a828309dd154633883ba852f0c4c14b4145857619cc18581450cb21a322a4c2f10c6d128669f8099078e0df4173436d844e0db21b5c4a10aa90b365918aa8801f0c0c209836b04e20fd41758ce301d6003c110870105990a7e31c829e8313062436285508177175c44780ba8a830f1c37f45398a0a04da28bc5170a4a009a299c0eb01da0092293c71308dd14962f684168a2f145c0fe81f713e5) (ReplayFast.packedGroup 6 0x29c30883fb014a3bc2072c00909fe0c44163830b15f204042088163045e2d040738cfd02420de4072870e82031f1c096408987c60bbc326867b0d0a196c3298a2507760f4a02fc089001213fc1888101058e0e6c18582ef00be19fc021817d159a0ffc0d485cd14dd05f612c8411001213fc18882c7073600745698227045e019c0db84df0f4a1dac2a480ad06f2027c38883611de61b341be80a7118201ea053c09f1d4a114424b40438616002427f831101f60eb405383d115fa010a053c67f061613fc1888123049a029a02fc101062205f430a81630822002427f8311058e0e6c00e8ad3044e366c11781b709be1e943b58549015a0de4386837d00bd06de1cd830b05de100420d87a5105a394453e417d82020e6c18881b7025b002427f8311058e0eb46cd4101873600741888ad306160024177864d0cf61a1432d865307760a8420d87a50ed60404578836d16090406177830b0012196c342867b0ca60eec150864d021d022600e816c80f731dc12d8d7080cf0c2c1e8889b01f6366c638800302fa3634342867f097201546ca812109aa32ac125803e802b011c0ed400986260024094812d0242007407d831106163c1400a81d3073e010e1e884b911360a1c0be4015803a0024056831106160e3417781d301120eb420883b51e0a04a40968121002a019c33f816300be226c7d7870d0b5e176c0214067875a10441da801d03a60e3478280ad04b2022403d87110b5e176c033889b00870cf41bd8b110912230435e804306b6184405282a307b204045788aeb15de2bb437385c90926022a080c2271aa207ac67c4067803a02b40e980891e0a019c30a81010c9e2d1a03dc01d015a0e340e98089075a09641da837d0d9a01ea044cae71676135c57f822709be1ea42a4407b9e0a00740e98089067a164403d408991821af410e8af115b2100425b407b891a004c7414067866a089c5788ae715b217241f384011a95005600e831106163c14094867b0d0a01ec00a805e80170ad458b400985020c2c188800900160c2c188801d0112048c033867f161e088a033c1d3073e029c126806704b20914000861b0c1e089c35d8af1038e18ea053c987038e089c6ca81dd1ac90226005830b06220224177801d07a2226c099800d014e074e58683a10531029e1cf80a715e20a2457340a7844e36540018d9318e23634053805509aa00fa0bec17d000506de1138614814f12b43278cb7195e13545ad400b875a1044188800b0a0a1a24340812f02c61c3c75485ab0b460dfc1be83b500be03dc130866d0a7616540ed400b86160c440538009845a166c0058009036d029e1da80e1003a0c4418583ad0112029c09940e5801a017a053c38d05de0a640e980e50f2a029c1fd82a285332c745688b1915e603f458641d3806a074c1138af10513108456c4287844e071a10ec2271b9a35c467c81dd85820a220e9c003066a12b4653825b18b105be00586828203185401a8227066a193c0b640898622022408081ab0769005600a8faf0e150406219801d0112040434286870cf627c432682ef075a132420881630e1e16ac2d1816f011a021c09181d103ae00043f4853507f618544608ef1044e09b458e8b1915160b4c4ef416f803a0eb4080868702660a641fd8ef081130c440b78b530111071e56680e715d505f64178d8c82df071c0b7801d13e21a14343830b0cf601ec0be801501c20f420bec70f0e1616ac2d1817d011a021c3f4821d0a75071e00e86850d7a071c20881dc838f0c2c342867b0d0e1c2c070817d93e20a1a0b7c6850cf61a1c185817d003a27c403d81c7079a00541e880810246074c0b780ab093616c42d38ada838f27c43428687061619ec387870b0b56168c0e3821d8c5a3bd20e3c287011a074c370417d93e2007403d821d0c421c2c00e8287010e02040e3824503ba0e14191817c850f04cc25983d0843b104431081dd8f8e230470b41a18c720362020c1ab0995007600e84fb16a601020bfc5090fe21592077c0810a0a162c21140d583ba0764046859480af077c1a281da808300741fc877100ae010400e83110cc20fe43898b630342168c2eb899710322c845a08b4315f2039c1c78b45048603540568aa716422d0c3e3821d1619035615782b10c6a0f340774057803a10cc02083f900ae2a9c04d82bb09de1984188871316862c345b181a102c63c241438b4480af0c341c14041882a0cb200ec50305b20104590801d07ee1c4c12180d5168a2d0c1c780d71682039c57c830b00ae19cc058c17f0c8202c2175c505027107b632381d8808313bc00ec5030c2a140c00e82d916190076281804106920ccc16c8b210632139402087c707c60f2c185822703da175c3898541003907b61d6830b09ca01045538b3b01722c8420287c70c9a27c45f381ed04da007605d82eb003a2d121e5c4e500820b6419987c715f22c841ca80bb16890e5618c8a3f16810d2627f82058cbe1c4c15d82050ce21a2a199c09b00810b1e07b89c8858b03ac3f9428985122c0a0b4c32302d2336a117c59b102501062818040843b0c641ca4041828a01043e38713043a08bc5a18af9154e2c84237831908b22d12117c21d008207d438987c714fa0c2c2378057075a08ba10ec3e300821f1c272826f043a2d0c5538b210d4e171c0ad840506320ccc1ca877f0f0e)) (q (ReplayFast.packedGroup 6 0x5042fa85f314c6008453b826f080e2a840168a8107c602ec06b8101044e0bc40698aa90dce0e7c3b386a505c20f0441586c3062e0c643ac8775151e06dc16184110381034e27f865f05761dc406982050e260f0c1dc821f024236220a0c203005a0b1c5404021840613fc531802d15020c2c3398141087a2aa43b386a5106220cc396876f067a008405683e3044e0e7c19883bd15f60a420b4c19502d1055654d88071529050632f87130d2102ee2cc820303ee2a840168155040607dc1758a7705322adc2de85ef0c2a09bc20388ab0bc20ac41f180e70926026c55482cd0dce00c44158f7b0282156a04dc1f70176026c1518a8f06320e4c678429983ee0ac42f7861505822a842fa8a9d0202039c2c8822719e507960f2829882ab080c0fb828904060bac0fb8a7715460b2455b815505b10bae18582e985ae0cf216cc2d903d62a8216cc4070bde185413781f70bc200b415883e3101a203c3e8882d059a1c4c55084e70926039c5de84e11ef615f433483190546096454741eb8bbe07aa16bc08d05d50b26101802d0bde185415881f7154613fc5508a9d02020234113813906161a9c53b80e719fa0b5c67c42c794c613fc0808b30858313fc15885ef0c2a274c59842b1840607dc54042a383ee080c55242998baa16dc24c814c84f3086c549424994f217744c080231325016e2c8805a845f18fc7c7421d8bba008c54d421b8aea0e4c2a941198ade1c7a016c02d0232086c10e81fd049108762f78b730f65086e2dd85c103fa27da08cc02d040604642fe821b00590466567811902a9086e1df843c821b05c427140c78bea0062022c3dd0b0100b60fb81fd040602c44f780b1040607dc0168aa90bde18541f58599064e0114117814904de0bc40638aa302e2043454783a709c60cf20f0c7590eea26ec7bd410d840607dc058802d155217bc30a83eb064e0114117814904de0bc40638aa30aea08e41cc81910d8a013c13a878d0d4220b419e82cd04362ada063c575080e1b9c2f087cd09ba1424045882b106a2a3c3b183a7085e35142698aa0808b02c401685ef0c2a080c0fb8aa90b32104c339830b058a031c0b8810d0ada1abc2fa8a9d03260a642f6850d086a0234282802503c209440228018821b02c42f78615040607dc0168aa90b320c2c2098673058a031c55083e9156e13fc05582a3063e2a940ca8a8f07321b1413a86a1043a073c086427590422cb2063c20303ee2a842cc830b0512031c1f48a8f156e0c741d3851f09fe02ac0b38195153a02340ec40c783ee080c1f5859915460a243e683e910562adc3ea84ff015615940c98aa4816317f40c640ab815606e407680c7121e0092016c119040607dc01683bf154500b608c802d03ee080c058822f09de2a3c1c780e7154102c608c802d03ee080c2cc83f709de0c2c54784cd016100b608c81f704060c9c01685271549046608c83ab031909562da8278816319cc38980b1167109467b1848c84573d8c1158f3e808b0d0c02240c39c0e324c12a8df2815709d40758499018602aa115c6410acd05ce12882b10ad105ae0b9822b06a504362ea851102d60874086853a8563097c128410d821a14b41a84269821a0dd429d426584ca09a4263426584ca322a150c563036d06360c68026849316fc2e089fc846b0fbc11a424383fa07dc4fc41b9827204dc04080c6829305242fe81b883bf021c0d740118022077a0dcc149031b2c2c5834149840600b61588203005904f60a48248805b0a84143818d040207dc4c285ef0a2e06e45208aa90b0a05c40168a8f027a1854188850d032617b421a8221097a2a7209ec6e703ee22ac54f840704de32ec1f5882b1ef60c6c5508031997620cc397882b0fa21d6432780e709ce0fa4634813d036e00c4233418d8542145c1438b0903ee2adc4558aa3048604fc5548a8f15421b9c20e880d0eb206dc0c683c88543080c15082b183ee2a92157c26f05e235ca150c287040607dc55082431552166427f85ef0f66080c0fb813f151e0a8c10c8aa3054213a2151c5ed032614342ea81710b0a3a1c21a814d08a6079402942a187d609bc37384070af21f34351882b10621d647bd8731036e0d641af429982e21614016421989fe0324188802104310a262bc8aa2850f08bc0fb8a7284ff1c6c21f424b87520fc2010c08d004108be290822f084e092a12dc71b1385092e0fb820112fd08be10181f714ed023e3e2826f08060bc404740cf82e6033a111c4f70d29086606486630432072210ec31f02d6052c7c241eb89ce17da0eec0371ded074e27f80c90cc60b240e441c78b9a1b9c1f180b9028a32ec41588351ef61cd4195415f8632100c236815e836f101c59f412d86320f8c3d2812d0f02221a0bec8d30e7a23320a6c5d5097d051632780b90da632ea096c6e70f461e947bd882d04fd040627f89d281cb1c6c3398b390826270c7bc83c719c63cec17340a7810e07440a6408993e21a32042cf0508f901ee40386a902b60bb2004c3130011019e1cf8cea80bf000c4f882e8801300240a240438b8a022a004c30b001213fc188801d00be2b6457c8b47044e0f8c13786e7080e0224163800301ca19fc1cf80430d4a104412c83c1045e0c5c03383b500f61c141bc8b410242066407388010716226c677407b88220d8438886cd06fa021403d86bd0d76) (ReplayFast.packedGroup 6 0x62c55c402f805e00440b6817b83ea2b1a0b6c1f517da164c558402f802205ec017816d005e05ec0fa8bed0b262ad2017c18903ea00440c78a6f00220f6c0cb802f1586010c10c8abf09262aea0cbc011067500be008840103a60b4c3b381a910561ca44698a990022065c01782f714f9065e0088ab2831f1c640c6c0e90679062e27e842a831307d40c4417d862205f20c4c01115161c640748a8282fb088409d417b80221e7400e417380222b6439f8b4682d7004459a415d8bda104c15c82e704ee0e920a9c01115b2089c586413180220e841cf8b0c81d3164c074412387fa048a021c5e50dce010a097c1cd02f60a32096ca030fbe0d92091c3e7025a106a090c5711d96048206dc01101ba036c58140ef8ae20482076c0111681007e3908019803e0eac32b4011802217bc07680190f6503b60088598804739443be882a80231c6c206801100320c4c0118243013210b40b1835c81930ec404c4011960e2064008401f939e0c3c1e6801e818b144c05dc391066d0226043812f02460222058c31904de089c11c839117c20f02018c3e3044e00c2042c3e30175012e116816f026100c618c83910629009e20882bb0e1e15341dd85a30cb21be2011c1fd0032008c01380b10a15008e0118019004e2cf4189871b01320e34025857500620a7417040318032008c29f8027167a1c6c19381d3009600c42ea831301320e34206857505c21b0c385870d0ce216b4011808502e62d2c132404b83ee27f2018c3270bde1af455585970d4a38aa011c0190046145c1214023803206340fb81fd018a00c42f089eb0096008a062c503004f00640134023804627f2025c9f309ce27d200cc1f7003100be2078271060602340b4802f026a0b9411e8220805f02342c881690a66113c24740218bda3c9200cc01106220cf4282808d027603242f78019103200d200cc01106220cf4282808d0276031406088190b7a0b5c00c8271001e19cc07683d502ba054c10185e115422a042738023154a162c2248197045500660088311067a1414046813b018220642de82d70f2a03e402582030bc22a8427384c100321c4c0a9802f150200841a084a50b222a8a017c327004600bc0778aa482bb1c4c00f41378622198c10c80c909fe03dc75281370276126441c415384062aa207bc663039203dc0648304829b07940a641498aee06220a2c5d508a5039618480e480f70f9403d412587d60512090c5c50861046620182ae8203196c11140f783a60402069c3090941031e35b816a80b718642a84031898a024a016c28715e500861938148803f0fe4222401b83c6006a008c0110232007a008c1f7004200b408c80d3002208042df86e9107a03dc4c4898b1056139c3ac824905a2149402e897f130606dc0c580308023034c1f585bf0dd20464008833d0b220084016805b09ee06cc32d865310561ca438d826305a215d410080c70d4a234c71589830752153433d809881a7034c08cc011067a00841898505023203940994119811a11aa07bc7671301034e010802d0402048406980c6818703dc13089f11e0a1bb2008c011018607dc53540c38186004400f40c38af20044092802d0d7a0084189802d02321a9c206871b138610fc71580e503ae129c061411983ee297a00fc20103ee25f2008c2010022007c0fb898c803f08040168021002206bc0c7801f0b161af42bc89b90e3638aa071c71b0a55007e0d7801105a215bc2ee801f024206643548807041a20c441981150e5a1dbc071401f8a1215bc2ee85bb005a031c09086e70d52201c08c820d105620c441a815b02a605743ea87e7107a148c0be855b003e262a0d7c2010022066401081f701a7262c1f1872107e61e5c2958f7912fe03d44c182ef04de039c5de80d2833300b4063418f80221eba0aac227073e366a090c20103ee264a063c20103ee2602008c021062604842b6802d067a023428282d7027600441d482511e0a031a008c08d00222da2099c08d0a0a10dc16b4121804204842f6840d02661c6c4e1870d071a1b0c17081210bda0084206871b0e1a1b0c4e1838d026616fc01682750d4607dc5434133824a00b401081210d7a103409983130a4a1c6c02e89c3094e055435381f71589055671581d7018504ce0fb8a8c824305540fb8021024a00b4099871b087e04841f48279157904865648ac502422a6a0bec6e70d460daa0aac1f7005a0084092813302aa2b14560821b04fe2a520aac02d0042049409986a702aa2b240be827f152d05f66c888310e5a026a0aac02d00420494099827f024214242ee86a707c62b3c54d821d02aa22943738119011620ac418815302ba1f543f38523003e09e2099c1f7026505061c6825a82672a345438a8907d61f3441587d50e36159421f8a7e824f06640ec41258a060082071c39f044e0bf4071401f892a13442a7818f003e1ec475e41218d4e0e4c0be40bb84de0bc4069409b87c6089c6a940899a5a06bc099402183ee16641018021153e298c05d80d701122aa4166882b10661f443978aa10c9e16f427383e908ce31a42b68a9d08ba110c45840898406008454f8a63005a2a0405d80d70e26026c551828915421a9c2de80d709ce07ac40688110fa21cc42308669005a02241cf81271c1e1b9436184c8811300b404482270006049413240d386320e4424e40218406)))) (q (q (ReplayFast.packedGroup 6 0xc43a4821c8063103438d85ed08de280438682890cd21b0c062401980320b7400c815f048609b40e38313084e0794018821d01361e4c3af8a0301ae0b5c51c409b91a6090a018c01904da071c0af842700621db438d809b0d8610340d3409b83ca090c40c81bd044e0e4c18c83e301661e343c0809b065e1a84161814f0b0a14347c28287014e02e413f40a7903206f42a480a68167090c05d80a781ca0a22018c01904da071c121815f084e079440c81bd04b6089c202839306320f8c189872d042e026c19786a10586053c2c2850d047e14dc2d184350e36029c05d836706d200c4144823703020b5c3a382471479029e36a8dc680630e4c18c80bb06d20a240c08d3f01d6076c1e280a6803309b400e8ee106761c8400c801d1dc21d2c00e81c1167a09e41f98721053a08041f181890166089c018823d0bae363c37e864d0d42354c3c2876f13a20b9a19dc01d10a906ce05a80b3036509b6026801d03e209fa017c3190782026c136802f0efd099635185711af908b60f886a50d4e2b1205bc39f074607f201dc22d1e0a00ec09d40b3816609e405c8188816702dc059819683ef12ac3dc881b04c9055e0ab81f6816b02d405b80de82a3146c0a8433783f62a8219ac47b1ad508a61ff8174819f0fd411480ce866707ec0f88a9e865b10040bac5c502e90a5e2008407025506be07380ec819325b40644159837a00740e041498d46171423140df81be1c640d740df81be279c0a481ae81bf037c0fd8a6281bf05644f381af01be173c0fc880912f9037e06f89e702b306bc392814981d2299206fc1af0e4a29ac0fc897d0a0e037c53680f114c9037e0d780df1abe299a06fca690bc614240d7820914e21a8c2e286e71d6219a40488a5d0e4a124c29783870fa61fbc0ac80df0292297c4be829714c10c0e1848302865707cc12843238216000a18fc1f3031d0c6e0f981ae862f07cc0d78227031d0c5636186c50cd2188c0bb430d83e6065a182c1f302d90c0e189805980b20a62176c1d11e910bae247833c85cf1e5c14c42e58ae208aa170c62f0d290b7610682d983ea09fa166c3990491029e0e580a6848b0f846a54081810209120a8c1510ff609da164c5eb054d0046008887c80130044004401d80220072049c011012505960088164807f004401f42c7802220ba0c2c01103090b0e00888c0858300443e342b180221472157c0110f050a8e0088a0a853b00444de4299802226b2148c01115990a360088a1285130044582428780222d5a13fc011159509e600889d684ef00442bf4265802213ca131c01109e109860088af484a3004454c424980222c82121c011165508f600889dc84570044529422580222c9a111c011168508860088ac6843f00445a2421d80222d8210dc011146508360088b46840b004459d420380222b42100c011136d07f60088a1e83ef004458d41eb80222c320f2c0111639078e0088a56839b004451341c9802227ea0e3c01114b50706008899e837b004457841b380222b9a0d7c01114dd06660088aa6832f004455d418f80222a2a0c5c01115850626008899082f700445ad416d80222afa0afc01113c904ce0088afe825b004453e412b80222be2087c1fb014903f638c816281871b2c22340a5955202940f88a34814b00445a38bed0b262cda045c01112d101660088936808f004400b8aa7008e2b6457c801d168e1b9c5a28b0d00b22c843e3812a80b3004400b8b4108222be4553804715b209bc00e83fb080e2d1c3738b0d07ca2d1400480590c3219c436687111ca2071c2d7882b10622cec3ac8f7b0fce13fc0db8317046606041c483d71686030c052822502a6000409d40598022005c00e8aa7008e0fec02c8b3b00222c3400e8b470d4a011c56c83e5168a022c5a1823302b611fa045c01109fe2d042088b0d003a2d1c3528af915b209bc20386e7001205a40dc8f8f0262054c025808b05e20f045f1800309aa0c5c16e8d828117004456c8af90012054c025882280b3004400b8aa7008e002424f813302d5011e0088af9161a2d140238b210f8e0e52023c011168a2d04586801d168e1a942f285cd0dce0024728882b0eb206dc0e98b3b0926011c2ad861b0c1e19c436685450a8e1aec2488fa31c41011e0088b41003a2d1c2e686e7168a2c342498047168608cc2be87e2808f0044586801d168e1a9424f800902d205ac04685910a0a0b5c0be8f8f00da0f3c21c8487008e03ca017c1910eb21ca40964017802201640bd8059005e17ac00b81f50bd62a24564840102da0bcc0488a7a80b300bc045818900b207d4008839d0012007456586a5080219cc17d8b71021e0b4c32684ff0d1d0166008839d003a016407e81f500222b2c54c8a7d0dce04ae362819102bd016620081f500220e745658ac300b229f207ec0110822100413d801d07f607d4008839d003a0f7413d8acb14fa1b9c35280fd05e609bc26f8abb021e1e8c3d284ff0c9a3dec3b58781062e095475280ad0255062600883de811700bc0fa808b0bd61c6400b80e91569022e045839d01221c645f688090ada16e43b38863106e1b0c36287ad017a137c53a406f80de2e92045c5eb011607d400b8a8c811707d437486e70bd60f7428380910e3220246af85e5085629cc2dc8a850d7a2a1c04581bd0d46128c713416d873a06a45b785c91582) (q (ReplayFast.packedGroup 6 0x1c9401481650a020c3c184860701e23c0c2dc8177011226a44d389a5135e265428485e30d4602ca044c1770126061c0f88993131626244c68509040d01b6189806700321c9428087fe80cf02246af805f86260c241878089011a0c9c047805f00da0ea404b80f501b6019a02fc08d064e0224187805f00db027c4e9405f861e0224181808b011a025c1848313064e026c120806d0986200c02f809f89ee0cf204dc31b0d4a0f9c19584030161025e0468227061e0c6a047c3130421023618982110bfa0c7a045c089167a026a044c08d0e4a0c3c04480b5062603440478c5f061e022c046859b13b20c3c2cd8725046a133c3098313012e140407880ca8117022c1878089016a0c4c068808d0e4a32f2046c2ef061e022404583130e360844182831b02aa04bc04d408b81161c940c6808c811f1c9403e833d01d2024a045c1f901260c3c045831681130224046c1f90125022618681650679021e287834f028e0b6a042c24d010900c600e82d8801300c41858401010e10540048311047a00d2018c009003a0c4407d8313061607fc102844d0062193c65d88330ede0892043c3110626113420080fb02b2056c177817480130c4c00e800904fe07d4052400986261ecc189830b02b60bbc004832d02550026004815b05de08a2004c31302b60c4422681990012092407680e7011d00260ad8311062600c40048087029e04fc10f81210f99021e004831106260c2c0ad851505de03fc0dc831d074e101c0ba8087043e064c0ce81d903da04a41e38088810f056c188831300620bbc00484ff011a14542e2830b01fe06e41d3840702ea1f34419876f10621f9c35181990a1203bc2b8852303ce110c4e8864d010e049c04f41b984920ffc0dc40ff811a0c44189803102b60bbc10e87cd01fe20aa10ec40306ae17141018b64811b0c44189815b05de08a4226408782b614540048311025221740468087013e38ec1a8415b843a0c4c0ad8222843b0c44189821d061600d414b8615047b007416e8239806232ec3278833106e1dbc3d68045044b04ac07589d0843b0c4c3d9821b88320cf2109c3ed07d6037a105c44d040a03ac147420387420b320d0c6970341075e14f870e83a30cf40e881d710f5074603b83a9067a02345ae410984be04220dcc261044a06be17b817480ef01dc070801882b707d40c5415789fe06e207fc775035e046203bc25d01f6082c1c68819075601dc17e8203003e0f9c35280ff10621cb412f888681ff20641018e5101bd01de1d588190b3603ec109815701fe00dc77b807702b6034207fc8190b3603ec654811501fe02e402f8ce909ee394a0abc0fb075620642cd8213041607441848303049a08e4692821b194e03fc0f38156843703ec01b8ef700ee034467384f70645084e1d58819062d082e1958018841310545ae417f8bca05fa0aec67302b9081e2f382a08403030412e4017882a005a013c713004d07fe05289c4818717b406141e5880e0a2a0eec5c306d505ce0ff820905a1057e0f5824904461d0c0cc40bb8b8a17340c540a780323964109408b8bfa02ec07d815f0bfa022c053817306c6082c0b641cb825a0bdc0cc41c19dca07ec0f889848367190c16541a7803a1c8c275419f803a057a02cc059051102de1d881790d7a0b0c05b80111a6d06261d183a10732288a0afc6e9003e057c21d820682bf1d2c5ae415b89ee1e8400141579032166c00c80df031e089c0ab8689084a000c1cf811519d6077465541579032037c0c7822707c60c0c137859b00320bbc0aa827f0dce055c20483a9080e056c00181150a921da43ac87751ef60aac0c0819d03de1794168415b8606206406f815707520adc19e82bf09060c1a0abc18f044e166c15b824d018a35d20aac6e907e614ac00f414b9abe024a099c5a51699004600881c903fa056c11540118022055c0c7400b8016094a08bc1f1154901c608b837b026605542f68071027a052c0cf4155822e17b406183708267045c2f6837b00e2072c09980e30abe0ae2099ce8b08ca0cf208bcfa306e6038e246833c81671b9c2498d4d022d016602c812d0b9a206414880e304c20c6419380b306061a941f3871b044e11c4326864f026613fc34a40e386061c6c09689b103e20a32060c81906350216188813b027203043ca401981c60064071829d080a08445ae81890dce0fb40af8399034e0eac10086a5081a021414c830306020704113802f0a4a05da042c3190dce02140e0860b05de39440aa882a834f0a740d389cd0401069e04c83030dce02143de81c082bf1c6c5ae415584720e6439482ad062a25aa071cb5d081208441d481a7038206cc0af80e307de0552071cb5d01c608420d9c3f31429069e5ae824b0421055638d82010d4a09ec100839f05c605520b2c72501d103ae0b28204818b094411c812c80630f841f5844c803f09b400c8031003e07240498b3d0416086a00fc03100320314075801f04ba0062075c25d063603ac0d380b901f6034439083f3122a0bf418b8ca8834f03ac07d80d10172069c12e40bb817611320d3c72107e60c0c48a831b062e2e340f98251010a063a075c5fd04b9031600c8031167a097205dc20b01bd02e607d81b2816709841c9802c814f08141058196813707cc13f403184da071c00c808b0bfa00640f2824301160e640bd8819037a) (ReplayFast.packedGroup 6 0x4b417d831d074e147c200819f0892002413f867307420a040b681751bf237dc0c584d5021a3a4c6fa4055803606641d0801b03320bcc137802d04a21044027818f033e09fc37383dd09be1e8c0b685e701ce1ecc1d38058809f00b4128801b033201540968449009e082202ac01b0f66006c0cc82f307fe00b41288209064e006c0cc801d002e09fc15e80bb0351013e193801b0332005c022402d86ae007c00d8199005a01160fd81c8805b00b4110801b03320e5c0c886c500aa00641fe82fb008a1e8c3ac87750e52280c0f2804f01ae04b411b8094805b00b400d8199072e0ff42b68585031602ec5b2814905e61b0c22a812c805b006c0cc839707fa00b40cb82d30c9e0bec122402d803606641cb83fd05f605d4016818b031e05c428685ed032610d40a6405580360972016c6a50245006e036881901be0154360801b005a04b202ac40d003604b402a801910321c6c06f82f5094e03146ee401b80c2006c03082b70606102c1f38213031e003c0534061856e0c0c0b0827e8037006c40c80de801b003400c401b856e0c0c2058061039239640c786a500aa09441c984050dce0adc181840b044e00bc00d406183560adc181840b00aa1c6c0644059880e078202ac06d00b2034c096881901be1b6c016c055032e13fc01640599032034c00c816d01ba1c6c06f806d025a03d417a8d0c807701b404e402d831e002413d803b00590156096826f003a09fc24f827b042612c40b6871b081a1d6400e827f0dce00240db84071ef625b40c7831904a2058c21f8221030e024a028c02b0679004635e801102f234ea026c71b12d9000603686db103201340e381e303fa1a940e482df10621f9c119822b03fa0a8c0498227123e0144036800080a30bc4069828c809b2cf4049402d85e200b2006c33d01f60064006825c807f1c841f98428801b019c40c8019001a02e4068871b19a100b61138000805700e4033802d0a0a140427b802b0d82006418288190e36006404c83a9003e08041868317025d00e6282850116b900de16981a8805b1404282800d003100ae026809280371494110400d801a0bf406040158ac219bc257400d84ba0bfc04881f305f229da001c0590059000619e8015000631bc0068d7f0386000200ac00318de00346bf805100aa35046bd86d700350006001800d1afe1b8c36b8d771b0e01d40068d7f0dae361c36e8d850002000c6378d7b0916038c00a802b00f9006e0398d868007000c0068d7f00c600dc00d800d1afe1b7436b8d851e7a361a01bc003001a35fc0e28d76800700346bf80890072350419e801b08ea35ec0328003001a35fc0e880710126358c24f8061006e362436b87031b0d00e619e801b08ea35ec0008065001a35fc11d86dd0f8636143fe863304ee1b5c28a8d87007e2d643c4401b801a35fc19e80790dba36146c486d71b0e1b8c6bb80011af2050c6a0807f1a4e0d1437a81d100d20cfc176853d034e107c1d88ef501a618440da803901262d2400d407f8362054203cc065067a00342424065801a35fc04481d1013e024c0068d7f00ca1b5c6c3837f036a3502032c1d1013e024c0068d7f0dba0ec46c2834500c706fc69340018a7e00346bf833d0aee362403c86d70dba1b8c6c38d851aee018c0e88fa71ac61c0c049849f09ea000c000822f1af6018401b40638a7e00346bf86d71b0e1b8c6bb80790aee0cf42b880630456024c22585d500ca35042a18d7b0c7e11e4129406580ca0dfc0d28ea1041d01e60068d7f0a7e1b5c36e86e31b0e36146bb8fa709d901d63f684ec80c700346bf853f0dba1b8c6c28d771f4e07442764015867a01e40068d7f00ea00542a18d41059e13b200ac07500c635e422e8079001a35fc03f80e309da1b7427a82cf002a3612044c6e31aed01fe0d5805500c635e403a807d1b0a003436e8d7e80fb00346bf8633007e145413b87f91d8a3c7201fc697007e1e2203ac00d1afe1b5c6c34063801a117403c8443091500fe0cf86be805713d4049400d9b120cf4006848318de00ac03e80fb04d635dc27684771af613dc049858b039e0ca46a081050a9633a41548d8680570cf40068505001a022c00c400d807e31bc19e802b0b0e000c0068ce9020e0b1c6bd8fa309d9003600680631af5003601f84ed001a360c637833d0056164c0018055006e135424f8edd012602243e04063807e13b419e802b0b0e3e8a01fc33d0056161c00084811af2164c0018063195207dc0318115195100de6c184d5007d00ae19e80371af611ec01584ed03663d8c44d807508923a0a01bc02b1af2000c22e82cb00fe00040468ca9006e047c5ae88191ded023608a81f680ff00ac22e82cb1af2000c03f8ce9011a042c00c408d81f60b1a03fc33d0b1614fc0318ca90f7232c43d880611d8a358c22f800d09aa360a015c33d090211cc6bd802b00fe023c637800319d2041c163407f867a120463784731af6015429f8f1d0f821c9c2c180031b061354347826304fa0444654402b80560cf42408c6f08e6165c159852d012606ec693402b867a120463784731af6015400181ab0b2202340ea8d27023600ac00c807f02721ce47628edd09aa360c047c00d09d902366bb86d90dbe36246c38d850e063ce4347408b8bfe3622044c72700fa098a036c33d00cf0c4c03380190bd601b418980670032))) (q (q (ReplayFast.packedGroup 6 0x11e0b98000808704cc000404181e20002014c029000100fe0898000807b2214000403b854e000201cc0bd000100de4138000806b357c00040319d620002016c587000100962c9800080471c6400040218c12000200fc6010001006e2e880008033002419a806f0271003e2f58000801b0244000400b86de0002001c0bf0fb6099a000c001001a0064005800f0e3605040118003140206140d183b11ab9000e011800b00020034007801b003e00dc33980031032136c137802d039a00840fe4023801a0064585800f8f66002e00d800d0032002c10d800e80430fb43738022801f003400c80510012003c072881901c212a2007c00f0002007c2e6800d0032002c0108249058207ac20283190f9239440a7882b0eb21ca4469821f0bda1614012818106d21b0c15c806702550096006801901c2076a007c021001a00642fe8001049201440058171004a003c0958031043e17b40c9850d0b0a10d4070817c8063003400c80ed01ce179c0c886c514061d743b08217009e0e3414940258042003400c85fd040a0004124801f0012113465d882b0eb2009410f8a0301ae0ba2012c00d003217f4010844d000209242028205001605c400f80090bda064c2868585086a08e4209867301860b141528f3f004a031c0ae40018086003400c871b00ba0002017c06d02c1009e05480a31cf90076317803c802f070404940118b26052a006c1f30035002e006800b0012004400b83b7003a006c0fa820300c9007600880090db6010a00bc0171616004200bc38d00160034021801b03ea0192008c00b0dd2003400b82c30b2e00c40084017803a002c0068017004e096c10980090dce010c0238223043e07ac22681530582092420986a9080a00ba013c0e1003a002400586e905861af4013840d0e3610fc072804b094e03ca013c0430759007640c800d004e00c42cb801d0346061415883b31ab100c602082e50305009e00e800b0dce003440c801b0176086401a81f50492088c10f80ed092605fa00ec8190085002e00f800b0076010a005c03100162064106400b80a2007c00e8031055e002c0de820d00da1b6c16186bd01a600640bd80dd051203d417a8d0a8017104402d8019001a0aec013833d0072197c32c82830cf60854192870d0b561a7c0058597007e097201cc69500be010a00ec00d0062007400f820d055e000621f802d00010036006801f02c60abc018c0310411003600d804d001a01245ae800900861ecc0c986a30072003c028808501c205f40cd833d0b16015c1a080f28073013402481f50d46010c124800d0f66064c5ae85cd089a00e409587c510561dd4226826f00120bc408c820b01ae055a033c1b701d900e6026804903ea1a8c00687b303262d7400480430b9a17b433982b908260b1436181df0406002413a856d02d600e4347813b04fa0baa026c04903ea088a024c00d081a01b4026400d8dd2019c2f680af097601a4006805d016e17b420b805d0e3601b420686bd058620644e1804900ee012c07940698e3601b4080833c80cf010c160801b03ea057a032c2230492087c362826480c301b440a40458d2601bc165400980c20114004831300c707ec08b400980122fb419c8008808b01140fd8060808b01840f88063030e0c2c004850703560c4c07d805514ee142402288271abe07fc103833280c72ccc004406180121c6400482c901260184476800880c32fb4004405983ae1c3202ac1f103f62a8a022ca91066d010e00d81f516ba010c0f587b3003a0834004801b1ca220d439a8045008e09640b182bd0ce219f4111874f015a04ec09881d10102033403d4045803a08340f58e5110621f9c39686a507da00242088449050219cc10f8131058a08cc111816903be0114226815306620ef409280ab04090116004827119c605f2021c043001e11343d983a7063a147c09f801b001210441408673058a059c02a882b106620d43978735008a00240558169032a0352022c44d0036007410685cd07da1b9c10280eb0c9e07a407684b50089015600e820d0a321f1465d864d044608140b48144809f00741068137040a0d1c2848045808a088a021c7b30036010c076812b027e087c2f283a7003a08341f686e70822039c09b844d04de13fc178805910560b7c28c87c50d421934111845702e2175413440438036007410683ed0f6604fc10f820501da124c0218223074e0116086833c806f007400c402d83e2006a010c1f50037006c3d9816d006e011401680df001e04b4073802108220fd400d81990802007413f8009074e013c0d781cb0316341c6098169019e01ac1398530809f006c1d08198806f006c3d9801b0332011400b818f0802007413f802d01be013c0e981cb006d013e22480218036066402281fb0392002401680df0042072c13884130ce6003c15280c3002d008600d81990802011400e827f005a037c010812d01ee003c01b818e8043006c0cc8401008a007413f83e104a20e5c20d87a30eb205d40c5804f02da07ec0e480e7050a280c36180210441013e022801d04fe00b406f801b033205b40fd81c9030204dc1698009009e035c07384410259013e022801d003609440b685e70332100413f83e1005a037c0f782310eb604b44168767001e063a022c01b16b900b600d8199008a006c0cc804f031e00b41288b5d00aa) (ReplayFast.packedGroup 4 0x18c08785c30dce084c08e856b0d4620c441a87e703b9002e0048693059600dc0098ba48003005c004800f0046009c0168007005200340158025002a0ecc018866f0ce20364190802f00160f0c02d8699000204e4326800502de0114029835a8003008c012800707660624006802b1d92020c01980f9023e00040088559066500ce011800f001a0d5401280070766002400b8035006602fa01ac0090a7100be018866f0ce2036419080170046003c00a8025000e0ecc013802d0c9a00140158707034200d41fa802e806f00240228134806b003c02c829b05a900c6011800900561a4a017c035006e199a00ec009003a0ddc13e802182de04d2003c03b0046003c0148017007a00bc026840d006201b4006802b004a00840208035139e012c4b68011008e3bac0688179052a0dfc07a8c991372001c486403b804601b401e802b004200b401880a1005e005c007803b1dd60a5412d837f06fa18c40128029081a25b40bc8011009a015c0848257035a355a027c025009d005e01a802b00461a54004806d004a005a013c02b004d014615a837704a500960288025004d016e1a6808680af08b40f88a870d462a32012c0250679013e0e08102809b18b43c4402780460082000c0270001012e0308000809303f400040118022000200ac0150001)) (q (ReplayFast.packedGroup 3 0x240038017001a001401c83af06aa000a002c009004600ac34986710696005c3268005001e0004003800d0e0e004400d865b0cc6197c127838107f61a7412a40118022008c0048017001e00a4006802b00261204317827d00420d6a009c011004a00ac0068023002e001c00080090d2619c4016800900320b2c3ed8b4b076a02fa008c009004600ac3498671001e0004003801700520034012803f003e010c00e805105d6012409e87db075e02fa000c0010017001c02740018046005c00086310c1e00340158027005a002408082e10cba002c5a58659004a024c0078023001200b400380170c9a00a4015833300aa) (ReplayFast.packedGroup 0 0x33d00160094011800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26423 : (runProg 6 (evenMask 217) (s26423,get4 s26423 0) p26423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h78 h79 h80 h103 h120 h124 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u51 := (R u60 (R u52 (R u20 Z2637 20) 52) 60)
  have u50 := (R u60 (R u52 (R u20 Z2643 20) 52) 60)
  have u56 := (R u60 (R u52 (R u20 Z2646 20) 52) 60)
  have u36 := (R u60 (R u52 (R u20 Z2648 20) 52) 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s26423 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 (R u15 Z786 15) 16),(R Z4956 u36 36),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6410,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2482,Z7679,Z2482,Z2482⟩⟩,⟨⟨Z172,(R Z4084 u36 36),Z172,Z172⟩,⟨Z1107,(R Z5116 u78 78),Z1107,Z1107⟩,⟨Z1859,Z6815,Z1859,Z1859⟩,(R u120 Z2876 120)⟩,⟨⟨Z356,Z4442,Z356,Z356⟩,⟨Z1229,(R Z5560 u103 103),Z1229,Z1229⟩,⟨(R u120 Z2073 120),Z7096,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R Z3209 u125 125)⟩,⟨⟨Z512,(R Z4755 u78 78),Z512,Z512⟩,⟨Z1401,Z6018,Z1401,Z1401⟩,⟨Z2269,Z7507,Z2269,Z2269⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4989,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1643,Z6482,Z1643,Z1643⟩,⟨(R u113 Z2515 113),Z7794,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4138 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1134,(R (R Z5140 u78 78) u103 103),Z1134,Z1134⟩,⟨Z1925,(R Z6900 u64 64),Z1925,Z1925⟩,Z2946⟩,⟨⟨Z382,Z4535,Z382,Z382⟩,⟨(R u93 Z1287 93),Z5658,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z7174,Z2156,Z2156⟩,(R u120 Z3305 120)⟩,⟨⟨(R Z560 u79 79),Z4815,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6106,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7524,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3979 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z983 u84 84),(R Z5019 u36 36),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6599 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2616 113)⟩,⟨⟨Z276,(R (R Z4160 u78 78) u103 103),Z276,Z276⟩,⟨Z1167,(R Z5172 u78 78),Z1167,Z1167⟩,⟨Z1967,Z6960,Z1967,Z1967⟩,(R Z2998 u124 124)⟩,⟨⟨(R u1 Z426 1),Z4604,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1347,(R Z5727 u103 103),Z1347,Z1347⟩,⟨Z2197,Z7308,Z2197,Z2197⟩,Z3375⟩,⟨⟨Z580,Z4853,Z580,Z580⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6178,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2333 45),(R Z7545 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1003 20),(R Z5090 u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1788 u36 36) u51 51),Z6734,(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,(R u120 Z2775 120)⟩,⟨⟨(R u15 Z314 15),(R Z4330 u36 36),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1192,(R Z5473 u103 103),Z1192,Z1192⟩,⟨Z2001,Z7039,Z2001,Z2001⟩,(R u60 Z3068 60)⟩,⟨⟨Z481,Z4704,Z481,Z481⟩,⟨Z1377,Z5855,Z1377,Z1377⟩,⟨Z2236,Z7395,Z2236,Z2236⟩,Z3467⟩,⟨⟨(R Z617 u80 80),Z4889,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1504 29),Z6351,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z7587 u64 64),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z790 16),Z4960,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1580 93),Z6430,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2486 u80 80),(R Z7696 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z180,Z4095,Z180,Z180⟩,⟨Z1116,(R Z5121 u78 78),Z1116,Z1116⟩,⟨(R Z1867 u116 116),Z6826,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u120 Z2886 120)⟩,⟨⟨(R u16 Z361 16),Z4463,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u120 Z1236 120),Z5593,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u45 Z2084 45),Z7110,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z522,(R Z4759 u78 78),Z522,Z522⟩,⟨Z1409,Z6038,Z1409,Z1409⟩,⟨Z2275,(R Z7511 u64 64),Z2275,Z2275⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R Z5002 u36 36),Z926,Z926⟩,⟨Z1654,Z6502,Z1654,Z1654⟩,⟨(R u113 Z2519 113),Z7825,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4143 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,(R Z5146 u78 78),Z1140,Z1140⟩,⟨Z1936,Z6947,Z1936,Z1936⟩,Z2965⟩,⟨⟨Z391,(R (R Z4557 u36 36) u103 103),Z391,Z391⟩,⟨Z1310,Z5693,Z1310,Z1310⟩,⟨Z2161,Z7205,Z2161,Z2161⟩,Z3319⟩,⟨⟨(R Z564 u79 79),Z4819,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1445,Z6122,Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z7531,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3992,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z988,Z5024,Z988,Z988⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z6627 u64 64),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,(R u113 Z2719 113)⟩,⟨⟨Z289,(R Z4166 u78 78),Z289,Z289⟩,⟨Z1173,(R Z5181 u78 78),Z1173,Z1173⟩,⟨Z1973,(R Z6970 u64 64),Z1973,Z1973⟩,(R u127 Z3038 127)⟩,⟨⟨(R u65 Z446 65),(R Z4630 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R (R Z5753 u36 36) u103 103),Z1353,Z1353⟩,⟨Z2207,Z7312,Z2207,Z2207⟩,Z3385⟩,⟨⟨Z594,(R (R Z4860 u36 36) u103 103),Z594,Z594⟩,⟨(R u93 Z1487 93),Z6206,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),Z7559,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4050 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u52 (R u20 Z1008 20) 52),(R (R Z5094 u78 78) u103 103),(R u52 (R u20 Z1008 20) 52),(R u52 (R u20 Z1008 20) 52)⟩,⟨(R Z1813 u103 103),Z6767,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2787⟩,⟨⟨Z323,(R Z4338 u103 103),Z323,Z323⟩,⟨Z1197,Z5479,Z1197,Z1197⟩,⟨Z2034,Z7083,Z2034,Z2034⟩,Z3158⟩,⟨⟨Z489,Z4738,Z489,Z489⟩,⟨Z1383,Z5962,Z1383,Z1383⟩,⟨Z2240,Z7492,Z2240,Z2240⟩,Z3527⟩,⟨⟨(R Z696 u13 13),(R Z4907 u78 78),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1508 29),Z6362,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),(R Z7611 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 Z794 16),Z4972,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6447 u64 64),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2507 113),Z7715,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z4103,Z189,Z189⟩,⟨Z1120,(R (R Z5128 u36 36) u78 78),Z1120,Z1120⟩,⟨Z1871,(R Z6880 u64 64),Z1871,Z1871⟩,(R u120 Z2890 120)⟩,⟨⟨Z366,(R Z4515 u36 36),Z366,Z366⟩,⟨(R u120 Z1243 120),(R Z5610 u36 36),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u109 Z2116 109),(R Z7127 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u15 Z531 15),(R Z4763 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1415 20),Z6054,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2283,Z7515,Z2283,Z2283⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z932 u84 84),Z5006,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1658 u80 80),Z6534,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2555 113),(R Z7847 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z257,(R Z4148 u78 78),Z257,Z257⟩,⟨Z1145,(R (R Z5151 u36 36) u78 78),Z1145,Z1145⟩,⟨Z1945,Z6951,Z1945,Z1945⟩,Z2989⟩,⟨⟨(R Z400 u80 80),(R Z4571 u36 36),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1329,(R Z5710 u36 36),Z1329,Z1329⟩,⟨Z2182,Z7212,Z2182,Z2182⟩,Z3333⟩,⟨⟨Z569,(R Z4828 u36 36),Z569,Z569⟩,⟨(R (R Z1463 u84 84) u124 124),Z6134,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z7536,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4006,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u52 (R u20 Z993 20) 52),Z5036,(R u52 (R u20 Z993 20) 52),(R u52 (R u20 Z993 20) 52)⟩,⟨Z1755,Z6678,Z1755,Z1755⟩,(R u120 Z2762 120)⟩,⟨⟨(R Z297 u78 78),(R Z4171 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1179,Z5438,Z1179,Z1179⟩,⟨Z1978,(R Z6981 u64 64),Z1978,Z1978⟩,(R Z3049 u124 124)⟩,⟨⟨Z463,Z4651,Z463,Z463⟩,⟨Z1357,(R Z5768 u36 36),Z1357,Z1357⟩,⟨Z2212,Z7317,Z2212,Z2212⟩,Z3427⟩,⟨⟨Z605,(R Z4866 u36 36),Z605,Z605⟩,⟨(R u93 Z1493 93),Z6242,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R Z7563 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R Z5100 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,Z6795,Z1845,Z1845⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4370,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u20 Z1202 20),Z5501,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R Z2055 u36 36) u56 56),Z7087,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R Z3182 u64 64)⟩,⟨⟨Z501,Z4742,Z501,Z501⟩,⟨Z1389,Z5982,Z1389,Z1389⟩,⟨(R u60 Z2245 60),Z7498,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3533⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R (R Z4911 u36 36) u78 78),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1528 93),Z6374,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u16 Z2448 16),Z7630,(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4983 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1623 16),Z6462,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2511 113),Z7761,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4130 u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1125,(R Z5133 u78 78),Z1125,Z1125⟩,⟨(R u109 Z1906 109),Z6889,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u16 Z370 16),(R Z4524 u103 103),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u29 Z1255 29),Z5620,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,Z7165,Z2150,Z2150⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z546,Z4804,Z546,Z546⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6070,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R Z2292 u124 124),Z7520,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z941 20),(R (R Z5013 u36 36) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6567 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2612 113)⟩,⟨⟨Z267,(R Z4154 u78 78),Z267,Z267⟩,⟨Z1149,(R Z5159 u78 78),Z1149,Z1149⟩,⟨Z1956,Z6956,Z1956,Z1956⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z404 u80 80),(R Z4592 u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1337,Z5718,Z1337,Z1337⟩,⟨Z2186,Z7269,Z2186,Z2186⟩,Z3351⟩,⟨⟨Z575,Z4836,Z575,Z575⟩,⟨(R u29 Z1470 29),Z6158,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z7541,Z2329,Z2329⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4015,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u52 (R u20 Z998 20) 52),Z5045,(R u52 (R u20 Z998 20) 52),(R u52 (R u20 Z998 20) 52)⟩,⟨Z1762,Z6717,Z1762,Z1762⟩,(R u120 Z2771 120)⟩,⟨⟨(R u15 Z302 15),(R Z4184 u78 78),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1186,Z5459,Z1186,Z1186⟩,⟨Z1987,Z7027,Z1987,Z1987⟩,(R u60 (R u52 Z3061 52) 60)⟩,⟨⟨Z475,Z4667,Z475,Z475⟩,⟨Z1363,(R Z5823 u103 103),Z1363,Z1363⟩,⟨Z2223,Z7346,Z2223,Z2223⟩,Z3460⟩,⟨⟨(R Z612 u80 80),(R Z4877 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,Z6274,Z1500,Z1500⟩,⟨(R u109 Z2363 109),Z7573,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3688⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,⟨Z1091,(R (R Z5105 u36 36) u78 78),Z1091,Z1091⟩,⟨Z1851,(R Z6805 u64 64),Z1851,Z1851⟩,(R u120 Z2869 120)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4402,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u20 Z1207 20),Z5537,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2069,Z7092,Z2069,Z2069⟩,(R Z3205 u125 125)⟩,⟨⟨(R Z508 u78 78),Z4746,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1393,Z5998,Z1393,Z1393⟩,⟨(R u60 Z2254 60),Z7502,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3540⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R Z4915 u78 78),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u93 Z1535 93),(R Z6398 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2466,Z7639,Z2466,Z2466⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 (R u15 Z787 15) 16),Z4957,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1564 29),Z6414,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2483 u80 80),Z7680,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z174,Z4087,Z174,Z174⟩,⟨Z1108,(R (R Z5117 u36 36) u78 78),Z1108,Z1108⟩,⟨Z1862,(R Z6817 u64 64),Z1862,Z1862⟩,(R u120 Z2880 120)⟩,⟨⟨Z357,Z4451,Z357,Z357⟩,⟨Z1230,(R Z5561 u103 103),Z1230,Z1230⟩,⟨Z2074,Z7102,Z2074,Z2074⟩,(R u127 Z3242 127)⟩,⟨⟨(R u15 Z513 15),(R Z4756 u78 78),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1406,Z6022,Z1406,Z1406⟩,⟨Z2270,Z7508,Z2270,Z2270⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4991,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1645,Z6486,Z1645,Z1645⟩,⟨(R u113 Z2516 113),Z7810,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4139 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1135,(R Z5141 u78 78),Z1135,Z1135⟩,⟨Z1928,Z6903,Z1928,Z1928⟩,(R u60 Z2958 60)⟩,⟨⟨Z385,Z4536,Z385,Z385⟩,⟨(R u93 Z1292 93),(R Z5665 u36 36),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2157,Z7185,Z2157,Z2157⟩,Z3306⟩,⟨⟨(R Z561 u79 79),(R Z4816 u36 36),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6114,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2313 109),Z7526,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3980 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z984 u84 84),(R Z5021 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1712,Z6610,Z1712,Z1712⟩,(R u113 Z2617 113)⟩,⟨⟨Z277,(R Z4162 u78 78),Z277,Z277⟩,⟨Z1169,(R Z5173 u78 78),Z1169,Z1169⟩,⟨Z1969,Z6961,Z1969,Z1969⟩,Z2999⟩,⟨⟨(R u65 Z434 65),Z4615,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5733,Z1348,Z1348⟩,⟨Z2198,Z7309,Z2198,Z2198⟩,Z3380⟩,⟨⟨(R u16 Z583 16),Z4854,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1484 93),Z6182,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z7548,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u52 (R u20 Z1004 20) 52),(R Z5091 u78 78),(R u52 (R u20 Z1004 20) 52),(R u52 (R u20 Z1004 20) 52)⟩,⟨(R (R Z1789 u36 36) u51 51),Z6737,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,(R u120 Z2776 120)⟩,⟨⟨(R u15 Z315 15),Z4334,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1193,Z5474,Z1193,Z1193⟩,⟨Z2003,Z7054,Z2003,Z2003⟩,(R u60 (R u52 Z3072 52) 60)⟩,⟨⟨Z483,(R Z4733 u78 78),Z483,Z483⟩,⟨Z1380,Z5935,Z1380,Z1380⟩,⟨Z2237,Z7489,Z2237,Z2237⟩,Z3500⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4892,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z6354,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2393 45),Z7589,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z791 16),Z4961,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1581 93),Z6434,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2487 u80 80),Z7702,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z182,Z4096,Z182,Z182⟩,⟨Z1117,(R Z5122 u78 78),Z1117,Z1117⟩,⟨(R Z1868 u116 116),(R Z6828 u64 64),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u120 (R Z2887 u116 116) 120)⟩,⟨⟨(R u16 Z362 16),Z4495,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u120 Z1237 120),(R Z5598 u36 36),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u45 Z2089 45),Z7115,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u15 Z524 15),(R (R Z4760 u78 78) u103 103),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1412,Z6046,Z1412,Z1412⟩,⟨Z2277,Z7512,Z2277,Z2277⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z929,Z5003,Z929,Z929⟩,⟨(R Z1655 u80 80),Z6514,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),(R Z7831 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,(R Z4145 u78 78),Z244,Z244⟩,⟨Z1142,(R (R Z5148 u36 36) u78 78),Z1142,Z1142⟩,⟨Z1937,Z6948,Z1937,Z1937⟩,Z2978⟩,⟨⟨Z392,(R (R Z4559 u36 36) u103 103),Z392,Z392⟩,⟨Z1315,Z5700,Z1315,Z1315⟩,⟨Z2176,Z7206,Z2176,Z2176⟩,Z3320⟩,⟨⟨Z565,Z4820,Z565,Z565⟩,⟨Z1451,Z6126,Z1451,Z1451⟩,⟨(R u109 Z2318 109),Z7532,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3618⟩⟩,⟨⟨⟨Z87,Z3994,Z87,Z87⟩,⟨(R u20 Z990 20),Z5027,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1749,Z6634,Z1749,Z1749⟩,(R Z2731 u125 125)⟩,⟨⟨(R Z294 u78 78),(R Z4167 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1175,(R Z5185 u78 78),Z1175,Z1175⟩,⟨Z1974,Z6974,Z1974,Z1974⟩,(R u127 Z3042 127)⟩,⟨⟨(R u65 Z447 65),(R Z4631 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,(R Z5756 u36 36),Z1354,Z1354⟩,⟨Z2209,Z7313,Z2209,Z2209⟩,Z3413⟩,⟨⟨Z599,(R Z4861 u36 36),Z599,Z599⟩,⟨(R u93 Z1489 93),Z6214,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R Z7560 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4051 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u52 (R u20 Z1009 20) 52),(R Z5095 u78 78),(R u52 (R u20 Z1009 20) 52),(R u52 (R u20 Z1009 20) 52)⟩,⟨(R Z1814 u103 103),Z6776,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2803⟩,⟨⟨Z329,(R Z4340 u103 103),Z329,Z329⟩,⟨Z1198,(R Z5483 u103 103),Z1198,Z1198⟩,⟨(R (R Z2051 u36 36) u56 56),Z7084,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,(R Z3179 u64 64)⟩,⟨⟨Z495,Z4739,Z495,Z495⟩,⟨Z1384,Z5966,Z1384,Z1384⟩,⟨Z2241,Z7493,Z2241,Z2241⟩,Z3528⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4908 u78 78),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1509 29),Z6366,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7625,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z795 16),Z4974,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6450,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2508 113),Z7725,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4104,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1121,(R (R Z5130 u78 78) u103 103),Z1121,Z1121⟩,⟨(R u45 Z1873 45),(R Z6882 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u120 (R Z2891 u116 116) 120)⟩,⟨⟨(R u16 Z367 16),(R Z4516 u36 36),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u120 Z1247 120),(R Z5611 u36 36),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 Z2122 109),(R Z7144 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨Z536,(R Z4766 u78 78),Z536,Z536⟩,⟨(R u60 Z1417 60),Z6058,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2286,Z7517,Z2286,Z2286⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z933 u84 84),Z5007,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6538,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7848 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,(R (R Z4150 u36 36) u78 78),Z261,Z261⟩,⟨Z1146,(R (R Z5152 u36 36) u78 78),Z1146,Z1146⟩,⟨Z1948,Z6952,Z1948,Z1948⟩,Z2990⟩,⟨⟨(R Z401 u80 80),(R Z4572 u36 36),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1330,(R Z5711 u36 36),Z1330,Z1330⟩,⟨Z2183,Z7224,Z2183,Z2183⟩,Z3335⟩,⟨⟨(R u16 Z570 16),Z4831,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6138,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),Z7537,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4007,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z994 20),Z5037,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1756,Z6682,Z1756,Z1756⟩,(R u120 Z2763 120)⟩,⟨⟨(R Z298 u78 78),(R Z4172 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1180,Z5441,Z1180,Z1180⟩,⟨Z1980,(R Z6991 u64 64),Z1980,Z1980⟩,(R u60 (R u52 Z3054 52) 60)⟩,⟨⟨Z469,Z4655,Z469,Z469⟩,⟨Z1358,(R Z5772 u36 36),Z1358,Z1358⟩,⟨Z2215,Z7318,Z2215,Z2215⟩,Z3454⟩,⟨⟨Z606,(R Z4868 u103 103),Z606,Z606⟩,⟨(R u93 Z1494 93),Z6246,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),(R Z7565 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R Z5102 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,Z6798,Z1846,Z1846⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨(R Z349 u103 103),Z4378,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1203,Z5516,Z1203,Z1203⟩,⟨(R (R Z2056 u36 36) u56 56),Z7088,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,Z3183⟩,⟨⟨Z505,(R Z4743 u103 103),Z505,Z505⟩,⟨Z1390,Z5986,Z1390,Z1390⟩,⟨Z2246,Z7499,Z2246,Z2246⟩,Z3534⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R Z4912 u78 78),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u93 Z1530 93),Z6382,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u16 Z2450 16),(R Z7631 u64 64),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4984,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1628 u64 64),Z6466,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2512 113),(R Z7767 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,(R Z4132 u78 78),Z194,Z194⟩,⟨Z1128,(R Z5136 u78 78),Z1128,Z1128⟩,⟨(R u109 Z1917 109),Z6893,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u16 Z371 16),Z4527,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1266 29),Z5633,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2151,(R Z7166 u64 64),Z2151,Z2151⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨Z547,(R Z4805 u103 103),Z547,Z547⟩,⟨(R u20 Z1424 20),Z6082,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2293 u124 124),(R Z7521 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3975,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z962 u51 51),(R Z5014 u36 36),(R Z962 u51 51),(R Z962 u51 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6570,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2613 113)⟩,⟨⟨Z269,(R Z4156 u78 78),Z269,Z269⟩,⟨Z1154,(R Z5160 u78 78),Z1154,Z1154⟩,⟨Z1962,Z6957,Z1962,Z1962⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z405 u80 80),Z4595,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1344,Z5720,Z1344,Z1344⟩,⟨Z2187,Z7275,Z2187,Z2187⟩,Z3352⟩,⟨⟨(R u16 Z576 16),(R Z4839 u36 36),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1473 29),(R Z6166 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z7542,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4016,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u52 (R u20 Z999 20) 52),Z5049,(R u52 (R u20 Z999 20) 52),(R u52 (R u20 Z999 20) 52)⟩,⟨Z1763,Z6719,Z1763,Z1763⟩,(R u120 Z2772 120)⟩,⟨⟨(R u15 Z308 15),Z4314,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1187,(R Z5464 u36 36),Z1187,Z1187⟩,⟨Z1996,Z7029,Z1996,Z1996⟩,(R u60 Z3062 60)⟩,⟨⟨Z478,Z4675,Z478,Z478⟩,⟨Z1370,(R Z5830 u103 103),Z1370,Z1370⟩,⟨Z2224,Z7351,Z2224,Z2224⟩,Z3462⟩,⟨⟨(R Z613 u80 80),(R Z4878 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1501 29),Z6278,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z7575,Z2382,Z2382⟩,Z3689⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4080,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1095,(R Z5109 u78 78),Z1095,Z1095⟩,⟨Z1853,Z6806,Z1853,Z1853⟩,(R u120 Z2870 120)⟩,⟨⟨Z353,Z4404,Z353,Z353⟩,⟨(R u20 Z1212 20),(R (R Z5543 u36 36) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u120 Z2070 120),Z7093,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R Z3206 u125 125)⟩,⟨⟨Z509,Z4749,Z509,Z509⟩,⟨Z1394,Z6002,Z1394,Z1394⟩,⟨(R u60 Z2258 60),Z7503,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3542⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z4916 u78 78),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R Z1552 u78 78),(R Z6399 u64 64),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2472,Z7640,Z2472,Z2472⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3738,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z788 16),(R Z4958 u103 103),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6418,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R Z2484 u80 80),Z7685,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z176,Z4088,Z176,Z176⟩,⟨Z1111,(R Z5118 u78 78),Z1111,Z1111⟩,⟨(R Z1865 u116 116),Z6818,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u120 Z2881 120)⟩,⟨⟨(R u16 Z358 16),Z4452,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u120 Z1231 120),Z5579,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 Z2075 120),(R Z7106 u64 64),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u127 Z3243 127)⟩,⟨⟨(R u15 Z518 15),(R Z4757 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1407,(R Z6026 u64 64),Z1407,Z1407⟩,⟨Z2272,Z7509,Z2272,Z2272⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,(R Z4992 u36 36),Z883,Z883⟩,⟨Z1650,(R Z6490 u64 64),Z1650,Z1650⟩,⟨(R u113 Z2517 113),(R Z7814 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4141 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1137,(R Z5142 u78 78),Z1137,Z1137⟩,⟨Z1930,Z6918,Z1930,Z1930⟩,(R u60 Z2959 60)⟩,⟨⟨Z386,Z4547,Z386,Z386⟩,⟨(R u93 Z1293 93),(R Z5667 u36 36),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2158,Z7202,Z2158,Z2158⟩,(R u120 Z3310 120)⟩,⟨⟨Z562,Z4817,Z562,Z562⟩,⟨Z1440,Z6115,Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z7528,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z985 u84 84),Z5022,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1733 u36 36) u50 50),Z6614,(R (R Z1733 u36 36) u50 50),(R (R Z1733 u36 36) u50 50)⟩,(R u113 Z2708 113)⟩,⟨⟨Z285,(R Z4163 u78 78),Z285,Z285⟩,⟨Z1170,(R Z5176 u78 78),Z1170,Z1170⟩,⟨Z1971,Z6963,Z1971,Z1971⟩,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z440 65),(R Z4625 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z5738,Z1349,Z1349⟩,⟨Z2204,Z7310,Z2204,Z2204⟩,Z3382⟩,⟨⟨(R u16 Z584 16),Z4857,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1485 93),Z6186,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z7550,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4042,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u52 (R u20 Z1005 20) 52),(R (R Z5092 u36 36) u78 78),(R u52 (R u20 Z1005 20) 52),(R u52 (R u20 Z1005 20) 52)⟩,⟨Z1799,Z6745,Z1799,Z1799⟩,Z2780⟩,⟨⟨Z316,Z4335,Z316,Z316⟩,⟨Z1195,Z5475,Z1195,Z1195⟩,⟨Z2030,Z7065,Z2030,Z2030⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z485,Z4736,Z485,Z485⟩,⟨Z1381,Z5954,Z1381,Z1381⟩,⟨Z2238,Z7490,Z2238,Z2238⟩,Z3505⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4896,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z6358,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7592,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z792 16),Z4964,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6438,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R (R u49 Z2505 49) u50 50) u51 51),Z7709,(R (R (R u49 Z2505 49) u50 50) u51 51),(R (R (R u49 Z2505 49) u50 50) u51 51)⟩⟩,⟨⟨Z185,Z4099,Z185,Z185⟩,⟨Z1118,(R Z5125 u78 78),Z1118,Z1118⟩,⟨(R Z1869 u116 116),(R Z6862 u64 64),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u120 (R Z2888 u116 116) 120)⟩,⟨⟨Z363,Z4496,Z363,Z363⟩,⟨Z1241,Z5603,Z1241,Z1241⟩,⟨(R u109 Z2110 109),(R Z7117 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u15 Z529 15),(R Z4761 u78 78),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1413,Z6047,Z1413,Z1413⟩,⟨Z2279,Z7513,Z2279,Z2279⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z930 u84 84),(R Z5004 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1656 u80 80),Z6518,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2553 113),Z7844,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,(R Z4146 u78 78),Z247,Z247⟩,⟨Z1143,(R (R (R Z5149 u36 36) u78 78) u103 103),Z1143,Z1143⟩,⟨Z1940,Z6949,Z1940,Z1940⟩,Z2979⟩,⟨⟨Z395,(R Z4563 u36 36),Z395,Z395⟩,⟨Z1323,(R Z5708 u36 36),Z1323,Z1323⟩,⟨Z2177,Z7207,Z2177,Z2177⟩,Z3323⟩,⟨⟨(R u16 Z566 16),Z4821,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6127,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),Z7534,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,⟨(R u20 Z991 20),(R Z5029 u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1751,(R Z6651 u64 64),Z1751,Z1751⟩,Z2734⟩,⟨⟨(R Z295 u78 78),(R Z4168 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1177,Z5426,Z1177,Z1177⟩,⟨Z1975,Z6977,Z1975,Z1975⟩,(R u127 Z3043 127)⟩,⟨⟨Z455,(R Z4643 u103 103),Z455,Z455⟩,⟨Z1355,(R (R Z5762 u36 36) u103 103),Z1355,Z1355⟩,⟨Z2210,Z7315,Z2210,Z2210⟩,Z3417⟩,⟨⟨Z600,(R Z4862 u36 36),Z600,Z600⟩,⟨(R u93 Z1490 93),Z6222,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),Z7561,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4052 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,(R Z5096 u78 78),Z1042,Z1042⟩,⟨Z1815,Z6793,Z1815,Z1815⟩,(R (R (R Z2812 u51 51) u56 56) u63 63)⟩,⟨⟨Z332,Z4352,Z332,Z332⟩,⟨Z1199,Z5489,Z1199,Z1199⟩,⟨(R Z2052 u36 36),Z7085,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R Z3180 u64 64)⟩,⟨⟨Z499,Z4740,Z499,Z499⟩,⟨Z1385,Z5974,Z1385,Z1385⟩,⟨Z2242,Z7494,Z2242,Z2242⟩,Z3530⟩,⟨⟨(R u16 (R u15 Z730 15) 16),(R Z4909 u78 78),(R u16 (R u15 Z730 15) 16),(R u16 (R u15 Z730 15) 16)⟩,⟨(R u29 Z1510 29),Z6370,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7626 u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 Z796 16),(R Z4981 u36 36),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1606,Z6454,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z7730,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4114,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1122,(R Z5131 u78 78),Z1122,Z1122⟩,⟨(R u45 Z1886 45),Z6887,(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u120 (R Z2892 u116 116) 120)⟩,⟨⟨(R u16 Z368 16),Z4520,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1248 u84 84),(R Z5612 u36 36),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2136,(R Z7151 u64 64),Z2136,Z2136⟩,(R u127 Z3293 127)⟩,⟨⟨Z541,Z4799,Z541,Z541⟩,⟨(R u20 Z1418 20),Z6062,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2289 u124 124),Z7518,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z5010,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6550,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z7849,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,(R (R Z4151 u36 36) u78 78),Z262,Z262⟩,⟨Z1147,(R (R Z5155 u36 36) u78 78),Z1147,Z1147⟩,⟨Z1949,Z6954,Z1949,Z1949⟩,Z2991⟩,⟨⟨Z402,(R Z4583 u36 36),Z402,Z402⟩,⟨Z1333,(R Z5712 u36 36),Z1333,Z1333⟩,⟨Z2184,Z7235,Z2184,Z2184⟩,Z3337⟩,⟨⟨(R u16 Z572 16),Z4832,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6150,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),(R Z7538 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4008,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z995 20),Z5040,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1760,(R Z6698 u64 64),Z1760,Z1760⟩,(R u120 Z2764 120)⟩,⟨⟨(R Z299 u78 78),(R Z4182 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1181,(R Z5444 u36 36),Z1181,Z1181⟩,⟨Z1983,Z7011,Z1983,Z1983⟩,(R u60 Z3055 60)⟩,⟨⟨Z471,Z4656,Z471,Z471⟩,⟨Z1359,(R Z5781 u36 36),Z1359,Z1359⟩,⟨Z2219,(R Z7319 u64 64),Z2219,Z2219⟩,Z3456⟩,⟨⟨Z607,Z4870,Z607,Z607⟩,⟨(R u93 Z1496 93),Z6250,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z7567,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),(R Z5103 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z6801,Z1848,Z1848⟩,(R u127 Z2831 127)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4390 u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1204,Z5527,Z1204,Z1204⟩,⟨Z2067,Z7090,Z2067,Z2067⟩,Z3195⟩,⟨⟨(R Z506 u78 78),Z4744,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1391,Z5990,Z1391,Z1391⟩,⟨(R u60 Z2248 60),(R Z7500 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3536⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R (R Z4913 u78 78) u103 103),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1531 93),Z6386,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2453 16),Z7634,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4985,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1637,Z6474,Z1637,Z1637⟩,⟨(R u113 Z2513 113),Z7789,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4134 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1132,(R (R Z5138 u36 36) u78 78),Z1132,Z1132⟩,⟨(R Z1920 u103 103),Z6896,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z373 16),Z4531,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u93 Z1281 93),Z5645,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,(R Z7169 u64 64),Z2152,Z2152⟩,(R u127 Z3300 127)⟩,⟨⟨Z548,Z4807,Z548,Z548⟩,⟨(R u60 Z1426 60),Z6086,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2297 45),Z7522,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3977 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z979,(R Z5015 u36 36),Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6582,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2614 113)⟩,⟨⟨Z270,(R (R Z4158 u78 78) u103 103),Z270,Z270⟩,⟨Z1155,(R (R Z5166 u78 78) u103 103),Z1155,Z1155⟩,⟨Z1963,(R Z6958 u64 64),Z1963,Z1963⟩,(R Z2995 u124 124)⟩,⟨⟨Z406,Z4596,Z406,Z406⟩,⟨Z1345,Z5723,Z1345,Z1345⟩,⟨Z2188,Z7285,Z2188,Z2188⟩,Z3359⟩,⟨⟨(R u16 Z577 16),Z4844,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1477 29),(R Z6167 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z7543,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4020 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1001 20),(R Z5088 u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1765,Z6723,Z1765,Z1765⟩,(R u120 Z2773 120)⟩,⟨⟨(R u15 Z309 15),Z4316,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1190,(R Z5467 u36 36),Z1190,Z1190⟩,⟨Z1998,(R Z7030 u64 64),Z1998,Z1998⟩,(R u60 (R u52 Z3066 52) 60)⟩,⟨⟨Z479,Z4687,Z479,Z479⟩,⟨Z1374,Z5838,Z1374,Z1374⟩,⟨Z2225,(R Z7352 u64 64),Z2225,Z2225⟩,Z3463⟩,⟨⟨(R Z614 u80 80),Z4884,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1502 29),(R Z6291 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R Z7577 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3690⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4082 u36 36),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1096,(R Z5110 u78 78),Z1096,Z1096⟩,⟨Z1855,Z6807,Z1855,Z1855⟩,(R u120 Z2874 120)⟩,⟨⟨Z354,Z4414,Z354,Z354⟩,⟨(R u20 Z1213 20),(R Z5546 u36 36),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2071,(R Z7094 u64 64),Z2071,Z2071⟩,(R Z3207 u125 125)⟩,⟨⟨(R Z510 u78 78),(R Z4753 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1395,Z6010,Z1395,Z1395⟩,⟨(R u60 Z2261 60),Z7504,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3543⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z4919 u78 78),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1554 29),Z6402,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2473,Z7662,Z2473,Z2473⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z789 16),Z4959,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6422,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R Z2485 u80 80),(R Z7686 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z178,Z4094,Z178,Z178⟩,⟨Z1114,(R Z5120 u78 78),Z1114,Z1114⟩,⟨Z1866,Z6821,Z1866,Z1866⟩,(R u120 Z2882 120)⟩,⟨⟨Z360,Z4462,Z360,Z360⟩,⟨Z1235,(R Z5588 u36 36),Z1235,Z1235⟩,⟨(R u120 Z2076 120),Z7107,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z4758 u36 36) u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1408,Z6030,Z1408,Z1408⟩,⟨Z2273,Z7510,Z2273,Z2273⟩,Z3569⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u20 Z894 20),Z4997,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1653 u80 80),Z6498,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2518 113),(R Z7816 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4142 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1138,(R Z5143 u78 78),Z1138,Z1138⟩,⟨Z1931,Z6946,Z1931,Z1931⟩,(R u60 Z2962 60)⟩,⟨⟨Z389,(R Z4556 u36 36),Z389,Z389⟩,⟨Z1307,Z5688,Z1307,Z1307⟩,⟨Z2159,Z7203,Z2159,Z2159⟩,Z3317⟩,⟨⟨(R Z563 u79 79),(R Z4818 u103 103),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1442,Z6118,Z1442,Z1442⟩,⟨(R u109 Z2315 109),Z7529,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3991,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z986 u84 84),Z5023,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z6626 u64 64),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R u113 Z2714 113)⟩,⟨⟨Z286,(R Z4164 u78 78),Z286,Z286⟩,⟨Z1172,(R Z5178 u78 78),Z1172,Z1172⟩,⟨Z1972,Z6966,Z1972,Z1972⟩,(R u127 Z3037 127)⟩,⟨⟨(R u65 Z441 65),(R Z4627 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,Z5745,Z1351,Z1351⟩,⟨Z2205,Z7311,Z2205,Z2205⟩,Z3384⟩,⟨⟨Z593,(R Z4859 u36 36),Z593,Z593⟩,⟨(R u93 Z1486 93),Z6202,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),(R Z7551 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u52 (R u20 Z1007 20) 52),(R Z5093 u78 78),(R u52 (R u20 Z1007 20) 52),(R u52 (R u20 Z1007 20) 52)⟩,⟨Z1800,Z6765,Z1800,Z1800⟩,Z2785⟩,⟨⟨(R u15 Z320 15),Z4336,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1196,Z5476,Z1196,Z1196⟩,⟨Z2032,Z7082,Z2032,Z2032⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z488,Z4737,Z488,Z488⟩,⟨Z1382,Z5958,Z1382,Z1382⟩,⟨Z2239,Z7491,Z2239,Z2239⟩,Z3506⟩,⟨⟨(R u16 Z682 16),(R Z4906 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1507 29),Z6359,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z7604 u64 64),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 Z793 16),Z4968,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1590 93),(R Z6446 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R Z7711 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4102,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1119,(R Z5127 u78 78),Z1119,Z1119⟩,⟨(R Z1870 u116 116),Z6876,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u120 (R Z2889 u116 116) 120)⟩,⟨⟨(R u16 Z364 16),(R Z4514 u36 36),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u120 Z1242 120),(R (R Z5609 u36 36) u103 103),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z2115 109),Z7125,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u15 Z530 15),(R Z4762 u78 78),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1414,Z6050,Z1414,Z1414⟩,⟨Z2281,Z7514,Z2281,Z2281⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z931 u84 84),Z5005,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1657 u80 80),Z6522,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2554 113),Z7846,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z256,(R Z4147 u78 78),Z256,Z256⟩,⟨Z1144,(R (R Z5150 u36 36) u78 78),Z1144,Z1144⟩,⟨Z1943,Z6950,Z1943,Z1943⟩,Z2982⟩,⟨⟨Z398,(R Z4567 u36 36),Z398,Z398⟩,⟨Z1328,(R (R Z5709 u36 36) u103 103),Z1328,Z1328⟩,⟨Z2178,Z7208,Z2178,Z2178⟩,Z3327⟩,⟨⟨Z567,Z4824,Z567,Z567⟩,⟨(R Z1462 u124 124),Z6130,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2321 109),Z7535,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4002,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z992 20),(R Z5030 u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1753,Z6674,Z1753,Z1753⟩,Z2754⟩,⟨⟨Z296,(R Z4170 u78 78),Z296,Z296⟩,⟨Z1178,(R Z5433 u36 36),Z1178,Z1178⟩,⟨Z1976,Z6979,Z1976,Z1976⟩,(R u127 Z3044 127)⟩,⟨⟨Z459,Z4649,Z459,Z459⟩,⟨Z1356,(R (R Z5763 u36 36) u103 103),Z1356,Z1356⟩,⟨Z2211,Z7316,Z2211,Z2211⟩,Z3422⟩,⟨⟨Z601,(R Z4863 u36 36),Z601,Z601⟩,⟨(R u93 Z1491 93),Z6238,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z7562,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),(R Z5097 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),Z6794,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨(R Z347 u79 79),Z4362,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1201,Z5494,Z1201,Z1201⟩,⟨(R (R Z2053 u36 36) u56 56),Z7086,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R Z3181 u64 64)⟩,⟨⟨Z500,(R Z4741 u36 36),Z500,Z500⟩,⟨Z1388,Z5978,Z1388,Z1388⟩,⟨Z2243,Z7496,Z2243,Z2243⟩,Z3531⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4910 u78 78),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1527 93),Z6371,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R Z7629 u64 64),Z2435,Z2435⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u16 Z797 16),Z4982,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u16 Z1620 16),Z6458,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2510 113),(R Z7731 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4115,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1124,(R Z5132 u78 78),Z1124,Z1124⟩,⟨(R u109 Z1905 109),Z6888,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z369,(R Z4522 u103 103),Z369,Z369⟩,⟨Z1254,(R Z5615 u36 36),Z1254,Z1254⟩,⟨Z2145,(R Z7157 u64 64),Z2145,Z2145⟩,(R u127 Z3294 127)⟩,⟨⟨Z542,(R Z4803 u36 36),Z542,Z542⟩,⟨(R u60 Z1420 60),Z6066,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2291 u124 124),Z7519,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R Z5012 u36 36),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6554,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2558 113)⟩,⟨⟨Z263,(R (R Z4152 u36 36) u78 78),Z263,Z263⟩,⟨Z1148,(R (R Z5157 u78 78) u103 103),Z1148,Z1148⟩,⟨Z1951,Z6955,Z1951,Z1951⟩,Z2992⟩,⟨⟨(R Z403 u80 80),(R Z4590 u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1335,(R Z5715 u36 36),Z1335,Z1335⟩,⟨Z2185,Z7245,Z2185,Z2185⟩,Z3339⟩,⟨⟨Z574,Z4833,Z574,Z574⟩,⟨(R u29 Z1469 29),Z6154,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7539,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4014,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u52 (R u20 Z996 20) 52),Z5042,(R u52 (R u20 Z996 20) 52),(R u52 (R u20 Z996 20) 52)⟩,⟨Z1761,Z6714,Z1761,Z1761⟩,Z2769⟩,⟨⟨Z300,(R Z4183 u78 78),Z300,Z300⟩,⟨Z1182,(R Z5454 u36 36),Z1182,Z1182⟩,⟨Z1984,(R Z7015 u64 64),Z1984,Z1984⟩,(R u60 (R u52 Z3060 52) 60)⟩,⟨⟨Z472,Z4666,Z472,Z472⟩,⟨Z1360,Z5809,Z1360,Z1360⟩,⟨Z2222,Z7340,Z2222,Z2222⟩,Z3458⟩,⟨⟨Z611,Z4871,Z611,Z611⟩,⟨(R (R u93 Z1499 93) u125 125),Z6258,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2361 109),Z7570,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3686⟩⟩,⟨⟨⟨Z139,Z4078,Z139,Z139⟩,⟨(R u93 Z1083 93),(R Z5104 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,Z6803,Z1849,Z1849⟩,(R u120 Z2868 120)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4392 u103 103),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u20 Z1206 20),(R Z5532 u36 36),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u120 Z2068 120),Z7091,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3196⟩,⟨⟨(R Z507 u78 78),Z4745,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1392,Z5994,Z1392,Z1392⟩,⟨(R u60 Z2252 60),Z7501,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3538⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z4914 u78 78),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1533 93),Z6390,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2456 u64 64),Z7635,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4986,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,Z6478,Z1639,Z1639⟩,⟨(R u113 Z2514 113),(R Z7793 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4135 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1133,(R Z5139 u78 78),Z1133,Z1133⟩,⟨Z1924,Z6898,Z1924,Z1924⟩,(R Z2942 u125 125)⟩,⟨⟨Z380,Z4534,Z380,Z380⟩,⟨(R u93 Z1286 93),(R Z5653 u36 36),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2154,(R Z7171 u64 64),Z2154,Z2154⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z559 u79 79),Z4808,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6102,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2307 45),Z7523,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3978 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R Z5016 u36 36),Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6586,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2615 113)⟩,⟨⟨Z273,(R (R Z4159 u78 78) u103 103),Z273,Z273⟩,⟨Z1158,(R (R Z5167 u78 78) u103 103),Z1158,Z1158⟩,⟨Z1966,Z6959,Z1966,Z1966⟩,(R Z2996 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4602,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1346,(R Z5726 u103 103),Z1346,Z1346⟩,⟨Z2189,Z7307,Z2189,Z2189⟩,Z3372⟩,⟨⟨(R u16 Z578 16),(R Z4849 u36 36),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1481 29),Z6170,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2332 45),Z7544,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4030,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u52 (R u20 Z1002 20) 52),(R Z5089 u78 78),(R u52 (R u20 Z1002 20) 52),(R u52 (R u20 Z1002 20) 52)⟩,⟨(R (R Z1786 u36 36) u51 51),(R Z6730 u64 64),(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,(R u120 Z2774 120)⟩,⟨⟨Z310,Z4318,Z310,Z310⟩,⟨Z1191,(R Z5468 u36 36),Z1191,Z1191⟩,⟨Z1999,(R Z7033 u64 64),Z1999,Z1999⟩,(R u60 (R u52 Z3067 52) 60)⟩,⟨⟨Z480,Z4703,Z480,Z480⟩,⟨Z1376,Z5845,Z1376,Z1376⟩,⟨Z2235,Z7390,Z2235,Z2235⟩,Z3465⟩,⟨⟨(R Z616 u80 80),Z4887,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1503 29),Z6350,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2384 45),Z7585,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3691⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4083 u36 36),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1102,(R Z5115 u78 78),Z1102,Z1102⟩,⟨Z1857,Z6810,Z1857,Z1857⟩,(R u120 Z2875 120)⟩,⟨⟨(R u16 Z355 16),(R Z4430 u36 36),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u20 Z1218 20),Z5554,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u120 Z2072 120),Z7095,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3208 u125 125)⟩,⟨⟨(R Z511 u78 78),(R Z4754 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1396,Z6014,Z1396,Z1396⟩,⟨(R Z2264 u36 36),Z7505,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3563⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4955,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1555 29),Z6406,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2478,(R Z7666 u64 64),Z2478,Z2478⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26423 ok26423)
