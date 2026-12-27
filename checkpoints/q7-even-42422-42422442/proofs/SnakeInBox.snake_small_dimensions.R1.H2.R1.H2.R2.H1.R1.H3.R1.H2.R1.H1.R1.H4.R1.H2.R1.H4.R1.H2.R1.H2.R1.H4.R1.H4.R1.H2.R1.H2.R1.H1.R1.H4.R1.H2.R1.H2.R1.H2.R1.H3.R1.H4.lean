import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s20906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379382255796850196496) (lf 57349) (lf 57349)) (node (lf 11342766245) (lf 9298122889031309770816) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082885) (lf 11140923430) (lf 114912724082885) (lf 114912724082885)) (lf 3244301)) (node (node (lf 110510650499207) (lf 6715389545532692463640) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318524493969) (lf 1130512371275055172) (lf 97318524493969) (lf 97318524493969)) (lf 12618104419007622332438) (lf 3473751)) (node (node (lf 97316511015049) (lf 7527172394363048755240) (lf 97316511015049) (lf 97316511015049)) (node (lf 516157) (lf 936823496263729160) (lf 516157) (lf 516157)) (lf 193520556703776) (lf 1008895936393117712)) (node (node (lf 1279055281669701644) (lf 7822338317239982850094) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 1663171) (lf 130851816669204) (lf 1663171) (lf 1663171)) (lf 139104127393965) (lf 864790088797028387))) (node (node (node (lf 1597587) (lf 7527046280379342618640) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 138000521560072) (lf 11745452171) (lf 11745452171)) (node (lf 183623811121166) (lf 130857722839148) (lf 183623811121166) (lf 183623811121166)) (lf 3309861)) (node (node (lf 13624270987) (lf 7084360455804573614104) (lf 13624270987) (lf 13624270987)) (node (lf 7717969971) (lf 138002668896336) (lf 7717969971) (lf 7717969971)) (lf 1843413) (lf 3309923)) (node (node (lf 14161207443) (lf 7084360466799689891884) (lf 14161207443) (lf 14161207443)) (node (lf 1126004373065187498) (lf 9395503116) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1925283) (lf 864774695835664408)) (node (node (lf 6510092321) (lf 7527136372163099492404) (lf 6510092321) (lf 6510092321)) (node (lf 8412670172895966150788) (lf 10067181590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986913395) (lf 1135007172595253302))) (node (node (node (lf 10000375941) (lf 7084369458605781860368) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 1130517865209397262) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416017) (lf 8707800060372300988486) (lf 5436416017) (lf 5436416017)) (lf 3424567)) (node (node (lf 112709673787525) (lf 7896071238244798824472) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148056213) (lf 7231790284410349322248) (lf 12148056213) (lf 12148056213)) (lf 2056413) (lf 3187075)) (node (node (lf 7822230218758660702340) (lf 7822284272944942678060) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980091061) (lf 738671705165398036) (lf 16980091061) (lf 16980091061)) (lf 1892455) (lf 774711505823563816)) (node (node (lf 88253503491431971867082756) (lf 9298167918430513791028) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259986953) (lf 107759119400992) (lf 57729259986953) (lf 57729259986953)) (lf 1711436585663037500) (lf 954873077803057219))) (node (node (node (lf 10134610055) (lf 7896125277042280857616) (lf 10134610055) (lf 10134610055)) (node (lf 1360121175480778766) (lf 16845668388) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 8929188018558074372242) (lf 3162439)) (node (node (lf 96216999387271) (lf 9298167903037351002136) (lf 96216999387271) (lf 96216999387271)) (node (lf 1499317) (lf 90169080578056) (lf 1499317) (lf 1499317)) (lf 8389369933) (lf 116561319460899)) (node (node (lf 18143619768341) (lf 6715425586424339398702) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187619047702560) (lf 96766956208148) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 8389501035) (lf 918841537910636588)) (node (node (lf 56628540203047) (lf 8265096208204882935862) (lf 56628540203047) (lf 56628540203047)) (node (lf 936859236700815496) (lf 96768029949988) (lf 936859236700815496) (lf 936859236700815496)) (lf 3219847) (lf 1135023665269669972)))) (node (node (node (node (lf 1138821) (lf 8264825971336519286800) (lf 1138821) (lf 1138821)) (node (lf 11342766217) (lf 9298113886230101524552) (lf 11342766217) (lf 11342766217)) (node (lf 130306155323533) (lf 11141021734) (lf 130306155323533) (lf 130306155323533)) (lf 3408153)) (node (node (lf 92919001391241) (lf 7822194189957278826520) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751766673) (lf 138004682801220) (lf 106114751766673) (lf 106114751766673)) (lf 14967038103) (lf 3440987)) (node (node (lf 114908697043081) (lf 7822338313941447966760) (lf 114908697043081) (lf 114908697043081)) (node (lf 417835) (lf 74774576168968) (lf 417835) (lf 417835)) (lf 106994141370981130044981282) (lf 1134996725959720976)) (node (node (lf 1279072875734794252) (lf 7896161322331974303790) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 55531042086981) (lf 15973122068) (lf 55531042086981) (lf 55531042086981)) (lf 1135037413930401964) (lf 918841538447507508))) (node (node (node (lf 2483101701) (lf 9297933711458680799248) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 137997836943368) (lf 59926403915789) (lf 59926403915789)) (node (lf 663629) (lf 1441910) (lf 663629) (lf 663629)) (lf 3162411)) (node (node (lf 3020005387) (lf 8264952076524132401176) (lf 3020005387) (lf 3020005387)) (node (lf 12282388627) (lf 16845275240) (lf 12282388627) (lf 12282388627)) (lf 1843401) (lf 3457387)) (node (node (lf 1677893637) (lf 7896017206044386557996) (lf 1677893637) (lf 1677893637)) (node (lf 532541) (lf 107761535320076) (lf 532541) (lf 532541)) (lf 1876069) (lf 900827138058944536)) (node (node (lf 53330676293649) (lf 9298023803242437673012) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217821732469624815622) (lf 1062939679260966944) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 64329148440629) (lf 954868685058244672))) (node (node (node (lf 13221666949) (lf 9297978747454954586128) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 138000521658388) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085556881) (lf 108859436630086) (lf 123709085556881) (lf 123709085556881)) (lf 3522875)) (node (node (lf 7527046280383705464964) (lf 7896107267041817853976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 675614718815289352) (lf 65424633159703) (lf 65424633159703)) (lf 1728715) (lf 3416479)) (node (node (lf 47832447000599) (lf 7527172396562072010796) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592303) (lf 891794094777696276) (lf 4362592303) (lf 4362592303)) (lf 7986798663) (lf 918826693899681832)) (node (node (lf 99517413531813) (lf 7896071254737473241142) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874249) (lf 13288128544) (lf 57729796874249) (lf 57729796874249)) (lf 139105000063196) (lf 1135017068199903304))) (node (node (node (lf 13355901063) (lf 8265096187314162008080) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221903) (lf 1130533259983028262) (lf 131403519221903) (lf 131403519221903)) (lf 64327135043605) (lf 3457357)) (node (node (lf 783705509597364358) (lf 8264925063722461151272) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1499305) (lf 891809492369981448) (lf 1499305) (lf 1499305)) (lf 16980386013) (lf 774708755769425936)) (node (node (lf 10330320810210796666888) (lf 7084369475098456277038) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 175926223028256) (lf 7305793440084505690132) (lf 175926223028256) (lf 175926223028256)) (lf 7315693645) (lf 1008900885470511148)) (node (node (lf 127005875364007) (lf 7822320312737077985344) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772262603) (lf 1071964474460110884) (lf 15772262603) (lf 15772262603)) (lf 3416479) (lf 1008923977362178134)))) (node (node (node (node (lf 1138823) (lf 7822176171160722800656) (lf 1138823) (lf 1138823)) (node (lf 11879653513) (lf 9298113888429124780108) (lf 11879653513) (lf 11879653513)) (node (lf 8707854109071898132620) (lf 108863463161926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3440925)) (node (node (lf 7379382255801213173892) (lf 6641611576436974796824) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 864788446912544912) (lf 138001997692998) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101255893) (lf 3318163)) (node (node (lf 936828446616682632) (lf 8265105207707556298792) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548459) (lf 15973023752) (lf 1548459) (lf 1548459)) (lf 1876163) (lf 878296495538143256)) (node (node (lf 14899724438) (lf 9298167915131978907694) (lf 14899724438) (lf 14899724438)) (node (lf 117111747322053) (lf 130853696094230) (lf 117111747322053) (lf 117111747322053)) (lf 131407344877742) (lf 1008913530995081268))) (node (node (node (lf 4630618117) (lf 9297942718657935556624) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 138000521592844) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 794705) (lf 108864805060676) (lf 794705) (lf 794705)) (lf 3457325)) (node (node (lf 3020005381) (lf 7527091320773662916632) (lf 3020005381) (lf 3020005381)) (node (lf 64324987412517) (lf 16846258284) (lf 64324987412517) (lf 64324987412517)) (lf 1008923978503880856) (lf 3457393)) (node (node (lf 3556941829) (lf 7379517379178834346028) (lf 3556941829) (lf 3556941829)) (node (lf 8389107765) (lf 129751768203276) (lf 8389107765) (lf 8389107765)) (lf 7047258149) (lf 963859940656201752)) (node (node (lf 352291) (lf 7822338320538517733428) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 130853024088096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13724904574675183108148) (lf 1008911876090232867))) (node (node (node (lf 4764803079) (lf 7896071233846752313360) (lf 4764803079) (lf 4764803079)) (node (lf 8707655931444491223180) (lf 16845537300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123159329734800) (lf 130855843201104) (lf 123159329734800) (lf 123159329734800)) (lf 3506497)) (node (node (lf 1171471) (lf 7896125281440327368728) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503480342) (lf 882780298318970888) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1810525) (lf 3539325)) (node (node (lf 14429659287) (lf 8265060173910305767468) (lf 14429659287) (lf 14429659287)) (node (lf 516143) (lf 9932374036) (lf 516143) (lf 516143)) (lf 15503777959) (lf 1134999476013858856)) (node (node (lf 8412526040113757855906) (lf 7822320307239519846454) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512069) (lf 15972761632) (lf 13490512069) (lf 13490512069)) (lf 1139548160517701820) (lf 1008918477656555596))) (node (node (node (lf 40133852274697) (lf 6346436649659320827928) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781442908838841073806) (lf 138001998282822) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14295802005) (lf 3457359)) (node (node (lf 18143082815497) (lf 9297969753449839362088) (lf 18143082815497) (lf 18143082815497)) (node (lf 1581237) (lf 7674728314962298044424) (lf 1581237) (lf 1581237)) (lf 15101321431) (lf 819744752043212816)) (node (node (lf 10268893333) (lf 7379562416274619760686) (lf 10268893333) (lf 10268893333)) (node (lf 106115624304816) (lf 882786898610257940) (lf 106115624304816) (lf 106115624304816)) (lf 7315497005) (lf 1135014320024813612)) (node (node (lf 8486322021408760414342) (lf 7822338327135587500096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 129753378816036) (lf 59928820162629) (lf 59928820162629)) (lf 3547567) (lf 1135030259721961539)))) (node (node (node (node (lf 1204363) (lf 6420241635954756255760) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 9298122900026426048596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436432399) (lf 130855843790928) (lf 5436432399) (lf 5436432399)) (lf 3211553)) (node (node (lf 7379454317793767399556) (lf 7822203197156533583896) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3691421747) (lf 138002668781648) (lf 3691421747) (lf 3691421747)) (lf 15101255833) (lf 3490145)) (node (node (lf 936845489248239752) (lf 7822203208151649861676) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 2056383) (lf 81373255860236) (lf 2056383) (lf 2056383)) (lf 1892547) (lf 878300893584719896)) (node (node (lf 4362346521) (lf 7822239241346715402292) (lf 4362346521) (lf 4362346521)) (node (lf 8412670172896167502018) (lf 7674737329858134196246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315726417) (lf 954870335600754742))) (node (node (node (lf 9463472261) (lf 7822230214356251344912) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577771) (lf 137998105477132) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223437) (lf 114362363281476) (lf 6510223437) (lf 6510223437)) (lf 3457327)) (node (node (lf 95117487743115) (lf 9297978751853001097240) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170917) (lf 2056310) (lf 12148170917) (lf 12148170917)) (lf 190221686292554) (lf 3277173)) (node (node (lf 117110136283269) (lf 8264961094718503436332) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559221) (lf 129751902421006) (lf 12953559221) (lf 12953559221)) (lf 6778560549) (lf 1008889885857701912)) (node (node (lf 1466531) (lf 8265096207105371308084) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 15973351456) (lf 57729259987013) (lf 57729259987013)) (lf 2072827) (lf 1135012670153392192))) (node (node (node (lf 9597689991) (lf 7896107262643771342864) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 16845766688) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 130857722282088) (lf 5704933395) (lf 5704933395)) (lf 3195205)) (node (node (lf 3154239495) (lf 8265096191712208519192) (lf 3154239495) (lf 3154239495)) (node (lf 12819292327) (lf 74774575579144) (lf 12819292327) (lf 12819292327)) (lf 794717) (lf 3441023)) (node (node (lf 14429642887) (lf 9298113870836938735660) (lf 14429642887) (lf 14429642887)) (node (lf 12819292335) (lf 90169885884436) (lf 12819292335) (lf 12819292335)) (lf 1630362445917274154) (lf 864785697394393132)) (node (node (lf 1368103) (lf 7896125297933001785398) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 950304) (lf 14027399365) (lf 14027399365)) (lf 3129406) (lf 1135019269370642508))) (node (node (node (lf 79791760605864921497911300) (lf 8264898033328603856920) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318524526761) (lf 16846274736) (lf 97318524526761) (lf 97318524526761)) (lf 65426780905495) (lf 3424597)) (node (node (lf 10035389081661512712200) (lf 7379562412976084877352) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1581225) (lf 7674737322161552801800) (lf 1581225) (lf 1581225)) (lf 193520556802128) (lf 900827137522073616)) (node (node (lf 10268876937) (lf 8265006131814288850990) (lf 10268876937) (lf 10268876937)) (node (lf 614467) (lf 108861583835156) (lf 614467) (lf 614467)) (lf 130307900154029) (lf 954870335063883822)) (node (node (lf 57727112241189) (lf 7896161332227578953792) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344237589254090412032012) (lf 11812519974) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3227913) (lf 6420151563962208682000))))) (node (node (node (node (node (lf 548875) (lf 7526956208386795044880) (lf 548875) (lf 548875)) (node (lf 92919941079177) (lf 9298167925027583557696) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510062301381) (lf 1071986464827211814) (lf 121510062301381) (lf 121510062301381)) (lf 3375377)) (node (node (lf 84122371432581) (lf 7084324427007554584600) (lf 84122371432581) (lf 84122371432581)) (node (lf 106114751783057) (lf 1130517868833275972) (lf 106114751783057) (lf 106114751783057)) (lf 14430134471) (lf 3490135)) (node (node (lf 114908697059465) (lf 7896107275837910876200) (lf 114908697059465) (lf 114908697059465)) (node (lf 499755) (lf 1071971069650927624) (lf 499755) (lf 499755)) (lf 15101321425) (lf 1008885487811190800)) (node (node (lf 1279072873855746060) (lf 7896125293534955274286) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 1728707) (lf 81371645935636) (lf 1728707) (lf 1728707)) (lf 1135037413930598604) (lf 864790095440904244))) (node (node (node (lf 7158066364012550996100) (lf 7822194185559232315408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 1130511267736879112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 15839133804) (lf 1712209) (lf 1712209)) (lf 3162407)) (node (node (lf 909820592747806859) (lf 7379508360984463310872) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12282405043) (lf 16846028880) (lf 12282405043) (lf 12282405043)) (lf 1745097) (lf 3178857)) (node (node (lf 945853788350218387) (lf 7379508371979579588652) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1548349) (lf 91268860657676) (lf 1548349) (lf 1548349)) (lf 1990851) (lf 878307490654584856)) (node (node (lf 35736342700049) (lf 7822284277342989189172) (lf 35736342700049) (lf 35736342700049)) (node (lf 1630279) (lf 129752439291926) (lf 1630279) (lf 1630279)) (lf 7852679219) (lf 900827140743299136))) (node (node (node (lf 11074117765) (lf 7379517363785671557136) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511117) (lf 137998239596558) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223377) (lf 1071971073811677254) (lf 6510223377) (lf 6510223377)) (lf 3359035)) (node (node (lf 112711552868493) (lf 8265006119719660945432) (lf 112711552868493) (lf 112711552868493)) (node (lf 846776247694688404) (lf 7305577260705321746440) (lf 846776247694688404) (lf 846776247694688404)) (lf 1827027) (lf 3219847)) (node (node (lf 954862087049461892) (lf 7896071249239915102252) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 747678904554356756) (lf 16980091053) (lf 16980091053)) (lf 7986815079) (lf 810740302842593320)) (node (node (lf 88255274378863047984037892) (lf 7379562420672666271798) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 13153894432) (lf 57729796874309) (lf 57729796874309)) (lf 1711436585662906428) (lf 954873085252239432))) (node (node (node (lf 11208351879) (lf 8265060158517142978576) (lf 11208351879) (lf 11208351879)) (node (lf 97318524510375) (lf 138000521805862) (lf 97318524510375) (lf 97318524510375)) (lf 1744981) (lf 3293511)) (node (node (lf 11745239183) (lf 6641602578033813061672) (lf 11745239183) (lf 11745239183)) (node (lf 12953510057) (lf 792724803009429512) (lf 12953510057) (lf 12953510057)) (lf 761933) (lf 734170311808974864)) (node (node (lf 13745439023113) (lf 7084360467899201519662) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028284) (lf 130853696077844) (lf 175926223028284) (lf 175926223028284)) (lf 7315742797) (lf 954870334929666092)) (node (node (lf 88859811084653856798556166) (lf 9298113876334496874550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1062946280089419812) (lf 1663051) (lf 1663051)) (lf 3293443) (lf 1135023662652096579)))) (node (node (node (node (lf 1204357) (lf 9297843639466133225488) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 9298167929425630068808) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132676) (lf 11141038118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3424537)) (node (node (lf 110511187435657) (lf 7895981166252251250712) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751733905) (lf 138001863573572) (lf 106114751733905) (lf 106114751733905)) (lf 14430036119) (lf 3473755)) (node (node (lf 114910844559501) (lf 8265060171711282511912) (lf 114910844559501) (lf 114910844559501)) (node (lf 1414164371881738282) (lf 9127657480) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1892581) (lf 1135014318145765392)) (node (node (lf 12819030159) (lf 8265096203806836424750) (lf 12819030159) (lf 12819030159)) (node (lf 46734412128261) (lf 9933062164) (lf 46734412128261) (lf 46734412128261)) (lf 9298226494919463764140) (lf 954862087988478004))) (node (node (node (lf 4630585349) (lf 7084333429808762830864) (lf 4630585349) (lf 4630585349)) (node (lf 11068316684945203691532) (lf 1130533257969762312) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436448785) (lf 7674737355146901635140) (lf 5436448785) (lf 5436448785)) (lf 3375405)) (node (node (lf 3020038157) (lf 9297969744653746339864) (lf 3020038157) (lf 3020038157)) (node (lf 16308953267) (lf 2056296) (lf 16308953267) (lf 16308953267)) (lf 15101141145) (lf 3285391)) (node (node (lf 3556974613) (lf 8264952087519248678956) (lf 3556974613) (lf 3556974613)) (node (lf 8389140541) (lf 8707800028486463782924) (lf 8389140541) (lf 8389140541)) (lf 7315726437) (lf 918841536568459288)) (node (node (lf 10625756967207516176400) (lf 7527172400960118521908) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1035945575462789314) (lf 130852889853984) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 68727329169461) (lf 954868679756505152))) (node (node (node (lf 13221798021) (lf 7379562399781945344016) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 1130512368053829652) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085524113) (lf 13288407110) (lf 123709085524113) (lf 123709085524113)) (lf 3350935)) (node (node (lf 918828891648401546) (lf 8265042148516679974936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11437512784544503578662) (lf 82472499068936) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 2056403) (lf 3441021)) (node (node (lf 10268893331) (lf 8265042159511796252716) (lf 10268893331) (lf 10268893331)) (node (lf 532543) (lf 936830091722489876) (lf 532543) (lf 532543)) (lf 6912794663) (lf 954870334661230632)) (node (node (lf 99517413499013) (lf 8265006136212335362102) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532530700077023240) (lf 114356189265952) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 139105000063164) (lf 1135017070347386952))) (node (node (node (lf 13356032135) (lf 8265105194513416765456) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 138004682555430) (lf 131403384938639) (lf 131403384938639)) (lf 12544200348022960848916) (lf 3490125)) (node (node (lf 1187857) (lf 7084360464600666636328) (lf 1187857) (lf 1187857)) (node (lf 1499289) (lf 96766150901768) (lf 1499289) (lf 1499289)) (lf 14832804045) (lf 878296495001272336)) (node (node (lf 1261025489527685140) (lf 7527091332868290822190) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 175926223011872) (lf 7674728321559367811092) (lf 175926223011872) (lf 175926223011872)) (lf 7315693613) (lf 1008900880973979692)) (node (node (lf 6715398561535624495238) (lf 7896107289032050409536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980235) (lf 108862657576996) (lf 13758980235) (lf 13758980235)) (lf 3449251) (lf 1135024764781297750)))) (node (node (node (node (lf 1204359) (lf 7895963147455695224848) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 8265105227498765598796) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 130855172702278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3473693)) (node (node (lf 7379454313395251101828) (lf 6715398552731947221016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 864788446912512144) (lf 1130533262130511942) (lf 864788446912512144) (lf 864788446912512144)) (lf 14430150857) (lf 3375457)) (node (node (lf 7674638247921714299016) (lf 9298167911833444024360) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 2056381) (lf 666609712812425228) (lf 2056381) (lf 2056381)) (lf 1876131) (lf 783715955561054232)) (node (node (lf 14899724430) (lf 7084369478396991160372) (lf 14899724430) (lf 14899724430)) (node (lf 112713432342661) (lf 11812388886) (lf 112713432342661) (lf 112713432342661)) (lf 131407344877742) (lf 1135006073083625524))) (node (node (node (lf 2483200005) (lf 6715425569931664982032) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856010252) (lf 1130512367516958732) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6510223377) (lf 936856481612562500) (lf 6510223377) (lf 6510223377)) (lf 3506477)) (node (node (lf 5167489029) (lf 7822239225953552613400) (lf 5167489029) (lf 5167489029)) (node (lf 64324987297813) (lf 16846274676) (lf 64324987297813) (lf 64324987297813)) (lf 761939) (lf 3482023)) (node (node (lf 5704687637) (lf 7527091331768779194412) (lf 5704687637) (lf 5704687637)) (node (lf 499757) (lf 15973056524) (lf 499757) (lf 499757)) (lf 7315693637) (lf 963877532842246168)) (node (node (lf 1351843) (lf 8265060178308352278580) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 11140382752) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986896983) (lf 1008911880586788928))) (node (node (node (lf 2617434119) (lf 8265006115321614434320) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488486540) (lf 138000521674774) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159329702032) (lf 13959495760) (lf 123159329702032) (lf 123159329702032)) (lf 3522881)) (node (node (lf 1140973575) (lf 8265060162915189489688) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730988573316399126) (lf 891787497707929608) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6510321749) (lf 3359103)) (node (node (lf 12282159251) (lf 9298077842039919706156) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 792723704303091732) (lf 12953575607) (lf 12953575607)) (lf 7047274537) (lf 783720904101576748)) (node (node (lf 8412490009117514285188) (lf 8265042165009354391606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 110514274869385) (lf 852000) (lf 110514274869385) (lf 110514274869385)) (lf 3129462) (lf 1008918473160097859))) (node (node (node (lf 40134926016521) (lf 6641584554839210524696) (lf 40134926016521) (lf 40134926016521)) (node (lf 8781505959783715651726) (lf 138002669371472) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 990909030104334484) (lf 3490127)) (node (node (lf 44531361882121) (lf 7084369471799921393704) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482921) (lf 882780300735184904) (lf 1482921) (lf 1482921)) (lf 1843423) (lf 864780748316999696)) (node (node (lf 10268893321) (lf 7527136368864564609070) (lf 10268893321) (lf 10268893321)) (node (lf 1597507) (lf 7674737328758622568468) (lf 1597507) (lf 1597507)) (lf 68726792233005) (lf 864786796906020910)) (node (node (lf 8486322024707295297670) (lf 7896125303430559924288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 15973253156) (lf 44535388872717) (lf 44535388872717)) (lf 3383707) (lf 1135030264486920288)))) (node (node (node (node (lf 1335435) (lf 6641602564839673528336) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 9298167937122211463254) (lf 11745468587) (lf 11745468587)) (node (lf 5436399631) (lf 13960085584) (lf 5436399631) (lf 5436399631)) (lf 3178789)) (node (node (lf 1006739467) (lf 7895990173451506008088) (lf 1006739467) (lf 1006739467)) (node (lf 3557187603) (lf 1130533262801600592) (lf 3557187603) (lf 3557187603)) (lf 1761481) (lf 3514795)) (node (node (lf 10134659219) (lf 8264925065921484406828) (lf 10134659219) (lf 10134659219)) (node (lf 1466539) (lf 96766418747404) (lf 1466539) (lf 1466539)) (lf 1892515) (lf 819744752580083736)) (node (node (lf 6509830169) (lf 8264961099116549947444) (lf 6509830169) (lf 6509830169)) (node (lf 7822338331541218279556) (lf 936831192845123606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 24696946792) (lf 963870386754863158))) (node (node (node (lf 10000343173) (lf 7896017190651223769104) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 16845471756) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395921) (lf 130855037894724) (lf 53331750395921) (lf 53331750395921)) (lf 3506479)) (node (node (lf 112709673787531) (lf 7379562404179991855128) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148170901) (lf 5460866824533992112136) (lf 12148170901) (lf 12148170901)) (lf 1827037) (lf 3309941)) (node (node (lf 810731505810817156) (lf 9297978762848117375020) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953559213) (lf 15973072910) (lf 12953559213) (lf 12953559213)) (lf 15906676933) (lf 1008913529116033048)) (node (node (lf 1351717) (lf 9298113875234985246772) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1441824) (lf 40136939708425) (lf 40136939708425)) (lf 2056435) (lf 1135014321366990912))) (node (node (node (lf 10134560903) (lf 8265042144118633463824) (lf 10134560903) (lf 10134560903)) (node (lf 1360121175480811558) (lf 138002668584992) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 14430150867) (lf 15838576744) (lf 14430150867) (lf 14430150867)) (lf 3227973)) (node (node (lf 9731956875) (lf 9298113859841822457880) (lf 9731956875) (lf 9731956875)) (node (lf 12282290327) (lf 9127067656) (lf 12282290327) (lf 12282290327)) (lf 6241820749) (lf 3473791)) (node (node (lf 14429905047) (lf 8265105209906579554348) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 792724803814735892) (lf 1564855) (lf 1564855)) (lf 16040960235) (lf 878307491996762156)) (node (node (lf 30239724216359) (lf 8265060179407863906358) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455598217) (lf 966688) (lf 114912455598217) (lf 114912455598217)) (lf 25636552766) (lf 963886874261880899))) (node (node (node (lf 79791760605869319544422404) (lf 9297915701458217795608) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 106114751783085) (lf 16845766772) (lf 106114751783085) (lf 106114751783085)) (lf 1540295949585891398) (lf 3359063)) (node (node (lf 79724190736521) (lf 7822284270745919422504) (lf 79724190736521) (lf 79724190736521)) (node (lf 1581209) (lf 891787499989942280) (lf 1581209) (lf 1581209)) (lf 1585320401323032608) (lf 954852740864573456)) (node (node (lf 1253525) (lf 9298023799943902789678) (lf 1253525) (lf 1253525)) (node (lf 680003) (lf 936830093333495828) (lf 680003) (lf 680003)) (lf 139104127590605) (lf 1008901980485607470)) (node (node (lf 57727112241161) (lf 8265096213702441074752) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827885064449117683724) (lf 1071964474594328614) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 3293449) (lf 6641512492847125954576))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822104113566684741648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 7822338331533634011208) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 129753513033766) (lf 130306155323589) (lf 130306155323589)) (lf 3408145)) (node (node (lf 92918464454789) (lf 7379472332187444281368) (lf 92918464454789) (lf 92918464454789)) (node (lf 106114751766697) (lf 138001863475268) (lf 106114751766697) (lf 106114751766697)) (lf 14430134423) (lf 3359067)) (node (node (lf 114910844559503) (lf 8265042157312772997160) (lf 114910844559503) (lf 114910844559503)) (node (lf 516147) (lf 114358336749576) (lf 516147) (lf 516147)) (lf 15101305041) (lf 1008913528579162128)) (node (node (lf 1279072875734892564) (lf 8265060175009817395246) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 1613893) (lf 129752305074196) (lf 1613893) (lf 1613893)) (lf 1135037413930598572) (lf 878307492533633076))) (node (node (node (lf 1089541) (lf 7895981161854204739600) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1130512367248523272) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 15973351540) (lf 5436448841) (lf 5436448841)) (lf 3309863)) (node (node (lf 1155085) (lf 7527082313574408159256) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 138004547862632) (lf 12148170899) (lf 12148170899)) (lf 14295834777) (lf 3211625)) (node (node (lf 1220629) (lf 7527082324569524437036) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 130853696012300) (lf 4362575925) (lf 4362575925)) (lf 1990819) (lf 900809545872900120)) (node (node (lf 53328528744465) (lf 7896071253637961613364) (lf 53328528744465) (lf 53328528744465)) (node (lf 5839069255) (lf 747687700647411744) (lf 5839069255) (lf 5839069255)) (lf 137455262646450) (lf 918839888039215168))) (node (node (node (lf 13221601413) (lf 7896026197850478526480) (lf 13221601413) (lf 13221601413)) (node (lf 130304812916909) (lf 1130533258372415502) (lf 130304812916909) (lf 130304812916909)) (node (lf 123709085556937) (lf 114362497499206) (lf 123709085556937) (lf 123709085556937)) (lf 3391803)) (node (node (lf 774698310208405636) (lf 9298023787849274884120) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 666607518621007880) (lf 1499191) (lf 1499191)) (lf 1827019) (lf 3375485)) (node (node (lf 954862087250813060) (lf 8265006130714777223212) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564735) (lf 96766955618324) (lf 1564735) (lf 1564735)) (lf 7047274567) (lf 864783498371137576)) (node (node (lf 88255274414891845003001860) (lf 7527136373262611120182) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 108858631045152) (lf 44535120437257) (lf 44535120437257)) (lf 1711436585126035516) (lf 963880277192015939))) (node (node (node (lf 13355835527) (lf 9298077826646756917264) (lf 13355835527) (lf 13355835527)) (node (lf 97318524510351) (lf 1130511269750145062) (lf 97318524510351) (lf 97318524510351)) (lf 64327135158341) (lf 3457353)) (node (node (lf 11745222795) (lf 7379472340983537303592) (lf 11745222795) (lf 11745222795)) (node (lf 12953510041) (lf 91268592222216) (lf 12953510041) (lf 12953510041)) (lf 1024093) (lf 878285499884830736)) (node (node (lf 18143619768329) (lf 7896017207143898185774) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187619047702560) (lf 96766956322836) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 7315742765) (lf 963864889196724268)) (node (node (lf 88859811120682653817520134) (lf 9298167919530025418806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 630859) (lf 130853696208932) (lf 630859) (lf 630859)) (lf 3318163) (lf 1135023667417153620)))) (node (node (node (node (lf 1335429) (lf 6641584550441164013584) (lf 1335429) (lf 1335429)) (node (lf 97318121808009) (lf 7896161338824648720460) (lf 97318121808009) (lf 97318121808009)) (node (lf 8117504253868195217548) (lf 891820490170613828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3375389)) (node (node (lf 110512261177481) (lf 8264916047727113371672) (lf 110512261177481) (lf 110512261177481)) (node (lf 864788446912544936) (lf 16845930564) (lf 864788446912544936) (lf 864788446912544936)) (lf 122609976533143) (lf 3490139)) (node (node (lf 114910844559497) (lf 8265096200508301541416) (lf 114910844559497) (lf 114910844559497)) (node (lf 1564861) (lf 1071986462813945864) (lf 1564861) (lf 1564861)) (lf 1925349) (lf 756694357796782104)) (node (node (lf 12751913102) (lf 9298113871936450363438) (lf 12751913102) (lf 12751913102)) (node (lf 97926681079912863791333380) (lf 82471291191318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1135037413527748780) (lf 954870335466537012))) (node (node (node (lf 1409392645) (lf 7895990169053459496976) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059428) (lf 138004682309640) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6510223433) (lf 891820485338775620) (lf 6510223433) (lf 6510223433)) (lf 3391789)) (node (node (lf 5167521805) (lf 7084369463003828371480) (lf 5167521805) (lf 5167521805)) (node (lf 1482805) (lf 138004683128940) (lf 1482805) (lf 1482805)) (lf 1843353) (lf 3375473)) (node (node (lf 5704458261) (lf 9297969755648862617644) (lf 5704458261) (lf 5704458261)) (node (lf 4094074925) (lf 114358605185036) (lf 4094074925) (lf 4094074925)) (lf 7852597349) (lf 954852741401444376)) (node (node (lf 303139) (lf 7822320306140008218676) (lf 303139) (lf 303139)) (node (lf 963880284776317062) (lf 11006148640) (lf 963880284776317062) (lf 963880284776317062)) (lf 64328208916533) (lf 954870336271843392))) (node (node (node (lf 1006706695) (lf 7527136352371890192400) (lf 1006706695) (lf 1006706695)) (node (lf 6936768500368374268044) (lf 1130517865612050452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123159329734856) (lf 15973531718) (lf 123159329734856) (lf 123159329734856)) (lf 3375425)) (node (node (lf 918828891447050372) (lf 9298059816646293913624) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437512784544503578646) (lf 738665108095631368) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 2056395) (lf 3473789)) (node (node (lf 10268893319) (lf 7822338316140471222316) (lf 10268893319) (lf 10268893319)) (node (lf 4228309039) (lf 130851816079380) (lf 4228309039) (lf 4228309039)) (lf 16040911047) (lf 1008898686447255592)) (node (node (lf 125905692565637) (lf 9298023804341949300790) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532530700077006856) (lf 130855843004448) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 139104999932092) (lf 954875284275494988))) (node (node (node (lf 1122313) (lf 9298122862643030704144) (lf 1122313) (lf 1122313)) (node (lf 7010555477762724118670) (lf 16845684774) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12544308438262509879316) (lf 3359055)) (node (node (lf 9346855575561) (lf 7822230227550390878248) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953493673) (lf 130853695979528) (lf 12953493673) (lf 12953493673)) (lf 16980353237) (lf 878297594512916496)) (node (node (lf 1261021641035644936) (lf 7896026214343152943150) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953575601) (lf 882786897804951572) (lf 12953575601) (lf 12953575601)) (lf 8389501005) (lf 1008913530458210348)) (node (node (lf 8486322024707362447522) (lf 8265042170506912530496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053954476615417994) (lf 114360215797796) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3482023) (lf 1135030259721961507)))) (node (node (node (node (lf 1335431) (lf 8264898028930557345808) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 9298122895628379537484) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 13288996934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3490077)) (node (node (lf 7379454317793297612932) (lf 7084333434206809341976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 864788446778294416) (lf 138001997791302) (lf 864788446778294416) (lf 864788446778294416)) (lf 1761493) (lf 3408225)) (node (node (lf 936845489248256140) (lf 7084333445201925619756) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1564851) (lf 7231790286609372577804) (lf 1564851) (lf 1564851)) (lf 1925351) (lf 878297595049787416)) (node (node (lf 122058542596238) (lf 7379517383576880857140) (lf 122058542596238) (lf 122058542596238)) (node (lf 125908377247941) (lf 7674728322658879438870) (lf 125908377247941) (lf 125908377247941)) (lf 16040935598) (lf 864791194952532022))) (node (node (node (lf 4630683653) (lf 7084360451406527102992) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 1130517865075179532) (lf 97318390292645) (lf 97318390292645)) (node (lf 663569) (lf 8707800059272789360708) (lf 663569) (lf 663569)) (lf 3359023)) (node (node (lf 5167751181) (lf 7896026202248525037592) (lf 5167751181) (lf 5167751181)) (node (lf 11363464594523139899412) (lf 16846274678) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 761931) (lf 3178869)) (node (node (lf 99516071190675) (lf 7822239236948668891180) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107757) (lf 6051198666989325418510) (lf 8389107757) (lf 8389107757)) (lf 7852564549) (lf 1008889885857439768)) (node (node (lf 1368227) (lf 9298077846437966217268) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 107763951239200) (lf 1646665) (lf 1646665)) (lf 7986798679) (lf 1008911876090257472))) (node (node (node (lf 4764917767) (lf 9298023783451228373008) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 138004682424342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 129756331606096) (lf 5839167571) (lf 5839167571)) (lf 3547567)) (node (node (lf 3154255887) (lf 9298077831044803428376) (lf 3154255887) (lf 3154255887)) (node (lf 12282388647) (lf 74773770272776) (lf 12282388647) (lf 12282388647)) (lf 6510321741) (lf 3383707)) (node (node (lf 14429642899) (lf 7896161321232462676012) (lf 14429642899) (lf 14429642899)) (node (lf 12953575599) (lf 7305649324896429572116) (lf 12953575599) (lf 12953575599)) (lf 7047028777) (lf 878300894926897196)) (node (node (lf 8412526037914533249156) (lf 9298059833138968330294) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 15838576672) (lf 14027399367) (lf 14027399367)) (lf 25636552766) (lf 1008918479804039244))) (node (node (node (lf 40134926082057) (lf 7084306412609045069848) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715618958) (lf 16845766760) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1761367) (lf 3375445)) (node (node (lf 10035389081661512728588) (lf 7379517376979811090472) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1482905) (lf 1071964472581062664) (lf 1482905) (lf 1482905)) (lf 1827031) (lf 878307490117713936)) (node (node (lf 10268893321) (lf 7822284274044454305838) (lf 10268893321) (lf 10268893321)) (node (lf 565315) (lf 891794097059708948) (lf 565315) (lf 565315)) (lf 139104127639757) (lf 878307492130979886)) (node (node (lf 1384489) (lf 8265060184905422045248) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 96768164167718) (lf 59928820162573) (lf 59928820162573)) (lf 3178761) (lf 6198790635077291409424)))) (node (node (node (node (lf 1597579) (lf 6715389541134645952528) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 1130480481410842632) (lf 11611234443) (lf 11611234443)) (node (lf 183623811153990) (lf 15973351528) (lf 183623811153990) (lf 183623811153990)) (lf 3195173)) (node (node (lf 9597722763) (lf 8264925054926368129048) (lf 9597722763) (lf 9597722763)) (node (lf 7717953587) (lf 138004682899536) (lf 7717953587) (lf 7717953587)) (lf 1761433) (lf 3539297)) (node (node (lf 14161191059) (lf 9297942734051098345516) (lf 14161191059) (lf 14161191059)) (node (lf 2056371) (lf 936825693675978764) (lf 2056371) (lf 2056371)) (lf 1990891) (lf 819738699561877528)) (node (node (lf 4362346513) (lf 9297978767246163886132) (lf 4362346513) (lf 4362346513)) (node (lf 8412634141899923931268) (lf 1071971070590451734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 24696946768) (lf 1008906378532118582))) (node (node (node (lf 11074084997) (lf 8264952072126085890064) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511141) (lf 138000521609230) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448785) (lf 13154189380) (lf 5436448785) (lf 5436448785)) (lf 3391797)) (node (node (lf 112711552835723) (lf 7527136356769936703512) (lf 112711552835723) (lf 112711552835723)) (node (lf 12685058213) (lf 630578716770140168) (lf 12685058213) (lf 12685058213)) (lf 1810643) (lf 3252619)) (node (node (lf 954846693886673028) (lf 7379562415175108132908) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16980123837) (lf 792716007721582612) (lf 16980123837) (lf 16980123837)) (lf 15906676901) (lf 1134996726496591896)) (node (node (lf 29140078370853) (lf 8265105214304626065460) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 891820483057057824) (lf 57729796874311) (lf 57729796874311)) (lf 2056427) (lf 918844288233209928))) (node (node (node (lf 11208302727) (lf 9298059812248247402512) (lf 11208302727) (lf 11208302727)) (node (lf 1360112928808026126) (lf 16845176864) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 14295916691) (lf 1949800) (lf 14295916691) (lf 14295916691)) (lf 3293509)) (node (node (lf 96216999387275) (lf 8265105198911463276568) (lf 96216999387275) (lf 96216999387275)) (node (lf 12953510069) (lf 792723703497785352) (lf 12953510069) (lf 12953510069)) (lf 8389369941) (lf 3506559)) (node (node (lf 7896026202252887867526) (lf 9298122878036193493036) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564847) (lf 91269397528596) (lf 1564847) (lf 1564847)) (lf 15906726059) (lf 900827139401121836)) (node (node (lf 56628003282983) (lf 9298077847537477845046) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490495625) (lf 792724804888477732) (lf 13490495625) (lf 13490495625)) (lf 3187075) (lf 1008922871206674499))) (node (node (node (lf 79791760605869320014209030) (lf 6420241640352802766872) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318524526737) (lf 16845766774) (lf 97318524526737) (lf 97318524526737)) (lf 1540278906820018198) (lf 3408215)) (node (node (lf 97316511015053) (lf 7896071247040891846696) (lf 97316511015053) (lf 97316511015053)) (node (lf 1384601) (lf 1071965572092706824) (lf 1384601) (lf 1384601)) (lf 193520556802080) (lf 954870333050617872)) (node (node (lf 1253513) (lf 7822320302841473335342) (lf 1253513) (lf 1253513)) (node (lf 1614019) (lf 1071971070456234004) (lf 1614019) (lf 1614019)) (lf 139104127590573) (lf 1008913530592428078)) (node (node (lf 57727112224777) (lf 9298113881832055013440) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 8707800042780114944038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3178765) (lf 6715299469142098378768))))) (node (node (node (node (node (lf 1106053) (lf 7895891089861657165840) (lf 1106053) (lf 1106053)) (node (lf 97318121824393) (lf 8265060189303468556360) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724033677) (lf 15973269542) (lf 114912724033677) (lf 114912724033677)) (lf 3457297)) (node (node (lf 110510650499205) (lf 7527046284777389129752) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390276241) (lf 1130533261996294212) (lf 97318390276241) (lf 97318390276241)) (lf 14967038151) (lf 3391835)) (node (node (lf 97316510998665) (lf 9298059825442386935848) (lf 97316510998665) (lf 97316510998665)) (node (lf 516139) (lf 130851011362824) (lf 516139) (lf 516139)) (lf 123709958095056) (lf 1134986279256350736)) (node (node (lf 1279072875734892556) (lf 9298077843139431333934) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 46734412161093) (lf 130851816767508) (lf 46734412161093) (lf 46734412161093)) (lf 1067481769849749676) (lf 900818892459933748))) (node (node (node (lf 872488965) (lf 8264916043329066860560) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 1130517864806744072) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223437) (lf 1949872) (lf 6510223437) (lf 6510223437)) (lf 3424553)) (node (node (lf 1140957195) (lf 7896017195049270280216) (lf 1140957195) (lf 1140957195)) (node (lf 16308936883) (lf 16846274664) (lf 16308936883) (lf 16308936883)) (lf 1745049) (lf 3309929)) (node (node (lf 3556941843) (lf 7822230229749414133804) (lf 3556941843) (lf 3556941843)) (node (lf 4362575917) (lf 11812306956) (lf 4362575917) (lf 4362575917)) (lf 8929278100447367282850) (lf 900803493190197272)) (node (node (lf 53330676293657) (lf 8265006135112823734324) (lf 53330676293657) (lf 53330676293657)) (node (lf 6912794631) (lf 96768029392928) (lf 6912794631) (lf 6912794631)) (lf 68727329415221) (lf 918841539252813888))) (node (node (node (lf 11074183301) (lf 8264961079325340647440) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 16845488142) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724066449) (lf 130855172112454) (lf 114912724066449) (lf 114912724066449)) (lf 3473723)) (node (node (lf 918813498284261508) (lf 7822320290746845429784) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633258023) (lf 81372987424776) (lf 65424633258023) (lf 65424633258023)) (lf 2056415) (lf 3391869)) (node (node (lf 1237015) (lf 9298023798844391161900) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 882786895388737556) (lf 4362592311) (lf 4362592311)) (lf 7047274535) (lf 900827139132686376)) (node (node (lf 88255274414894044026257412) (lf 7822284278442500816950) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 130855171833888) (lf 57729259970569) (lf 57729259970569)) (lf 14020088509751603462204) (lf 1008916280780783688))) (node (node (node (lf 11208417415) (lf 7896161305839299887120) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221927) (lf 1130517866820010022) (lf 131403519221927) (lf 131403519221927)) (lf 46734814781461) (lf 3391821)) (node (node (lf 11745222791) (lf 8264916056523206393896) (lf 11745222791) (lf 11745222791)) (node (lf 1581239) (lf 882802293115224072) (lf 1581239) (lf 1581239)) (lf 15101305037) (lf 756694357259911184)) (node (node (lf 18143619751945) (lf 8264952088618760306734) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187619047702560) (lf 11812372500) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 8389501029) (lf 1008900880973791267)) (node (node (lf 100617059360903) (lf 7527172407557188288576) (lf 100617059360903) (lf 100617059360903)) (node (lf 876619) (lf 11812503588) (lf 876619) (lf 876619)) (lf 3326211) (lf 1008923970718318659)))) (node (node (node (node (lf 1597573) (lf 7084306408210998558736) (lf 1597573) (lf 1597573)) (node (lf 11342749833) (lf 8265096220299510841420) (lf 11342749833) (lf 11342749833)) (node (lf 8707800064226900869260) (lf 107763951534148) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3391773)) (node (node (lf 6198790635083801870468) (lf 9297933715856727310360) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 797232803100295312) (lf 1130517868967493702) (lf 797232803100295312) (lf 797232803100295312)) (lf 999917328870719638) (lf 3539291)) (node (node (lf 792713258540826760) (lf 9298113868637915480104) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1548467) (lf 129751499767816) (lf 1548467) (lf 1548467)) (lf 1990885) (lf 774708756306296856)) (node (node (lf 14899396750) (lf 8265105211006091182126) (lf 14899396750) (lf 14899396750)) (node (lf 97926681115941660810297348) (lf 10066591766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040935654) (lf 1008905283517022260))) (node (node (node (lf 2483134469) (lf 8264925050528321617936) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 16845438984) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 663625) (lf 1071965576119238724) (lf 663625) (lf 663625)) (lf 3440941)) (node (node (lf 42334217707533) (lf 7379517368183718068248) (lf 42334217707533) (lf 42334217707533)) (node (lf 29140480991253) (lf 138004547928172) (lf 29140480991253) (lf 29140480991253)) (lf 1646745) (lf 3408241)) (node (node (lf 46732801155093) (lf 7084369473998944649260) (lf 46732801155093) (lf 46732801155093)) (node (lf 499765) (lf 1071986463082381324) (lf 499765) (lf 499765)) (lf 7047258181) (lf 954870333587488792)) (node (node (lf 319523) (lf 8265042163909842763828) (lf 319523) (lf 319523)) (node (lf 1035937878814244998) (lf 96768163627040) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13724936101522781798452) (lf 963877535526600768))) (node (node (node (lf 2617319431) (lf 7822284257551779889168) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 137998642249748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912656949392) (lf 1062963868517335120) (lf 114912656949392) (lf 114912656949392)) (lf 3408193)) (node (node (lf 918828891648401540) (lf 7822338305145354944536) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11437512780695877238806) (lf 747672307484590088) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1126021967398977738) (lf 3506557)) (node (node (lf 12282175639) (lf 7896125292435443646508) (lf 12282175639) (lf 12282175639)) (node (lf 516151) (lf 81371645345812) (lf 516151) (lf 516151)) (lf 16040911015) (lf 1008913530189774888)) (node (node (lf 6641602578041397330052) (lf 7527172402059630149686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912455614661) (lf 13959299104) (lf 114912455614661) (lf 114912455614661)) (lf 1139548160517701820) (lf 963882481382768716))) (node (node (node (lf 22541666230281) (lf 9298167898639304491024) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781505959783715651750) (lf 138001864065092) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14295916741) (lf 3408207)) (node (node (lf 18143082831885) (lf 8264952085320225423400) (lf 18143082831885) (lf 18143082831885)) (node (lf 12953493657) (lf 11812274184) (lf 12953493657) (lf 12953493657)) (lf 16980353229) (lf 810737552788455440)) (node (node (lf 84122774184073) (lf 8264961095818015064110) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559217) (lf 1071964473386369044) (lf 12953559217) (lf 12953559217)) (lf 8389500973) (lf 1135001675037114412)) (node (node (lf 8486285992611741450374) (lf 9298059838636526469184) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 11006705700) (lf 1679437) (lf 1679437)) (lf 3514795) (lf 1135030262339436640)))) (node (node (node (node (lf 1597575) (lf 9297915697060171284496) (lf 1597575) (lf 1597575)) (node (lf 3154468875) (lf 9298167931624653324364) (lf 3154468875) (lf 3154468875)) (node (lf 5436432455) (lf 1062963873080770640) (lf 5436432455) (lf 5436432455)) (lf 3522845)) (node (node (lf 7379454317793767399558) (lf 7527055291976643887128) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1466419) (lf 16845946950) (lf 1466419) (lf 1466419)) (lf 1843415) (lf 3473761)) (node (node (lf 936845489248256136) (lf 7527055302971760164908) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1564843) (lf 7305577262904345001996) (lf 1564843) (lf 1564843)) (lf 1990887) (lf 810737553325326360)) (node (node (lf 2214797329) (lf 7527091336166825705524) (lf 2214797329) (lf 2214797329)) (node (lf 117111747289221) (lf 1071964473520586774) (lf 117111747289221) (lf 117111747289221)) (lf 16040902830) (lf 878307492667850806))) (node (node (node (lf 4630814725) (lf 7379508356586416799760) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 137998105378828) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 1071971073677459524) (lf 5436448841) (lf 5436448841)) (lf 3408175)) (node (node (lf 81000834017446539126980612) (lf 8264961083723387158552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363716799950764785684) (lf 2056430) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 680011) (lf 3228021)) (node (node (lf 117110136283283) (lf 7896026213243641315372) (lf 117110136283283) (lf 117110136283283)) (node (lf 1024061) (lf 90169483231246) (lf 1024061) (lf 1024061)) (lf 7852564517) (lf 1008895936929988632)) (node (node (lf 1400995) (lf 7896161325630509187124) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 11812012064) (lf 44535120453701) (lf 44535120453701)) (lf 7986667575) (lf 1008913531800387648))) (node (node (node (lf 4765048839) (lf 7822320286348798918672) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488437388) (lf 16845553686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7718215763) (lf 15973613648) (lf 7718215763) (lf 7718215763)) (lf 3178821)) (node (node (lf 3154239499) (lf 7896161310237346398232) (lf 3154239499) (lf 3154239499)) (node (lf 12282388631) (lf 130851010773000) (lf 12282388631) (lf 12282388631)) (lf 8389402717) (lf 3408255)) (node (node (lf 12282159239) (lf 8265096202707324796972) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 1071946881200062484) (lf 1581247) (lf 1581247)) (lf 13282128667113555558440) (lf 819749701120606252)) (node (node (lf 8412526040113556504708) (lf 7822338321638029361206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 1949728) (lf 13490512009) (lf 13490512009)) (lf 25636552766) (lf 1135019267223158860))) (node (node (node (lf 79791760533807327459983364) (lf 7527028270378879615000) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8781505959233624260750) (lf 138004548419692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 65426781003847) (lf 3391829)) (node (node (lf 10035389081661512728584) (lf 8264961092519480180776) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12953395353) (lf 107761266884616) (lf 12953395353) (lf 12953395353)) (lf 1843297) (lf 900809545336029200)) (node (node (lf 1253527) (lf 7896071250339426730030) (lf 1253527) (lf 1253527)) (node (lf 581699) (lf 891794097865015316) (lf 581699) (lf 581699)) (lf 139104127639725) (lf 900827139535339566)) (node (node (lf 22542605918217) (lf 9298077853035035983936) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 130853696225318) (lf 59928551661581) (lf 59928551661581)) (lf 3211529) (lf 6346364587667236257808)))) (node (node (node (node (lf 1335443) (lf 7084324422609508073488) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 137997836353544) (lf 15772000427) (lf 15772000427)) (node (lf 183623811153934) (lf 1441896) (lf 183623811153934) (lf 183623811153934)) (lf 3260709)) (node (node (lf 11476787339) (lf 9297942723055982067736) (lf 11476787339) (lf 11476787339)) (node (lf 3691405331) (lf 138002668879952) (lf 3691405331) (lf 3691405331)) (lf 15101239497) (lf 3162467)) (node (node (lf 12013723795) (lf 6715425585324827770924) (lf 12013723795) (lf 12013723795)) (node (lf 2056363) (lf 130851279208460) (lf 2056363) (lf 2056363)) (lf 1925315) (lf 864780748853870616)) (node (node (lf 6509830161) (lf 7379562419573154644020) (lf 6509830161) (lf 6509830161)) (node (lf 8412670170696942895236) (lf 130851950886934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 24696914000) (lf 1008913531129298998))) (node (node (node (lf 13221568645) (lf 9297969740255699828752) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 1130511268139532302) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 936857581124190278) (lf 6510223433) (lf 6510223433)) (lf 3424565)) (node (node (lf 95117487743109) (lf 7822284261949826400280) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685058197) (lf 666607513789169672) (lf 12685058197) (lf 12685058197)) (lf 1810635) (lf 3449251)) (node (node (lf 954862087250813074) (lf 7527136367765052981292) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12685058221) (lf 82473304375316) (lf 12685058221) (lf 12685058221)) (lf 15369543845) (lf 1135014318682636312)) (node (node (lf 29139809902597) (lf 9298122882434240004148) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535120453641) (lf 936856480001851424) (lf 44535120453641) (lf 44535120453641)) (lf 2072701) (lf 954873083104755784))) (node (node (node (lf 13355786375) (lf 7822338300747308433424) (lf 13355786375) (lf 13355786375)) (node (lf 1360121175480811534) (lf 2056224) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 16309215443) (lf 15973843052) (lf 16309215443) (lf 16309215443)) (lf 3342661)) (node (node (lf 9731956871) (lf 9298122867041077215256) (lf 9731956871) (lf 9731956871)) (node (lf 12282405017) (lf 7305649318299359805448) (lf 12282405017) (lf 12282405017)) (lf 761941) (lf 3539327)) (node (node (lf 1253401) (lf 9298167914032467279916) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 891809493175287828) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 918828892922937388)) (node (node (lf 30239724199943) (lf 7896161326730020814902) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027399305) (lf 91270471270436) (lf 14027399305) (lf 14027399305)) (lf 3195139) (lf 1008922877850550356))) (node (node (node (lf 79791760605869320014209028) (lf 6641602569237720039448) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 106114751783081) (lf 2056368) (lf 106114751783081) (lf 106114751783081)) (lf 1540295949585891350) (lf 3424599)) (node (node (lf 114908697059469) (lf 8265006128515753967656) (lf 114908697059469) (lf 114908697059469)) (node (lf 864791196094234776) (lf 108860778528776) (lf 864791196094234776) (lf 864791196094234776)) (lf 1585320401323032608) (lf 963859940119330832)) (node (node (lf 2214764557) (lf 8265042160611307880494) (lf 2214764557) (lf 2214764557)) (node (lf 1630403) (lf 114359142055956) (lf 1630403) (lf 1630403)) (lf 130307497500845) (lf 1135014320159031342)) (node (node (lf 1333122667058085896) (lf 8265105220901695832128) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 100344827939109294114897932) (lf 1071971071664193574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3195149) (lf 7084234350616960499728))))))
set_option maxRecDepth 524288 in
private def p20906 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x78e0d781e28cab0d7464c46178caa185a323c69b0c8d19ce34d86988cd71a6c339464b8d3619aa2f3c64b0bcd001634880048ab31acc2ac46698d6619a2332c6b30cc9181e35986068c7f1afc31f46278d7e189a322c6c90c89178e36485e28ccf1b2433346858daa1a122ffc6c30bfd156635485588a131a8428444b98d1e12e2344c68909711a1e34584b88d0b1a1425c46478d1a12e2322c68709710c2e323830a8bc7191418540058bc600122f3c5e70009147628e85849a47015c6914d178366345a090c383024105162dc81448bc30df42f04cdd86ae33721d6c069075916962dd85a4844706dc11141ef836a07ba0f6c1b503d90fb61c083ec83af06cc0eb41d5836607520e8c1b303a1074e0d981d283d706d40f5439b86fa0e6a1d0c37d074117362dc85cc8b9716e42e545c98b7217221d8c37f076111861c18460839f06cc0e74c89866e32221cec37d07390e661be839883e306dc0f84ccf86fa333a314c4ef0c51350e203839c9a83008c28c81ee99fb052c0114257820e023a0f2c547035e33f40f2425184a20c4412b4d3f842204040474d3d82021892647c359191d34ee1ae81929a730fac20842d585aa0c8269bc03f07ba348269ac0a101d133f667e85569a67023c00480e88cef1b2433b4d318c1e0d821c7c375071d34be0d781e483e315740f840ed81da01e2696c52d1a3134ae65c8d189a5314d423485b08cc705e401d80948c871b54321830a8cbb0d5c0c645e582f200ec048416f82de02521cfc33b04990afe1be839e85770afc15d832089130b5c19042c984b203a2132c3770592152469182398912198a0f8c2650472027c111407f836a07c203ec5e50cb9000603e800100fd349e1ba802b071d34962ad859299a305c46684d23835e152c0f2462582fa084404b424384d2165211bc243046e0c82244c6910c4912162448485099d33d62ab86610d4533261bf83d319e901ae0358cc880a70b2402945498a9211e41d445fb8d2217ea690c17500b60252029c1af0a8e014c0f243ab86fe0eaa68fcd1d13520cd44904d1d86560c94193892c95b300e4047801101912b3655f8ad905662b322c6c1b30086073a2c4c11b027514362c6850d0b11346e36686318d6618c268cc5450aad345e29f81d68be710d42f946c784be1b1c36486369a2b10d46514d13861a34462798192965702bc5954d0f8a1614342c84d0d8cce1b243374d0b990a097a316c62d0d921b5a64bcc97099d0ffe1aa83fe9a1303a40c64d078dbe192618586550c910b361668d058db2190635f86408b9f067c2e74d03813a031a10ec1b7043a008a0e1c02903851ae61bb805707511aae35586b89a0306d42a78526824304842428460838706b41df81f7009e070c67fc0790c3b187436185f699fb165c3514cfb87920ef45124cf9843609b233cc6bf0cf133de1be83dd19eb00fc1cf4cf386920d8a2f4c6c70bd22ebe34a84fc8d830cac2e0438d86ea0e32330c6c10cc12e9e5d38bb703f22eba678c1ad038533be1ba852f07860e32676c19106ba1652675c3e509aa0fe2067c4f50329032e0658009019d321e1ad8c8699cb339427e4cd38692334a674c3350ae61712673c4ff19cb0d9c671c6990d3619421ffc21b04f609ca1fdc3fb096a0ffa670c4d309f117462dc84ed0ba1337e270856d18f5337625d81928b9f065c0ce88c2828b13bc2e7413f8862315a04cc13f0016051204bc099000e025a2f0c0490735177e00285e10bbd336e27f8cd98bb2335e63b86928c171afc30542ab85560c8266ac4eb0821334e195836699a3046c0ae46bb864e31ba1d6c37f0759116e22d84ce8bcb179435d4ccf8a7e012c1ce43d58d2219721d6c48b07aa0eb2666c37f07590ebe1bf83ae99930dfc6644c8389ca13644af4671990619c2665c55b0b1d33262a883ae83e706d40f9466d8cda1b5434943b386fe0eca35ec68309fd180635e8600998f1b543364cc58b72173a32cc6c30cb119ee36a867a9987177434a45ed8bda19c2660c6c90c591a0e63c86948cff1a6c34145eb8bd619fa65fc65d0d22188265ec4ef082532ee19d8c9c9973196436186a4996f0d2c1a88970996b156c2c246d38da61672659c63f0d7e1b2a658c21b04dd32be28b851d0b1d32b6285850d0b1d32ae2f786ce995302942af8c9c994f174c652c59f0da71b4c36a86ac994732442b786cd0b3a1ac62f686b099230ccc6484ca198ee1b1264fc1b703720c8264ec21b04a5326e63485d88c5316e41a185810ba1183e32785dd8d92183a10cc5dd0c52086264cc0e70325325e09081908c7b1b2431e4c9587020e0c2674c9388aa11fa648c4e50ade1712647c2a3191b086c19f8320991713940c24c7398f2193a2f9c3350ade167435686af0be617a433686c718e520060cc819d1001322627285c2990f053c0c846238c36165e36086228b2b165428a85968ca71b7c1b185f18be2194a34fc5dd0d3e1422642cc7f0bb1320e35986da9903097c63fc6db0c731acc31c46358daa18d263ec11b004531ee2ce85c50d5e31e636486c698ef1b543694c758da61b6c2f985ed0d8a19c4639c5c518e312d420f4c6f869631b62ec8c6b86ce31a636986d50c9918561948367015619440c385ef8bde1852633c0ab030e319607a8c638c1e1b24302436b886213fa1b4c36b06020da2630c34706d1) (q (ReplayFast.packedGroup 6 0x149a71dc33f1c75391e168890a9c2706440c9806101d12ff67098bfc8c4700640ae41c58c460712722c4511835390e2b68bd480bb01740f54e419c3e128c4fd4e3f89ca1712111c2951775027e04f82229c7b114421a8bce9c77093c15cc2b9064138e61958dce9c6f02bc71ac42b07f938ce13c8bba84ef0d7413b4cef808633ba6e7c56d1b9d38c62728de89c5f32442728cab1bd138b62b78bd49c570c6c12a4e298ade308a713c3510da5346e19b8d1a9acf0ccc6b34699877a1a6270ec3510bb1381e1ab8e1c8a8714b42a14dfd884e37f26bec19b1c0d33ae1978d7c8433047c67541b18362086270cc3331c11170e1a78d708a930d042e541e3866e386202bc05703c50e3e26e85c2806b00d41c743b38a9a0eca02ac0550a9138961ab8d109a57012c6954ddf867a377a68bc04b1a2d388e1ab8df49c43135421c84fe9c13138c7044e1f89ba04b419b81848bab137c6f442d189c60b42163cc770baa0b1c3214e1d85120dc270dc4fd0baf335c2eb44b987ca136c25c430f86360c3c0e4824e9c3313940c34cf1887a03d2182c58102890b460568186859f0b4418282ce882b013c20a43db87b600fc04a45398a9a163a01bc539006d32fe0618582806f00dc1c68cbf19e1374e099812d0ff517fe297838c879f0f3c2ff46bd8d7a17122ffc405199d17de2ff85f68497010c1254d298096374a03ec07d1a5134962a782671a49092e29e824b03a5374e1208dd28bf318042fc4cff8a7200dc67f8cf09c2f07dc03c4e1580ce0b6c0f54e1383f22fb230ec4e5066e17120e0c61d03810ea602883a89c23156c68045438a86155a707c53b07b210141ce4d55842a08c46aa862b18ee18d42ed82c704b538362768e0b86821732704c0b5030d359e21384d5016a061c6b38dfc9c0f13646be4e0582aa05640114e0389b21912700c22104e537fe1be8381081537f626a83fc9bf70d6c27a815b032137e626c819f1bd137de1ad814f0319054627a8151031d1a062f686809beb13d40a881909a170d446854df386b6055c0c64df1998613f26f7c4331bdb13640cf8deb9bd208ce66184fe845f08cc181822e9bd30ccc05581869867067c3794b0198662c041dd8c3e84eb0a0408b427184ea0c5c1384ce989aa36146744de7814a04426f2c4550d09378e2b88de1885236b26efc4e91989320664085da9bbb0cf46624ddb80c607aa6ecc2150ae202d41184dd7842a37560ed825a9b5336a43654dd38a7a074a6e8c4e50ade37042e24db7866635bc2d586170da236da6e7c4e10b89373603381ea8c5f0cb414c81bd056a18bc1194dcb8a7a07426e4c1bd042a346a6e3cc910d8a371663b8dc3869e17626e0c2150d8a1b3431a86310d62096c6dfc22d03f2166a6dec6330bde06226ddc27f06e136e610a82309b6f15cc27085c69b6b15bc6d64db389c233a2317c63f0c5d36c63398daf886213e21fec3e507f936b61a586d29b5736343624da98cf211b26d3cc9b06c5369600285089b4711246b14b3b81aa2cea6d0c6dd0ce619fe21384f88b870cc42d585c288ff19fc23f4d9f87ca1a1205cc0bf0172008a6cec2991b2117de2fb80769b370d8c6cccc730b89365e1a18d9589d217326c9cd050bad36462d58cb3866232cc2e141ed8a9e07b26c7c4290b3d363663b85d897eb07dc5fa4d73867609ec6b942cb83b60b2a6c5c1db120d36261f2841e9b0f10f466f4c7598ea17626c2c6cf0ce613e2369c6d30bb1360e2798c869a3715bc6488d1b04590c2e14c81db061618e412d4d3f8b6e0a6469f4d81867a35d26b5c35d1ad519c6338841c9aff0f946bd4d7d82560612659ccb3056d35ee2ec8671083d35e633f85da9aef191c36e4d75850635ce1aa83709ae316dc2eb4d6f865a136c05a8d6d826606226b5c0e31a2135a61fe8d6703111826071827282d318240b44d678cd2184a33fc67f0db9359632586ce9ac70fb426746098bba18226b0c047039d357e0e881cf0a16001c0f74d5d80d2333263ec06118f9078e2a581e29ab713d40c84d5985320d346abc5e30c6e097a1c7c469071d1a1e2f6868684d7018c1354d558c8618ac118417b82f60262243c53f090d354e27a81929aa3019c16d807e88f719f423d448d808a0e6a1d9c48d076503b629f804b074101ee3278364805700ac03d404d804e01340764d4f82360b040a0448780960afa241c4870906133a2f0c4710bc11a3629f83d9008a1a326a6c2c103a9352e02e8094875f142c1d74d49867e32726a3c0c3081d351629f81d49a870c5c1294d3f9a0e1752695c53f03a533be11f81d29933016c0b9808e97d700f40e74b3782fa0252359c35b064112fe0be868a882b151c0fd81e2881f103c25f84148593165c1648d2300323262164c54b00ae165c16481e28d3314bc69586b284d709ac34c46d5966e2fac36a45c989d21722675c2d702b9095e01c825697d70f5c5f54c99858a057209bc13702451ace01886b298cf106c5f6438f8a6a0e3a5f5cb370d861b565f6841b17d5081e103805d0d351b26279818e8d87017c66646bf87d6028a11cc2391a451ace1f98cee8d5314ec1ce46a180b605d4048469b84ce1a662a781ee8d23136427e468f8666319a346c37d1a851a2e02c8d3e84cb015c132454986ee15220e3c42719d506b60d681c6838306b40e041c5835a07121d4c3770751) (ReplayFast.packedGroup 6 0xb4a785c0ad14253c2605689b29e0f114c5e74f05838a266c13789ca9c6739bc71980f49e071edc72e87f29e03146c290858e996716ac26e812f196539a61948e689dff0cc46e74efd9dd632ac1c74c6b866e31aa77dcd3119d536ee2ca8c26941f13b42e645d587ca10ac20f422b829204c207ac0f5045607144a2892b04df0cbc637422b81ea283c1158dbb11cd03d607a826f066631bc47f40f584560ba4137835d01ea37d42ea4ef9895e114a2eac4a70ba903d6055833318de071477a89cb11860d3c21a812b030218343098c770c0e176c07a85b701a2354c4ff4e81876a114a2eac6bb139627fc4fd834f0b6e175474085da9def114458e4ef598de269a137ca0f045631b41378dbb86aa0cf46dd426f81560ccc4858e4709c615c41374c6d867a3ada593c3551b7508ae115891b164e25141a481c512560cbc636422b964e071411589a712ce0ccc752422b964e08aa0adc35b02b508ae196822b18de25e2115c0ab042a0d441158ef38dae3872755c12b0266236274cc0eb05f20a3a704cdb91cb23822593cb2705f2239a593c1c501560be447788e9042a0d441158b26855f0d441a7896e84570ccc2ee8cc10bc60604157822a9d2f3aac3084b278c6e3a5a507ca0f12be2c9c74c4a0f964e283a776c34d1a7d3ba663b85d2964f0be459345e79c6e3ba2098c34f0b6e0b342e14127824e04c42f34b279dda239a154c2a906410986593858d17cd0976130830704b93bc60e28e2f12553bbe2af840e9dd313947744eed9c5e244a775c32f09be04cc0c24d9189ca04cc6c84ca9866e13942ee8c7919513ba66758e3111193b9e6458cab1b9d32a60f18ca90b8938de6e2860c97c307144cd89391c6e15bc0de8be09a8b012c6a24ee58c2218fc15a4ee38016004c0474ee1803600340634edf98ee3b5276ec4ef1c153b2676489ca9db702ac4a24ed9916e27847598ed7825a2afa76ac34b0bb13b4e21a8dac9da333041184ecf800e04f2766c01d001e0312762c3410ba1071617881c4899313ac20984c908e53a6635d8a02941f38bc76241c59d32096450782ad01d62eec14a82050422082c0fa8bb317a62b6c5d684150a6200a40e24ecb89860652764c34f1d7d3b1e1a383609d8b39744a24ec380ce09c2564c06f15913b0629e85849d7f10d43694ebd8a2a16120abc15702a6008a75dc07f00ce09b2725c5bb1c9501fe139826d0a9e01fa22dc4eb08b53ae600380e89d6f13bc2e64e939d26227275ac0ab015a254274cc0eb141e0bc474c4eb3916e01bc47b4eb18aaa166a757c1db16b53ab619383669d57182c0b547d18fa21f540114ea98b6e170c22a814908fd3a9e36d8e1c8d670a8c3594ea586920d9c751ce9d0c993a8672c82309cb70d446d2c6351cb507861a5836683bf07840ef8da49d3f183474ecc771c393a6e10a822a9b1b36343064e9985222eea74bc35101aa097a74ac35104bd3a4e03788e89d23110407c415b89ea056c0ca4e818bde1b725fac0ab12bd2f8605586130c6208ba507c2f3141d2b3e10d8279049d2af621e8e26941f2b3c1788bbb17c2160412382f5157a2fd432785dd1c1a283a5facacf05e22eec5f08581048e0bd41b48abd81d623fc46189f500de10f40568abd163a0f7c04b4be18a922b3a571c4df15c5283e1948e9109be283a5eec0391d012b7656e8be117ea2baa56ecadd03f607f45ee4e918652283c0c282d1025a234a747c2a306b20c82746c4df06522b8e096818495bb2b740fc8ae29d17146428f858e9d0b003c010813c9d07153c2c84e41802207aa71dc0ad03052b3e567835d1cdd322e19b82d088bf0cdc64542a788be0a9a567c2e1159d352671d858e959316dc0a48ac8959f0bc473689cb069e39045678d491d09390673682f11c820d3c17089ca9c8339b41788acf04f223fc74284350bb21b5c36d85dd0d62167c2aa89ed05ea39044614d498bb2352436b4e3b8b7a156c71d4af987722be26a4c3371a912b3e56782f305c23a0a73bc2f311fd2e4e19b8e7696cf2d9c0b18b92971b05245c64ae5832201840c94ae195c22b92567c2e105e63a3473682f112f2272c0ed80eb05ea230c0378acf1a66326402d800900163a2c0ae4e8d9cda0bc447f4169866e05a46454e8b89ea384a699c18d00b234ca642cc851cf13a262b689f49d0f016c0ae4e859cda0bc4501469b80ce1a6a741c1eb1bb6019c0c64e818022031a73fc98503b6276a73ecaef00ba2fe21fac4e107ea171273dc00703d52b8657081f9161539e606a82609cef322c73ac125058539ce0a485b7059d39c619483669cc7398c4f24e6f8b2a2f5a736c32918dd09be13786129cd710f45094e699a620b42733c98b03b62782732c31704a9398e48981db132139860bb8190897b12f426484129cbf32ac0f14d4998f2177427281e30b8a02942af8d489cbb0cac6374e5b858e096a67ec14d19f938de718893881cf0a9464640e581ce03926b2cdb31aca38da72cc6310c2502760c9809d1c2538de27085731c6d395e7028190992f0fac70940e581ca008a09ac135004516960c88c9702b90a9e15385a480fb01f401a4e558ed21db42934e538ade2542728c2a5004509be3348e3480c709bc03182729c9b0d24726406380c601fa727c60f06d139361a3896e9c970a9c1904a0f85a2283a715ce2b058539261908c9f043e))) (q (ReplayFast.packedGroup 6 0x13e43418c889d271a542ee8c7903c618740528eee9d130a641154e7f867a0dc2733c32b0ade36647564e5788620dac2ce86b10d2d369e1a58da69ca306f45f64d07842a341c70e4da9871e16ac6d44c0f865e0612606cc0f078e0f046064e3b89c638ea703c33b1c0d35f61978d7c876701a41d9430b869a0c2a164c06105910b1e1a782c69a7f0d3c69f46bd89ae1af2724c34f12d1336666c84fc9a830ccc0c34c11836a35022a8c5510a4d303e60783bb182131fe63f839a9c7f171463c834b15d7193c1b14ae98652339a573caeb15ce0ee45744e3d8a160ec22ebc5d709fd38261a58ce699c7338c1b44dd1823a04f26b8c1b31ae12b7656e82b914ea28840fd8a6288bb0d2c66d413788ba04da6c8c329030d35c60db824e9adb135426989809aab0cac0f04d33833e210268ac5c3138d31fe0258c7e9a1b0d0466242a58182008a09bc2a5026d34160d0819f1095203e0d0819f101d329e19f8e489943023408b42bd8a760e6209ac03b026a0252049c05f007a024a15cc2bd057132164978def1081320627b81a10b9e066c3ff4c7f867e01140248e2a86370c6c18882c298d70c9c195876e97bb327c72883208c4700443114b439c32183c756462d9b7218b470e4275811209d258cc0b50ae23822507c5710c5d18ee1a7832d1e1d175610a825a892706f45a94465866637421fdcd2b1b96163420742cb866e177463c81e31c7e029423242af9c3a32846e7429385323b92134ce89140509160ce87b2846f06743db400980123ae20b9c173032107b67718e8681eb2d0c07a414f869e16dc6b88d05059503d60f680f5046e053c2e783430c5227d405684e3048a272c1a7843d141e27ec1498261134e15242af82690dae199c1fd838716310986197826085270d3c3068c7704d335c424e89fe848b37dc64380d1097633142af8e351a1a17520a7c1ed128a08dc07a85cf1db60ccc0a7835d1bea27fc17589cb069e35c436b85dd048a0d044d38c6b04c3137c6b6424583da03d42e7823705d625141228ec8829f07b44a283331db603d42e7823701d625e41488351042a053c4e58d55048a0c346fa89ff06820c144d342458abe15c40a289f4829f25e41a8814f1bee37ec06889ff04be165431d8b91086a320433584790841081e0998b8883db0bec07a81ed1ae608dc19e820706ae0d441b8828505ce124a0f6c0f5046e0cf4122835706e20abc13f829317ba0b9c0f682f1141e09842e580991d5606f431780ef166a09a45ab4bdd8abe15c40a2819711a50abe11b833d06ae3a641b8423781ea08dc1578bdc97eb1b5c22a8644894b0c9c6d342af97c208dc07a82af06ba173c6fa89ff086a0bac4e585b7194e0bf447f855513da0bd44d382991b2212944fd4be186960cac6d34bdd833a280a5a1c19d01e92c6625789ec855f03ac1578595086a3be462b49b98ca6170a157c0f50b9e08de11b8d7306760d5c1b8828505ce0abc07a82fb092707b4103829303b63212229cc7f04b908de17d8236860b08547764237846e03d216bced10d5d08de11b8d1504890a4e0cb887884c3065c45442578d8a3242122c197111908de0cb88e0840f065c44e41ed832e22da07cc4f51cad03d60e280f51dce23bc13081ed038a18a44d980f9134e0d2c73440f9838a18a44d9843d01f107b60e280f513823b9c13083371dea0bec6b981c511de22a4037896705ce266c0ed8e7d17662b6c1038bd681f3071431489b30676283c4dc84db05f622a4784806f025a03e4631818281eb07b407a82371e0a38dc1378eeb18d508de17581ed81d609840f686291c7907b613080f51dce03ac5dd829306ba071417f821b14be10d45eb8f03179e09a4780845108a606340c982d7097613141908237014609140ab8393082503d617d826101ea3b9c12b830481eb0bec1308d731dce0d5c17380f501d607b42498ada83db3a4c75981db17ae07b45d94493812e01746998bb300b63264731800b1dfa05742498e66860b0cec50782fb038a02647558b4484af0cec507827b060a03d40e280991d560b9c12b8abf1db23a4c0ed8b4d03da2d0a12bc0f501d6017412b8b43162602b473f425797ba095a130c2611dce03ac1af822284c3071413089a7038a3bc44e0833d141e26e417d88a90132179e0968b5084c33b9c0e280eb01ea179c14a89451db606f413045e7838a03ac5fa85e7067a283c4ab81330b9a13bc75a80cb05f6026458c45e785ce0bec4af80f50bce2f825facee701ea07140de8bf5067a2eb42e5cdcb0b952fd607a81bd038a2eb47888dcb1c5a2fd2788cb210b1a2eb2787c21506153c3619e8a0e9dcf07d407a4c97898a325a772c215065a178a2e3c3310b8d170663c85c11ca733042f182b10459391e7238a170ae2257a723c56d1ca538ce7278cea9b270d0c19045838a7a160a00cc019002603a2635c4a713f511962af825088570cbc0958ee519d50ade19b8ee681eb39bc7198c6b01ea23fc0e2826f11dd03d607a85b906ba0d0c10d8321052e0714477832f05f621e41828a0f0256242c723890d09c602b41f2842b0c1a184c30886850cd218fc1fc8465056d31ae71989131b2623fc1a58c6b1daa23fa6c9ce33122639bc07a833b04f613940e288ef065e086c17d8879025633ac30886170c7e1b4471f855f049e06ec17388f705320ad2169c34f1b26) (q (ReplayFast.packedGroup 6 0x128c18e409387a20c7202ac42300620154049859914e9026e036831f06322b72049c053094603b202acf050062121c0bb84a1006200046a284cd0abe108c6678d2b09821044061831d05e2153452c4031808600c454b40438a722ada018c00100aa024c121809b006205cc51a804303a632b454e417380aa024c0b98243013600c454d800102f20b046b0417987ee2a7c26085b9099629342398469129a15bc508409b84d629ca018c05504862a74121805500620e8c51a40318486015454d822502e62a642978179005616f418f8313014a00c41fb8a2904a6196c2ab860114ce07ec513820f1482026c05b80ef14b50e8e11f8a7284870e8c2a38a75048612fa2a3c3a30a8e196402a80930d6e05e42cc8a6903f628ac107869a8a8f015404986b70b3229da25fc41b14850e8e553805501261adc2cc8aac82e705cc542426b8b7a16e429e82410b15083e01e84be82e7015454181790002131c18c841b151228fc1358a6503f6288c537803d02e61a2a0bcc05502f2024c2de85b9041e160c543420f80aa05e454185991509082e33085971a4616dc2a54179841605e409280550126000426085b9099611cc1078599153e11a4487420f95322aa41f884691211082e02a80930b7a16e410585831535082e02a809304161adc552420b82f200ac34c8ee50a8e15ca0bdc4a3094224120bcc055012600ac000817b02f2082c1f988e4841705e40008a5102f60154049802b074615cc231820b09461a92105c20b1456083c552420b805600041258a1d041628da2b9c001155e092c51c43a387e223920bcc00114a201540bd809300561adc54d8a73120228d41d181790ae524061fb88e5894624022b9c23f020e2b62105c20b1a590e8e02a8093074600ac00085b9047e0f8448389010ae62392487c90f0ada2422514c0311e211ade2de85b90b0505ee0bd8a508d4b0004263831902de064234dc41b148905ee160817a8d1b13e4774869280ab015455c46598b7a155e1338e8280ab2aac55b8a8d14fe155c5588cad00a917fe0be840a80ab14bc01580010d1a33bc51d83f70bfe195c32c86610d4a015468c8a570d6e28a434d8a6c945307ec517810d19311ade2de85bb001e00f46808a2f03f629b2346c001004a00c40e9823f1475155e7608a7e808f011c6a6455187be05e404a440b821a025a091c123077e0eec5414123944e0edc511409380021334260840d0496102a015c123012600ac1da8ef114522a4424383bf15321a3423883af946e293c0bf8a5c824700ac04983af076a121c2508122875f3c3c51283b91445048e091802b01263a041d7454d8b9e3204404819910a50ebe67d8a2707822a3a091c02b012633ec2638319075e0f041dc8a230246289a1d7c02b012633ec2638319144a2a3c1e38a810247048c0828192863b014c66740938632024c02c84c700b60652091c001058a34aa049c001076a00f459b402b876a000418f84cd063a132c0d9837f0056154401e809300be0ebc08381010146008c690866302450ebe1d78a6f0a873be477a4053800213342608d290d721042015c02b075e2a1478b8ef480071ad435b869f0c02000c05b402b875e0ed41e4802b0aaa00040d985570a7e351477a84870a860ab42a6846314d62a7455a8ab30b4216c435a859700a60eb452a45578a722a22015c3a300562a2a2a8c3af14463c5477a43af86fe16f42dd81b30aa20f1c1d785270a9a155c02f8a2c8aaf15441e381b3075e0ed41e185570b7616f41bf8f150a4d155e0d9837f00020c7c266831d099600f404981d31a42198c09180230172028c080810314e50ebe2a883c7076a0ebc02f85391459154629c8aa68a8f32e401a45438b7a16ec1bf8550879f340453c400184020002107cee5041732e42a1400184160004531404d808e353a000c20f0416288478c83cf078200042cb86a3041607d402645438a5e0f1c69343cf84160f3c7818ef4879f00042cb86a31e32151c1058a8b03ea3c4c53740019e32082c00083c9078e0bcc5378a731a2e0b16025831f0626383a015c52b0a5a2abc54f83cf152900060fa820b1e3200042a3804f14de14bc53d85570a5e1a9435386590bf6349c01a802b08c629240af80470582050408d8a5302ca2962000cf19041607d40008a7d0a8629ea026cd2d14f5000677a8547009e34bc16286a30d4e17ec53c854d14e229f40298a5302ee000451e841b009a3c6c53940018cc2152c23a8061059233440758a591492059c0004f1b8d1a28c2707c68d1c1e094a78cc20b14e93c5e2a68aa6847308e42a54f158a9a28b2789c3c70aad3c461fb838c9d8316f42dc8ec08a7316f429c4ec184823b02015c3c700553c3e1e083c715013c262458d5c9e0b131c18c81909e0729c477cc54d14f13bd62de85bb03660df429f85269de32a4454283bb14512a2e297852d15150bbe09e82ef02853bbe21c856d0d793b9e2b8856f10c93b9629783b91a313a5e0968e9715c53b8e1a483670606097a76dc3350ade1af276cc33b19513b461a08d949d9f04b40cd845f1d93330c3484eb989e60d5c0c84033806614dc0d6416f80b600ec0b74eb580b2024270bc0291c2d1ae611f8d2a80ef009c07880768a97152c35c4eb384b2015a755c4eb08253a660098ece9c57030c144825081f30d5c07c41c9867e0724715468389ca) (ReplayFast.packedGroup 6 0xd862288bcc8617075c73687b683ab008400781d506160bd4706813c8617008400784b883ab075c3db83290416075417082f50f3e1cec1a3819906c2193c2ee845f15c61fcc29787de83ab1e440ea82fd05d21cec3cf81d70f6e0d1c0cc83291df63a2426f87e9092a1f7a0eac511001e0754185820b06fe0df42998b6d16ea14b407a87c70e0a0eec1db8ac5021a2dea299c74f0aaa1f1c296c1d70f6e1e4425184af0fbe1cec26f81991c650c2e3a7820b0a320dfc5a98b5f16c215540fc87c716b635445b28b3d08f2126c3f441d7841614640108017001e0bc40eb877d06160bec17c82e702761d3c0f78eaf0f3d0c2e0eb877d05e21e44197820b0a3e14642888021001e03d42c9870505160a243a781d50eda06f410a8b57061604ec172879e8973050c253813a83af12e4178879104161444010800f1ae61db40eb82fb05f204ec249874e89730a0c07a870488d3076c5d8420b841614cc39d812b05e21e42105c5330e76082c3a78017001e1edc0cc852d0f8e025403a853309720df4234837f15a62b441dc84a30f8d11a62348533002e003c10580950a5b14cc296420b8a661cec105812b0f21082e29981250a6a12e4297820a88d3049429984b90e7604ac3c8852f0fe611a43a7802b0a6b1cec0cc82ed0f6d14b625184b888d314d41be853915e62c2423487df0946125429645398a661cec0b180750f8e128c24d87df025e1e44010801705c205745d045358a661cec1bf837d185a2bec03a87c70946312423487de8a67129c3ef82f502661e42297c37d070613b4239452d8f8e0e943f4452b87020df42c080c31979148e25387de899b183c0c243f798720fdc59644c1884e33a225fc37f17920ee45e944b98fbe04b439d43f58f9a04b439543f180561f921eecadb03ee2eca1e8c69518f20e3a1e7c43b09fd0ebe0cf84fa874f335c27c43a388aa1eba1b9c1990e650c762c88aac85b309ec65d417b89d216e40bd42d5885215b46d642c58ada15bc3b0426b85f20252121c3571aa5083e1aa8cf8841700ac3f941b186ba37d20bbc7a7070e1eb20b9c19f0055049e09380d280570df40bb837f177a00ac0b98bc107822b441da8bbf02fa0df400b800f012204345da4177805605cc1da817707760ee45e58ad5002e003c0be8091021a2eda0bbc37f179105ce015812786fe0df45e183b71791031e1e38af880fb090c22f402b80fa00ac0938177018e05cc0d88b4b095e3a120d8c7df025a12bc39d41738056049c03e87df1dfa09ac0b980c7066e13940108017001e007422387d107ca373c36286cf0bde117c0bcc4670d09049e0bb80d384162f3a053c35d032101f625180c6805705dc27284ff058a05e40b98177018e0dcc1c0837d0d261a5434b869d0c6a331c2ee8c79041e181c358845f03c6322430e8125014a00ac2af86570cbe132420784130dc2111c26086fd1c5e1584053876300fa169c2d1878d03921d2c06980d504ba03dc0fd859e81a71d8c19b8779036200c464786490f5a0d1c3cc407d8a6a01f434f812701a60e9c21042c582e60b1434a85dd18f2078c1fb861c858b05dc27284fe82f305dc2808173018e1a5410782d482ef031c19b84e502ee05e424d84a9095e128c3f4873b0fbe1154571812d0497184433c846a82f313940bc824b175d05e62728baf08460df42ee81e3014a31e430e855f081e05e416a42c186720dc20bcce1f095e1caa0bbc0c702ee108c16082c502f213941b5869518f218741be85dd03c602942af840f05ab128c3e642c58846127c16287cc82f31f7c3ea84eb02f10b060bb80c708460cdc272851f0a321444291837d1dfa083c34a84a9095e0dac3ea826b0e760b0457142c589ce05e2160c6170da21874648855f1a8e3952135c705038a1e42125c3370bba31e41fa81e282ef0fcc1f88176848732ac30e420f8bba31e422f8469191105ee2798c94818f0cdc007801d02f61ef410786f9018e02b416885dd0c2e1a5436886910c3a1f1c1be8b2907e2082c596420f82f61ef419b8eef1b9e1f1c3628c771c3a35ac3bb41e58c2e12e20bdc4e502f6108c0b9820b0f8e13f434181e50d2a13ac2ee87c308d2117a105c5030a0a297c64a41e589ca0df41c184fd0d061a542ee845f024a11a423987c282f713941be817909ce1f1c74984fc82f30e041be8dff081a157c05281779cbe18720b9c37d178503ce16c82d48137156c2ae827280b323b4096887280ab30345734053866a15bc26b85c4806309ec76c402b8a6628a2000c031000216f41be85bb0a7e340455b400180aa00040188d2b00560b14539402b800200c402c805307b200ac2ff8a2e805700040188d29156201640298a6d009e01642958001006214fc02386b907b2121c01585b903f6241c2728a51147605ec0f2817f01270d3c66c4053800200c402a8d45055a00ac54f8a67063a014c550852d0b420f741e880ed144e2a3c23181fb0b62082c35a4059800200c435c853f008e0eba02ac031000234ac025842300aa0f74667831d02fa025404b80590186045202ac0010062026c02a8093152634a45384093884600c404985430061026e211803102e616f4018837d0b7614fc1e78a2101e6014402a8031000235140158a7714c6092c518802714f2026c03c85f50b2e3acc2ca40f380aa00040798a77049628c20b9c05301da)))) (q (q (ReplayFast.packedGroup 6 0xd920bdc35d0c1105ce21f82f6828713d43244123824605cc02a8143097d05de0eb8500824705cc1bf8497094205dc35a812309ce14141b983f5024e05ec2128c4486e7049c1bf819902f61cac2128b7282f70e941b941238d6a05dc0b984f3092e0dfc0938c9506e60c6468883a51496048c0bf8a32824703fc07d812282ef05cc03187230942018c3d684f3092e0ed41bf86b5025a05ec0bb84e7192a14d4525417b876a018c1bf837d0a6a2da20b9c17307020154254817b00561f2a1c0c17300c60e043d183f700c6108c22387a709aa38841f28cdb0d261a1425186570f5a37ec1d1438182e60d8626c823386963362106ccc30419075e76f869282e705cc0a1805482e7018c25487a303321ca2091c37f06fa048a0a1c0630342066c39140c99b621b72031c0631c0e0322031c0630daa11441c040638bea050c06486d500aa3a2c26c823303ae018c0b986ed05ef0e9c70e42338286032401586290e15050e2fa82f7046603246b9862902850bde11986d51d160d82119c2fb0daa075c02a41438daa015422184d903e6050a114c06f01ed07ce1a88cda80c70324745851903e60d5413d821b05ee0b9403141f38a32005c17281f282e70d5413d8cb0828705cc3bf40c98daa015417d80c90466075c0a184d904521a542ee83f10dd60ccc0c28ae3024a14bc37e43f18daa015417d80c90466136411486950bba1a4c63b81d7028637a426c830b0ec617642978301024a0612119c7111bde1b920ebc19b0a85050e06482fb0daa01540a1802b0a6637bc3b841438336197c27640c985f61b5402a81430192066c38881d704521a4c63b833d05f61b5402a8d750a8d08a636a805509b2032421184f883af015426c8423045213b20a1c0c908461b5402a81431e1a136428f85110b0a00ac3b882331c3235043ec80a50c1d050e36a805509b2032421181d709f6161c1f884ef0286382c3c644fb8daa015426c80c908460bec27d86950bba17a437c84ef1c161c622c3c6d500aa1364064842309f61a542ee869318ee0c2e57183010bb10b161998ae283af1b5402a851f0a22161c26c82fb0192108c27d86950bba0c2c2a484fb0d2a31e42f482c50c3a075a185c30b0df335f4775872e8cb32b840fb81fd18010f761ee8bac8433086419045e98e223b6c39f454b86a2341a114cd8500a5032606482290a950e0636a80551d1604fa114c0c904520e042f4837f06fa041c1f045e98daa015474584311831151e0cd8e1d0e2913b60cd873e87ef10c47458bcc845308a43ae80c90702029436a805509b20ccc1fb81870bba1a5436a836b00a90fde36a805503360bec394422987ee08a427643f78192152c17c80c9070203ec0078d210cb90e061c0837d081a151c20742298daa10b402a420d83362b8a0e9c5e90b89032636a8055041a196428f85110b0e08a4106837f06fa310461a8c4f0772032460b837f18820df461a83b90a22008400b800f003a0a0c1458c1103a62ff43a340c98f7a1d74007801d01922cac37c4229841a005c007801d07ee13b41148705051609fc35083571a1108a62af800f0a22074c1148bec87ef1d742b887bc841b14441bf800f06fa17d41f083f717da074c10687059d1630621fbc51f0a22161c2fa8229801e0df400e8c55019a0fdc1148b2c8dc315c471345f58daa10c402a422984521d8218fc31f0be91b5625684970042005c17386b982ba3ae2091c123151e28941e28a808d6f13cc28346b58042003c25684a102791a960fb8cfe8d37137422a812f1b511a6608086d48d1712b402a4683824e12a437c465f82e61b9232dc0e302b505de0bb87a28cb3109c21687bc8caf0d2c1a787968b070d3c66d420b84161e120ebc1d70fb21dc40cd85828c232bdc3088afe8c93038c69d461187722c2a2a3c51f0a22151c2c342c5858a1dc42b887d88c1f0e041be8eaa8c031bd40cb87228bff067c0d086f48beb000412745a38116045a2c5cc39188a0ee46294583846638622b9c3331631156e000831f062609ec12745578ae2359a107c27b041d152e28f851107020df4766840d081e151e27785848a87067c37245398656339229ac5350f5d12fe1be84bf178514d61d287a28a6700ac38544ed86fe0df42768b01077214b61e08af089db0dfc1be8c2b018e30fa1c1c021001e0df41c184ed0a5914ae34984f88a470e9420e4463816a2c821d7c4bb08e5050e0cd814286171e2470c8754846f00ac3dd420b89b2067c1d786950bba35f47758723094e1eb20ebc4d709aa1f620a1c4fb198635f202ac05503ae1eda02ac30b00aa1fcc231800f0042007400b835f046e1c140a1852b0fa2138c24e87e9094e1f7c1f28bf51da9050e02a87f302861e44231832904161f5427784af1a1a1f1c2af842f1b59082e3b6849d0fd2082c28f851107de138c05a85870312343430684bb18ee321c2e1879e80ab118c25784630f8e01543b6832b09ca10bc0eac56f18f501563e3851f0a320dfc1be81d50e0a0154143827d0b261d3c2178555188e30ec62883bb021a2c1a02ac7c706fe0df40be805488c70c2c0cc873a83ab0d7c11b830a82870c2c0ea87f303321cec0a185ab0a45050e18581990e76148c18581990e760ab4105837f0042003c1be846302862ddc5b884af0f8e0ee45c1452d9c1a04ec23944b98b562d3a1fec42907f9) (q (ReplayFast.packedGroup 6 0xe0437f460f89e60642304c0c3067e0952300c4d7045d17fe1d081a10e6d16c626b85b08bf70a6465945f5865234c474645e9828e11f22f3c1b5036e0d742a345b18ca219cc117413b86ae04ea2a1c2990a9504ee09d831306e114ce2a1876f0ada1d7a09dcc9f06720bec0da81b305f2024409d8533174d150e2b785710fad04ee00f800d02761d0c386874d0256150c5a245878ade1d022a3c0e304d9150e0cd870c8a6714cc2a3801f001a04ec0d985428a8f1da40cd870e8a87150c3a68737037a04ac5a9454383361c340de853d83662f9a299c78f03361c5a293c2fb011d12e60db81b906760c821f6c357067a327a1d0c19b03321eca048c01f095a00dc1738015092e1ae2037cd71197e093201bc4ad006e149c03784a10e3e1ee43c1800d003e050425c87a880df0e8429384ad006e003400f813b094201bc048878b0a663a32048c12b169e16ac04843a18942149c00f84ad001a04ec01b83ed0e120e0401b87d70f2612b439e8513001a0e843f0812f168e12a41c387c88a7331a467945278a4e0fb4256800d003e04ec29c853d0a42146c0958d6b0b222e2229ec1990de514e60cc87828a4f0fb425680370a42146c006801f0dc604ec6b5859109421cf438b872d026616ac5c344b9825e12e2205c4a9057d0fb625683ed032e067438f43ed894212b400f800d027600dc03785e70f5202443c5406f895a01bc39643b1836a06cc5d68bb303f22f4a048c43f0fc101be01b87171dfa1cf201bc4a1092e00dc292801f08c213a42dc852100361adc2818da2806f1284289800d09520afc00f84ad028200540d980910a720ec4392840b0dee065c5a38b13157e2d0405680ab00de00da1d8c4ad003e128429c84a9001a005404883ed0a36125c1d88513057e050429385430e2e1b8c099853d0a8e0eec5a380f11629151e5a480f1162d150e2a1812f0a7a01c437385471692066417c86f28a8f0f041dd8b6c8a871bbc03885468a4f12b400f84a10952003400a809107da146c24b83b10a260afc0a0852700ea150c3778547832e3b5a2a1c075025e14f65618ac107722b12293c4ad003e128429c84a9001a005404883ed02821c5c371807302662aec6cb852687db1284292801f092e118400684ad028212a427485b9002a06cc396878b0f7e13cc0f884cf0f520fb404886fb00e2068c56643ed8a42006c1c083ec8a73003400d80c50c523b8203dc5e300f514d619781991df50d4e17483528a6717743278d5486a70d4c29980eb05ce0a5458d453381d6003400d80c486a702ac1a982e90e810d4e29981f501d60d4c172829486a707d4075800d002a023c29a835306de149c0378a1f193d14d607581f5052914ce0d981b5174d14be05587408a4f02ac387451f8852362228ccee7104215b4414427384e60994136403180621a5210cc1c510b507c61ab84f315ca3ae471285b9067a377c73f81f104310e0627983808a230e94210450186ba038c0c644fb88aa367a11cc07100de08e220bc4170c8a1b5c2e944ed9d0e002c35044cd865636641b340638436018a265c21b06e609f4031c26d193a018c12644bf874a11f2255c329099a0da2247c4f30ca910fe1a5841b83320c942728efa801f13cc688800f0321092625b847c847708ec1248320882b03d4380440b82561e1a1fbc12b1c9e06021fac06519990fc61a58d7909010ea62078d1717d90e8e26984fc8707115423e438189ce1124283400f801e31f207cc00f01f10c660078ca68593003c5ee4135801e04d20abc00f02ad0a960078cfc81cb003c0724265801e384211bc00f1c0902e600780b8843b003c10e4211801e149a011c00f0045000e00185b083a7135c0e94205900222ec0cb884a82fb115426e8da880f301e42b7856d124901e64da85711259014608081928087013c70b402995560c640218a97098e132c55c817d145e0f040148a57091e11e41328903040a29b2014c043152e05f451783c1054a00045308ab9063214c41088a6d1a320f04028800114c200a42a286a30d4e165c33085fb082a0ea403c847501aa03ac1648a4684230004530853100862a5c16d8211040b081453f42118782151447a85b719ea0ea20beca7f02fa010c54b8d3d042208da18cc00114c2131c18c81fd14fe28bc69e8192854b131c18c8e608423084420542379546106c523422f886613fa0c1c12d0305082e0de822e81a7003c05d82a480b304ac02c4063801e14f470840558866339a007c06301a6015426c84fd19c6003a031c00f01a6068402a4017843605ea007c00f095e018c00787a3093a12b402a84a70f5a1ebc00b843f19c21a4c63b8e1d0b861dd43cb812781c637da00ec4d30d19005e031800f002e17fc3454017803a005c02a401d801e018c25581270f45005e11b85b900c61bd40078017003a136422184ff0d261a5463b85dd1bf21d6c24e87af0b861e5c6fb80e9191e082a091c0ad1ded034e256800f801e01541c0838301a6048c031819d0c010e0e21a8380846f018c11b4381801e015409180630dea1b940cc86828057134c67240218696135c29c400f80c6048c2ff8021001e00ac09e83810e46179c3d643818652136403181230bfe0d2c672402b80c6048c2ff836100550dfe19484d919c900ae03181230bfe00ac1c187ba86fb038c1ae8373843609f413941d7864a) (ReplayFast.packedGroup 6 0x65203dc34b042a0c9c03d4211842230f41dd8c4a84230f1c1e08c30836706cc66182d0840713841e741f986f20dec32241e7866e1af20dcc405057906de1938362836713541e74157864e382209dc2f11e1a026209ac219135d03fe0838221014503e607c812b0266231a07cc8a3025a26b201ec2030079003600681e6801f003400740d3801a034a074c00d01f103960068134817300340ab4091801a0a92037c00d01c9014600682368047003405c401f801a084200ac023001b005400681f8802b1b54006853d003e005402882f918661b1a028c00d00a201bc09d4051802a0bf435c85fe803f00541af86a3003e179a00ac6d5002a1d141228050802b0054028c6ef01221d34028819f0dcd014600683570972014409d80c301fe1d242138a7281230034376874506ae12e4263819280a300340db81b3073e04ea006c00d0a42146c04882830b26014407485210a36003404882830b260a2414585130e820fb42c2836d0ea10146290851b001a024414185930512144c1f6858518be02441ab800d021a06e4048828907da14cc08385130a42161420884c500a106e60068091020233720dac56f0862135c63d4091836a024412285ff1cd902460da8f01001a1c7c0dc86d70dba31e433980910f6610c41d084d909fd024633080910f7206dc0d983370c3a32446e7855f0eb218243d241b99c3a06e43b941b5863a3c0400681b503720bac3b9879505fa1ad43a2431d86963b5418cc3290ca509e619481a118dd09de19f86b2848b198400f41b9836a06dc071827681df085474a40e9836a06cc6038bf303ee2c42062c65915c22f7c0fd8bee806f0d4432f401b89ae36141c7400d801a0c8c00d831d0a42146c06280e90b222f5c01b87b881d31ee4290851b04f21d442c78655003e0912062c00d0646006c3dc831d18d61ee463780378352183a00dc323063a003400a87ef033e1b5200ac2f1012100360068037063a0c8c290851b0a2614940dc80c5003e03bc00a835d0b1e1bd455b8318802b148428d85930ee6005400d80e9167503be290851b07621d1413c86e2818b091436a400d806e0c8c18e800d0036031419c832b003e03ba19cc5130a4216143ac856f01562cc2077c5130a42161407a824506a62f54590856f0d161d6201bc31d064600dc19c833b0a2614842c2800d0036031400a80e91a2603d426b844301de15bc3a98415833e07ca19cc03706760ce418e832304fe14842898585001a006c06284cb0762067c20a44cb8e8214bc2b78b30882b024420a40ef96722cc40778bd4806f0d5c64f84c7006e0d5c64f83230a26148413d858504fe149c2c38ab086db15bc62f431d89961bcc1b6836f063a13b43734527836a003400a8a6d0df607dc2938a2e89db06d40068c9f098e29b437d819103ee326451744cb86460d2c384832b06be0d8c32886730de2007c272836b0e010c7619187090a42146c289827f050a1614374856f063a327a237ce9d0d890f361ae86e480e7155403983cc82eb05d427640478402011a236c5f9016d100e26f813308d90e760038ccc86b30e7415f8403080211bc267400b8016001c0ae403d807a352a155cd7d19861542154cd45081d079e1ac821b04da079c2dc834305560aa405c42ab868616e41ac821b0556132a37ecdf11dd511961a884648477000411d455183361a420c1c4df03050c7e01d8550818f0f0c063417183323a32026c171009900ce159803286270c4c18f46fb800229820efc32d1ca506be0d781de8b4b2b942d24305865a0c1237cc2bd18fd1bde1a88e788573000415c46f58de2024412246f18de6007c0d087008ddf1d14376c1a10e991bae0ed8b5c8dcb16e46c9406f867601ba371c59317ad1b567808bd680df148428981b7036601ba363c7b30d730bcc048453d87da07e429e86c70d721d12363c1f90a7a1a8e1f681a10d461ae633085e785fa17fa29ec5210a360c8c2f38591177107e60da853d17f207e460f45ff8bfe0e8438f44b9897204ea35ac1db180d1a8e330874c86470c8c1f686f30d6a068435146b586460fb473686f28d47198438043238cc20fb412281b70b721ae41ae81b906420d0c1a983230d6a1364351868b030e177434a822e8d1713643458433068e339a35cc3ed0cc209142dc85210a3606dc0dc85930d8e0d0c190835b0d711b1e075829117711ae61f68661048a1ad426c84430d721b7433984fe8d73136422186b90696160c3ca46b989b2387457487728d6b19841f682451cda1eca122c24501d606a461946a789b237aa351cdef0eb11a2e055875685a30cbc168468388c2358a1fbc32907ed1986768809087db16e41f6465f8886336a32bc43908b919560da81b317622eac0fc8bd08c2b38740ed84528c1f007c3f743659d923baa00fc497003d023e10a86c7192100de00d8e12803f12b41af80370652005400f82e102ba023c0cc860f0e361cc41ae85c30a721c4a047c35f006e007c00a82e102ba023c19f83650f421fac39e85b717190d961af8657006d023e1af803705e6007c00a82e102ba195432f800d002a023c1b287a10e7a1d44564870886cb0d2c19484e506ca193463b85c30eae1854378465f89e60d7c01b838103220d2c18686570ede2d0c3eb4657837206cc2728e75095519561af803705c21fac3cd876509ca0d1c5a186150f9e))) (q (ReplayFast.packedGroup 6 0x19c0ae44218afa15dc00f441589aa07ca101c19f1916330c101407180e210520c3c32f030d105620a84211436073c2218a01035205da265c50f0a3912f62af84bc89130cdc6c34421884201c62568070884310841af84888843108407a81ce884310840e781a90b623552247c393081d122620a84218842073c0cf89fe88431054210444f800a05a2215cdc3126d108603889ff039e110c26b84ff0d2a31e421084d705c2160c4e44421934a0e3c25389f8882b0bec0384379815a02ac4a7424f888639aa103c56d0ade253a038c20700e228040e788df032e39b2038c20700e2237a11cc0cb1641081e0e78031033a397401841c98952113a0d7c595177106560ca81ae82d3065428440f7832a1a7a002c195000900de0ca85de806300c40e78037118203dc71280d11ae617cc44540f7806e00c446082f10942229c2ca88d70132081a01bc071006d03561aa833b04361222038c031039e065c17884a101322d44095812d136d00de01881cf006e093c4a184a909e60d740c88147091e065c4f5802900e205744d2812b02d100de0e7803713e6065c4bb8351049e250c06a84350bb23afc15283790db6157c1f180a50c0e18e42f681c901ee1bdc11c842087db01c4748437998ca078a0e4c4e7032e1394208844513d601c407b86030c0a18d42ee825d19d6117c0ed89a5024a072447e4037832e0ada018c1cf006200dc50d88dd13fe068c0e2843f13790c8663c81df0d8100de01881cf0b9e0c8426b803707da230201bc031064200dc0e7415d81ce323c0ae403789ae173c52f8037046610cc29284d712860de46be8583134a323c4e4403789ae00dc1f6c44307d900de01b897686f3135c6f843218062073c2e78a0109b20ca42218e08849f065c71740318062237450d81cf06f20d5c2728337032e38bc0e2895b137a0cec10d827b19d6185c36885c50abe156c127832103760a5c21543798062286c4c788dd039e13940cb81c5137a3a7c6754031882a0de40e784cb0886135c0cf8e2f09fe00c444544cb882a073c1bc852f04f60cec0d28ca90d2a132a297c525034a135c22184cb0d2a17746be892905ba160c49b441586f2135c0e7852f1136110c20a452f839e0bc4297453d86623bba297c443034a135c27f86950bba07cc6be89648a4b069471744cb834a18021bcc1cf11be110c0d284d909fe1a542ee8d7d05e226fa160cca90d29073e26584ad039e07c416041cf86f221ac0e784ad100d073e0e7885103320b3a1bcc1cf0a4a21420e7c86d039e0de417884a105ce20ec43385fb1089073e435852f10da135c0e7827b105a14ce0648e1c8a5f21b4412852f10a214944358db5085e12a442c452f90da2094297886b09e6389425080d105e2219c272883b0b5636dc43084e70a0e108c2b785c70d8a1b2c6638679080612dc20f452f904a06d619a81b48a4f376c0f580670cb9124e6488c73036d073e0e784ad0995073e0e782c190a20b3c0cc8806839f0bec29382c1100e20ec095882509963ae4250809905f20b9c409800b039e124a160c3570581149e1ab833b06e114960d082ce8a4315bc2188c7a899721ac16784cb0342214228dc4271afd144e6d08e1c899721ac167819b06f30bec40342cf859e21ac1bc81f11cda21420f8c4f306ae39840f8437990da0de472e885086f30de42658d731059132e12c8e6e86f321b441282cf10d6324436785ef0d8a31dc2798dc3108a321c4038e1f19460de44334463823e019c0ae42cf89b20fa441682cf046621421f6c3371c110b3e6b982cf10a21aec41242cf904a0b3c1bb886d067a05142af84d91cad0b3e167882487d313641bdc35119b10de6217849f10b10dde2b7833503a50b3e43080cb08c507e60688150832b06541bd83791c0619bc265419583f206543f884e50a2506560fc83e90fa606543da83770e7206641a582cf0c523ab43b542cf8c9a31dc0fc8195059d0dde0fc81950f6a0ca463781f90a361dec0ca87b506f60ddc0ce87030286140409387e7028e0fb43ce451b83f20fa43e9851309ca1fc40ca87b50c521dac1a58e1d0dbe17c40db451383f206543da834b06f60de432386dd0bb10fa60fc81950f6a0de41bd84e30c8e1b7476a419583f206543ee83e903f20dec1bc84e50c8e1b746e182e70f390fa678687f0832b07e417d83e90e71014627a8051032913b610a8d0a89a30d5c73f44cb86ee0de4218841c88f7037c06d8014873f0d74037818c86eb037c6f942cf9daa1ed2125c05f1c7a3322122c1db059d07e6122824b06ee0de426f81f90cde1072122c423048a134435b4245885e125c25487c5095a091412582e706ea0dec1bc8689073e19e42db846b025a1c72122c24508f612b4390447b84960fa626f812d06ea0dec235867506f60de4342439f86f60ddc23d424b895a0fa424b84a10fb63ae40f88147073e092a1f4c24509421eaa1b6c3e9003d092e1bd837706d9091625684a90942092c21782448497092c3e044b98052133a122c37706f20912125c24b0e4d11ee0fc847a88fb396c31544059aee170a1cec39d07350fc60cc85f487db16dc1f8424b86ea0dec26f812d049605c21d8c351074310a46bd439f89ca137c3f1436d83f219f423e43538cee11aa19cc4f3064713a4283400d84fa0032152c4351af509163388ed4846f15b430e421980de) (q (ReplayFast.packedGroup 6 0xd844e244b3869e16dc0d284b31c3512d60cd81a705c2035426c84fd0d261a5463b85dd1daa12d2233c36113e5069e0cd812301aa069c173846709b213f4349869518ee17742e18ceb05e2265a233c9d90862370c36e86731e1a119c27c41a78336069a064c0c90b8507ce19a8520834f136409180d503e613f43498c770b861a742f88695098e13540d38021138913561b489f6834f31e42ee8e1d00a6008425a8973127e0a8c647833f0002069a263c12301aa07cc27e869318ee170c34a8c790bba0b9c4ee81e31922187470e80a51266157c16c896a83e7285403881f3004227ca0f9c43106d60ddc0f98695129e260c19d8289195106962e18149034911fe36c85eb192511de70e89728857088400a43ff874a270a1bcc4391b090736068851e834f17745c940d5834e03520d2c5b708fd035606a8439034a13540e641a58246073c0d281cf03020de206ac0d509aa099621c81cd89f21a4c34a8c77198e05761f285d3083a11dc32240d589aa048c06a84390336155c27f81f312861a544bb827d0bba0d7407186490a02086c67584c704da05744d240d58246066c06a8e210d261a5463b85dd039a080470c842a8403038c14183570676086c1ff820f0b2632bc656826504022b3a0e6cdc30399035626a843903e6388434a85dd09aa155c67586550c92140416e84c701aa24a232ac2dd12c9194621385b70039164e0718ebb0a010f2e0408112839b38744b64123824607342c9421f8aaa01d41e541cd839a066c1b041cd843e13dc0e6824f0196048c0cd884d127e02ac1fb8ef6896b33ac4d0421f8ca212d4091821f0286067c4014651833612d609184b50b27073412788031bde221a25ac21f024610c40a1859309b213fc34a85dd0d2631dc1278ded096a0b846e189328b2713642c9833309fe3b6c34a88650bba3c34571885e887706f41164373910e37b440142a584fa0dcc0118343195e018a091c123039a10ec09181cd09ea087c1ae819301a20a946fd83e51bde1ff41a78d7a854b37ec12787f711020f941a782a48c8f1ffc6b288c48a4b15c429246179c32220a091c123034f13540d382328247066c21881228c1f370c49741238c1e073412780cb09ee048a307c1cd09aa155c127881f09fe1a4c34a8c770bba183c16e86119b862072307cceb1035073627a8649043d05662a780cf02aa05641a18caf039914961938b43060e1492304c08d023118161418e7e8c0706f45f1460186963ab214bc297056917fe0de8b588bf7045408b803901990e2e1a68dd6843f087c1c585f50336225a2fac4d90a650e2e2fa838a8bf30cdc15745f58486034428f85ed0d2e109c26a84f88be703441e745e786ae177e1448e7e8b9f067c3fa4579833e1fea2bbc19f0fed14b60cf880a8a4b386405a8ea0887710ec296429386a20a4a25acceb124912161d18cc30589094e1ea8168843f087c1c5848504a635b4786857884a710c42c18252890b0e2c1a885d90db617b41bd84b504860344218841e84a737ec4b54195832a096a10fc427093613dc2268484843b15b42b8888e839b008c210825304a2087c10e81cd003d11061b88105048510ce193832b12a50fde21985768367067c0d94073888201ca1e9c19907ed00c62df803082770bec09d4181849e0602125c3d3049506a610d835504f60cec2924055835201522e3c19d1cd101660af80588b6303446854593849e20822c8c433100510560cd88ba871710c420a438987160e24227458789aa134c467457f846e227a20ac4150afe0d8220ac41509b225cc2bf81f2882b15fc20a84d50b0637ec4b444158afe10522c2c12d134515fe0d0819b117a225426a82f68aef109c4264313988631441dc8c3680a3376c02841e981322d420adc4d50aed01460ad8e4100a103ce10d81e9062603ca292c2b9049901460ad8e7b00a10c4e2dd8525062512162ca8bcc81d300241ab84f5032203a405084848afb135c26a88d48af3135c26a89868aef10e40f9455b866e337a127c24f0936071e27b84311e0d05e626c80ad07ca38ec0bc81c6879b086c1e6451b9dd620d205ec51b017a0052297cdd3100a04ac41c452d884e200a292c57f0af2007a28dc51b0029072e0e582c2818f2c04063852d185514761a583511c9108661ae821884230844308451b843a1afa284c3251d8d114e6ed819287db10c400d43cf86a2146a127c4f7049e0d746fa8d730a99093e12782f9093a3202127c19f049e32040a880d1101e37ec0d088410c2a20aa127cdfb1c46090c068819f03361ff43fa86150ff1060e2298e1c830301c40b582fb1e1a073c27b8629049e142427b824f09b20fb40c083cf03e61a5444d89890bba060a284c27b1c890fb6785824f09b202b40c0c1f3130505060098007028105ae0b58181039e12b40ce819711810606736850902d612b40e7807102d618a44a180ab1da2269419688c102560604309860707da12a44f545099cda073c4f9816b00e2138c05684e91da2269416886130cd238d42af8571198a0d0c4a1446789a61354506437981960de4590416b839e05ac4ff819d02d627fc0e781c504de26f20b5c1cf033e073c221817700e2073c353894302d618a44f9416b839e01c426c822f0d261a542ee866709b202b41688e3b1bfa071c1f289a50abe1a14762846713f104be097816a82bb) (ReplayFast.packedGroup 6 0x230c4d3823901c60d7422b89cb053208ac4ff80cf028e125423389fa88af0c7446189a70472171c4fa812b05d223fc0de84ef0c9214041ba84c502a60b6c06983fd1682162401d83dc887b050c11589fe84730c744d3832d12f2085421e89cb05320d34182864313fe183411c443d863a230c4d3812b0b2a0ba447f828d037a2d8c6b08be4886f054c0694113811a111c0894425936615cc4b3441f872227b2208c5c713e91026194819918dd10161a584a487fb345c6e584128117022c223811087e710bc28843b19bee0344276438986960d8a193c6531c3909d62078411072e0fac00a41b784ea10240db42d789c614d216ac3e509c604cc22a8de50c8a183433a866f04c2107c1f9846a839307244fa800505ae079416a8984860314e470e42d792a20c9c16b81b1024e284c15289da85af0d2c4a88327130a085416b89db1cb60b76326836285af16c46fb41f18ad6159405881f0839300140e4831d14060cdc6e786c518ee0abc4bc81b1024e0c020e4c005063a0e241d881c909c625e416b82dd0c723a9a16ec8ff1396076c12e80d102a227fc25383e505ba27ea16bc35105ad0fe62aa89ec876323fc4a28571076206c409389ff139616dc1a780b30bb61b5c660820b05ea269a1d8c94512f20a3410a85711c4e342c211843701a2168c4f6438985fa0012180c9cb0b8627fa16ec45508090b5e16e8df6854b0d2c4dc42399dd612544fd41f183ba113a0f2c21b04fa1404093835d01c6052c0a68593004606da0e6c4e11b350726280835d01c6052c0a682a4836f0224140810e816702d44a24005800a06dc0478497094207c405988d51006233c17888a5071e1b143678c770bde38741308897015635cc44340b3894207c417881cd09c215b419b81c9055e35cc17380b31122224c0998d9c839b0bc4038880b11b622ac22a80ad03ca09820e4c50d0196191c59840b3900a02cc44c408f839a06dc0028e251ad608e406881c9112e23541a8808f1c0e221a0e4ce2501a208e46b581c884730d5c278833d09d2110428341cd836e381c11c41c98392073418083a0839b373c3628cc7039908e60db800505f235ac0f8850d0472087412bc59518bd08e6443889711aa119443b41c98762227a0dbc005047206dc45e83891ad60b5444b41b7800a13cc0e481b70ffe095c24488c484af13a416b41b7839200140db8d6b112a365c2fc88c4839300141fc842904ae0d742ca81c918ad0fe60db80051ad60b5476a86d718f2365c2bf42dd81a20e8216aced50dbe17c41948cf284af0d2c2148d1101a235fa0dbc0050472095c0db85bf05aa135445e42d5836e0b5444388030ade3b4a12bc0051ad608e40db8257117a220c44a8335055d095e0028d6b047206dc19583f9110e225c10a82dd1162396c12b43f98472001416ac2d5036d0e260ce8802836f06dc1c488c5033a202a1c4c4e909e60b5e0e48506836f35ac16b88bd110e225c1938349042a0b744588e5b0c9a06da16ecd6b112e0d6c2d88d1085af0b5c44188c51da2125c25088a1118206a445f42d785ae08746f042d789e613a42838d6b1b76041468985cc852f1b34648423b87ca109429141a99ade11540f2411f869e31d2002c00501ea2022059c56d1579001600280af0676234c11c828901660d5410d84e3023e23842b68337046e1b2c366863f0cd20ff4052817f05b206a412688a903760a5c11d411f86aa177a059c005015e234c44e85e711c210a42b68cdf0b3a0c0c18083310d5a22a431a82dd05da02ca057c8d3111a15c408f8809087a02bc75f859d060e0c0416b411f823e234c4468571000a138c19980b507fa19a43668d811b9e23820b4c3fd0cd21b3430e411f911a2274469857109c60ccc05a8db90c66192c1fe40b390f2375445b40058472153432f80050436230c469827d06ba038c280826d00ce0d2c2ec86d718f212d4152811f0dc90016461865f11a61984461889d09c60d2439a834307ca10a46f08ed51af6157c2b485630dae1b6c06b80d90ba2199c32285ed0d62236422b8459083a363c2a281690712001405983f88cc30b54470465f9186234c6f1888c8cb322e42db88de81d303a40f842b79bf6224a03dc29900f508e615b823911a6196419e80f51012197c6ba889c8cbf03d4404833d06ae381c17882f905ce39fc44688a910f2172c45b8571037a076c5d48ba51a4a2eaa2e3c4e30ae2171a32ec27d1939196611c8e6d118508e615b823904ab125c0f842398cb208e47368883117a15cc44a423984aa221c6b58803015608e212acd6b0c8e08e2076c0ed04a912ae27184aa8cb3365c15b4613917e04cc450452186a2370215bc2b70a42238446982370d8a31dc1738dc3116d148615b85210c26143432c8e2d110d196615b86130a1a390c2904647815a191a32ac88103b621c2323c0b50fed184e6b98e6e87430f941d041cd839a38921d8c3e507611486290880b11aa389417880d1115602b46788c6305a1148670385208b8f386405a86130cd20ff2290c8d50a1a08745ea44d58c8e220a15bc2b711aa2314470834b0652171c4058d6b1d4a227a15bc4d51cba0adc45e44d589aa230c45e82370d8a31dc6b58e1d1129135619582d511a635ac7528896898f0d2c2e342b7856e1ffa25ac8e11c72230a233c32f1d2d069e0d384b50336035409184670966))))) (q (q (q (ReplayFast.packedGroup 6 0x2f844e040818696124a033c40f19aa0e541b640378046020401b828905060a2c473891311de242c474832d055d00de01180670046020401b827d0502391c473891311fe242c19680be806f008c0408037050e008c723813112a2285c4fa8433130a0d2c1c482150642193a098c0230262280c4c88d1d060104c60118e4702910206011808102620a24141895f1256254448d8331055d04c6011813100cf27044d989a7065613840338e3e82630204011813104fa391c4af8951128a0cc405f41318262056419881491b4e27d20acc023011e280a0a4c33109c2171436286d118ee17c41c48e1d12f104c60118269011f0c946d34081804608942868e47011e0a0c0408131138226cc4b383350a4236ca098c023044a391c28681bd17e102060fa81d11a1e0202047c023044a391c28681f50392057c17f808f17e206f44e089b3134e347c05fc4e11c7d023e0fa8d6117d62e1462d8b0f02c607ec5d182db180902060fa8beb1abe316458681fb1805017657e8b0707722bd201bc05d006d019e2b689c080bb244c2b6890a802b021c0408014806f244c47f890b11d20d2419581cc804700dc3148022805f376c02e8110804700dc1a185b9026200bc10d827d02f6038c1ae8e4b00c609b407380bf0046153c0338421043212ec686402f806e179c0d6808f006e04c417081491c1a05640ca83510356076c0178e7d17f237345b3402f9c1612ec2a482e1055a0d0c12082c3005e0c5422941ad829200dc09882e1011e057c7068e9903d604940ac8549055a06540db81db17f200be1208247044a16fc6048b2317be14dc01781ad0c3e1aac2d785a11815077e19482a4836f23fc4858199095506ae47f83f1121906564bc898b1c9a0fc20acc9cb1c9a0fc44f0414985e604c601b85e7011e00dc098814904fa086c0af817b01c60d741e6826d02b2118c2804149806e038c00641318262269c0a489cb0532023c4fa815f025608ac4ff85950852065424a8098832b2df424d844c81db0af40764149826225e44fa8dfb13fe0f942718e1d0dae1b6c32285ed08aa08ec4fd84a313d904c6204808f806e18a404782fb039104565f586988167034c13a40af86b60dd40c68437022901462c68beb021d00de01b82fb00a20bc401b40a9888e3282028c03718da00dc6c080af006e0cf41ab859500a224ac4a8842905ce24e414c812b0456256c786844101322df2028c051006e165405782e70152259c4b7898511d204ac05a8a0e81530b9c05489b313b618ec48540a985ce0d4410a833d1e1a02642e580a90666033c6d2862a8153266c47b812b037a2d5a04fc0d10485014617c8037863a02cc0af81c909de04c401b80e3024e140468689cb029a052c2af81b71b86034c47f86db01161ac475889ec806f04c418e89450166057c0e4833309de1ec402880eb12f2085404f89cb069a06ac30c8d0d0abe3694315822d046200bc054854b1a160a7c06c8036813f04c41a080b302be072427785b9013e1acc2ae8d0c8277085468580d11c4e04ec316413181660c744d382fd026101b60368423022104ee2118de682630c744d3894501660ccc4bc821506a20bac4e582991dda07e2059c31d128a02cc09d89a7029219240a184bb0261052618e813b134e02cc4e5834f128a1ec44bc82150292065419989f51b4a13bc31586ad1a1a157c2ba857b1b7208b405880a9054e007c2a08dc31c4e342c2cd854b0db6106406c853105420a7c2ac844e8293269c46189ff0b6e05242e186d90c82091473b4195928a0ccc10a847d019d04ee18e80b31396230c14c843d063a02cc4e5894512f204be14986d71b8502ce170831d1bf627fc1ba88c3128a269c05989f509de04ac09780e30c921404262815301a60ba447f83fd037a04ec2518f0913da10bc1d2807517da2d5418f8ade827702645ab8b35076612c45aa844718cd04be18e88c3134e02cc4fa812b09de0dd41ad894512f2165410a813b025e157c2e883111a1603440c6819302a6131406984130d7e0e5c05c412f863a25144d389790b2a37ec461812b027606544ff84a31e1227b41d2812f182506561a8821506b6063406880ef0c6e077c0978c24827702645b1812f85d20a32059c945134e0cb4461857107ca10a4059812b09c635a2067c3331bb1014618e80cf128a0bec067831d128a0d5c30280cf063a25144468357123616541738939025e04ec49582ed11ce0144234413b825604ec5a6412f9272256c0a485c31e1a0bc436c89571256182c09740cf819e0bc40678341063a16e411c815f039213bc686855f0aea027c4e5834f032a050c28089ff028e129c2db85c313f61b6426f84550bd61b4c20b8480813f1acc6fb8127013d08e6067831d11860ccc11c89cb0822109424a89fb1c6e2b8a212c4ef026334342af833313fe0bcc4e585c30db61ac436c86410dae3304461814911fe04c473983091b7d104618e841084730b840674195863a033c1998979042a0d442b989f509de34342af82e11396369431586ad1b7208b405880a90a96342c70e86d30b360a8414f86db083214c431c85590329033e06782fb019e0c744d3823905fb050c280812713fe051c4e582cd8b6e0a641a782cd0bb508e62ca8bb905fa0a320fccd5703f227fa067c0cf067a3adc06780af1e1a36042ca8425013204ac5a640cf863a) (q (ReplayFast.packedGroup 6 0x2ec2ee826101621c1c099846b0d26331c63b8e030b8601a46fb80d1003a0fcc1f3838d0b6a094a044c83f1922206a034c69318ee1a54034808882c720d41f6885482af024417d81a1033e014c40f88350666055c0b58dfb036221042a1882a82af014c41a84ef08aa055c2e182eb1909024617d809082af04cc36b86dd0bba19dc701867304c211ac1f184f9014a0e14211840c8273020c28080e3050605340a580d3021d046608c8ef281ff27e418289c6812302440d080ff1bee37ec29980d112ee10c427c81950d261b7466385d907e612bc65b40ff83ea14cc07f411992820a4c4e340ff865e25a448a89750a3a0a642188dc30dae1b6c2ee85e30d620984113859c8123014c0d880830a02038c0938033028e05340a5809101a6021c0888423034203844d189f9059a271a070c52b18ee19ec6e180e11391014e26c806f05e20bd40298c808183069c21881230d261a5463b8cc7034208640ae88bc80af13e409181a70d2a31e406e805680a70b8402940878182111c043811080a701bc15682f503ea0bc40a181a1086203fc27c86930d2a31dc63c860f00a6066c0c140ff855a07d432484bb1c15014e0298a0081c30ffc1c140dd8d261a5463b8c7904ea170c02988b8802b00cc00a40bd866a075205dc19f105102260cf861080d331e4648806880c3018476140838a0205340a58649098a049c071835d0106022404880ff0491028e2e189e280df0bd400b4069909209046f6893a80af234446f8db3111501160918163047100d622383ca8067088406e83eb0176028a00ac447002a045c08c80e101a5005e02b82ad03ea00cc01a801704fa039a00bc35d04360114071801704da153c6a4404582460b8419f821b06ba01a415c824d1a0604e400580450322130c1d7406985c20bcc0374057806a136417880bd05c210c4034403582ae2eec15681f5006612541ae80e305c207b414082f1094600d42808d2100ad00d626c84fd006a05da0f6c4eb072e04e40058ecb08e505de13c88fc82af00cc073c4a3038d02f60d3812304720864292888a80672eec01982ad03ea039c13e8283048e02f42dc82ad03ea0d0474780331776039c218828304fa1364091806902ee0862073c033034e0914073818105e20b8401981a709b213fc3498c7708ba060a073c03309ee11440d38245034e09a205ec03317760ab40fa821b017a0a0c21881a709b213fc34a869d0bba17c41b48617117902f617982ad03ea2eec10d82f1052901a60d384ff0d2631dc034827480df086c14b406989fe1a4c63b81570305015e1ae8adb17a607ec0fe8bb3175a098c15c40358d3a17c41b488f3096621d2019c2e11dba0ab40fa84f705e200cc031814309b213f425886950d3a2f4c2238c790be22f3c1b4822d0b321872019c1c704460ed41798a5f055a07d41ae8259044a086c64680e7049e0ae415d8bad16a22f64019861b0c42165c1ea803517860e4c037839f017a07b4034846307ba2f2402b8bb284470bcc1788222852f0d7475d818c84eb170c440426981960dcc3238b1c849310ac03f424784920cdc1234249834e15f421884ff0d2a31e41238dcf06ee221a123c1a70afa08cc462424588721642031c0e306ba09f410d833f002e030c72580628483110c4244239834e2342116c947118a12144fe422b8186094210cc1a7118105ee63b817a841b1aec48c420b89b203220fac2790bea07d417a82fb12c507fe1bc823683eb09e42fa81f512c6224426c819b06d61a4c1738c771b8625820fac2f1112a066c26c84310b0607d20fcc495039d07d6170896883e317cc0a841dd87c6116a0e8cdef124107360048eb48393066c2bc41bf917615542cf41b7841a0e8a0d6c249083906ae0f1861d014a12f20cac6730cd631c427c418987ee13e20c1c5c3115903564da80d5115505ee2e1889282c738644454085810a04620acc44701be11ec069848e8293068457441158b6e10c400e40f788f22f2206cc5b708fe170a047c439011d035e1a5806c811f16dc2eb406d89b20ca402a40418b12010401d810e806f008c047828905060a2c01b89c11256259c23288ee806f023c1458283006e0a241f7802301d6035c4af87671236239c641833106a2387436b86d90db6177463c86270d62187464485610ace169c06c81bf05620acc2f18189042e029405b85fd01ee07742a9818303fe167c068806c81b3008c01b808f05060a2c06b828912be246c70e86d718f218742af838f12ae036408280fd0752128c217894a81b300dc011808f05060a2c06b828912be246c70e86d718f20e3c4ab84eb0b2a0d5c0c984c517e616341fe40d7865a04543f68991122608540de83511c3a342c2a586d70db6035c06c829d0536330431c822d1d3607c42ea4115822a04c62378c90822b23a40de8d1b19220c1c6d540bf865e3722047c08f006e02fc14388ff04fa269c01189791406165470e86d70db631e4358838f0c3a27ec2af81150846111c1fc859e822b315c6a3842f083d02fe0478945017e034407184ed12f102fe04789a7128a008c501856f017e23fc1408979042a0d4470e81310dad02fe04789a7128a00dc0fa81bd022a0a3432481430976131405f83fd021a052208ac023140615bc0528115041505265f98267018904c619885c0822b18c414b40bf822a0442047c08f0046) (ReplayFast.packedGroup 6 0x48c3248501015e03760f882e709ae16fc00d80dd1b5d02be00d8431117e02bc07f83b3188a0e942518414824703342ca80ff017b10c400684d705ee10c426b85bf0036381c05e40ff815e04fa066c139001901a6061858106861972006c069001a006c1b086910d261a5434b8c770bba1ac40c18eeb05d222fc2188875094606fa006c00d00d311d400d80c109b201a41738658818331b4015400d8342006c462801b086202bc26c82ad005601a417b85b701fe22b4071800d05d2055c1fd8e51018102be00d84d90056108c22388bb02e60e9427c80ff0d261404663867b028e06b202bc0e3050602ba028cea3035100ae091801b00ae005c0a88357019a0a0c028817902ee13fc01586951cfe229463c8237115503360fa8123019a0742091c01b09b2015c00b8151024e048c45086571149048e071801b02a2048c45e81a70a7a38842ab88c50d26220c0068c770305049e02b81510036048c45e815b1129048e00d84d902a205e422e41158d2631dc70e869d0be20cbc0f08894817b21f405e889e80af015c099828303ea033600d815102f2136414180cd05ee225a066c01b02a2048c14482830516033409382e70a4e0452093c89b11ae022c4454115803616540a88179022a315c603810b0caa02d459941159132045444940cd8036054406681b1112d033600d815102f23c340bd855b03d903060d0887480af0304093801b02a20d5c01581f51cfe0332015c01b02a205e40bb81d109a200ac0f8805683a313440e840c1824e006c0a881770181049e0ea813300a3006c0a880511e1a033617881f1024d014628080e30036048c27b8f0d03e200ac0058623019a17ec08783df089900ae00d8151055a07c4286817901c60ba402884d902a200ac0fd80bd11a907ee10e8603098221ea015c151110e00ac44741f185ce08020eac1d503e907b6370888e83ab04cc78681d182f6006c0d8c15109b205e417b417b8036048c0a888971136227c77f82e702f61b120abc1a11105053e0d088c08267006c26c8151018303040bc84f8824f22ac45284c110fd03fe0d0889480370bec00d406d93fa0d944d4402b89b207fa00dc02b024e09e4257849d094e0074143827d05d603fc0ea801b13f223ec0a789c68057049c099849d003a129c13e84d902ae00ac21884f900da37143494157803a129c218827d09b237dc06884f903621a4c63b847709f6055a099c127095e13dc2268431003a09f40e84127803a07946dd401b82660d94093801b02fa27aa0eac4d912ee03241758968805700ac4ba41d18b2a06845e641b192ea0f3c4f841a9864a33ca0a7c299029d069e0918218816713ac05940ed891a03b20cac4dd1b3906260cc8c6082f310c400241778b0e00120b1c1f512cd057e15681f482a3057c0d34149833e05e209cc1a11cb904be1ec8358824f068426c8119086200740f282f712f50466314801c81770c9405d40ff83ca07d2070c13302f902ee1a3836281630f441d1401b885a006a048c1f51dd625d2047c66d1b5d022e6b78e59019d022641b8df9124501ee0d08d32803b129c00e402b92ee00ac4b4406d8a262712015c65112e5007600e8e2300da00ac06b8088803b01ec036801d0056022426c8def045e25543498c770b860b9449a40899bde2502015c07b00da00ac044407b81ae01b4015801d0d76208a036c02b003a134c03686fd00f6022c172808e80f7014c711807a811f014c04780911bde24a2048c0531bde045448f408f81220b3a045c05300f7074441a406d8056007426986fd069601b402986bb103500ae03d82e500f6022c015801d011e25d41d88940811f13641bd820c80f70074015808b05f607d403d808f023225d2047cdf5068a0dfa03dc1f500f625d407f894080f7023c4ef895500f62622047c08f0d7624d2047c5c318d21422045c02b003a014c0d880830a02038c093814d0296136404581390506023c08b810f0846029427f8cc3030d022e04580b1141a255429289f881631364058816313e102c626c86910d261a5463b85dd0b86364449a80b513ad023e4cc89b713620d3c047408b89b2034c088842309fe1a4c63b845d1b86271a015c01d00560d940fa402b85f614040a5814d028e06c409380e30106134c00e808b01620d2c194802a8117134c069808b0222108c070834b0291007600e80bb033e0684044401d8176007426c82fb0342067c029881f106a21346b785dd0d2a062205dc01d09b202ec0d0812f02a2388c5068e23084e0bdc27c89890d26049c63b8dc313bd05464f889f902a206c406883cf12e904be0d080bb003a1364132812e82c7109c17b84f912ea1a4c0938c771a2904be4f8812f0a662602097c08301c6049c14189d7022e170c21183a68177007426c81a105f602c605d80b1025e055e6fb8dfb01a227cc1e78976825f014c0ab812f02c6250c0f8891482c714746c68d6e825f271449f812f12e502c60298157036227cc058894282af07d40d889a48177055c02980bb0a6625cc0d4891482af014c05d8501024e051c06c89c5035224ba05dc1f5024e04544c940b19ade177434a867e803b136400e4091822a20ca00ec1a1033e024400e808985f6213a034c4310d1900761f7809102ae014c0cf81a102c610c40cf8e23039e014c0cf84f90d2a31e404484550cee100c2d685a90036))) (q (ReplayFast.packedGroup 6 0x50c0a7400d80620084001819b00c6005c00e8337008a04cc6fd824301a200ac43e889308620032015c031002e0084001819b003a018c022813301ba055401582431c3a1b5c63c861d0abe056401481f5071e0d4406884f5036a222421881dd1af501160188e07004100c600b8003190200740298031048603440cd824f0aee067c02287fd069e0cdc218856f18e9014e00b80030336067c022820b0ff90116001801705ce320200ec017003a000c0cd80450286018c0a78d8111bd011600b801d0006066c0318021008a030407f809f11bd0116031802b05ce18a445c889f11be0be4121887b01a21852010c0030336005c26c853311290076001819b033e14b4640833d003a0bc47868d73164e07242e58044803b000c0cd819f0ff2057c64082e71e1a1ff404c852f05f2173c00dc5270dd5005e17d801b0006067c00e824f039e136400b80c900f5005e001801b033e007412781cf09b237dc068808f095e3412006c56f023d000e0378055002e000c0f8814300d200340298069066e003400b80550006050c010802b0966074c2af856f01ce0b9c48f40218036018c453400380d2005c02a800300da196c01084d9001a024c4c9406d89b20034044400380d20cdc03681b709b2005c01583ef01d600342a881d30d261a542b785670ac231dc2ee8c79030a078c644812906c2174c3c085b50b66000a036c4d9002e006c006806c80d3005c0348055028601cc0068091137e12cc173899c8123015400b8d8100d313640068069046626a2034c4d9002e003402a80690cb610c411985831325022611989a480d301cc02a8017005601a40448333036e136400684fd0d261a5c34e8c770cca17c430089a3134a370c218899309460ba44cf88eb074a087a044c4d9001a08cc4904073802e006c006805500c6050c453406d8466228200bc06d0122028c10184d7002e00342218e2f09fe079c49286950d2e157c2ee866508be078c09280a509920e141c8808900e6238c2c182e9123d01b604880b100d9028e03680910b7e0034058811480db024426b8017001a028c19b806d023213f40e986950abe177422f81e3024a02942648391038d028e0798091801a015426c809101c2035c41f88ab01aa110c6f784ff125a1a5c0c0860709662674051820f01a208a417188f081c30bec04840d7802e3c34048c00d012201b46f7811901ae18a407040d781ae248208cc15101ae2282048c00d0d221a4c34a806d0122038606b89a88123331c63b8091003a136400686290886035c0ae89a080db00341b08834802f01b426b800d09fa1a542ee845f002e02c400e852f1bde249c767887e802f01b42df800d01c23b3c08c80171141046603680f389ae13f4006869318ee02442e182eb01e5038641c80d7134501b626c800d09fa1a4c34a8c770bba01b40a880e10c52136427e86950bba1a4c63b800d023237bc18589268233206c162883881c30c2c4dd406d80da136427e8693198e31dc34a800d115603842218def10fe0604314815d114901b626c84fd0d2631dc006801d0122170c036811905ca18a44ce41198d2631dc04885c30d2a199c2ee800d05ca265c4198149133101b626c811904660074314806c8233136427e83610d2a199c2ee8693001a048c4d18149134103ce4c980d71065011604c87f70fea14bc2ff400d80aa011407984d909fa1a542ee8d7d0126006c0068143116903ce02284d909fa0b9c02a86950bba35f400d800d0cb6338c46040e781860b62058c05504f60cec160869081470cec13d80f2808b039c02a804509b2046427e86930d2a1a7463b85dd0be20cbc0588d7d030e3bac2e180a51166028c00e81d30abe0da416c89c68233011426c805509fa1a5434e85dd0be20cbc6be8187181e3bac05282eb02ae14bc0e98e310abe0da444482d90c2502c60c0809109b213f434a85dd1afa303c775852f1bde2222022c04501620aac1b288051bde18a444440b18232011626c8233008a136427e86950bba02c417d8138816305440ab80b1100a06cc467404589b213f434e85f1008a0d2c0eb404589b213f434a85dd024e054404881810089049e26c84fd0d2a17743498c7702a2170c09f812702b61ff40d988b082b70cf402a8355003a09ec1b84127824e048a09fc2e709b213f434a85dd0273048c1b2813e802f005c01088aa80ab04e41f480550122226c26c84310b060ada048c01d0036060202ac05507d2024421884d90b060b9c449409185f6015603183e900aa1fe406b889480ab0d8403183e91056129c1f484d903ea110c27f86950bba02441a5805482af3bac46d413f836627c209cc13903e90156192805482733b246be4133836a222a093c2d11389048e28d884e80a7014c1bb8928822b10c440d8edb107d03fe0fa801d111e227c296832d042a018c46f8dfb1ab222e2070c0170ff503761ab8d5a819b115411d838706a619ba05ec61302561612057cccd1aba01940c64063803600340fa8063015e22ac13c88a103e206d443f40af803600340fa806304f2360445040638056018c029408f811e0fca006c00d019a02bc05e80dd001a02c419884d7055a00ac00d88bf08620ddc1b584eb0d7a160c44186950abe22b4061827d0bba31e4174825108be351409281ab08e502f600680af09ae006c05e811506d502be066800d01c2) (q (ReplayFast.packedGroup 6 0xee1d089e6805b01bc279818f089235ac0168027000900b62ca8103020a06bc57681651721009e256806e801f01440378083065201bc039834905ba01bc6b5859509ca00b406d832900e60d2401380fb02022c940bf8b630076003c031855f1b35009e03780730c6a0ca41a48aeb00de01cc1a48d6b01a2097c10b825d0b2a00b40288329044a03ac63c8dcf00ee2bb40138b250186022a03bc06f1ad6165411280eb01fa01dc5888027809e009a03bc06f1ad616545994027804e11b403b402d80a203440378073069208946b580eb010a139466984cd0c9a193c2b686350bba078c22f802d0b2a06bc12e825f0202085c56b80b7009e17da042c06f010712b4466405181be00dc03780731ad606640288595035e0a1c0f58bb10106362c4ea408383322f341a484e5099a16645e84051833201bc6b58084806f01bc6b5835b1b06344401b80510332020c042c105035d020e0378d8309e60d6c0c8803700a2051c250819906523a5c19c8a0880a323340a28004806f01bc1ba84f306b606440a98d1101b602e40688d8300e600a401b8d0b042609dc02888a2806f139419483490332106c66984cd0c9e157c2b685dd15c6117c092803705460cfc0e54037935600dc4d6406f811e020c1ae812d00de079408a81f10266086c13e8029004602440c3815b0312066421f864f05960ae4042418780460244647843f010904b6096815b080a061a096c0231b8e0242047c023025a056c0488337034a387415786d7011e18f463c8c910c3a01bc2af8e2b05f606ec1788115035202120d2c023025a056c099802301220cdc1a68326825b0244170812c830f0b9c099412d810a0b9c09983490836011408a408b80e6015404589ef0bf2279a045c0730632387203cc42f1945015624b84a91ad6165471280d11d72051c0c3807305e212841c08e07011601e4276894900aa253203cc50d01a204b462f856d00f20b544ac412d8ae202d461080fd165d022e2868595025a286450a895d011626fa096c20718bd01ce2508073030e0e04703850d1ad604b40d98256825b01cc0c384ad1ad6263444f84df025a35ac03981870702381c4c3891d08520f9419980b50ae235a20c3c3571c4a13cc73f8105064501ce0398d6b0942125c4c489751daa1b6436d85eb0bda061c254897c830f10bc1d283f3083a034425b85e90d910516224833880ab015434083f280e701cc07480f1895a0e0400240739ad613cc078835b1bf60644688897701a216540a28973089212a44b88f0900e5051622a84db07ca1a1c28f40f19ad625a42568895092e3aa44bb40e982e23b7c3064019830a00641958ea480330694079802301fd00260048019013b0a0c13d836f003a03fc04e855f035a15bc0a280a281430ccc6de8230813b0a0c13d801d01fe03041b782f1024e0b9c17d819501620cb40de81a9025618fc31786cb016a05dc75b8c910145006600c82f100050026004828b04fe006600e8186801309fc1458019051609fc2798357013a002413f828b050a06c44188595163e12b40cb889e803313a42dc80e880130064142827f0516206421a85950912315c48b84451d7213cc7128357013a00245eb8b330d4203c4588401985160a1413f84a10b7e3ae42798e2506ae027470980190012028417781bf0a1a132c27381b7088a048425c41bf8ade2f54598817f170906de2738eb909e602747098c97081a34e426581b50a76048400f84ce836b142c75e40e981d238920d9c56f0ada245a0d8c831015624720d6c5191bbe05dc2b880fe83572c0c0b28b9c83530a6409582b48167069c2868c16806f11240594003800600da011c003004500160018004826b000c09a41a78006391a0d2c003038906860018e62833f000c726419b800622320cac003108d061e001882e830b000c48d4183800622720c0c003132105ee0018a1682f3000c42941778006218a0b9c00312dd057e001899a82bb000c4ed415b8006274a0acc0031395055e00189e482ab000c4fd41518006262a0a7c00312b5053600189fe8297000c50d41498006230a09fc003140504e600189f48267000c4f64129800624aa093c0031079048e00189a6823f000c4e041198006238208ac003119503fe001882681eb000c49c40f38006257a073c00312890386001887881bb000c48840d78006239a06ac00311ed033600188fe8193000c48940c78006242a060c003102902c600188088147000c437409f80062612049c00312f102460018a0a811f000c50340898006216a042c003135d020e001897e80df000c4a540698006280c037806880f70a1c042406f800601ec4fb8a0300de27bc25089fd0106136c06640838006280c25089fd095a04b4462407b8006280c03d84ad118901ee0018a03089235ac23a806f13de12844fe8455034a27341ad8595015e01ce1d2842f188501be00184a9140501b621780c680d3125c500401f8b7616f400f4063861a350a02ac455097d014e00189390b6e256a022c4ad000600dc6dd80030046079428080e30106052c0a6810f01a6391c018c50d184500ae203848c8043000c41e886f108e06544344017800620f400b886e803b000c07a4017871e21a2006c56f0ada24fa001c003034200340188021002e000c0cd80630286007426c81f103e6222a010c00d0062005c001819b00c6) (ReplayFast.packedGroup 6 0x15bc0cc802c806b060c0a48349092500c60128033002a04a40738045006d008e00180330046069c01840338002007c6dd402f888e1822016c4e50656171403e86d1025617c46698162803f00545f0802d004a0d74071801501ce000410d801f02b200646e186d718f208dc09c80c3006a044c03f401f804a00b4073865b029a0df41ae80010436151c2a7801509ca07940a48019195a32bc665801f191e048c34d812b02aa00bc09c856d007e2e14052804704a100be061844700cd00b601280e3002a140400c802d0072056401781390066021c05c40399b8e0052016c0810029009e2518018802b0094011813f0696010401380191daa1b7c2f8803901e6378c0bd81430a0200540a9802c8073008c09f81e5007239c2020c0271b7500b60ab814b0b6e30a2013c001004a008c09f840501e50096011802505ce055c01380010516002407980c9071618e436d8dc2804f0be4011802505ce055c1a7835705e2047c14c832f1b861b5c2f182130db618e40648593034216540c085270baa009a012c2e7004a0bc40718283005a006464880410d8a37140af40418ade0cd464886c50d9a31dc318802f1b8605742ec80a9060e10ec06a402f89ca02d401f402d86ae00b400482f105ce00940f881430a0203d40a78129028e014c14c83371a7e0b4c10981d90a8d00b612c82e7004b00b464886c518ee3874012402d866e00b40c28173004a0bc436b816305f618f463c8183035208dc30e81bb013e157c715402d866e387415786d70db631e431c861d0abe0be41a885950032149c017802701ea00b40ae402f81ae031c016c001018608ac22382f10551009e1ab81db17ee096c12e800106120344121818d00a6051c16940259b8605ca000c27d1cde0004144802300a200e40128be1029100961448287000201040118051007209f42ca8003004e06640498337055e04e4061844705c200bc35a8158800313cc13e85950002013c0128c37021a00b2012c04f00b609f42ca800101e20144143822501d6016457a816702ca2dbc5cb8e1502362fec02e800f093e013404c813d17d20ab401281f70382010a02ec3b5077e3c246174059809e09f42ca80010952003c02c8c2f077a30ea02cc3b5092e1b0a027c04f021a09f42ca800100b2125c254800f0d860c4a02cc04f00b609f42ca80f1050e12a400783c3076e311c361805f0cc6122c5c08161173d013e13e8595009e01641e183c5160d013e13e828701e2165402d805d044a018458181ab17fe059c5be804f076a0eec7848c42809f013c075800f093e01343528bec80c309f42ca8001005b0414225818f001e0eb4016405d9c2a06ac082818e80b709f473740598952003a025c3d70d85000602884f30002042c0828449089634440c78d13199e0c5c02b835b01da1aa4248800a800313cc2508381000203c4143827d044a03ac254805b092e0e641cd85e10df20e74294850b000e07bc062805916b22d745638b7903862dfa000c4f3050e000411f8235047a14fc0258d4500b6044406d80df08f60b240c581370815016e0808d37031d015e1868e6480830664066403f8ada05a201ecc5f18ba166462b4019801e10bc013803d0a02003c00c800301c60d5c0a180af00de016c02881f1004600fc0598057001609aa01fc00301c60d5c0a180af00de14040208649098a12ec0f88023089a042401f8413013606d42c7805c807f016c17c83da807b165403040278032000c6dd801900060d740718061195a32bc013821b04da09cc0358051001e00f4115844d085e306a01ec03d00c5009e00c806100a2008c0138cad196a000c714803e80c300640018c26807f04a40738037887e066a013c13f01e600e435d401985e201440078037004e00fc073819b0332006201fc59500462f5c03c8039827e066408c40278b2a309c2178c57050e04345eb8b11004e052403a80cc804f06640708555004d00de028800f007e01dc071827100d631341ae8e010a02018401c8117021e2c442268407006d00e6104809501ca00e402e4077807e003c14085010286357462680771622041c0b7805c80ef0f0462e406395de30541e08c1e807f32bc65680e306ba00a401f827d043632346478273061e164a01fc5010c920ecc26284bb195a008c028800f196a018c02d82f3012a00fc01c8413089a10bc2c540638a0219241d980e3001e018c140806f822e043c22684070421018e28086490766014400782111a56050c1ae84b108e20b8418d859304ce031406680dd03be035202ecbd7171205fc599405185ea0112016c05d005a00de1e083bb187500b662383c7185d009e2178ca51da9003e0378037001e051c013802d115e125c25088c901b2231a01dc1991ccd00b601681991cda00b201bc02d00de0d6c68880d11b0601cc76a86db0dbe13b431c85f11dc600dc0cc8884805b003c0a3806f00aa01cc1a8802d06b6054c68880d1007601bc1ad8d1108f6034402a8d8311760dd403983510892034c01485d90dae1b6436d863d0c1618e4077893d00f623e412e825f04260c0c1848277133e04ac15a81f702d900b603780551386009c45d805113d63aa425089e8801f01bc02a84f303220d6c250800f138601444f489eb1d5212b445d400f80de00b40138339065213cc0c780d100e631bc2768199001e2212028c49700dd)))) (q (q (ReplayFast.packedGroup 5 0x6e00d8bc8808721d40ce87f4808301045688ad5005e2b4a020c041178200c45e24041806e003c5de4007800e0afa01fc4a90075003e1e3800e807710bc00740398786003a01bc3c1001d00d61df800e80670ef400740318776003a017c3b9001d00b61db800e80330f24007401580320052013c055000500960398002804705ac6ee80708043307460c85991841007e29d8cf680370e94007401387c201b4007c021003e006c09984ad003e006c01289eb13d222ec0078ea90045003e00d801f1176003c102813309e627a426f884b06b63444068802713de13a400986290a0e24f4211868e804f007c00d89e9004a27ac34d82e1133d009600f801b092e04ca010c01b003e1284099401f804a007c010800f004e0954038802505e2128407c802d119a231c0be88a2805b007c25082f1004e0954038819710ae217434d8836804f125c00f8025004304540cb8020803f0bc400f8025094203e40f44025895a007a00dc34b19360ca41a58367001e006c1af84ad0409006e0078089033a006a00fc00f003a0222009ced104aa12b400280f9013200944f38013001e065c0568d97003d0096256800509420d2c1af802505ae0fc4502402589423b444d680e9133d004e007884a80230eac28b8515199a004400986828047003c0ad88430046065c25688ae8047008c4e1815b004a09544ea40258046270c0ad82f10942265477e89d08047009c0118e5d13a9008e01180251261009e0ce8842804b210c0ad825513863b442568995115e02ac1e94023908618a426389ce8043003c044401b800609bc09a40179ad6000a004c00905f6002400b819502f20bd40938ed50dbe17c405d4009801205e42a6832918de05e2004c00905e2049a004c017032a02c409582ad00123a240fc80208013008c00b8195016204ac156835705f23c3473f80c1013235cc00d8008802f008c1738179002e0b84093834b05d602c431482d702ed005e1738179004a0bd476a86d7094e31e400b402581460b9c0bc80b1087e009a011c02505ce009407f82eb0a9a008a013c2e1024d009607f8195004a0d5c0138e7f05f2027414740279b8e028a012c19502f20d1c25280fe80471aec0bc401f81962c4a00cc16702ca2cfa00acac702c22b2a001c003004a005401980e70ade0cd400f80931b760064011828c80070054001813100661024028819a8047023409d4003803e00cc0c280150006008c02881828007005400f8033030a324436785ef0006067c16f818302e2009c0a8402389ca00ea001c015006215bc0118003004a007c0228035005a024c091821509ca04ac05f80a1019a02940178018805b) (q (ReplayFast.packedGroup 4 0xba40ba403d803a013c00b803d1e120162026c1410bc900ee1fa8050801b00ec006404781ee2e3a022c811102e16ac4064037833a065c43a4035807a0112016c02d00a900c601b8031008e00d4585403798a6311401b8b04808f00cc0184045808e0112024c01d007e013c2f0804908e21004097805b0a1e017408e804d08c101760248dd0800f33341d5850b000d00b6016803300722da2016cb75005a2db2000c0010c4900c6625801915fd00be090805a801f00bc6258c31001e2bfa00bc0170b2a0004613402f806200bc01b8af680b700742674031961600c461e405580aa2dea02cc051032201941fa835d1a6a120a02acb73005e2daa004c5c90011014e75c800880a31b24004404f8a060022026c4990011011e2798008808b141c004403f8a0a002201ec4e7001100a62568008804f12840044025892e0022010c4a90011007600484a9005100365ca8b99005e2e6a001ccad00410006001803f002e165462b8003020a112422580510d92005c2ca810d0002125c6ae800503322b5c5e3803717a10006012800309e6009c000801d084611240828d1303260d141ad8d95001a167435686af18ee18d4660860f042a0ccc067825b058e271200ec0030672005c2ca800100060e04286803c801b009c000800d00d1002600e80030011) (ReplayFast.packedGroup 3 0xbc0078487037200ac0238009000a100400a800b0b4a029c67680570522309a00ac04f002e00a4174835b03220b6c06280428013011c0138021037200242438017004a00a400a800b05b60b841748041018a2e2c01b8044808f00840128029004e0b9c0058052801f00840074041817a068c297402f804201240074023804200a4013809705e6013200dcbdb002e008401280290036008c04b82f9008e05aa011c01b17b600fc00b8021004a009c02081b9008e008a00dc01700420094014802700aa010400582e70035002e01f804f00160afc1cd850f080200ba00dc017004a05ac010801a80ab00840128029012e))) (q (ReplayFast.packedGroup 2 0x9401d4005806a0012008c00900260084784400f80120084018400b80120084012802700162f3c5e9803900322f0c1258ada801700240108bcf17a600cc5e44009801200840128027007e013c00e803d0021002600b80210052002402a804f014e073402840098036007401f804f002e00840128029004e) (q (ReplayFast.packedGroup 1 0x9c003800e800300140048021004e000400f800319ed00160058009004200940148011002e008c02a8005009600340b0802c8023002400980110042) (ReplayFast.packedGroup 0 0x40028021004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20906 : (runProg 6 (evenMask 217) (s20906,get4 s20906 0) p20906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h56 h63 h64 h79 h80 h92 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u124 (R u108 (R u92 Z3088 92) 108) 124)
  have u122 := (R u124 (R u108 (R u92 Z3094 92) 108) 124)
  have u128 := (R u124 (R u108 (R u92 Z3097 92) 108) 124)
  have u116 := (R u124 (R u108 (R u92 Z3098 92) 108) 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s20906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4741,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 Z1017 92),Z5741,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1951,(R (R (R Z7622 u64 64) u116 116) u128 128),Z1951,Z1951⟩,Z3375⟩,⟨⟨Z174,Z4954,Z174,Z174⟩,⟨Z1233,Z6536,Z1233,Z1233⟩,(R Z2215 u47 47),Z3721⟩,⟨⟨Z385,Z5373,Z385,Z385⟩,⟨(R u29 Z1468 29),(R Z6857 u116 116),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R Z2460 u44 44) u47 47) u64 64),Z4030⟩,⟨⟨(R u14 (R Z692 u13 13) 14),Z5552,(R u14 (R Z692 u13 13) 14),(R u14 (R Z692 u13 13) 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7279 u55 55) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2780,Z4425⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4804,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),(R Z5984 u24 24),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R Z7678 u24 24) u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55)⟩,Z3495⟩,⟨⟨(R u65 Z233 65),Z4980,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1267 29),(R Z6624 u123 123),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u124 (R u108 Z2280 108) 124),Z3773⟩,⟨⟨(R u65 Z447 65),Z5432,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u113 Z2517 113),Z4079⟩,⟨⟨(R u14 Z793 14),Z5599,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1763,(R (R (R Z7387 u64 64) u116 116) u128 128),Z1763,Z1763⟩,(R u49 Z2895 49),Z4506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4838,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1134,Z6140,Z1134,Z1134⟩,⟨(R u56 Z2049 56),Z7771,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3575⟩,⟨⟨Z286,Z5006,Z286,Z286⟩,⟨(R u92 Z1347 92),Z6754,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u109 Z2316 109),Z3866⟩,⟨⟨Z509,Z5457,Z509,Z509⟩,⟨(R u93 Z1533 93),(R Z7188 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2575,Z4254⟩,⟨⟨Z904,Z5645,Z904,Z904⟩,⟨Z1828,(R (R Z7447 u80 80) u116 116),Z1828,Z1828⟩,(R (R Z3180 u61 61) u64 64),Z4563⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4870,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1173 u24 24) u55 55),(R (R Z6400 u64 64) u128 128),(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,Z2133,Z3642⟩,⟨⟨Z332,Z5049,Z332,Z332⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z6805 u64 64) u128 128),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,(R u45 Z2337 45),Z3946⟩,⟨⟨Z566,Z5509,Z566,Z566⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z7232 u24 24) u116 116),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R u56 Z2736 56),Z4336⟩,⟨⟨Z954,Z5688,Z954,Z954⟩,⟨(R Z1867 u116 116),(R (R Z7506 u24 24) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3320,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1023 92),Z5772,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1966,(R (R (R Z7631 u64 64) u122 122) u128 128),Z1966,Z1966⟩,Z3433⟩,⟨⟨Z184,Z4959,Z184,Z184⟩,⟨Z1241,(R Z6556 u55 55),Z1241,Z1241⟩,(R u108 Z2222 108),Z3737⟩,⟨⟨Z392,Z5383,Z392,Z392⟩,⟨(R u29 Z1477 29),(R (R Z6871 u116 116) u122 122),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2505 49),Z4042⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5566,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1729,(R (R (R Z7289 u55 55) u64 64) u128 128),Z1729,Z1729⟩,(R Z2784 u120 120),Z4436⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R Z6008 u116 116),Z1114,Z1114⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R (R (R Z7687 u24 24) u64 64) u123 123) u128 128),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,Z3517⟩,⟨⟨(R u14 Z255 14),Z4986,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1292 93),(R (R Z6664 u116 116) u122 122),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u124 (R u108 Z2285 108) 124),Z3806⟩,⟨⟨(R u14 Z470 14),Z5437,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z7000 u64 64) u128 128),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2522,Z4084⟩,⟨⟨Z797,Z5606,Z797,Z797⟩,⟨Z1789,(R Z7406 u80 80),Z1789,Z1789⟩,Z2956,Z4526⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4847,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,(R Z6188 u24 24),Z1139,Z1139⟩,⟨Z2071,(R (R Z7784 u116 116) u122 122),Z2071,Z2071⟩,Z3596⟩,⟨⟨Z296,Z5015,Z296,Z296⟩,⟨Z1380,(R Z6777 u123 123),Z1380,Z1380⟩,(R u109 Z2322 109),Z3875⟩,⟨⟨Z522,Z5464,Z522,Z522⟩,⟨(R u29 Z1555 29),(R Z7193 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2589 49),Z4278⟩,⟨⟨Z920,Z5657,Z920,Z920⟩,⟨Z1837,(R (R (R Z7460 u64 64) u80 80) u128 128),Z1837,Z1837⟩,(R (R Z3205 u122 122) u128 128),Z4582⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1184,Z6432,Z1184,Z1184⟩,Z2156,Z3675⟩,⟨⟨(R Z349 u103 103),Z5335,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u124 (R u92 Z1448 92) 124),(R Z6820 u24 24),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,(R u109 Z2358 109),Z3990⟩,⟨⟨(R Z586 u28 28),Z5521,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z7248,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,(R u56 Z2746 56),Z4350⟩,⟨⟨Z980,Z5710,Z980,Z980⟩,⟨(R u109 Z1905 109),(R Z7527 u55 55),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3331,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4792,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1032 92),Z5800,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1974,(R (R Z7654 u24 24) u116 116),Z1974,Z1974⟩,Z3454⟩,⟨⟨Z189,Z4966,Z189,Z189⟩,⟨(R Z1251 u120 120),(R Z6580 u116 116),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u108 Z2269 108),Z3756⟩,⟨⟨(R Z401 u80 80),Z5403,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z6880 u55 55) u64 64) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2509 113),Z4064⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z5579,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1749,(R (R Z7339 u24 24) u55 55),Z1749,Z1749⟩,(R (R Z2835 u120 120) u127 127),Z4452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1119 u24 24),(R Z6056 u24 24),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z7740 u64 64) u128 128),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z3531⟩,⟨⟨(R u14 Z264 14),Z4993,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1316,(R (R Z6688 u64 64) u128 128),Z1316,Z1316⟩,(R u108 Z2290 108),Z3829⟩,⟨⟨(R u14 Z476 14),Z5444,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1507 29),(R (R Z7030 u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2526 49),Z4098⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5618,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1815,(R (R Z7419 u55 55) u80 80),Z1815,Z1815⟩,(R Z2970 u60 60),Z4533⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4853,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1144,(R (R Z6232 u64 64) u128 128),Z1144,Z1144⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7804 u55 55) u116 116),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3618⟩,⟨⟨Z300,Z5023,Z300,Z300⟩,⟨(R Z1385 u28 28),(R Z6783 u80 80),(R Z1385 u28 28),(R Z1385 u28 28)⟩,Z2329,Z3879⟩,⟨⟨(R u79 Z545 79),Z5476,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2617 113),Z4306⟩,⟨⟨Z931,Z5665,Z931,Z931⟩,⟨(R u108 Z1846 108),(R (R (R Z7475 u55 55) u80 80) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R Z3209 u122 122),Z4602⟩⟩,⟨⟨⟨Z159,Z4937,Z159,Z159⟩,⟨Z1197,(R Z6460 u24 24),Z1197,Z1197⟩,(R u108 Z2177 108),Z3684⟩,⟨⟨Z364,Z5350,Z364,Z364⟩,⟨(R u124 (R u92 Z1452 92) 124),Z6840,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,(R u109 Z2409 109),Z4002⟩,⟨⟨(R u92 Z594 92),Z5532,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z7254 u122 122),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u56 Z2750 56),Z4364⟩,⟨⟨Z986,Z5718,Z986,Z986⟩,⟨Z1936,(R (R Z7560 u64 64) u128 128),Z1936,Z1936⟩,Z3339,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,Z5841,Z1065,Z1065⟩,⟨(R u39 Z1981 39),(R (R Z7663 u24 24) u55 55),(R u39 Z1981 39),(R u39 Z1981 39)⟩,Z3470⟩,⟨⟨Z193,Z4972,Z193,Z193⟩,⟨(R u29 Z1255 29),(R Z6608 u116 116),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u108 Z2275 108),Z3762⟩,⟨⟨(R Z405 u80 80),Z5424,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z6916 u64 64) u128 128),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2513 113),Z4072⟩,⟨⟨(R u14 Z789 14),Z5591,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨Z1759,Z7362,Z1759,Z1759⟩,(R u56 Z2852 56),Z4488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1125,(R Z6092 u122 122),Z1125,Z1125⟩,⟨(R u56 Z2044 56),(R (R Z7747 u64 64) u128 128),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3540⟩,⟨⟨Z276,Z5000,Z276,Z276⟩,⟨(R u92 Z1335 92),(R (R (R Z6712 u64 64) u123 123) u128 128),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3847⟩,⟨⟨Z505,Z5449,Z505,Z505⟩,⟨(R u93 Z1527 93),(R (R Z7166 u64 64) u128 128),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2532 49),Z4103⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5633,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1821,(R (R (R Z7430 u24 24) u55 55) u80 80),Z1821,Z1821⟩,(R u109 (R u93 Z3141 93) 109),Z4546⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4862,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R (R Z6304 u24 24) u80 80),Z1148,Z1148⟩,⟨(R u45 Z2090 45),(R (R Z7833 u55 55) u116 116),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3633⟩,⟨⟨(R u39 Z319 39),Z5037,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u92 Z1391 92),(R (R Z6790 u80 80) u122 122),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u45 (R u14 Z2333 14) 45),Z3883⟩,⟨⟨(R u79 Z556 79),Z5492,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1590 93),(R (R Z7214 u64 64) u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2705 u55 55) u61 61),Z4326⟩,⟨⟨Z936,Z5674,Z936,Z936⟩,⟨(R u108 Z1855 108),(R (R (R (R Z7487 u64 64) u80 80) u122 122) u128 128),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),Z4616⟩⟩,⟨⟨⟨Z164,Z4947,Z164,Z164⟩,⟨Z1228,(R (R Z6480 u24 24) u55 55),Z1228,Z1228⟩,Z2209,Z3710⟩,⟨⟨(R Z379 u24 24),Z5363,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u124 (R u92 Z1457 92) 124),Z6848,(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z4012⟩,⟨⟨(R u108 Z606 108),Z5537,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7264 u64 64) u128 128),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2770,Z4396⟩,⟨⟨Z993,Z5732,Z993,Z993⟩,⟨Z1946,(R (R (R Z7577 u24 24) u64 64) u128 128),Z1946,Z1946⟩,Z3353,Z4737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4742,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1018,Z5745,Z1018,Z1018⟩,⟨Z1961,(R Z7623 u55 55),Z1961,Z1961⟩,Z3392⟩,⟨⟨Z178,Z4955,Z178,Z178⟩,⟨Z1235,Z6540,Z1235,Z1235⟩,(R u108 Z2217 108),Z3722⟩,⟨⟨Z386,Z5376,Z386,Z386⟩,⟨(R u29 Z1470 29),(R Z6859 u55 55),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u108 Z2466 108),Z4031⟩,⟨⟨(R u14 (R Z693 u13 13) 14),Z5553,(R u14 (R Z693 u13 13) 14),(R u14 (R Z693 u13 13) 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7280 u116 116) u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2781 u120 120),Z4426⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4806,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,Z5992,Z1091,Z1091⟩,⟨Z2030,(R (R (R Z7681 u24 24) u64 64) u128 128),Z2030,Z2030⟩,Z3498⟩,⟨⟨(R Z244 u77 77),Z4981,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1281 93),(R (R Z6628 u64 64) u128 128),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u124 (R u108 Z2282 108) 124),Z3793⟩,⟨⟨(R Z455 u77 77),Z5433,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1500,(R (R Z6970 u64 64) u128 128),Z1500,Z1500⟩,(R u113 Z2518 113),Z4080⟩,⟨⟨Z794,Z5601,Z794,Z794⟩,⟨Z1765,(R (R Z7391 u64 64) u128 128),Z1765,Z1765⟩,(R u49 Z2902 49),Z4516⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4839,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1135,(R Z6148 u116 116),Z1135,Z1135⟩,⟨(R u56 Z2050 56),(R Z7772 u55 55),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3589⟩,⟨⟨Z289,Z5007,Z289,Z289⟩,⟨(R Z1358 u122 122),Z6755,(R Z1358 u122 122),(R Z1358 u122 122)⟩,(R u109 Z2318 109),Z3868⟩,⟨⟨(R Z510 u78 78),Z5458,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1535 93),(R Z7189 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2577 49),Z4262⟩,⟨⟨Z906,Z5653,Z906,Z906⟩,⟨Z1830,(R (R (R Z7452 u64 64) u80 80) u128 128),Z1830,Z1830⟩,(R (R Z3181 u61 61) u64 64),Z4564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4871,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1175,(R Z6404 u24 24),Z1175,Z1175⟩,Z2136,Z3649⟩,⟨⟨(R u79 Z334 79),Z5314,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u92 Z1444 92),(R Z6806 u24 24),(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u45 (R u14 Z2338 14) 45),Z3974⟩,⟨⟨Z567,Z5510,Z567,Z567⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z7234 u24 24) u55 55),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u56 Z2737 56),Z4344⟩,⟨⟨Z959,Z5691,Z959,Z959⟩,⟨Z1871,(R Z7507 u24 24),Z1871,Z1871⟩,Z3325,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1026 92),Z5781,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1971,(R (R (R Z7632 u64 64) u123 123) u128 128),Z1971,Z1971⟩,Z3434⟩,⟨⟨Z185,Z4960,Z185,Z185⟩,⟨Z1244,(R Z6560 u122 122),Z1244,Z1244⟩,(R u108 Z2224 108),Z3738⟩,⟨⟨Z395,Z5385,Z395,Z395⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z6873 u64 64) u116 116) u128 128),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2506 113),Z4044⟩,⟨⟨(R u79 Z767 79),Z5567,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1730,(R (R (R Z7291 u64 64) u122 122) u128 128),Z1730,Z1730⟩,Z2785,Z4442⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4815,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1116 u24 24),Z6012,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z2034 39),Z7733,(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3527⟩,⟨⟨(R u14 Z261 14),Z4989,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1293 93),(R (R (R Z6672 u64 64) u116 116) u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u108 Z2286 108),Z3823⟩,⟨⟨(R u14 Z471 14),Z5438,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u29 Z1504 29),Z7011,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2523 49),Z4088⟩,⟨⟨(R Z802 u15 15),Z5608,(R Z802 u15 15),(R Z802 u15 15)⟩,⟨(R Z1812 u103 103),(R (R Z7407 u55 55) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2965,Z4527⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4849,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,Z6200,Z1140,Z1140⟩,⟨Z2074,(R (R (R Z7786 u64 64) u116 116) u128 128),Z2074,Z2074⟩,Z3613⟩,⟨⟨(R Z297 u78 78),Z5016,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1382 u28 28),(R (R Z6778 u64 64) u128 128),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 Z2323 109),Z3876⟩,⟨⟨(R u79 Z539 79),Z5468,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z7194 u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2591 49),Z4288⟩,⟨⟨Z926,Z5658,Z926,Z926⟩,⟨(R Z1843 u44 44),(R (R Z7462 u80 80) u116 116),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R (R Z3206 u122 122) u128 128),Z4584⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4889,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,(R Z6436 u55 55),Z1193,Z1193⟩,(R Z2158 u44 44),Z3677⟩,⟨⟨Z353,Z5341,Z353,Z353⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z6823 u24 24) u116 116),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,(R u109 Z2360 109),Z3992⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5523,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R (R Z1632 u24 24) u28 28) u64 64),Z7249,(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R (R Z1632 u24 24) u28 28) u64 64)⟩,(R u56 Z2747 56),Z4351⟩,⟨⟨Z983,Z5711,Z983,Z983⟩,⟨(R u109 Z1906 109),(R (R Z7538 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3333,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z5802,Z1042,Z1042⟩,⟨Z1975,(R (R Z7656 u24 24) u55 55),Z1975,Z1975⟩,Z3455⟩,⟨⟨Z190,Z4967,Z190,Z190⟩,⟨(R Z1252 u120 120),Z6584,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u108 Z2270 108),Z3758⟩,⟨⟨Z402,Z5410,Z402,Z402⟩,⟨(R u93 Z1488 93),(R Z6902 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2510 113),Z4066⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z5587,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1751,(R (R (R Z7342 u24 24) u64 64) u128 128),Z1751,Z1751⟩,(R (R Z2836 u103 103) u120 120),Z4462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1121 u24 24),Z6068,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z2039 39),(R Z7742 u116 116),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3533⟩,⟨⟨(R u14 Z265 14),Z4995,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1327,(R (R Z6692 u55 55) u122 122),Z1327,Z1327⟩,(R u45 Z2298 45),Z3830⟩,⟨⟨(R u14 Z478 14),Z5445,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R (R Z7033 u55 55) u64 64) u128 128),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u49 Z2528 49),Z4100⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5620,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u103 103),(R (R (R Z7422 u64 64) u80 80) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u63 Z3011 63),Z4534⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1145,(R Z6248 u24 24),Z1145,Z1145⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z7807 u64 64) u116 116) u128 128),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3619⟩,⟨⟨(R u39 Z307 39),Z5024,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1386,(R Z6784 u80 80),Z1386,Z1386⟩,(R u45 Z2330 45),Z3880⟩,⟨⟨(R u79 Z550 79),Z5479,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1580 93),(R Z7203 u24 24),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u56 Z2635 56),Z4314⟩,⟨⟨Z932,Z5667,Z932,Z932⟩,⟨Z1848,(R (R (R (R Z7478 u64 64) u80 80) u116 116) u128 128),Z1848,Z1848⟩,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),Z4603⟩⟩,⟨⟨⟨Z160,Z4939,Z160,Z160⟩,⟨Z1198,(R Z6464 u24 24),Z1198,Z1198⟩,(R Z2187 u122 122),Z3686⟩,⟨⟨Z366,Z5352,Z366,Z366⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z6842 u116 116),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,(R u109 (R u79 Z2412 79) 109),Z4006⟩,⟨⟨(R u92 Z599 92),Z5533,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1659,Z7257,Z1659,Z1659⟩,Z2754,Z4378⟩,⟨⟨Z988,Z5719,Z988,Z988⟩,⟨Z1937,(R (R (R Z7563 u55 55) u64 64) u128 128),Z1937,Z1937⟩,Z3341,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),Z5855,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1984 39),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3488⟩,⟨⟨(R u1 Z195 1),Z4973,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1260 29),Z6612,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u124 (R u108 Z2276 108) 124),Z3763⟩,⟨⟨(R u65 Z434 65),Z5426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),(R (R Z6934 u24 24) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2514 113),Z4074⟩,⟨⟨(R u14 Z790 14),Z5593,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨Z1760,(R Z7371 u116 116),Z1760,Z1760⟩,(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),Z4490⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,(R (R Z6100 u64 64) u128 128),Z1128,Z1128⟩,⟨Z2045,(R (R Z7755 u55 55) u116 116),Z2045,Z2045⟩,Z3542⟩,⟨⟨Z277,Z5002,Z277,Z277⟩,⟨(R u92 Z1336 92),Z6714,(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u109 Z2313 109),Z3848⟩,⟨⟨(R Z506 u78 78),Z5452,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1528 93),(R (R (R Z7169 u55 55) u64 64) u128 128),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2554 113),Z4104⟩,⟨⟨Z883,Z5636,Z883,Z883⟩,⟨Z1822,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u128 128),Z1822,Z1822⟩,(R u109 (R u93 Z3150 93) 109),Z4548⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4863,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1170 u24 24) u55 55),(R Z6320 u80 80),(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨(R u109 Z2110 109),(R (R (R Z7836 u64 64) u116 116) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3635⟩,⟨⟨(R u79 Z328 79),Z5040,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 Z1394 92),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u45 Z2334 45),Z3884⟩,⟨⟨(R u79 Z557 79),Z5494,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z7215 u24 24),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u113 Z2708 113),Z4328⟩,⟨⟨Z941,Z5675,Z941,Z941⟩,⟨Z1857,(R (R (R (R Z7488 u64 64) u80 80) u123 123) u128 128),Z1857,Z1857⟩,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),Z4651⟩⟩,⟨⟨⟨Z165,Z4950,Z165,Z165⟩,⟨Z1229,(R (R Z6484 u24 24) u122 122),Z1229,Z1229⟩,(R (R Z2210 u44 44) u47 47),Z3716⟩,⟨⟨Z380,Z5366,Z380,Z380⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z6850 u116 116),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,(R (R Z2457 u44 44) u47 47),Z4022⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z5540,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7266 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2777,Z4403⟩,⟨⟨Z999,Z5733,Z999,Z999⟩,⟨Z1947,(R Z7593 u55 55),Z1947,Z1947⟩,Z3357,Z4738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4744,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1020 92),Z5754,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1962,(R (R Z7626 u64 64) u128 128),Z1962,Z1962⟩,Z3393⟩,⟨⟨Z179,Z4956,Z179,Z179⟩,⟨Z1238,(R Z6548 u116 116),Z1238,Z1238⟩,(R u108 Z2219 108),Z3733⟩,⟨⟨Z389,Z5377,Z389,Z389⟩,⟨(R u29 Z1473 29),(R (R Z6862 u64 64) u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u108 Z2472 108),Z4032⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z5554,(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,⟨Z1712,(R (R Z7286 u64 64) u128 128),Z1712,Z1712⟩,(R Z2782 u120 120),Z4428⟩⟩,⟨⟨⟨Z35,Z4807,Z35,Z35⟩,⟨Z1095,Z5996,Z1095,Z1095⟩,⟨(R u39 Z2031 39),(R (R (R Z7682 u24 24) u55 55) u122 122),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3505⟩,⟨⟨Z247,Z4982,Z247,Z247⟩,⟨(R u93 Z1286 93),(R Z6656 u116 116),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u108 Z2283 108),Z3794⟩,⟨⟨Z459,Z5434,Z459,Z459⟩,⟨(R u29 Z1501 29),(R (R Z6978 u24 24) u55 55),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2519 113),Z4082⟩,⟨⟨Z795,Z5602,Z795,Z795⟩,⟨(R u39 Z1770 39),(R Z7398 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2942 u122 122) u123 123),Z4518⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4843,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1136,Z6152,Z1136,Z1136⟩,⟨Z2067,(R (R Z7775 u64 64) u128 128),Z2067,Z2067⟩,Z3591⟩,⟨⟨(R Z294 u78 78),Z5010,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1360,(R Z6758 u116 116),Z1360,Z1360⟩,(R u109 Z2319 109),Z3873⟩,⟨⟨(R Z511 u78 78),Z5459,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1553,(R (R Z7190 u24 24) u80 80),Z1553,Z1553⟩,(R u49 Z2578 49),Z4270⟩,⟨⟨Z907,Z5654,Z907,Z907⟩,⟨Z1831,(R (R Z7455 u80 80) u116 116),Z1831,Z1831⟩,(R (R Z3182 u61 61) u64 64),Z4567⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1177,Z6412,Z1177,Z1177⟩,Z2144,Z3656⟩,⟨⟨(R u79 Z340 79),Z5317,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1445 92),(R (R Z6817 u64 64) u128 128),(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u45 (R u14 Z2339 14) 45),Z3976⟩,⟨⟨Z570,Z5515,Z570,Z570⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z7236 u24 24) u123 123),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u56 Z2738 56),Z4346⟩,⟨⟨Z960,Z5700,Z960,Z960⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7508 u24 24) u55 55),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z3326,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,Z5796,Z1027,Z1027⟩,⟨Z1972,(R Z7643 u24 24),Z1972,Z1972⟩,Z3451⟩,⟨⟨Z186,Z4961,Z186,Z186⟩,⟨(R Z1249 u120 120),(R (R Z6568 u64 64) u128 128),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2233,Z3739⟩,⟨⟨Z398,Z5398,Z398,Z398⟩,⟨(R u93 Z1484 93),(R Z6874 u55 55),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2507 113),Z4058⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z5570,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1735,(R (R Z7305 u80 80) u123 123),Z1735,Z1735⟩,(R Z2786 u120 120),Z4444⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4820,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1117 u24 24),(R Z6016 u55 55),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z2035 39),(R Z7735 u116 116),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3528⟩,⟨⟨(R u14 Z262 14),Z4991,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1307,(R Z6676 u55 55),Z1307,Z1307⟩,(R u124 (R u108 Z2287 108) 124),Z3826⟩,⟨⟨(R u14 Z472 14),Z5441,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u29 Z1505 29),(R (R Z7015 u64 64) u128 128),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2524 49),Z4094⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5610,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1813 u103 103),(R (R (R Z7410 u64 64) u80 80) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2966,Z4528⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4850,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,Z6204,Z1142,Z1142⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z7793 u55 55) u64 64) u128 128),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3614⟩,⟨⟨(R Z298 u78 78),Z5019,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1383 u28 28),(R Z6779 u80 80),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2325 109),Z3877⟩,⟨⟨(R u79 Z543 79),Z5474,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u29 Z1564 29),(R (R Z7198 u55 55) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2613 113),Z4294⟩,⟨⟨Z928,Z5661,Z928,Z928⟩,⟨(R Z1844 u44 44),(R (R Z7464 u55 55) u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R (R Z3207 u122 122) u128 128),Z4596⟩⟩,⟨⟨⟨Z141,Z4892,Z141,Z141⟩,⟨Z1195,(R (R Z6448 u64 64) u128 128),Z1195,Z1195⟩,(R Z2159 u44 44),Z3680⟩,⟨⟨Z354,Z5345,Z354,Z354⟩,⟨(R u92 Z1450 92),(R (R Z6825 u24 24) u55 55),(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R u109 Z2361 109),Z3996⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5526,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u92 Z1637 92),(R Z7251 u116 116),(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R u56 Z2748 56),Z4352⟩,⟨⟨Z984,Z5712,Z984,Z984⟩,⟨(R Z1920 u103 103),(R (R Z7545 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3335,Z4701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z5805,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1976,(R (R (R Z7659 u24 24) u64 64) u128 128),Z1976,Z1976⟩,Z3456⟩,⟨⟨Z191,Z4968,Z191,Z191⟩,⟨(R Z1253 u120 120),(R Z6592 u122 122),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u124 (R u108 Z2271 108) 124),Z3759⟩,⟨⟨(R Z403 u80 80),Z5420,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1489 93),Z6907,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2511 113),Z4068⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z5588,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1755,Z7354,Z1755,Z1755⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),Z4470⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1122,Z6072,Z1122,Z1122⟩,⟨(R u56 (R u39 Z2040 39) 56),Z7743,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,Z3536⟩,⟨⟨(R u14 Z267 14),Z4996,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1328 u28 28),(R (R Z6696 u55 55) u123 123),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u45 Z2299 45),Z3842⟩,⟨⟨Z488,Z5447,Z488,Z488⟩,⟨(R u29 Z1509 29),Z7039,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2530 49),Z4101⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5623,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,(R (R Z7424 u24 24) u80 80),Z1818,Z1818⟩,(R u63 Z3016 63),Z4535⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4857,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,(R Z6280 u55 55),Z1146,Z1146⟩,⟨(R u45 Z2084 45),(R (R Z7811 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3620⟩,⟨⟨(R u39 Z310 39),Z5027,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u92 Z1388 92),(R (R Z6787 u80 80) u116 116),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u45 Z2331 45),Z3881⟩,⟨⟨(R u79 Z551 79),Z5488,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1581 93),Z7206,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u56 Z2647 56),Z4320⟩,⟨⟨Z933,Z5670,Z933,Z933⟩,⟨(R u108 Z1849 108),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z4604⟩⟩,⟨⟨⟨Z161,Z4941,Z161,Z161⟩,⟨Z1199,(R (R Z6472 u24 24) u116 116),Z1199,Z1199⟩,Z2189,Z3707⟩,⟨⟨(R Z377 u24 24),Z5353,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z6844 u55 55),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,(R u109 (R u79 Z2421 79) 109),Z4008⟩,⟨⟨(R u108 Z600 108),Z5535,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7259 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2768,Z4380⟩,⟨⟨Z989,Z5720,Z989,Z989⟩,⟨Z1940,(R (R Z7572 u24 24) u116 116),Z1940,Z1940⟩,Z3351,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),Z5956,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R Z7674 u24 24) u55 55) u116 116),(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,Z3489⟩,⟨⟨(R u65 Z221 65),Z4974,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1261 29),(R Z6616 u55 55),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u124 (R u108 Z2278 108) 124),Z3764⟩,⟨⟨(R u65 Z441 65),Z5429,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1495 93),(R Z6938 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2515 113),Z4075⟩,⟨⟨(R u14 Z791 14),Z5596,(R u14 Z791 14),(R u14 Z791 14)⟩,⟨Z1761,(R Z7373 u55 55),Z1761,Z1761⟩,(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),Z4495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1132,(R Z6124 u24 24),Z1132,Z1132⟩,⟨(R u56 Z2046 56),(R (R (R Z7758 u64 64) u116 116) u128 128),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3564⟩,⟨⟨Z283,Z5003,Z283,Z283⟩,⟨(R u92 Z1344 92),(R Z6716 u80 80),(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R u109 Z2314 109),Z3854⟩,⟨⟨(R Z507 u78 78),Z5454,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1530 93),(R Z7176 u24 24),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2555 113),Z4114⟩,⟨⟨Z894,Z5638,Z894,Z894⟩,⟨Z1824,(R Z7444 u80 80),Z1824,Z1824⟩,(R u109 (R u93 Z3151 93) 109),Z4556⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1171 u24 24) u55 55),(R (R Z6328 u80 80) u116 116),(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨(R u109 Z2116 109),(R (R (R (R Z7839 u55 55) u64 64) u116 116) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3639⟩,⟨⟨Z329,Z5042,Z329,Z329⟩,⟨(R u92 Z1440 92),(R Z6794 u24 24),(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u45 Z2335 45),Z3885⟩,⟨⟨Z562,Z5497,Z562,Z562⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z7226 u64 64) u128 128),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u113 Z2714 113),Z4332⟩,⟨⟨Z943,Z5678,Z943,Z943⟩,⟨(R u108 Z1859 108),(R Z7489 u24 24),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3318,Z4655⟩⟩,⟨⟨⟨Z166,Z4952,Z166,Z166⟩,⟨Z1230,(R (R Z6488 u24 24) u123 123),Z1230,Z1230⟩,(R (R Z2211 u44 44) u47 47),Z3718⟩,⟨⟨Z382,Z5367,Z382,Z382⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z6852 u55 55),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z4024⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z5544,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7268 u55 55),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2778,Z4404⟩,⟨⟨Z1005,Z5736,Z1005,Z1005⟩,⟨Z1948,Z7607,Z1948,Z1948⟩,Z3372,Z4739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1021,Z5756,Z1021,Z1021⟩,⟨Z1963,(R (R (R Z7629 u55 55) u64 64) u128 128),Z1963,Z1963⟩,Z3395⟩,⟨⟨Z180,Z4957,Z180,Z180⟩,⟨Z1239,Z6552,Z1239,Z1239⟩,(R u108 Z2220 108),Z3735⟩,⟨⟨Z391,Z5380,Z391,Z391⟩,⟨(R u29 Z1474 29),(R (R Z6870 u55 55) u116 116),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2485 u80 80) u128 128),Z4041⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z5557,(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,⟨Z1723,(R (R Z7287 u55 55) u122 122),Z1723,Z1723⟩,(R Z2783 u120 120),Z4430⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4808,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z6000,Z1105,Z1105⟩,⟨(R u39 Z2032 39),(R (R (R (R Z7684 u24 24) u55 55) u64 64) u128 128),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3510⟩,⟨⟨(R u14 Z249 14),Z4985,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1287 93),(R (R Z6660 u55 55) u116 116),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u124 (R u108 Z2284 108) 124),Z3799⟩,⟨⟨(R u14 Z465 14),Z5436,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1502 29),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2521 113),Z4083⟩,⟨⟨Z796,Z5603,Z796,Z796⟩,⟨(R u39 Z1784 39),(R (R Z7399 u24 24) u80 80),(R u39 Z1784 39),(R u39 Z1784 39)⟩,Z2953,Z4520⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4844,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1137,(R (R Z6168 u64 64) u128 128),Z1137,Z1137⟩,⟨Z2069,(R (R Z7783 u55 55) u116 116),Z2069,Z2069⟩,Z3594⟩,⟨⟨(R Z295 u78 78),Z5014,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1375,(R (R Z6763 u64 64) u128 128),Z1375,Z1375⟩,(R u109 Z2320 109),Z3874⟩,⟨⟨Z512,Z5462,Z512,Z512⟩,⟨(R u29 Z1554 29),(R Z7192 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2579 49),Z4276⟩,⟨⟨Z908,Z5656,Z908,Z908⟩,⟨Z1834,(R (R Z7457 u55 55) u80 80),Z1834,Z1834⟩,(R Z3183 u61 61),Z4572⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,Z6420,Z1181,Z1181⟩,Z2145,Z3672⟩,⟨⟨(R u79 Z343 79),Z5322,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u124 (R u92 Z1446 92) 124),(R Z6819 u24 24),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,(R u109 Z2357 109),Z3986⟩,⟨⟨Z576,Z5516,Z576,Z576⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R (R Z7237 u24 24) u64 64) u128 128),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u56 Z2745 56),Z4349⟩,⟨⟨Z979,Z5708,Z979,Z979⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,Z3327,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4788,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1029 92),Z5797,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1973,(R (R Z7646 u24 24) u116 116),Z1973,Z1973⟩,Z3452⟩,⟨⟨Z188,Z4964,Z188,Z188⟩,⟨(R Z1250 u120 120),Z6572,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R Z2241 u123 123),Z3741⟩,⟨⟨(R Z400 u80 80),Z5401,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z6877 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2508 113),Z4062⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z5572,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1736,(R (R (R Z7306 u64 64) u80 80) u128 128),Z1736,Z1736⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),Z4450⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4821,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1118 u24 24),(R (R Z6028 u64 64) u128 128),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z7737 u55 55),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z3530⟩,⟨⟨Z263,Z4992,Z263,Z263⟩,⟨Z1315,(R Z6680 u122 122),Z1315,Z1315⟩,(R u124 (R u108 Z2288 108) 124),Z3827⟩,⟨⟨Z475,Z5443,Z475,Z475⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z7027 u55 55),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u49 Z2525 49),Z4096⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5612,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1814 u103 103),(R (R Z7411 u24 24) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2968 u60 60),Z4532⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4852,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1143,(R Z6212 u116 116),Z1143,Z1143⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7803 u116 116),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3615⟩,⟨⟨(R Z299 u78 78),Z5022,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1384 u28 28),(R Z6780 u80 80),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u109 (R Z2328 u77 77) 109),Z3878⟩,⟨⟨(R u79 Z544 79),Z5475,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7199 u80 80) u122 122),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2614 113),Z4296⟩,⟨⟨Z930,Z5663,Z930,Z930⟩,⟨Z1845,(R (R (R Z7467 u64 64) u80 80) u128 128),Z1845,Z1845⟩,(R Z3208 u128 128),Z4598⟩⟩,⟨⟨⟨Z158,Z4896,Z158,Z158⟩,⟨Z1196,(R Z6456 u24 24),Z1196,Z1196⟩,(R u108 Z2164 108),Z3682⟩,⟨⟨Z355,Z5347,Z355,Z355⟩,⟨(R u92 Z1451 92),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u109 Z2363 109),Z3998⟩,⟨⟨Z593,Z5527,Z593,Z593⟩,⟨(R u92 Z1643 92),(R Z7253 u55 55),(R u92 Z1643 92),(R u92 Z1643 92)⟩,(R u56 Z2749 56),Z4362⟩,⟨⟨Z985,Z5715,Z985,Z985⟩,⟨Z1924,(R (R (R Z7556 u64 64) u116 116) u128 128),Z1924,Z1924⟩,Z3337,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4797,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1056 29),Z5809,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z1978 39),(R Z7662 u24 24),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z3458⟩,⟨⟨Z192,Z4970,Z192,Z192⟩,⟨Z1254,(R (R Z6600 u64 64) u128 128),Z1254,Z1254⟩,(R u124 (R u108 Z2274 108) 124),Z3761⟩,⟨⟨(R Z404 u80 80),Z5422,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1490 93),Z6908,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2512 113),Z4070⟩,⟨⟨(R u14 Z788 14),Z5589,(R u14 Z788 14),(R u14 Z788 14)⟩,⟨Z1756,(R Z7358 u55 55),Z1756,Z1756⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),Z4472⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4828,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1124,(R Z6080 u116 116),Z1124,Z1124⟩,⟨(R u56 Z2042 56),(R Z7744 u55 55),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3538⟩,⟨⟨Z270,Z4997,Z270,Z270⟩,⟨(R Z1330 u28 28),(R (R (R Z6700 u55 55) u64 64) u128 128),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u45 Z2306 45),Z3845⟩,⟨⟨Z495,Z5448,Z495,Z495⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z7094 u64 64) u128 128),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u49 Z2531 49),Z4102⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5632,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,(R (R (R Z7428 u24 24) u80 80) u116 116),Z1819,Z1819⟩,(R u63 Z3018 63),Z4536⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1147,(R (R Z6292 u64 64) u128 128),Z1147,Z1147⟩,⟨(R u45 Z2089 45),(R (R (R Z7814 u55 55) u64 64) u128 128),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3632⟩,⟨⟨(R u39 Z316 39),Z5036,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u92 Z1389 92),(R (R Z6789 u55 55) u80 80),(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u45 Z2332 45),Z3882⟩,⟨⟨(R u79 Z555 79),Z5489,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z7211 u55 55),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R Z2652 u60 60),Z4322⟩,⟨⟨Z934,Z5673,Z934,Z934⟩,⟨(R u108 Z1853 108),(R (R (R (R Z7485 u55 55) u64 64) u80 80) u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z4614⟩⟩,⟨⟨⟨Z163,Z4943,Z163,Z163⟩,⟨Z1200,(R Z6476 u24 24),Z1200,Z1200⟩,Z2203,Z3708⟩,⟨⟨(R Z378 u24 24),Z5358,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u92 Z1456 92),(R (R Z6847 u64 64) u128 128),(R u92 Z1456 92),(R u92 Z1456 92)⟩,Z2435,Z4010⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z5536,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7262 u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2769,Z4384⟩,⟨⟨Z992,Z5723,Z992,Z992⟩,⟨Z1943,(R (R Z7574 u24 24) u55 55),Z1943,Z1943⟩,Z3352,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4802,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R Z5972 u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R (R Z7677 u24 24) u64 64) u116 116) u128 128),(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,Z3493⟩,⟨⟨(R u65 Z232 65),Z4977,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1266 29),(R Z6620 u122 122),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u108 Z2279 108),Z3765⟩,⟨⟨(R u65 Z446 65),Z5431,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1497 93),(R (R Z6942 u55 55) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2516 113),Z4078⟩,⟨⟨(R u14 Z792 14),Z5598,(R u14 Z792 14),(R u14 Z792 14)⟩,⟨Z1762,(R (R Z7384 u55 55) u116 116),Z1762,Z1762⟩,(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),Z4496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4836,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1133,Z6132,Z1133,Z1133⟩,⟨(R u56 Z2047 56),(R Z7770 u116 116),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3566⟩,⟨⟨Z285,Z5005,Z285,Z285⟩,⟨(R u92 Z1345 92),(R Z6749 u80 80),(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R u109 Z2315 109),Z3861⟩,⟨⟨(R Z508 u78 78),Z5455,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1531 93),(R (R Z7187 u64 64) u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2558 113),Z4116⟩,⟨⟨Z897,Z5641,Z897,Z897⟩,⟨Z1825,(R Z7445 u80 80),Z1825,Z1825⟩,Z3158,Z4562⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4869,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1172 u24 24) u55 55),(R (R (R Z6348 u64 64) u80 80) u128 128),(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨(R u109 Z2121 109),(R (R (R Z7845 u55 55) u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3641⟩,⟨⟨(R u79 Z331 79),Z5045,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 Z1442 92),Z6797,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u45 (R u14 Z2336 14) 45),Z3886⟩,⟨⟨Z565,Z5501,Z565,Z565⟩,⟨Z1606,(R Z7229 u24 24),Z1606,Z1606⟩,Z2734,Z4334⟩,⟨⟨Z953,Z5687,Z953,Z953⟩,⟨(R u108 Z1862 108),(R (R Z7500 u64 64) u128 128),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3319,Z4656⟩⟩,⟨⟨⟨Z167,Z4953,Z167,Z167⟩,⟨Z1232,(R (R (R Z6492 u24 24) u64 64) u128 128),Z1232,Z1232⟩,(R (R Z2212 u44 44) u47 47),Z3719⟩,⟨⟨Z383,Z5368,Z383,Z383⟩,⟨(R u92 Z1460 92),(R (R Z6855 u64 64) u128 128),(R u92 Z1460 92),(R u92 Z1460 92)⟩,(R (R Z2459 u47 47) u64 64),Z4026⟩,⟨⟨(R u14 Z682 14),Z5546,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7271 u64 64) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2779,Z4416⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z5738,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1950,(R Z7608 u55 55),Z1950,Z1950⟩,Z3373,Z4740⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20906 ok20906)
