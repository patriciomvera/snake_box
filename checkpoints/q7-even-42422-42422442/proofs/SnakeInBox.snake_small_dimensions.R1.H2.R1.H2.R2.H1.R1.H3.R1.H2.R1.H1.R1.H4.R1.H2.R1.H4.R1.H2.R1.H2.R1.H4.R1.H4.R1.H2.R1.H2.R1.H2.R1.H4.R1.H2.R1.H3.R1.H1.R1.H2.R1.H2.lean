import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s40866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153056760108089528) (lf 108864805060676) (lf 57349)) (node (lf 31337759301641) (lf 963877532842246168) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702322458773) (lf 8265042148516679974936) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206673) (lf 78074452492296) (lf 15101206673) (lf 15101206673))) (node (node (lf 11208417415) (lf 3522845) (lf 8560118002699601379364) (lf 11208417415)) (node (lf 1466531) (lf 864783498371137576) (lf 1466531) (lf 1466531)) (node (lf 12416622761) (lf 8264925058224903012382) (lf 12416622761) (lf 12416622761)) (node (lf 123709622395033) (lf 9076770936559321677832) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 10537246853) (lf 3342663) (lf 1044936280431722552) (lf 10537246853)) (node (lf 101716168335497) (lf 963875884313002048) (lf 101716168335497) (lf 101716168335497)) (node (lf 1441187619047702584) (lf 7896071250339426730030) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 9076897040647423164430) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 117660831105059) (lf 1220629) (lf 1220629)) (node (lf 105015240155303) (lf 7379508356586416799760) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874249) (lf 10403102742) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911023) (lf 7231862349700968775702) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335431) (lf 2105537) (lf 118761215164496) (lf 1335431)) (node (lf 119309428007063) (lf 878300893853155356) (lf 119309428007063) (lf 119309428007063)) (node (lf 65424633258007) (lf 7379454319987958022172) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852302357) (lf 91268592222216) (lf 7852302357) (lf 7852302357))) (node (node (lf 79791760605869319544422404) (lf 3309863) (lf 9002902910864219226148) (lf 79791760605869319544422404)) (node (lf 125906229436549) (lf 900827139401121836) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564861) (lf 7379472340983537303592) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 108861046964236) (lf 1827031) (lf 1827031))) (node (node (lf 9731956875) (lf 3391835) (lf 1099009162774216814) (lf 9731956875)) (node (lf 8560118005452542083208) (lf 5829855753602429288464) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1597507) (lf 7896071254737473241142) (lf 1597507) (lf 1597507)) (node (lf 7449927751) (lf 17181081620) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516071190661) (lf 878297594512916496) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318524526737) (lf 6420169582758764707864) (lf 97318524526737) (lf 97318524526737)) (node (lf 128107668906181) (lf 14496784472) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577880275) (lf 1153035863883120662) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 17181769832) (lf 2483200005)) (node (lf 1269907) (lf 756694358199435294) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925142) (lf 7379508363183486566428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713788950) (lf 8560027915313891016712) (lf 12618104419557713788950) (lf 12618104419557713788950))) (node (node (lf 7379382255801213173892) (lf 3473717) (lf 828759099599945766) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 1008901980485435427) (lf 127005338443943) (lf 127005338443943)) (node (lf 4094074909) (lf 8265042157312772997160) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668560) (lf 9002749775282748817420) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 44531361898509) (lf 3457381) (lf 1153049060304551992) (lf 44531361898509)) (node (lf 33538124849165) (lf 7379400270195359711248) (lf 33538124849165) (lf 33538124849165)) (node (lf 12027736550504451858498) (lf 891797947497889800) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1908841) (lf 9002758786880050085908) (lf 1908841) (lf 1908841))) (node (node (lf 47830836371475) (lf 1008895936393117712) (lf 47830836371475) (lf 47830836371475)) (node (lf 92487031301390908245950482) (lf 6641584554839210524696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15906513037) (lf 828753601303609382) (lf 15906513037) (lf 15906513037)) (node (lf 7986798647) (lf 101166210285606) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1543577607) (lf 3457297) (lf 8707610890496253411364) (lf 1543577607)) (node (lf 1288063580369010702) (lf 900806791725080606) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 11511056563710617518104) (lf 6715371534432717832222) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777753) (lf 1153022668803866632) (lf 1777753) (lf 1777753))) (node (node (lf 24740152582149) (lf 3408193) (lf 7305793449980110340134) (lf 24740152582149)) (node (lf 57728185999399) (lf 1008905279020490804) (lf 57728185999399) (lf 57728185999399)) (node (lf 532543) (lf 8264961094718503436332) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 127552879132686) (lf 1925315) (lf 1925315))) (node (node (lf 936828446616682632) (lf 3252619) (lf 8560226107782356140102) (lf 936828446616682632)) (node (lf 8707709976289488486564) (lf 7895963147455695224848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 96767426281486) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 1153055654958497812) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532435) (lf 878297595049787416) (lf 118208171532435) (lf 118208171532435)) (node (lf 64324987297813) (lf 7379481339386699038744) (lf 64324987297813) (lf 64324987297813)) (node (lf 130856783577286) (lf 972886381565771846) (lf 130856783577286) (lf 130856783577286)) (node (lf 16577798361) (lf 15570698344) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 286727) (lf 16443613373) (lf 130855037943876) (lf 286727)) (node (lf 48929945329673) (lf 734173611149213724) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002839869819446395028) (lf 6420178592157042720796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 792714907404632072) (lf 1728595) (lf 1728595))) (node (node (lf 1122313) (lf 3473695) (lf 9076626836764408348708) (lf 1122313)) (node (lf 55528894341157) (lf 963862690173468712) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953526425) (lf 7896017198347805163550) (lf 12953526425) (lf 12953526425)) (node (lf 761939) (lf 9076897037348888281096) (lf 761939) (lf 761939))) (node (node (lf 1171471) (lf 3293515) (lf 936856486444400708) (lf 1171471)) (node (lf 97318121808009) (lf 1008911880586788928) (lf 97318121808009) (lf 97318121808009)) (node (lf 175926223011896) (lf 8265105211006091182126) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443613413) (lf 91269397528596) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004497941) (lf 878285499884830736) (lf 29139004497941) (lf 29139004497941)) (node (lf 131404458762415) (lf 7379517363785671557136) (lf 131404458762415) (lf 131404458762415)) (node (lf 119310502125765) (lf 11007123492) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944145) (lf 8707601875600417259542) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 1597579) (lf 3187075) (lf 135253889826896) (lf 1597579)) (node (lf 119309428007049) (lf 864776894657355804) (lf 119309428007049) (lf 119309428007049)) (node (lf 93696104730989123407855638) (lf 6715389547731715719196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308436063285182484) (lf 108860778528776) (lf 12544308436063285182484) (lf 12544308436063285182484))) (node (node (lf 92919001325703) (lf 3391789) (lf 8707836070477622345764) (lf 92919001325703)) (node (lf 8412526037914533249156) (lf 1008900880973979692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564851) (lf 7379481348182792060968) (lf 1564851) (lf 1564851)) (node (lf 1585320401323098192) (lf 130851279847436) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 10671497359) (lf 3318163) (lf 140753864360052) (lf 10671497359)) (node (lf 3154485291) (lf 6641512492847125954576) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 8265105215404137693238) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 7231862348601457147924) (lf 6912794663) (lf 6912794663))) (node (node (lf 810733705035423890) (lf 878301992559493136) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 106114751766697) (lf 7379400274593406222360) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311039013001) (lf 15973179502) (lf 119311039013001) (lf 119311039013001)) (node (lf 1675403390463279156) (lf 101166076067876) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 134156391448686) (lf 9463472261)) (node (lf 10478164980977407000588) (lf 878296495940796446) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1515577) (lf 7379517370382741323804) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 7969741112153366380552) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 7379454317793767399556) (lf 3473719) (lf 972874287676063782) (lf 7379454317793767399556)) (node (lf 100617059360903) (lf 819754099167117364) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559197) (lf 7084333445201925619756) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 9076897039547911536652) (lf 843843) (lf 843843))) (node (node (lf 1225023080250851340) (lf 3260777) (lf 7674737355146901635140) (lf 1225023080250851340)) (node (lf 11068532857727317475340) (lf 6346391609265000529936) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12027736550504384708614) (lf 1071941932593037320) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 1071953478270435348) (lf 15638257833) (lf 15638257833))) (node (node (lf 84023517546404981246148614) (lf 702645109250031640) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 7895963151853741735960) (lf 12282388627) (lf 12282388627)) (node (lf 129756332327052) (lf 108863463579718) (lf 129756332327052) (lf 129756332327052)) (node (lf 16577880247) (lf 118758396592166) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617368583) (lf 3211543) (lf 828759099465728036) (lf 2617368583)) (node (lf 999886538786652302) (lf 963877533244899358) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 101717107974297) (lf 6420241643651337650206) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348761) (lf 8560172030501967134728) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 9887652990688889487364) (lf 3522881) (lf 9002902911963730853926) (lf 9887652990688889487364)) (node (lf 57727112224777) (lf 878307492667850806) (lf 57727112224777) (lf 57727112224777)) (node (lf 4228243487) (lf 8265042159511796252716) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 17181032462) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936845489248239752) (lf 3449251) (lf 1153049061244076102) (lf 936845489248239752)) (node (lf 8707709976289488437388) (lf 7084324422609508073488) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 10403086356) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941739) (lf 101165136543766) (lf 1941739) (lf 1941739))) (node (node (lf 118209782210711) (lf 819738698689306648) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025196665124454420) (lf 7084360455804573614104) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130856783495310) (lf 1044949473161969744) (lf 130856783495310) (lf 130856783495310)) (node (lf 17248985305) (lf 16510222454) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17181802684) (lf 114362497499206) (lf 77978150488493595035746308)) (node (lf 10330573011789929414664) (lf 878294296783290396) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772796967) (lf 7379409283991684235292) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089988771729391762) (lf 7969660047360073564168) (lf 1089988771729391762) (lf 1089988771729391762))) (node (node (lf 40133315338245) (lf 3195173) (lf 8560172045895129923620) (lf 40133315338245)) (node (lf 88255274414891845003001860) (lf 783720904101576748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 499763) (lf 8264961087021922041886) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 81373255860236) (lf 1728667) (lf 1728667))) (node (node (lf 25840603750411) (lf 3391829) (lf 972891880533196880) (lf 25840603750411)) (node (lf 128104447385737) (lf 1008916278633300040) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197728433) (lf 8264961099116549947444) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547813) (lf 108861583835156) (lf 16443547813) (lf 16443547813))) (node (node (lf 1946329093) (lf 734173610343907344) (lf 1946329093) (lf 1946329093)) (node (lf 7010555477762724118670) (lf 7896071233846752313360) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035271) (lf 12348489755) (lf 128107132035271) (lf 128107132035271)) (node (lf 202317522370640) (lf 1153011674626949142) (lf 202317522370640) (lf 202317522370640)))) (node (node (node (lf 1089541) (lf 3260675) (lf 130856380121176) (lf 1089541)) (node (lf 972878684850667656) (lf 900809546141335580) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107859607) (lf 8264916049926136627228) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 130851011411976) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 92919001325701) (lf 3359023) (lf 1153040262869221412) (lf 92919001325701)) (node (lf 56628540203047) (lf 864786796906020910) (lf 56628540203047) (lf 56628540203047)) (node (lf 1466523) (lf 8264952085320225423400) (lf 1466523) (lf 1466523)) (node (lf 193520556769360) (lf 6125057699778824273932) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 11745222795) (lf 3473761) (lf 7969876246530466807864) (lf 11745222795)) (node (lf 11611234443) (lf 7895891089861657165840) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 8265105225299742343240) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 9002749779680795328532) (lf 15638257831) (lf 15638257831))) (node (node (lf 1237015) (lf 900809545336029200) (lf 1237015) (lf 1237015)) (node (lf 7084346957107568115856) (lf 6420178589958019465240) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 7969930299079227113608) (lf 2097179) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2007269) (lf 118758262374436) (lf 2007269) (lf 2007269)))) (node (node (node (lf 10000375941) (lf 3195149) (lf 17181868148) (lf 10000375941)) (node (lf 103914386137229) (lf 878300893987373086) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953558569) (lf 7896071240443822080028) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 972874285662797832) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 5033287691) (lf 3359035) (lf 1098975077242667046) (lf 5033287691)) (node (lf 8486285992611741450374) (lf 878307492533633076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548469) (lf 6715425585324827770924) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 6051207674188580175886) (lf 1925349) (lf 1925349))) (node (node (lf 97316511015053) (lf 3375473) (lf 7969930296323065118788) (lf 97316511015053)) (node (lf 130304007577771) (lf 7379409277394614468624) (lf 130304007577771) (lf 130304007577771)) (node (lf 118210990497927) (lf 10403020812) (lf 118210990497927) (lf 118210990497927)) (node (lf 1049465172316979368) (lf 7305739396888977145876) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118207768879251) (lf 878288798956634136) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638579237) (lf 6715389545532692463640) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040730823) (lf 1044936279022436408) (lf 16040730823) (lf 16040730823)) (node (lf 1112522164304265398) (lf 134151559610406) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4765048839) (lf 3408153) (lf 1044931881579905060) (lf 4765048839)) (node (lf 1335331) (lf 774711505823563816) (lf 1335331) (lf 1335331)) (node (lf 12953526455) (lf 7379472335485979164702) (lf 12953526455) (lf 12953526455)) (node (lf 53332287234073) (lf 8560181037701221892104) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 10537246859) (lf 3227973) (lf 1153035864956862502) (lf 10537246859)) (node (lf 10920940896786378424328) (lf 1008906378532012067) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12953575599) (lf 7379508373079091216430) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 7305649321597894688782) (lf 7047258181) (lf 7047258181))) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 1153040265822011472) (lf 82814444134824463330082835)) (node (lf 11142112669538808283150) (lf 6641611572038928285712) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933703852101) (lf 828747553519894548) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 118757322850326) (lf 15906676909) (lf 15906676909))) (node (node (lf 7896026205551489900690) (lf 864780748853870616) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702322573461) (lf 7084369463003828371480) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436416017) (lf 140751984590875) (lf 5436416017) (lf 5436416017)) (node (lf 16443449529) (lf 114361557975096) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 1335429) (lf 25636552766) (lf 130855172161606) (lf 1335429)) (node (lf 101715094462613) (lf 783712101566103580) (lf 101715094462613) (lf 101715094462613)) (node (lf 65424767508519) (lf 6420223628153316507676) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241853461) (lf 1153002877594271752) (lf 6241853461) (lf 6241853461))) (node (node (lf 40134926082057) (lf 3162407) (lf 1153029267752779812) (lf 40134926082057)) (node (lf 99517145063557) (lf 819749701120606252) (lf 99517145063557) (lf 99517145063557)) (node (lf 516139) (lf 7896107270340352737310) (lf 516139) (lf 516139)) (node (lf 761885) (lf 90169349013516) (lf 761885) (lf 761885))) (node (node (lf 9961448981879765196810) (lf 3408215) (lf 1071975470382039128) (lf 9961448981879765196810)) (node (lf 128105521160329) (lf 1008923975214694486) (lf 128105521160329) (lf 128105521160329)) (node (lf 1153027620231151800) (lf 7896107282434980642868) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 129752305074196) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516071190675) (lf 774708755769425936) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715618958) (lf 8265105194513416765456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147913) (lf 13288128539) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986913395) (lf 936845489583292438) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630585349) (lf 3326211) (lf 129757942218856) (lf 4630585349)) (node (lf 253979) (lf 1008892084880695324) (lf 253979) (lf 253979)) (node (lf 105015642742935) (lf 7895990175650529263644) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 6125057697579801018376) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 110511187435657) (lf 3277107) (lf 9076861023945032040484) (lf 110511187435657)) (node (lf 88859811120682653817520134) (lf 900827139535339566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575925) (lf 7379562412976084877352) (lf 4362575925) (lf 4362575925)) (node (lf 141302345441489) (lf 7969732107153134878732) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11745353871) (lf 3162467) (lf 7969930289725995352120) (lf 11745353871)) (node (lf 8633859947400709554314) (lf 6420169578360718196752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15369576645) (lf 738675560167014408) (lf 15369576645) (lf 15369576645)) (node (lf 16577781959) (lf 6789149498030877360148) (lf 16577781959) (lf 16577781959))) (node (node (lf 30238650343447) (lf 963859940119330832) (lf 30238650343447) (lf 30238650343447)) (node (lf 864788446912512144) (lf 7379409281792660979736) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8560262142083443753096) (lf 882795697320525860) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2023543) (lf 134151425392676) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 3244303) (lf 7231871364596804927524) (lf 13221666949)) (node (lf 846763051944411276) (lf 864780749256523806) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953542169) (lf 8265105201110486532124) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061571222) (lf 7969822176946659196936) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 11476787339) (lf 3506491) (lf 7969822193439333613606) (lf 11476787339)) (node (lf 31338833174565) (lf 963869282075574307) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564735) (lf 8264952087519248678956) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 101164599672846) (lf 1990887) (lf 1990887))) (node (node (lf 97316510998665) (lf 3178869) (lf 1153040265016705092) (lf 97316510998665)) (node (lf 103915728511117) (lf 6420223621556246741008) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466154191170060422) (lf 1044920335097200652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960491) (lf 9076626827968315326484) (lf 7449960491) (lf 7449960491))) (node (node (lf 100615582834823) (lf 878296495538143256) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339638464533) (lf 8264916047727113371672) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040730767) (lf 1044942876092203076) (lf 16040730767) (lf 16040730767)) (node (lf 16577896633) (lf 13154779204) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13355786375) (lf 3391773) (lf 140749300858916) (lf 13355786375)) (node (lf 417827) (lf 810740302842593320) (lf 417827) (lf 417827)) (node (lf 106115288703145) (lf 6715398556030482104350) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564384969) (lf 8560226073697495678984) (lf 14564384969) (lf 14564384969))) (node (node (lf 95118293082253) (lf 3211591) (lf 9076897053841562697766) (lf 95118293082253)) (node (lf 128104447402149) (lf 900825489529700416) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819226783) (lf 7379517380278345973806) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 9002749776382260445198) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 3473791) (lf 9076897081329353392216) (lf 12013723795)) (node (lf 11142328850567594819598) (lf 7895990169053459496976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933166948361) (lf 1071941933398343700) (lf 48933166948361) (lf 48933166948361)) (node (lf 909419) (lf 17181098006) (lf 909419) (lf 909419))) (node (node (lf 1253401) (lf 900803493190197272) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 7379562404179991855128) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843409) (lf 1108016360619688046) (lf 1843409) (lf 1843409)) (node (lf 15638143161) (lf 130854232637496) (lf 15638143161) (lf 15638143161)))))) (node (node (node (node (node (lf 90117) (lf 1153055660596461752) (lf 114362363281476) (lf 90117)) (node (lf 48929945346057) (lf 1008895936929988632) (lf 48929945346057) (lf 48929945346057)) (node (lf 6936804533563976614036) (lf 8265105198911463276568) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 81372987424776) (lf 15101206729) (lf 15101206729))) (node (node (lf 13355901063) (lf 3359007) (lf 8707691955289546227748) (lf 13355901063)) (node (lf 1351717) (lf 878307491728326696) (lf 1351717) (lf 1351717)) (node (lf 12416622745) (lf 6715425577628246376478) (lf 12416622745) (lf 12416622745)) (node (lf 15101272217) (lf 1153040260990173192) (lf 15101272217) (lf 15101272217))) (node (node (lf 11610988677) (lf 3457353) (lf 1098979475960266808) (lf 11610988677)) (node (lf 128105521160359) (lf 963875879145463872) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187619047702584) (lf 8265006131814288850990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 82473304375316) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944596496403) (lf 684626310546522128) (lf 15944596496403) (lf 15944596496403)) (node (lf 97318524477583) (lf 7896017190651223769104) (lf 97318524477583) (lf 97318524477583)) (node (lf 57730333745161) (lf 738675561106538518) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407344877742) (lf 7305649325995941199894) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1597575) (lf 17248821441) (lf 127557308317776) (lf 1597575)) (node (lf 101715094446217) (lf 819744752848519196) (lf 101715094446217) (lf 101715094446217)) (node (lf 65424633159703) (lf 8264898035527627112476) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711205956) (lf 11812274184) (lf 12544308438262711205956) (lf 12544308438262711205956))) (node (node (lf 79791760605869320014209030) (lf 3326247) (lf 9076689887159191650340) (lf 79791760605869320014209030)) (node (lf 6641602578041397330052) (lf 963864889196724268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548467) (lf 8264916056523206393896) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 114358605185036) (lf 14967038111) (lf 14967038111))) (node (node (lf 87420906365063) (lf 3440987) (lf 1108016362028974190) (lf 87420906365063)) (node (lf 8560118009301034123400) (lf 6198790635077291409424) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 565315) (lf 8265006136212335362102) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 6125057704176870785044) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626117) (lf 810737552788455440) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751783081) (lf 6641530511643681980440) (lf 106114751783081) (lf 106114751783081)) (node (lf 119310502109321) (lf 15570526312) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108019665060905138) (lf 1153040261929697302) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 130857722298476) (lf 4630683653)) (node (lf 1269899) (lf 878294296917508126) (lf 1269899) (lf 1269899)) (node (lf 9076626847213796245654) (lf 7896017197248293535772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419007622332438) (lf 1153011673687425032) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 7379454313395251101828) (lf 3359031) (lf 882802295128490022) (lf 7379454313395251101828)) (node (lf 100616656707719) (lf 1008901984982138926) (lf 100616656707719) (lf 100616656707719)) (node (lf 4094009373) (lf 8265105207707556298792) (lf 4094009373) (lf 4094009373)) (node (lf 140752589619408) (lf 9076536751577721241612) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 44531361898505) (lf 3539301) (lf 1153052358839484472) (lf 44531361898505)) (node (lf 59926403915789) (lf 7895909104260166680592) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027664485213765386246) (lf 972852292208517128) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047028777) (lf 9076545763175022510100) (lf 7047028777) (lf 7047028777))) (node (node (lf 30238650327047) (lf 1008885487811190800) (lf 30238650327047) (lf 30238650327047)) (node (lf 12282405043) (lf 6715371531134182948888) (lf 12282405043) (lf 12282405043)) (node (lf 15906414733) (lf 882796796832153638) (lf 15906414733) (lf 15906414733)) (node (lf 7986667575) (lf 107763280150566) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617319431) (lf 3522833) (lf 9002758795676143108132) (lf 2617319431)) (node (lf 10551816850382935736334) (lf 900827138461597726) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11511056563710483300376) (lf 7084306415907579953182) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510288983) (lf 7305793433487435923464) (lf 6510288983) (lf 6510288983))) (node (node (lf 24740957921293) (lf 3440961) (lf 7674728331454972461094) (lf 24740957921293)) (node (lf 57727112241161) (lf 1008913530995081268) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228309039) (lf 7379562415175108132908) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 129751902421006) (lf 1925283) (lf 1925283))) (node (node (lf 7674638247921714299016) (lf 3277175) (lf 1153035867104346182) (lf 7674638247921714299016)) (node (lf 8707655931444491223180) (lf 8264898028930557345808) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 40136939708425) (lf 828747553117241358) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857723322538) (lf 90170020102166) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 118209782145171) (lf 810737553325326360) (lf 118209782145171) (lf 118209782145171)) (node (lf 93089501971846011145191444) (lf 7895990173451506008088) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122059750949006) (lf 1044943975603830854) (lf 122059750949006) (lf 122059750949006)) (node (lf 16577798329) (lf 15839133804) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 548871) (lf 17181868268) (lf 134153572876356) (lf 548871)) (node (lf 48932092846101) (lf 711654507528044572) (lf 48932092846101) (lf 48932092846101)) (node (lf 9002857884217955877012) (lf 6641539521041959993372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 712787) (lf 6789068426640514777096) (lf 712787) (lf 712787))) (node (node (lf 13745036271623) (lf 3490079) (lf 1153022670682914852) (lf 13745036271623)) (node (lf 55528357404677) (lf 1008898686447255592) (lf 55528357404677) (lf 55528357404677)) (node (lf 12416524441) (lf 8264952079822667284510) (lf 12416524441) (lf 12416524441)) (node (lf 1558296054108602394) (lf 1153055654153191432) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 17043571204107) (lf 3342667) (lf 140750643134532) (lf 17043571204107)) (node (lf 128104984289445) (lf 1008911876090257472) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691389105) (lf 7084369478396991160372) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 11812372500) (lf 15906676933) (lf 15906676933))) (node (node (lf 1946361877) (lf 734172510832263184) (lf 1946361877) (lf 1946361877)) (node (lf 131403519221903) (lf 7896026197850478526480) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147973) (lf 11141341222) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726417) (lf 8781388851895389683734) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 1335443) (lf 3195139) (lf 17181573200) (lf 1335443)) (node (lf 828746454143238280) (lf 864780749122306076) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107957927) (lf 7084324429206577840156) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262308438036) (lf 114358336749576) (lf 12544308438262308438036) (lf 12544308438262308438036))) (node (node (lf 110511187370119) (lf 3440941) (lf 8781623046772594769956) (lf 110511187370119)) (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564843) (lf 8264925063722461151272) (lf 1564843) (lf 1564843)) (node (lf 1585320401323098192) (lf 134149814779916) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11745239183) (lf 3375457) (lf 140753998577782) (lf 11745239183)) (node (lf 3020251147) (lf 6715299469142098378768) (lf 3020251147) (lf 3020251147)) (node (lf 1614019) (lf 7896107289032050409536) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 7305649324896429572116) (lf 16040927463) (lf 16040927463))) (node (node (lf 810731505810817156) (lf 864780748316999696) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318390276241) (lf 7895909108658213191704) (lf 97318390276241) (lf 97318390276241)) (node (lf 128107132035209) (lf 16375832692) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007283) (lf 107763145932836) (lf 2007283) (lf 2007283)))) (node (node (node (lf 10000343173) (lf 3260681) (lf 135255903092846) (lf 10000343173)) (node (lf 10478164998020038606868) (lf 783715955963707422) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35737953558581) (lf 7896026204447548293148) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 8560036922513145774088) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 1138699) (lf 3178809) (lf 1044931881714122790) (lf 1138699)) (node (lf 127005875364007) (lf 878301994975412276) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581245) (lf 7379481350381815316524) (lf 1581245) (lf 1581245)) (node (lf 942147) (lf 81373390077966) (lf 942147) (lf 942147))) (node (node (lf 1225023080250851336) (lf 3309929) (lf 7969885260326791331908) (lf 1225023080250851336)) (node (lf 11068532865973856059404) (lf 6420178585559972954128) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430052551) (lf 1098963530357309448) (lf 14430052551) (lf 14430052551)) (node (lf 15638241481) (lf 1107982275289464852) (lf 15638241481) (lf 15638241481))) (node (node (lf 84023517546408279781031942) (lf 878287699444989976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16308953267) (lf 8264898033328603856920) (lf 16308953267) (lf 16308953267)) (node (lf 15839395980) (lf 118759068229720) (lf 15839395980) (lf 15839395980)) (node (lf 16577781975) (lf 127554489745446) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4764852231) (lf 3277079) (lf 882802294994272292) (lf 4764852231)) (node (lf 999903581552459926) (lf 1008895937332641822) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12416639157) (lf 6641602572536254922782) (lf 12416639157) (lf 12416639157)) (node (lf 6510288969) (lf 1153029265873731592) (lf 6510288969) (lf 6510288969))) (node (node (lf 86321394720907) (lf 3547567) (lf 9076689888258703278118) (lf 86321394720907)) (node (lf 57728185999369) (lf 900827140072210486) (lf 57728185999369) (lf 57728185999369)) (node (lf 516143) (lf 8265105209906579554348) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 6125057700878335901710) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3187075) (lf 1153052359779008582) (lf 1204243)) (node (lf 1433647) (lf 7379472327789397770256) (lf 1433647) (lf 1433647)) (node (lf 57730333745223) (lf 738675560972320788) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726061) (lf 107762206408726) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782145159) (lf 819744752580083736) (lf 118209782145159) (lf 118209782145159)) (node (lf 93091568025198314593222676) (lf 7379508360984463310872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 1044953871208480856) (lf 1712209) (lf 1712209)) (node (lf 17248985273) (lf 2097328) (lf 17248985273) (lf 17248985273))))) (node (node (node (node (lf 1106053) (lf 16376496316) (lf 118760544075846) (lf 1106053)) (node (lf 10330573028832560988180) (lf 774708756574732316) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772796951) (lf 7895918118056491204636) (lf 31339772796951) (lf 31339772796951)) (node (lf 7852466259) (lf 8559955857719852957704) (lf 7852466259) (lf 7852466259))) (node (node (lf 22541666230281) (lf 3227941) (lf 8707745998485074772004) (lf 22541666230281)) (node (lf 99517413531813) (lf 783720897659125804) (lf 99517413531813) (lf 99517413531813)) (node (lf 499755) (lf 7379562407478526738462) (lf 499755) (lf 499755)) (node (lf 14899888282) (lf 6051198665889813790732) (lf 14899888282) (lf 14899888282))) (node (node (lf 25840603750407) (lf 3424597) (lf 1044949474571255888) (lf 25840603750407)) (node (lf 101716705222793) (lf 1008916274136809539) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197695665) (lf 7379562419573154644020) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369543845) (lf 114359142055956) (lf 15369543845) (lf 15369543845))) (node (node (lf 3557007381) (lf 711647910458277904) (lf 3557007381) (lf 3557007381)) (node (lf 8781505959783715651750) (lf 8265006115321614434320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455614601) (lf 12349300792) (lf 114912455614601) (lf 114912455614601)) (node (lf 202317522337872) (lf 792724803948953622) (lf 202317522337872) (lf 202317522337872)))) (node (node (node (lf 872488965) (lf 3285391) (lf 134154915053656) (lf 872488965)) (node (lf 972878684850651272) (lf 900827138327379996) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 135802102669479) (lf 6641611578635998052380) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 134149546344456) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 110511187370117) (lf 3408175) (lf 9076843009546522525732) (lf 110511187370117)) (node (lf 88858040197222780681601030) (lf 864786790463569966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1400987) (lf 7379517376979811090472) (lf 1400987) (lf 1400987)) (node (lf 123710025179345) (lf 6789140486433576091660) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 96217938911367) (lf 3490145) (lf 9002893914660080746552) (lf 96217938911367)) (node (lf 15772000427) (lf 8264825971336519286800) (lf 15772000427) (lf 15772000427)) (node (lf 4899512325) (lf 698139315229851656) (lf 4899512325) (lf 4899512325)) (node (lf 16577847527) (lf 9076536755975767752724) (lf 16577847527) (lf 16577847527))) (node (node (lf 17044108140563) (lf 900799095143686160) (lf 17044108140563) (lf 17044108140563)) (node (lf 864788446912544936) (lf 6641539518842936737816) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8560226109437932765320) (lf 2097307) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007221) (lf 127554355527716) (lf 2007221) (lf 2007221)))) (node (node (node (lf 11074117765) (lf 3244301) (lf 17181884534) (lf 11074117765)) (node (lf 86321998758028) (lf 819744752982736926) (lf 86321998758028) (lf 86321998758028)) (node (lf 35737953558553) (lf 8265006121918684200988) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 1044931879700856840) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 5033517067) (lf 3391803) (lf 1107982276497424422) (lf 5033517067)) (node (lf 8486322021408760414342) (lf 900818886352863267) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12684992669) (lf 7084360466799689891884) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 90169483231246) (lf 1876163) (lf 1876163))) (node (node (lf 97316511015049) (lf 3457393) (lf 8560226106682844512324) (lf 97316511015049)) (node (lf 103915728511141) (lf 7895918111459421437968) (lf 103915728511141) (lf 103915728511141)) (node (lf 15503909063) (lf 738675560435449868) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 7969822183543728963604) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301511) (lf 756694357796782104) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339638579221) (lf 7084324427007554584600) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027382927) (lf 1071957876786708536) (lf 14027382927) (lf 14027382927)) (node (lf 17249001717) (lf 135251071254566) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 1062946280089419812) (lf 9597689991)) (node (lf 303139) (lf 878296496611885096) (lf 303139) (lf 303139)) (node (lf 101717107875993) (lf 7895981169550786134046) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709622509769) (lf 9002902895471056437256) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 11610988683) (lf 3293509) (lf 9002983976757023670310) (lf 11610988683)) (node (lf 97318121824421) (lf 1008906383028650038) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575583) (lf 7896017207143898185774) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 7969732108252646506510) (lf 7047258149) (lf 7047258149))) (node (node (lf 10134659219) (lf 3383707) (lf 1153055658985029712) (lf 10134659219)) (node (lf 11142328850567594852390) (lf 6715398548333900709904) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729796874309) (lf 882790749048438804) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676909) (lf 130851950936086) (lf 15906676909) (lf 15906676909))) (node (node (lf 7896026202252887867526) (lf 864774695835664408) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 7379517368183718068248) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223377) (lf 140751985139800) (lf 6510223377) (lf 6510223377)) (node (lf 17248887001) (lf 118759604551736) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 1597573) (lf 25636487230) (lf 134153707094086) (lf 1597573)) (node (lf 119307280507029) (lf 878297595318222876) (lf 119307280507029) (lf 119307280507029)) (node (lf 65424767508503) (lf 6641584557038233780252) (lf 65424767508503) (lf 65424767508503)) (node (lf 7852466245) (lf 82472499068936) (lf 7852466245) (lf 7852466245))) (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 7969885242734605287460) (lf 79790579942186610048679940)) (node (lf 125906229469349) (lf 878301994438541356) (lf 125906229469349) (lf 125906229469349)) (node (lf 516123) (lf 8265042151815214858270) (lf 516123) (lf 516123)) (node (lf 15101321431) (lf 91268860657676) (lf 15101321431) (lf 15101321431))) (node (node (lf 9961448981879765196806) (lf 3424599) (lf 1108004267401068632) (lf 9961448981879765196806)) (node (lf 6789194545579406164104) (lf 1008923970718318659) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620231151792) (lf 8265042163909842763828) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274567) (lf 130851816718356) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339626131) (lf 774698305241579536) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959233624260750) (lf 5829873772398985314328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311039013061) (lf 13288824902) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577896691) (lf 1107982275423682582) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 130857453863016) (lf 1409392645)) (node (lf 221203) (lf 1008895937198424092) (lf 221203) (lf 221203)) (node (lf 135801968320663) (lf 8264925057125391384604) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 792723703497785352) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 110512261177481) (lf 3375413) (lf 1153051257985663012) (lf 110512261177481)) (node (lf 88859811120685952352403462) (lf 963865983540641827) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575917) (lf 7896071247040891846696) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564909264) (lf 8560027917512914272268) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 6420178585566483398790) (lf 3195235) (lf 8781623057767711047736) (lf 6420178585566483398790)) (node (lf 1417261) (lf 6641530507245635469328) (lf 1417261) (lf 1417261)) (node (lf 13490495621) (lf 747682759421771784) (lf 13490495621) (lf 13490495621)) (node (lf 16577781927) (lf 7231871355800711905300) (lf 16577781927) (lf 16577781927))) (node (node (lf 47830836387863) (lf 963849490866397200) (lf 47830836387863) (lf 47830836387863)) (node (lf 864788446778294416) (lf 7895918115857467949080) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1486246156182241290) (lf 972867689868099620) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7986896983) (lf 135250937036836) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 13221798021) (lf 3326223) (lf 7305658340891777351716) (lf 13221798021)) (node (lf 1302559) (lf 864777994370547742) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 6346436652957855711262) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076770979996205891734) (lf 8560117987306438590472) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 765696608578928779) (lf 3522875) (lf 8560118003799113007142) (lf 765696608578928779)) (node (lf 22542605918217) (lf 963869287243235380) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592311) (lf 7084369473998944649260) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 107761669537806) (lf 1892547) (lf 1892547))) (node (node (lf 114910844559501) (lf 3195253) (lf 1153049061109858372) (lf 114910844559501)) (node (lf 130304007577741) (lf 6641584550441164013584) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 1071941932861472780) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 9076680871163843870740) (lf 7181262891) (lf 7181262891))) (node (node (lf 118207768879239) (lf 783709901133471768) (lf 118207768879239) (lf 118207768879239)) (node (lf 64325255864357) (lf 6641611576436974796824) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040845511) (lf 1071964473856475204) (lf 16040845511) (lf 16040845511)) (node (lf 17249001705) (lf 13288996934) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 10134610055) (lf 3440925) (lf 7231952429390097743908) (lf 10134610055)) (node (lf 1351843) (lf 878300894658461736) (lf 1351843) (lf 1351843)) (node (lf 106115288703129) (lf 7084333437505344225310) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441666201) (lf 1153035862943596552) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 10537279629) (lf 3227975) (lf 882806693846089784) (lf 10537279629)) (node (lf 101716705222823) (lf 900825483422752832) (lf 101716705222823) (lf 101716705222823)) (node (lf 864796144030826654) (lf 7896026214343152943150) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852564517) (lf 9076536752677232869390) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161207443) (lf 3506559) (lf 1153055659521900632) (lf 14161207443)) (node (lf 97318524510375) (lf 8264925050528321617936) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259970569) (lf 1098963531162615828) (lf 57729259970569) (lf 57729259970569)) (node (lf 909415) (lf 6125057705276382412822) (lf 909415) (lf 909415))) (node (node (lf 13745439023113) (lf 900827138058944536) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702591025301) (lf 7896071238244798824472) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712273) (lf 140753864188020) (lf 1712273) (lf 1712273)) (node (lf 1153056760913527000) (lf 134152767569976) (lf 1153056760913527000) (lf 1153056760913527000)))))) (node (node (node (node (node (lf 155653) (lf 17248985325) (lf 118760409858116) (lf 155653)) (node (lf 48932092846103) (lf 1008889885857701912) (lf 48932092846103) (lf 48932092846103)) (node (lf 9002857885867424759972) (lf 6198817663272125448220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027399313) (lf 6051198663690790535176) (lf 14027399313) (lf 14027399313))) (node (node (lf 13356032135) (lf 3408159) (lf 8781478931584518651940) (lf 13356032135)) (node (lf 29140078370853) (lf 900812295390167080) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288604825) (lf 7084360459103108497438) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564270233) (lf 1153049057083326472) (lf 14564270233) (lf 14564270233))) (node (node (lf 11611119757) (lf 3195211) (lf 1107986675215024184) (lf 11611119757)) (node (lf 128104447402121) (lf 963877535526600768) (lf 128104447402121) (lf 128104447402121)) (node (lf 175926223028284) (lf 7896107279136445759534) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 6051207677487115059220) (lf 15638241477) (lf 15638241477))) (node (node (lf 29139004465171) (lf 734170311808974864) (lf 29139004465171) (lf 29139004465171)) (node (lf 131403519221927) (lf 8264952072126085890064) (lf 131403519221927) (lf 131403519221927)) (node (lf 99135754527527676485877768) (lf 1044920335768289302) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976937) (lf 7969732112650693017622) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 1204363) (lf 17248821441) (lf 130855843250256) (lf 1204363)) (node (lf 119307280490633) (lf 819740898585133084) (lf 119307280490633) (lf 119307280490633)) (node (lf 93694038668630720082395158) (lf 6420241642551826022428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200349672228290580) (lf 101164197019656) (lf 12544200349672228290580) (lf 12544200349672228290580))) (node (node (lf 79791760605869320014209028) (lf 3457321) (lf 1153030367264423972) (lf 79791760605869320014209028)) (node (lf 8412526040113757855906) (lf 963877534184423468) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548459) (lf 6641611585233067819048) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 118756651761676) (lf 1826975) (lf 1826975))) (node (node (lf 9731956871) (lf 3490139) (lf 140753461706862) (lf 9731956871)) (node (lf 8560118009301034107016) (lf 6346364587667236257808) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 581699) (lf 7896107283534492270646) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 792723704303091732) (lf 7986798663) (lf 7986798663))) (node (node (lf 6641530511650192507012) (lf 878300893047848976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524493969) (lf 6715317487938654404632) (lf 97318524493969) (lf 97318524493969)) (node (lf 128106595131529) (lf 15838961772) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007157) (lf 91270471270436) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 135255768875116) (lf 4630814725)) (node (lf 1286173) (lf 774708756708950046) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 8264952078723155656732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 792724803009429512) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 7379454317793297612932) (lf 3408183) (lf 891809494383247398) (lf 7379454317793297612932)) (node (lf 127005875314855) (lf 1008901980485607470) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559221) (lf 6641611587432091074604) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 1153011673955860492) (lf 843877) (lf 843877))) (node (node (lf 44531361882121) (lf 3178857) (lf 9076897063737167347768) (lf 44531361882121)) (node (lf 11068316684945203691532) (lf 8264843985735028801552) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12027736542807803314182) (lf 972862740790706184) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282128667113555558440) (lf 828759098391986196) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47832447049751) (lf 1008913528579162128) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170899) (lf 7084306412609045069848) (lf 12148170899) (lf 12148170899)) (node (lf 15839396036) (lf 972868789379727398) (lf 15839396036) (lf 15839396036)) (node (lf 13798700558169410289718) (lf 108862791794726) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764803079) (lf 3490067) (lf 9076545771971115532324) (lf 4764803079)) (node (lf 105014031999119) (lf 963859941058854942) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288719541) (lf 7379454321087469649950) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401673) (lf 7674728314962298044424) (lf 5973401673) (lf 5973401673))) (node (node (lf 24740957888517) (lf 3473729) (lf 7969876236634862157862) (lf 24740957888517)) (node (lf 31338833158153) (lf 864791194952532022) (lf 31338833158153) (lf 31338833158153)) (node (lf 4228309023) (lf 7896071249239915102252) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 130851414065166) (lf 1990851) (lf 1990851))) (node (node (lf 936845489248256140) (lf 3309943) (lf 8560262136579375169606) (lf 936845489248256140)) (node (lf 8707709976289488486540) (lf 6420241635954756255760) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852103) (lf 1044920335231418382) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941613) (lf 91269531746326) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488007) (lf 810731500307120152) (lf 100615985488007) (lf 100615985488007)) (node (lf 93091568025198314593337380) (lf 8264925054926368129048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130855843971214) (lf 1071965573368102982) (lf 130855843971214) (lf 130855843971214)) (node (lf 16577667257) (lf 15973351534) (lf 16577667257) (lf 16577667257))))) (node (node (node (node (lf 155659) (lf 140753864851644) (lf 135253084520516) (lf 155659)) (node (lf 48932092846089) (lf 878288799225069596) (lf 48932092846089) (lf 48932092846089)) (node (lf 9002857885867424645268) (lf 6715326497336932417564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 7231790284410349322248) (lf 16309215443) (lf 16309215443))) (node (node (lf 22541129293831) (lf 3522847) (lf 7305793448880598712356) (lf 22541129293831)) (node (lf 88253503491431971867082756) (lf 1008898681950724136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7084382990303170461848) (lf 7084369466302363254814) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1827027) (lf 78074720927756) (lf 1827027) (lf 1827027))) (node (node (lf 17043571204103) (lf 3178833) (lf 1071965574777389126) (lf 17043571204103)) (node (lf 101716168319113) (lf 1008913531800387648) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744817) (lf 7379517383576880857140) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 101165002326036) (lf 15906676901) (lf 15906676901))) (node (node (lf 3556974613) (lf 702640711203520528) (lf 3556974613) (lf 3556974613)) (node (lf 131403384971407) (lf 8264961079325340647440) (lf 131403384971407) (lf 131403384971407)) (node (lf 110514274869385) (lf 1441819) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657385143260479568) (lf 9002749780780306956310) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 1597587) (lf 3219847) (lf 127557845188696) (lf 1597587)) (node (lf 972861642219094152) (lf 864776894858919964) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107957911) (lf 7379472334386467536924) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262711091220) (lf 118756383326216) (lf 12544308438262711091220) (lf 12544308438262711091220))) (node (node (lf 110512261111943) (lf 3457325) (lf 9002983975657512042532) (lf 110512261111943)) (node (lf 1368103) (lf 810743601377476654) (lf 1368103) (lf 1368103)) (node (lf 1564827) (lf 6715425583125804515368) (lf 1564827) (lf 1564827)) (node (lf 193520556802136) (lf 135249326424076) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 96217938911371) (lf 3408225) (lf 7305793459875714990136) (lf 96217938911371)) (node (lf 7181017131) (lf 7084234350616960499728) (lf 7181017131) (lf 7181017131)) (node (lf 1630403) (lf 8265042170506912530496) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 7969732111551181389844) (lf 16577798375) (lf 16577798375))) (node (node (lf 810733704834072708) (lf 864770297789153296) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106114751766673) (lf 8264843990133075312664) (lf 106114751766673) (lf 106114751766673)) (node (lf 128107668906121) (lf 16509747227) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443662517) (lf 108862657576996) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 17181818990) (lf 11074084997)) (node (lf 10478164998020038606860) (lf 878297595452440606) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 31339772813353) (lf 8264961085922410414108) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 1153012773199069192) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1006739467) (lf 3211577) (lf 1062946280223637542) (lf 1006739467)) (node (lf 6715398561535624495238) (lf 864790088797028387) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12685058221) (lf 7895990184446622285868) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 6051198666989325418510) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1225023080250834952) (lf 3342697) (lf 8560181070686570725444) (lf 1225023080250834952)) (node (lf 11068532865973856010252) (lf 6641539514444890226704) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15503794375) (lf 1107970729612066824) (lf 15503794375) (lf 15503794375)) (node (lf 15638241449) (lf 140749300727828) (lf 15638241449) (lf 15638241449))) (node (node (lf 87421443301523) (lf 734173610880778264) (lf 87421443301523) (lf 87421443301523)) (node (lf 8929043885775664726162) (lf 6420241640352802766872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15839297676) (lf 882806692436803640) (lf 15839297676) (lf 15839297676)) (node (lf 16577781943) (lf 129753513033766) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617434119) (lf 3326231) (lf 891809494249029668) (lf 2617434119)) (node (lf 999903581552459918) (lf 1008893184392585246) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288719529) (lf 6715389548831227346974) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288921) (lf 7674737322161552801800) (lf 6510288921) (lf 6510288921))) (node (node (lf 9731940491) (lf 3178821) (lf 1153030367398641702) (lf 9731940491)) (node (lf 10920724715757726105608) (lf 963870386754863158) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 516127) (lf 6715425586424339398702) (lf 516127) (lf 516127)) (node (lf 7315726437) (lf 6789140487533087719438) (lf 7315726437) (lf 7315726437))) (node (node (lf 1543675923) (lf 3219847) (lf 8560262142076933308496) (lf 1543675923)) (node (lf 25841409253391) (lf 7895981161854204739600) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166964745) (lf 747682760227078164) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726061) (lf 108861718052886) (lf 15906726061) (lf 15906726061))) (node (node (lf 6715326495144419672198) (lf 819738699561877528) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740197) (lf 7896017195049270280216) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 1071975468972752984) (lf 6510223433) (lf 6510223433)) (node (lf 16443580633) (lf 107764488110136) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 1138821) (lf 25636552814) (lf 127556637229126) (lf 1138821)) (node (lf 10330573028832560971784) (lf 878296495806578716) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638441930791) (lf 8264852999531353325596) (lf 34638441930791) (lf 34638441930791)) (node (lf 7852417093) (lf 9002677715489687502856) (lf 7852417093) (lf 7852417093))) (node (node (lf 40133852274697) (lf 3309861) (lf 9002893903664964468772) (lf 40133852274697)) (node (lf 95119098552453) (lf 878297596391964716) (lf 95119098552453) (lf 95119098552453)) (node (lf 499739) (lf 7896071241543333707806) (lf 499739) (lf 499739)) (node (lf 794717) (lf 7969660049559096819724) (lf 794717) (lf 794717))) (node (node (lf 9961376916589078724614) (lf 3539285) (lf 140751448440912) (lf 9961376916589078724614)) (node (lf 128105521225897) (lf 1008916280780783688) (lf 128105521225897) (lf 128105521225897)) (node (lf 869299194305118384) (lf 7896071253637961613364) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 118757188632596) (lf 1892455) (lf 1892455))) (node (node (lf 3556941829) (lf 878288798419763216) (lf 3556941829) (lf 3556941829)) (node (lf 8781442908838841073806) (lf 7896107262643771342864) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668906183) (lf 13153894427) (lf 128107668906183) (lf 128107668906183)) (node (lf 202317388120144) (lf 7305658333195195957270) (lf 202317388120144) (lf 202317388120144)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 135254426697816) (lf 1409359877)) (node (lf 1269787) (lf 963859940924637212) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 7084333436405832597532) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 135249057988616) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 110512261111941) (lf 3457327) (lf 1153049058962374692) (lf 110512261111941)) (node (lf 88859811120685952419553314) (lf 878307492130979886) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 855787295240175770) (lf 7896026211044618059816) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 141302345490649) (lf 7231862344203410636812) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10671480967) (lf 3514795) (lf 9002902921859335503928) (lf 10671480967)) (node (lf 11745452171) (lf 5829873768000938803216) (lf 11745452171) (lf 11745452171)) (node (lf 6778560517) (lf 698140414741495816) (lf 6778560517) (lf 6778560517)) (node (lf 16040911047) (lf 1153011674492731412) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238247673875) (lf 900827137522073616) (lf 30238247673875) (lf 30238247673875)) (node (lf 797232803100295312) (lf 6715326495137909162008) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8560262138234951729288) (lf 747687708499165220) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547829) (lf 129753378816036) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221601413) (lf 3162383) (lf 792724804888477732) (lf 13221601413)) (node (lf 103364630364308) (lf 819741998096760862) (lf 103364630364308) (lf 103364630364308)) (node (lf 31339772715033) (lf 7896107269240841109532) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002144061571270) (lf 1098975075229401096) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 9597722763) (lf 3440955) (lf 140749300875302) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 900818892459933748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1548461) (lf 7379508371979579588652) (lf 1548461) (lf 1548461)) (node (lf 1876131) (lf 91268994875406) (lf 1876131) (lf 1876131))) (node (node (lf 114908697059465) (lf 3482023) (lf 9076734940747651481668) (lf 114908697059465)) (node (lf 97318390243469) (lf 8264852992934283558928) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430036103) (lf 96767426265100) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 8781478922788425629716) (lf 7315742795) (lf 7315742795))) (node (node (lf 100615985504407) (lf 756688304778575896) (lf 100615985504407) (lf 100615985504407)) (node (lf 29140480991253) (lf 7379472332187444281368) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040845521) (lf 891820488761327684) (lf 16040845521) (lf 16040845521)) (node (lf 16577896681) (lf 17181229094) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10134560903) (lf 3473689) (lf 1098975077108449316) (lf 10134560903)) (node (lf 319523) (lf 783718705078321192) (lf 319523) (lf 319523)) (node (lf 12416639145) (lf 8264916051025648255006) (lf 12416639145) (lf 12416639145)) (node (lf 15101272279) (lf 1153030365385375752) (lf 15101272279) (lf 15101272279))) (node (node (lf 86321394720901) (lf 3342661) (lf 1153040263003439142) (lf 86321394720901)) (node (lf 101716168335525) (lf 1008906378532118582) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 8560027918612425900046) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 3408255) (lf 1153049062452035672) (lf 12013707411)) (node (lf 11142328842320922066958) (lf 7084333429808762830864) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535120437257) (lf 972862741596012564) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941677) (lf 134150485868566) (lf 1941677) (lf 1941677))) (node (node (lf 7896026205551489900678) (lf 878307490654584856) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103916265447573) (lf 7896026202248525037592) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513262256791027728) (lf 1071984265065775208) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17248886969) (lf 127555697705016) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 1138823) (lf 210014640652350) (lf 135253218738246) (lf 1138823)) (node (lf 101715094462601) (lf 810737553593761820) (lf 101715094462601) (lf 101715094462601)) (node (lf 30239992635415) (lf 6715371533333206204444) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973254165) (lf 1153003977105915912) (lf 5973254165) (lf 5973254165))) (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 8560181053094384680996) (lf 79791760533807327459983364)) (node (lf 99517413499013) (lf 864785697394393132) (lf 99517413499013) (lf 99517413499013)) (node (lf 417835) (lf 8265105202209998159902) (lf 417835) (lf 417835)) (node (lf 1843423) (lf 11812306956) (lf 1843423) (lf 1843423))) (node (node (lf 87420906365067) (lf 3490135) (lf 140751985311832) (lf 87420906365067)) (node (lf 8560118009301034123428) (lf 1008923977362178134) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620231119024) (lf 8265105214304626065460) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274535) (lf 134150351650836) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321931657349) (lf 878296495001272336) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318524526761) (lf 6198808653873847435288) (lf 97318524526761) (lf 97318524526761)) (node (lf 128107132035269) (lf 13959913552) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662547) (lf 140749300744214) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483134469) (lf 3424517) (lf 134155988795496) (lf 2483134469)) (node (lf 1286299) (lf 1008892084880957468) (lf 1286299) (lf 1286299)) (node (lf 7010591510958326464662) (lf 6715425576528734748700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419557713788998) (lf 6789140484234552836104) (lf 12618104419557713788998) (lf 12618104419557713788998))) (node (node (lf 110512261243017) (lf 3391797) (lf 9003083054849314373668) (lf 110512261243017)) (node (lf 100617059377319) (lf 963865988708352046) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575901) (lf 8265006128515753967656) (lf 4362575901) (lf 4362575901)) (node (lf 123709958062288) (lf 8707601870102859120652) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1187857) (lf 3309923) (lf 9002983986652628320312) (lf 1187857)) (node (lf 24741897609229) (lf 6715317483540607893520) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026930679425286276) (lf 828747552714588168) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 7305658332095684329492) (lf 15503777959) (lf 15503777959))) (node (node (lf 47832447000599) (lf 963877532305375248) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 8264852997332330070040) (lf 1466419) (lf 1466419)) (node (lf 15906513093) (lf 1044925283906158628) (lf 15906513093) (lf 15906513093)) (node (lf 7986896951) (lf 17181212708) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1105927) (lf 3375377) (lf 7969741127546529169444) (lf 1105927)) (node (lf 1288046537603203086) (lf 878307491057238046) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 35737953443865) (lf 6420223629252828135454) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002144061472918) (lf 8781478916191355863048) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1155085) (lf 3350935) (lf 9002839861568947552294) (lf 1155085)) (node (lf 57727112241189) (lf 963869282075697204) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592303) (lf 7379517379178834346028) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 108861181181966) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559497) (lf 3309941) (lf 9003083072441500418116) (lf 114910844559497)) (node (lf 130303739076749) (lf 7084306408210998558736) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453701) (lf 10403037198) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 1153040261795479572) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782161559) (lf 783715955561054232) (lf 118209782161559) (lf 118209782161559)) (node (lf 64325255864341) (lf 6715398552731947221016) (lf 64325255864341) (lf 64325255864341)) (node (lf 14966907023) (lf 1098986071620747332) (lf 14966907023) (lf 14966907023)) (node (lf 17249001689) (lf 13960085584) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 11208351879) (lf 3473693) (lf 7305739405685070168100) (lf 11208351879)) (node (lf 1368227) (lf 819747502097350696) (lf 1368227) (lf 1368227)) (node (lf 12953526453) (lf 7379481342685233922078) (lf 12953526453) (lf 12953526453)) (node (lf 14564384921) (lf 8560262102494514708488) (lf 14564384921) (lf 14564384921))) (node (node (lf 11611021453) (lf 3260743) (lf 891813893100847160) (lf 11611021453)) (node (lf 97318121824393) (lf 900827140743299136) (lf 97318121824393) (lf 97318121824393)) (node (lf 1581121) (lf 8264961095818015064110) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1153011674090078222) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161436819) (lf 3539327) (lf 9076897093423981297774) (lf 14161436819)) (node (lf 97318524510351) (lf 6715425569931664982032) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333810761) (lf 140747891441684) (lf 57730333810761) (lf 57730333810761)) (node (lf 909359) (lf 792723704437309462) (lf 909359) (lf 909359))) (node (node (lf 31337759301653) (lf 963853888912646168) (lf 31337759301653) (lf 31337759301653)) (node (lf 103915996881045) (lf 8265006119719660945432) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206729) (lf 5460866824533992112136) (lf 15101206729) (lf 15101206729)) (node (lf 1153056760913395896) (lf 135252279214136) (lf 1153056760913395896) (lf 1153056760913395896)))))) (node (node (node (node (node (lf 90119) (lf 17248919741) (lf 127556503011396) (lf 90119)) (node (lf 31337759285257) (lf 1008913529116033048) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857885867424759956) (lf 6346391615862070296604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206673) (lf 6124985639985762959368) (lf 15101206673) (lf 15101206673))) (node (node (lf 7305658333200028598407) (lf 3440927) (lf 9002839860469435924516) (lf 7305658333200028598407)) (node (lf 29140078338053) (lf 900812289283219496) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953526441) (lf 7379508364282998194206) (lf 12953526441) (lf 12953526441)) (node (lf 1008925627905540248) (lf 1153052355618258952) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 6346382602072256233604) (lf 3244363) (lf 140749837828152) (lf 6346382602072256233604)) (node (lf 101716705222821) (lf 1008911876090232867) (lf 101716705222821) (lf 101716705222821)) (node (lf 175926223028280) (lf 8265042160611307880494) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241445) (lf 90169885884436) (lf 15638241445) (lf 15638241445))) (node (node (lf 1946329107) (lf 684626312694005776) (lf 1946329107) (lf 1946329107)) (node (lf 105015240155279) (lf 7084369458605781860368) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455614661) (lf 1071941933532561430) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976913) (lf 8560027923010472411158) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 1335435) (lf 3162371) (lf 134154378182736) (lf 1335435)) (node (lf 119309428007061) (lf 878301993364799516) (lf 119309428007061) (lf 119309428007061)) (node (lf 93696104730989123407855654) (lf 6641602571436743295004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262711205908) (lf 107761266884616) (lf 12544308438262711205908) (lf 12544308438262711205908))) (node (node (lf 84122371432583) (lf 3375405) (lf 8560262117887677497380) (lf 84122371432583)) (node (lf 8412490009117514285188) (lf 1008900885470511148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548443) (lf 7084333443002902364200) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 127552744914956) (lf 1843297) (lf 1843297))) (node (node (lf 96217938927759) (lf 3539291) (lf 1108019660563857524) (lf 96217938927759)) (node (lf 1400875) (lf 6420151563962208682000) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 8265042165009354391606) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 6789140490831622602772) (lf 7986798631) (lf 7986798631))) (node (node (lf 702645114753925252) (lf 819744752043212816) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106114751783057) (lf 7084252369413516525592) (lf 106114751783057) (lf 106114751783057)) (node (lf 128107668971721) (lf 15972810779) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564533) (lf 11812503588) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 78582687194285503361908741) (lf 3178761) (lf 17181802604) (lf 78582687194285503361908741)) (node (lf 10478020865789331144716) (lf 774706001822973982) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9076653868811560468630) (lf 7084369465202851627036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 6789149491433807593480) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 7379454317793767399558) (lf 3424567) (lf 936845490657034278) (lf 7379454317793767399558)) (node (lf 127004935774343) (lf 1008913530592428078) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953559213) (lf 6715398563727063498796) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 140749300662284) (lf 827427) (lf 827427))) (node (node (lf 1224988445433233416) (lf 3211625) (lf 1153056756886061112) (lf 1224988445433233416)) (node (lf 11068532865973856059428) (lf 6198817656675055681552) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 98531217821732469624815622) (lf 1044920334828765192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 936845489449074708) (lf 15638257865) (lf 15638257865))) (node (node (lf 84022336846697872777953286) (lf 734172511369134104) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16308936883) (lf 7379454317788934766616) (lf 16308936883) (lf 16308936883)) (node (lf 13960249484) (lf 1044926383417786406) (lf 13960249484) (lf 13960249484)) (node (lf 16577880279) (lf 114360350015526) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1543626759) (lf 3162391) (lf 1153012775078117412) (lf 1543626759)) (node (lf 855771350710796430) (lf 963857187447791646) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107974313) (lf 8264898036627138740254) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973401625) (lf 7969876220142187741192) (lf 5973401625) (lf 5973401625))) (node (node (lf 9887580933094851559428) (lf 3506497) (lf 1153029267886997542) (lf 9887580933094851559428)) (node (lf 57728185999397) (lf 864791188510081078) (lf 57728185999397) (lf 57728185999397)) (node (lf 516151) (lf 8265006130714777223212) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 135249460641806) (lf 1990819) (lf 1990819))) (node (node (lf 936845489248256136) (lf 3342711) (lf 1153040265150922822) (lf 936845489248256136)) (node (lf 8707709974640019669132) (lf 6641602564839673528336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874311) (lf 1071941932995690510) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693613) (lf 11812388886) (lf 7315693613) (lf 7315693613))) (node (node (lf 118208171532423) (lf 878300893584719896) (lf 118208171532423) (lf 118208171532423)) (node (lf 93091568025198314593337364) (lf 6715425574329711493144) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130856783577230) (lf 140750776483867) (lf 130856783577230) (lf 130856783577230)) (node (lf 17248985321) (lf 16376004724) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 548883) (lf 17181868220) (lf 17181474884) (lf 548883)) (node (lf 10330428896601853558792) (lf 756694358065217564) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1499191) (lf 7084261378811794538524) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 7305577260705321746440) (lf 14430134419) (lf 14430134419))) (node (node (lf 40133315338247) (lf 3178789) (lf 7969876235535350530084) (lf 40133315338247)) (node (lf 88255274378863047984037892) (lf 1008913530189774888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516157) (lf 7379517371482252951582) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 6051171644292049518604) (lf 1826971) (lf 1826971))) (node (node (lf 25840603766799) (lf 3375445) (lf 1107994371796418630) (lf 25840603766799)) (node (lf 128105521160357) (lf 963880284506996808) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115557171377) (lf 7896026217641687826484) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547845) (lf 107762072190996) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004465157) (lf 878287698908119056) (lf 29139004465157) (lf 29139004465157)) (node (lf 131403384938639) (lf 7379562399781945344016) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311039013063) (lf 1441947) (lf 119311039013063) (lf 119311039013063)) (node (lf 202317522370664) (lf 9076536757075279380502) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 129756868477016) (lf 7158066364012550996100)) (node (lf 972878684850667668) (lf 878307490923020316) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015777091751) (lf 7895981168451274506268) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367))) (node (node (lf 84122371432581) (lf 3506477) (lf 9076770951952484466724) (lf 84122371432581)) (node (lf 30239724216359) (lf 819750800632234030) (lf 30239724216359) (lf 30239724216359)) (node (lf 1466539) (lf 7379508369780556333096) (lf 1466539) (lf 1466539)) (node (lf 193520556802128) (lf 17181016076) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 10671480971) (lf 3440993) (lf 7674728341350577111096) (lf 10671480971)) (node (lf 11745468587) (lf 7379382255796850196496) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 8265105220901695832128) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 8560027921910960783380) (lf 15638257863) (lf 15638257863))) (node (node (lf 810733705035423876) (lf 878307490117713936) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 106114751733905) (lf 6346391613663047041048) (lf 106114751733905) (lf 106114751733905)) (node (lf 8560262142083443769540) (lf 16510050422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443662517) (lf 114360215797796) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 135256305746036) (lf 13221568645)) (node (lf 85837127663780156267462668) (lf 810737553727979550) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 31339772813337) (lf 7379562406379015110684) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 828759097586679816) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 2885787659) (lf 3277113) (lf 1071953479478394918) (lf 2885787659)) (node (lf 8486322024707362447522) (lf 864790095440904244) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12685058205) (lf 8264925065921484406828) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 82472901722126) (lf 1892581) (lf 1892581))) (node (node (lf 79724190736521) (lf 3285391) (lf 1153030369411907652) (lf 79724190736521)) (node (lf 97318390292645) (lf 7084261372214724771856) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512007) (lf 140747891343368) (lf 13490512007) (lf 13490512007)) (node (lf 15638012073) (lf 7231952420594004721684) (lf 15638012073) (lf 15638012073))) (node (node (lf 100615582834835) (lf 711652308504789016) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 6641602569237720039448) (lf 1482805) (lf 1482805)) (node (lf 14966988999) (lf 972878684984377400) (lf 14966988999) (lf 14966988999)) (node (lf 16577650871) (lf 130853024677926) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764917767) (lf 3375385) (lf 972874287541846052) (lf 4764917767)) (node (lf 8191210140077751713934) (lf 1008913529518686238) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288719513) (lf 7084324430306089467934) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 7969885227341442498568) (lf 5973286937) (lf 5973286937))) (node (node (lf 95118293049483) (lf 3195205) (lf 7969930279830390702118) (lf 95118293049483)) (node (lf 10920940896786378440712) (lf 963877534855512118) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12953575607) (lf 7084360467899201519662) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 7231862345302922264590) (lf 7852597349) (lf 7852597349))) (node (node (lf 3422724115) (lf 3416479) (lf 9076770976141740277840) (lf 3422724115)) (node (lf 61026049777679) (lf 8264916043329066860560) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 96767426330644) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941733) (lf 114359276273686) (lf 1941733) (lf 1941733))) (node (node (lf 7895918115861830975622) (lf 878301993096364056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 99517816152213) (lf 8264952076524132401176) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750363153) (lf 1098997066737025112) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443580601) (lf 108863999754296) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 1204357) (lf 210014640652350) (lf 129755660517446) (lf 1204357)) (node (lf 84122774184073) (lf 783715955829489692) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772698647) (lf 6346436651858344083484) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852499033) (lf 9076464691784659927048) (lf 7852499033) (lf 7852499033))) (node (node (lf 40134926016521) (lf 3326245) (lf 9076680879959936892964) (lf 40134926016521)) (node (lf 125905692598437) (lf 810742501865848876) (lf 125905692598437) (lf 125905692598437)) (node (lf 516147) (lf 8265006123018195828766) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 6051207673089068548108) (lf 6510321693) (lf 6510321693))) (node (node (lf 9961448974183116652550) (lf 3359063) (lf 1044953872617767000) (lf 9961448974183116652550)) (node (lf 128104984289417) (lf 1008923970718318627) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602264933595545776) (lf 8265006135112823734324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449944167) (lf 127553281785876) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321931657363) (lf 756694357259911184) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651726) (lf 8265042144118633463824) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119310502125705) (lf 13154607172) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990771) (lf 828759098526203926) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 17181638744) (lf 2483101701)) (node (lf 237595) (lf 963856087936163868) (lf 237595) (lf 237595)) (node (lf 100617327796375) (lf 7379481341585722294300) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 17180983304) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 92919001391241) (lf 3506479) (lf 9003074047650059616292) (lf 92919001391241)) (node (lf 88859811084653856798556166) (lf 900815593925050414) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548349) (lf 8264961092519480180776) (lf 1548349) (lf 1548349)) (node (lf 141302345490641) (lf 7305649320498383061004) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11745222791) (lf 3539297) (lf 1153030368606601272) (lf 11745222791)) (node (lf 15772016811) (lf 6346382602065745772560) (lf 15772016811) (lf 15772016811)) (node (lf 11953940559313576148996) (lf 10402988040) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 792724803814735892) (lf 16040911015) (lf 16040911015))) (node (node (lf 17044108140551) (lf 963849490866135056) (lf 17044108140551) (lf 17044108140551)) (node (lf 864788446912544912) (lf 7084261376612771282968) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8560262142083443769480) (lf 828752501791981604) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547829) (lf 130852890460196) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11074183301) (lf 3211535) (lf 6789149506826970382372) (lf 11074183301)) (node (lf 103364630364300) (lf 878301993499017246) (lf 103364630364300) (lf 103364630364300)) (node (lf 35737953542185) (lf 8265042150715703230492) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191327264458147414166) (lf 140749300629512) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 11476770955) (lf 3473723) (lf 7305739406784581795878) (lf 11476770955)) (node (lf 1384489) (lf 900827139937992756) (lf 1384489) (lf 1384489)) (node (lf 1548445) (lf 7896017206044386557996) (lf 1548445) (lf 1548445)) (node (lf 1925351) (lf 11812323342) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559503) (lf 3539313) (lf 8560262135479863541828) (lf 114910844559503)) (node (lf 130304007577765) (lf 6346436645261274316816) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503777927) (lf 882790748511567884) (lf 15503777927) (lf 15503777927)) (node (lf 7449960523) (lf 9002839851673342902292) (lf 7449960523) (lf 7449960523))) (node (node (lf 118208171548823) (lf 774708756306296856) (lf 118208171548823) (lf 118208171548823)) (node (lf 64324987412517) (lf 7895981166252251250712) (lf 64324987412517) (lf 64324987412517)) (node (lf 14966988943) (lf 972885282054144068) (lf 14966988943) (lf 14966988943)) (node (lf 16577896665) (lf 12349472824) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 1107982276363206692) (lf 11208302727)) (node (lf 352291) (lf 878297596123529256) (lf 352291) (lf 352291)) (node (lf 12416639129) (lf 6641611579735509680158) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509721) (lf 7969930263337716285448) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9731940485) (lf 3162439) (lf 1153052357631524902) (lf 9731940485)) (node (lf 92919941079177) (lf 1008913531129298998) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819292319) (lf 7084369475098456277038) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 8707601871202370748430) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161191059) (lf 3441023) (lf 1153052360986968152) (lf 14161191059)) (node (lf 11142328850567594852366) (lf 7379481334988652527632) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57730333745221) (lf 1044920335634071572) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 135249997512726) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551422750854) (lf 900809545872900120) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 8264961083723387158552) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712329) (lf 1108013062084804712) (lf 1712329) (lf 1712329)) (node (lf 17248755897) (lf 129754720993336) (lf 17248755897) (lf 17248755897))))) (node (node (node (node (lf 1204359) (lf 2105569) (lf 17181491270) (lf 1204359)) (node (lf 119307280507017) (lf 810733699330375708) (lf 119307280507017) (lf 119307280507017)) (node (lf 65424633258023) (lf 7084306414808068325404) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852466197) (lf 90169080578056) (lf 7852466197) (lf 7852466197))) (node (node (lf 79791760605864921497911300) (lf 3260711) (lf 8707755005684329529380) (lf 79791760605864921497911300)) (node (lf 125906229502117) (lf 878307491996762156) (lf 125906229502117) (lf 125906229502117)) (node (lf 11584834534455200006170) (lf 6641602578033813061672) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321375) (lf 101164465455116) (lf 15101321375) (lf 15101321375))) (node (node (lf 96216999387275) (lf 3359067) (lf 140753327489132) (lf 96216999387275)) (node (lf 8560081976655523119240) (lf 5756068777307456864272) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620096901296) (lf 7379562420672666271798) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986864231) (lf 135249863294996) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339658901) (lf 783715955024183312) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783085) (lf 6346382606463792283672) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912455598217) (lf 14496235547) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443662515) (lf 7969930271034297679894) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 135255500439656) (lf 4630618117)) (node (lf 1302683) (lf 1008913529384468508) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925158) (lf 7084360458003596869660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12617969311018801217558) (lf 7969732104954111623176) (lf 12617969311018801217558) (lf 12617969311018801217558))) (node (node (lf 6198790635083801870468) (lf 3424565) (lf 9076897052742051069988) (lf 6198790635083801870468)) (node (lf 96218610196615) (lf 963877534318641198) (lf 96218610196615) (lf 96218610196615)) (node (lf 4094074925) (lf 7896107275837910876200) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668568) (lf 8781388846397831544844) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 9346855575561) (lf 3342691) (lf 1153040264211398712) (lf 9346855575561)) (node (lf 59926403964965) (lf 7084252365015470014480) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 882790748243132424) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 7969741118750436147220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238650327059) (lf 1008885487810928656) (lf 30238650327059) (lf 30238650327059)) (node (lf 3691421747) (lf 6346436649659320827928) (lf 3691421747) (lf 3691421747)) (node (lf 14027366541) (lf 1071946881670430756) (lf 14027366541) (lf 14027366541)) (node (lf 7986798679) (lf 11812519974) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1006706695) (lf 3408145) (lf 8560036937906308562980) (lf 1006706695)) (node (lf 1288063580369010710) (lf 900809546275553310) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 11511025036863824265240) (lf 6641584558137745408030) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798001593970114710) (lf 9002839845076273135624) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 24740957888523) (lf 3375425) (lf 1153022670817132582) (lf 24740957888523)) (node (lf 31338833174537) (lf 1008905283517022260) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592287) (lf 7896026213243641315372) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 114358739402766) (lf 1990891) (lf 1990891))) (node (node (lf 792713258540826760) (lf 3342709) (lf 7969930297422576746566) (lf 792713258540826760)) (node (lf 6936768500368374268044) (lf 7379454313390888255504) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166964805) (lf 738675560569667598) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 9076897043945958047764) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488019) (lf 783709902542848024) (lf 100615985488019) (lf 100615985488019)) (node (lf 64325524299813) (lf 7084333434206809341976) (lf 64325524299813) (lf 64325524299813)) (node (lf 16040648847) (lf 140750642249755) (lf 16040648847) (lf 16040648847)) (node (lf 17249001657) (lf 14496956504) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 13355835527) (lf 3490077) (lf 7969822192339821985828) (lf 13355835527)) (node (lf 1400995) (lf 878301994170105896) (lf 1400995) (lf 1400995)) (node (lf 101716973658265) (lf 7895990176750040891422) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272265) (lf 9002983960264349253640) (lf 15101272265) (lf 15101272265))) (node (node (lf 95118293049477) (lf 3293511) (lf 972878686393663544) (lf 95118293049477)) (node (lf 128104984289447) (lf 963875879145439267) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441187619047702584) (lf 7379562416274619760686) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 107598678076773038304034852) (lf 1071953477867782158) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7748434236364146507923) (lf 98966985793588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403519221931) (lf 7084360451406527102992) (lf 131403519221931) (lf 131403519221931)) (node (lf 48933703852041) (lf 10066550806) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943791) (lf 6789140491931134230550) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945346069) (lf 963853888912908312) (lf 48929945346069) (lf 48929945346069)) (node (lf 134702859460757) (lf 7896107267041817853976) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027399313) (lf 76974940848136) (lf 14027399313) (lf 14027399313)) (node (lf 1108019664322756792) (lf 17181376568) (lf 1108019664322756792) (lf 1108019664322756792)))))))
set_option maxRecDepth 524288 in
private def p40866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471c349528584fa1cec16a48cf89e2233a941c3a9090e0322135c6a504d54a064be88db893e23ac46d527f885249f64bb88c792d2231a901c4f92405095e11e8256a4f7121c28a52798d3e1af24adc96d12b50cc613f8331005d4976032925ca4ef106415c527589e21452939c847105320a447b8544a4e30084374526f8e5215162928544a4db0e243c1526b8a4a01c42a35269878612d2933c27d0e6e1ba2932d1ab108d191e0bd86470c21498e04f8891912249864b68848a4bf46ac4a2525d8a4a151404f925b91ee25ac423491392d2244a92cc52b0b46495e027853ca4ab0044447896b104d494e26e85008a6f148c29b525192d623da927cfa71fc20b747df524d84e60a3a925c0750181492604285e2a48f148c37885730a6d49164298892a4871a7435e52418f3a1a4a91fc3d90de6010414852298de215dc3a248cb88be22644b588caa42f0cbc06c813aa41705cc0d351b389ee46ca904cf6f0d59479611c84e50372097a80bc6af1edf141476ec933126a239a4a4c23f04d5233e197839f072d233634a866b0d51147e320851d907e221a0d7c80f10221e6c38486e8835306a400b81ae800b003400280e6861b09ec026871107f20c3415440c98a3e128428e40c78192004c063482d909220ae008882d105521ce3578833903611868c6892a860724bc047c96910e5023613e843106060b4a004c06100c6019402f813d011e022c046901712923b747b68fdb1f8a01741c1923b202a09f44198715119e0b342188439086e3fbc6cd800900020ee41da84fd0676131c23084b5119a0d3c4168fad11223b3e379828e919f017491d90150012000417982fb1f5a233c7f7483380ba48ec80a827d001200048f282d105aa3fbc179843b1f5a40743798719106525260a2806100be25247b785d31d9d479613e923e92930514032805f1292479476f920b204947964a4805f0ba617447724949a02e0514046808b011e04f4031805f00ba002400091e51fba3b7c7e3838304fa1cf491d920105a2408c21882f30e2e3fc47d788cf8de620ce3a28947129220b44198891119e0a3c230833b09fa0eda8f2c08d0116023c031805f00ba48248f29229242e48ec2e98ee0a42f09f439e83831dc2164417f9217246d4796046808f00c6017c914852d00ba1cf42e98d5d23ca48942ac523f85f610c41695217a42e0b4a8f2c58723ca3b6a91ec441078606b291dc27d0e620bfc1685239879612d291bc52d0b221cbc2ac5235878610fa919c059035548c690f88cca45f25ac4a2522d847a1a4a915c17303e5485e0ee8bc6a427253c467501780c2018c02f805d081e405c90b8ecf1eca3d9c1c19200a02f103c0a2808d011e018c032805f00ba002400090111dba3f6c7e2838304fa0b5416687150e6e1cc41799019202a3eb437991e50e8a484c4a3882d11220a3c1a185bd202d485e0a2806300be485c7e392298ba63b5290bc40f028a017c02e9201242e3f741c18edea42f017420792010e7a14b4031805f2452485c2c385590d4219442e98d5d0d2548a6207805d04fa1cf41699201011a023c02f9209070a0e0c17f8ee523ca3b82904c14500ca017c90452218a564882913c52b04f6016c01752218bee14f24aed2210e8920de41b895ca44b173c911c6510d25359e6b38692a443251c90fc96d1121225e02b8401035520ee41d889681b7090c06d521d87020dec25a520d8bf2171a422c88d0d5e211449b4883a41a220a90dc777072d486649586aea42f3b6c7ec83831f85485639d82d2a42740049008fc2a42309f416a520f82e607b2906c9731255482e2ec85df202148267ee8ed70ba63f6a903c5f71fb948162fb85e6a4071a9411f813904d9480613e873d05a947fe264851aa3fb1dd42e6485392c2214a8fdc4cb0a35479638b91e4a3e708f48f951f992da23ba8fbc73d05a5245e4b98916a3eb21e4496491d92de22a248dc935123920fe41f891aa3bf08f48ef51f38992095a8f8c3a30a2d47be4798929112947b626391d0a3d71d3c2dc51e9917e25a443d51e7890e1d3c40051e580160004378853723c71d148f0c8ef12da251a8efc4d704ad38ee0498e3aa3bb0e8c8ed495392a61e423b9c32f07250a5e1978773052e0d824b8c79312a725c44b98950908321044a951db890a14528c5c47b2315476622391d7895e0e6a8eac10104ad474e13f8281096947461978364a39f13543ba8812a39b0b747dd51cb908221840a451c991c221e64b78878a38f05ec13551c591c222f64b788bca38714bc34951c1877e0f9a8dfc60b0c8146f61e191bb865e133425a51b98c121a4a8dbc4cf033e09528dac25704a6133c0d551b3847e075413551b1862a0ee28d7c70f0a7946b644791ab92d622628d4d1890a0d469e0878ed6a34b25f48d1c50111d321144744939905224e436651a1a33a206a8cfc0a903b208c28cec979116b255445a48b192e622c28cdc173005d466611f826ca32f08e426f850504c2465646f919392e6220a8c8c97b111724d4445518f90ba46364b98970a317131428a518992e225cc46f487f847a0414269825690bf12f411b850501c6239c1268843908621fa284c23701c609340a4887912de217a12ac23d04a9141e284848f0a0d461e11b8697097a092a8c2c23909be097a8c1c0bd0465460622984db0a0d45fe3b184b30d25) (ReplayFast.packedGroup 6 0x1522446c8eb11192206475888090c723ac43148d9926a23620b8c93502e1237649a89329073237441c485b91ba216a427c8dd109d22e649488b8906b24a441a48ff925223fa485c9551215240e4aa8902914b2554452486192aa2182023c969008d22fe4b488be91af25bc46b483192de20c2482c9731209230e4b988c28783253c1e0491f929e258a46ac96111a9234e4b688d290a325b4428482792d6209a37fc9430dfd242e4a086fe8d9b24fc3664909927a1b32345c9270d15241e491868a920b247c34548d9924a1a2a46bc9210d1516ee48585ba91ab241c2dd48d3920a16ea45cc9090b75127e46c849e90cb235424f483d91ae127a418c8d3093d0f0645c83c082e321940b84047907a011a008c831002120be4178010904f209c0084835906a004241cc83900214bd603592f4863308a418c52e580e24b92222c52d08894bce2b692f285ab09f416a529784f64a5a147c6f7051d191e2978646a4df01c4937523f85ce48fa0bfc24102fd0ce613f833885a309f416842cf84fa0b3a129c23d04a5096611e8258855709ec15542a984f60aa2152c27b05490a9e13d82a6859b09f416645598a5a15621e6c281079918462978610854709ec1514269847e09a2137c23f04dd099e11f82668877020421d46538e72194a046c08101190d4613f8350a47701f491d5201810a48029b0c06b00e23baa9afc4af095610fa2a0c71b0a4a495c2a0535d839a00ba9adc31326b3056405f411d823a00ba15cc71d04ea485415c436980ee09f417e838305a10d8e1b184a506d14d5e0c0822ea6ab0c4c0a980bea593054c96b522f8e32485496448998e362264917929aa37b13d48de52ff879e06aa451c8dd114523de17092fe913309d4292889911ee0ae42a3840f0c5e07ca9a9c42b096921664b0885902294d4602785a3257d4bbe27e8462a5670b84959486d83921f14977886ca69f0b840519215a4be1d1221dc27d087648529a6c82b11f14d2e3508658a6930dac08b443384fa10cc39d82cea68f1a942f042d384fa0b4c168842b24394bb613e92eca68b24b4488c96f12214d0e17d91f6929b018c3a2894d26654d068e484fea65f1494997533fa4821a4c0bd8610a67b0d6c1dd533b82ee1a4a99cc27505714bfe13a871d25fd0d463af8350a5c309d497a836f25c149ce38d9272a66f04fc04f53358e3615128fbc27d23ed4cce01a820901414cc6098802ea65f18d42a351f7886247da996c6ef25354bb639d92eca3c3478494d494d929a213a995c16d03fe072298dc22326354ae604192b8a653177434946538a5a020c329855890d701b44355327862e1d42992c00d022d4c8e12d81eea6430b7c98fc4191196028a42ac96b10a94c76112931b80960312971c70525c54c66065811691a325cc468849ea62f49dc97a5315a6260272982c63526094c4e42788dd1202150e2928542a60b149416f8729260a4c4620b92e4a61f089402580c0a5bb01c496e92e4a61b09f48fb530b8f9e110a984c21701894c1e02580bea5fb01c497e52dda5ba228a29ec52b0a794c169678546a607151493bc117257623ea477c8ef12da01c493b486792d6219a980c6c70d8a4bfe20b82b892cb23fc4b287c4a5fb4b6c96780a2a5bf019496f80a0814709d4051426b84d64a2a97dc16d03914ae6397852d0b2a4ae291dc38324754be63078658a5ef149421192c725ca4b3e96788fea5eb1c842a2435186fa0d4406c8338a5e7019496d52f18b161d42977c8dd12cd24ee4b6893b0d992596494896491e709f41694837906e23ca93bc8f924dd029696f809c81471c9c93b40018146000405252ed88660b4a915c21924554b8e29592e2a5d721e444252e9866e12d2930d26111dd4b9e12881aca5c7016497152e584ea1ca415c408d8e620232971c5a10a794b8647f92cf056d4b7e42792dd91ba240493752db8a4a1c943198546a5b30e1491d52d784520c4c06352d58f321f12969c94b0e894ace20b83dd11964aca968d1f911f14b3e49488a0905320a447646df8dbe1e0a966c6ed0e89495e3a2925112890d661ac825125251976296858d24ad196e32d868d0cb91e6e3cd870f0dd14b2e3879258a35f14ac8d752c988464aca963c7250c76151a962d29b00ca4b0e4a592c181422136494884ca57f087c03a80c4888b1ce403c85588887110c2548444a47f09cc91f52b384ea4aca95ec89d2577258442c52b98c9a156295bc017002607b295ac27505be0adc93280a0a5671c7403682b890d709d40b681fd082e0ae40e4889f081b253c4354319863216b40634409881a128c20452b1847213b440c919104bd4abe350854b0ca947de04291f6a55b1a7436052ab83ea3c341048ff283eb081c1068f1483e307d400f81f0a5534aa49558fb305ca3fd2955c2e905d63ea2954ce2f1c4a0b9c70f52a79c0638cc1f08e1ea54b09ec02982a2a547137c90452a1a5423c547f981fd1ee14a869508f0d040a3c0a950c20b03fe3da294fc17303494a7601280f1236922b64aa88aca5371c6c3a2529986520dda94bc71305554a563ae8782a5270354083426d894e128434f826ca52304bc01742d589ee13e416a528f89ea10f2943c17303dd46868d08376929b23744a648a9a50e22a2147c273007a0d0c147528d82e606aa945c0d502754a263508692a50f25bc4ba51c7847e)) (q (ReplayFast.packedGroup 6 0x20a68408eb3105241ea9c1c97327314c869df800ca5ab247c96a4bff8dde1d124b5c03f248d1bae21192d4801b3b4c7d38fa512d6029c990800d27160c5c7d6806b018e056409e872924de23e447d890123f24aec45186eb17fe17949bd872b12521b447c5840f05760dac3c14f8b9f1632640dc8d249f1706f40dd8c8e97ff2ffc31d86351f761f847d846eb9d2e033408b836f1f1624a437587051f023e3e01f8536839706f42a3400d9da625ac990800d1efa029c9c6924f270500367d2896b014e4c847c7938d018e04f49d1938302b23eb49d2806724de23ec47e92bb081a4e1c9cb81150236003406682af03964e6c31d87e51d854e5e9908faf24de23f448f88f926e21494033896b1f6606e40dd8e99272e4e840258fab235e3ee47de87df25aa3eea9d2cbff0c7618d49da8fbb0fca3ec29d1c96b1ec54e367d38f8f264225ac18982d71ec63eb47d293b31f514e0e9c193b727194e5606693aca71b2f1c65f81bb18c94e1e7d993ab1f514e0e5e38cbf037a32ca9a7d3a3022d4c869a793211f4e3ebc9c393a8a6e31c74394909ca69f3ebc9a7932180f225bc2ac86cf26423ebc92c93a4a6c73e1c3c48f8aa6433ebc990807912de4dc2053d395045208949b19383014e25ac9c68fad0fda10247b18f071f724ee41ee8fa8a773346431d87e11f754e36024938d277201dc06193bf85fa3e9a9c6c22927194ef62648254a77713cc133539592d64e0c9b19395014e4ee60ac8fa6a72b3ebc9219395272617cc69853b59f523e9420b93b4a76f13dc13353b59f523ecc7d282e10e3a01a499c88a111fe49bc7d653b3882e4b729d8d07b1e4e187483f53a7878a05fa9b1c07926e625bc9b153839f5e4e0c9d393a91f5d4ebe18280770185029e05385c6a75b4df492353ab85c23e929d4cfad0aba3eaa9d3c07912de4e967d585731f654e8e95d882ea74300fc38d924725a2151a414c03f248e1c6c414539f85fa01dc97053918e3601ac01f8829248d3e3e03c937326c53dfe7c38f7f1f023e3c7bd86f100d2253a9b1d3631f5d4e06378894e814f029c769416588ee110a053d383014e1c149c59381044a08a49658faf26f217944948165273d4e06053870527063ebc9bc938b12d6179449481652729029e9c1896b27024e441128229259617947b18faf26f207e49cf80b7014e05949708fb31e0e3ea47dc92b31f494e7e2048b811f523c1c1ee8fb8a7373a5c31a8eb8a7234e049c8822327354e7634f8268a7373ebc9bc938312d64e5405b80a702ca17949cd92e11f494e6e7d6852524de23e49cbc06904ea3c1c74c8f6302da00ec066882aa7233ebc9bc938127064e4403b9397016e4e6697b8164a72f25ac9cacb9527273eb47d886351ec54e469c0938312d64e367d28fa9271a4e441708fb2a7234b747d6538f8e16172a9c6c4171ec54e06027807927014e2e03c896ea707013c9c187050a794e2639585e4a70f1c149c2c9290bc94e0e7d7938300f24d3a9c1cfaf269e013c9c0c55926ff1b3c29e51d989ea47629bdc6a504d14dde20b84191f1d4d9641a88a092d725ac9bd52c58e021d424b5d2c512d601249bb8faea58b01d49b2896f12d6013c00b8faf258a087c0f781f309ee466434f8686a6fb209c476537b80ea25ac00b91b4a6ef087c057937726f33b4c0a08e98a6ef2e549218b970cc63ec29b2c96b002e01d48da807526ee087410f93651f514dde03a896b002e02c48da489d80d2045495d889d26724b9438e909ca6eb216444e53738e6a15624b5c96b00ea3ea410e80c506263e9a9b8cfb30afa3ec29b7c2b7257a046a9b6d2cf25c925ae03a896b018a4afc10b936512de179439587511e0e3ec438293678c3a3eaa9b2cfb11f5e3ecc9b285e51f5a4d9c9b5d2e11f4d4d9e38d857d26c23e942a2933f85c24bf49288fbb128a24cc7de87d31f7125ae4b583171f4d25ae99f80751f5e25ac10f80c126ce3e9c03a82fd02b23b4c8da8fad1f4a3a64035816b02e6149413a926f019a3c1c47c9369807620aa4b5d33f05ae01d47d7936712d63ec47698fb3236a3eb4035871b02e615147839251041625145ff89330c663ee47dd87d31f7925ae9b382d7042e3ec47698fb31f5a3c1c035861d12d63eaa9b3c07526cb156439a9363a65a3eca9adc17323694cfe7d7933f1f4d4d5634685e2a69f3ecc2b38faca67f01d418b8fb30ace3eb42ac8735265b1e247db53219f6215947d6531181d600ba982c69f2331478e01f86f123c6491a980c117257a0ada97bc5e525c30e14963c73705a14b16962909b0aba423a962c5710aca423295ac69d0bc546d60f781f309ee3b3e352919892e71cf42ac496f8e5e15624b6c111105525ae38d854524a2251494d86eb0a7925a68e1933e85a70bec169496380c64ad24b0c56f2589255611e91b48a13130c284494f8e3a4d3a4a1c72125c125060319320927f01c4982493d80924d6a49ac07326a924ce2b5932c92531cac993492780da4c021acc15106b11e6e295879a924b01c497b49238a4a4b1a490c071262123ae1398ece849708dc125426184720982146c27305190a461398290849b08dc126424f846e093a123c237048d092611b824884c708e4131425f8472097a12ec23904b90aee13a82ba856709d415945478a4a151a15bc275056d0ad613a82b4852f0e7414b45498a4a) (q (ReplayFast.packedGroup 6 0x23b4478885510a6045c074836b06760ecc413c5131f7902d611180b48f3700342c68faa815b01249ac40059f6602b40024739920a21da2fac4f10a3102b61708fa8800b00342c680790b2e029c2ad8faf000a02b449e85f5214e423c8f18eb88beb01e449e85f51f563ecc38e9229128e47e44b58e9713aa3b0c3ef8ec48beb01e449e806904ea3eac29187391d760504066803f0f3624342fa86630cda2f223cdc855104e04540b593228e731c7437892290c3a0ae44a3840f23f248ac49240ad801a16342cb82230e723ec2002c00d0b2e3ec47d7800d0ab616340348597014e02b43cd8005113a05647d9871d1d6e251c4a291f923564ce465a896b1d2e105c7594cb59f02105c83d489d800a1e6c03c8069017e012c7d9871d113a497c75b400580f21e6c002815926b63ecc38e8eb7128e47e47d5861d124b25ac749479b8f363dfc221892520f6422484089d58de248ba492d377040a2f0a3cdc07900d209d4002815926b64ec4990879b13aa42448598ebb236a028c066803f02d64d923cdc06927624c844ea91b502d61e6c9c3861d08323cca3cdc06904ea425c7948eb50146033401d9364800b01a403c80bf002e012402581ef03e6096c2079375270e001475d8141164502b600680690b1a029c2ad80ad0f363ecc38e8eb7128a46ac7d488f71ec522769d888f71f021874782479b842e1ce67d580b58c3a3c1a056c0690b1a156c05690892166425c9c3861d26ee085c79940ad8b1a156c0568f7f0886108c31b8cb4815b01a42c685970ab6085c9d884191f564e1c7d940a7801a1d3c0539071014e0c7400680ad05ae156c39c905520da249405a473985ae156c2c68fa520d61bc491780b5a0ee1f7c83c40ad814e003418e82d70ab602b482a871d20da49bc92889450e8a4b34377907320f2201483a40ad815a02f405a855b0b2e163439c8ed11de63bbc30e8ecd02e648ac23381aa8e730b5c7d2906f20d601a4378861d0572103c7be922b1e49029e7d980a706260b5c006855b0e723bac776806d0e3a23dc20b88a111fe0ae42ad86ef0de23be477792cb0b1a3bcc9978ef08e73029c0068fa50626227475f831320f61bc46db871d00ce0b5c2ad8745057248bc4a2840f211246ac92882b724de0dbc83e90850e721e6a75fc71d00ce02f416b855b11ee105c45091ab11fe25149378ec11d7e165c9c3908c9d8306c410292291d6e110c84b863717e93afe9c3908e9d6f1d1437786f1212a1f4c84c489d86260b5c2ad858d0b46227483e907f124a49bc8449251128a24cc84387d32115227638e84171139029e0538ed29d6323bc4b547a1a4a249ba053c2d7001a156c7d780a71f0e3dec38e87a11f0649bc92889451d6221647c04eb18ab6168c7c28933259a3e347c488051f211e867c38f7b00d20c4c6c182d70ab616347bf8f810e724e1c20793630f37176c34987a10fa1029e00680ad017a0b5c2ad879b014e3adc16b8eb120b641640358ebd8e36151437892569d634dc403482d71d6207cc2078ebd26713ac603482d7048205ec75e9339081e3ac40f84ebd914246ac47f894524de423442cc6f10e89029e3cd80a7001a02b405e82d70ab6216475bcdbd213a417c96e840f03e607c40bd8eb18d4a1a4a42cc3131f5e21642e1878b210521662d182d70ab6216482d905d00d61c6c2a29251128a24cc966906320c2201483348598b463ebc9b88eb10b86216244ec06905724ce444e86ef114223fc93790a1100a4292758c2d70ab6170c44e84191f5a49bc9288945259a24cc85c90b70fa642ea44ec06905724ce437688a1213e23fc937479b801a02b405e855b0b2e163416b8fb31f4a01a43cd908f270e103c0f981f102f61a946dd869290b31e2c854479b80d23eac9c3861d081e07cc0b98f06814f0c4c00680ad017a0b5c2ad8faf014e227475e879b1306216482d939120b1216613a818310b2148c84649839d6e3ac475a926f0de249444a2929a90b3033403493710306423401f93828f37156c16b80bd113a02b405d80b50b46260c3cd820b10b23adc7588e9302e64d9c96e48598282033475f905b1e4601ac38d8545250e23ec12d88589d7f060c7d64ebda0fa415c0c18eb29307426c82e81831d71227684e905f03063aea3cdc89d1d6e3ac403592fd0e3649bc4a192dd1d86494475f840f0e6625140f98933259a00ac7608ebd0eba1e6a44ec141130e2cc44c1906500d24dc444e817303e6103c99c889f24264bfc22f5065a0b601ac319871b0a8a41949289067128a1f4c4999062913b0334034937103063cac01d889d081e10640f990a302d620d44a587450dde42943e990a0913b00ec9b88069019a050499c889b105605ac0f7825b1139060e03480cd028249bc96e88fb081e4aec0f8825b0229029e189800d015a02f405d8faf0b2e16340534005800a4e3430e8f26800b148c82e8f2d1d72429c13a806900760504066896b11da23c44138853030600129c6c20b1e463a4c79791e38e3a478a9c3c6f105714dd684890591d6a01a438e9339028203349ba538392d623b48d58827267205ac9b3c40f03e5029e053935b26433c1c7d4820b1f61029e9bc91b51306261c0b581731f56029c7918e931e5e01a4066803f2759029e7d58983130e010c9b3905d1d72429c0349394801b003403b80a72642031c06280492705) (ReplayFast.packedGroup 6 0xdca9d6c7c3077e3bd29d4c4ef27514eae27784cb275311c428c53a589964e4a9d1c4ed10324e868c88260a73706241255399923620729cbc8d912f54e5634d86750d7d4e4e1d3939189e2146a9c6c7c31031093e0c9824e890b12149c5c3af0191246e48d897aa70f1c44152487190f221c29c1c05705454de60d887b908814dd615e8390a6e31c1c152536b89de11bc28c536990c222222a3c0630ada1ca4050925b0a8d4d9e10b9286a6c71c1c9b0c04d054d4d662cc938aa5e31c14978534da13a0f6c22f533f840e3e144488000a33701ec8cd53378e520ada996c6f3006e2124423921f235623ac1488925097e0ca4996532f81420024000532d8e3a018c4929339077e138c1bb88b510794cae09e925c871f01f41c75323909a252c990c71d0e894bfe1e78290a4531c7491452d380a24b4c0d691d326214bf646888a7069525b602982a6838f211c43391ab109209d47c0841702da1b24159896d038d0a361ec828ca1771c4c85d52f791220a42187c057061d260e37e8982a5cf1a8c8cc479f8f3e0f32969c05125cd4b1e389805b1df14aee040843111e5499602b83fd0546134c94f525f80ae1c4420082a8a4af246431e524b806a081c4b052318c161a2a917c761067148ae01c80a0a1230e0c84851e38066017c99b43f782e60fdc0d551e18c9a16244b951b1860e0fe415450bb80b614f285cc649216f191434950b3909a4b4a854c36f1249429602d8efaa14701648d74efb85f23bea187c30f0e0e427e1fb82a8a13b0f6c37d8290a1371bf429b50978e42425a84cc59d0ea1425e019814524b942563978750a1270f0c220509182ae0ed2844c29108bf48c422f508582e62522841c723056d41f63d08846a0f7110c20b8cb2a0ef021416950758e46018c0a1836f013e41ce93282b6a0e3056c1dd506b819a0dbc08b506581023bea831d06105a61b3c15482a707da0d3c90e84b5085e0b32830c35307e60a8a82dc73d05a141661a784b49f6b0e1c28591b09f5b00cc09f8f9180be4bd47c6d25b01393e2603b80c49f0f087c9254f8580860f641484f838b5a013418892be9f0301b420b9338920f244c4834f7f8e220aa275aceb5128d003600680c29efb0f0c27a84409ef71b3c1534f6383a205fa799c075043a0312797c311009a01dc77d4f058e0e0a9a77ec7a1111d118e1ec923f2462118a77dc7310e0e3be647982d1055246f41534ef78e260aa277ad281102d3bc6027859f01853bbe38982a69ddb4e7c2f24eeb86aa0a9a766c16d019a00ec7664ed180ea087405f4ecd8a4a4d3447b4ec5809a0a8a761c71d1d8348fc379895c9d7f20e448085489d771a842f34eb980ee0bf405f4eb78d42195275ad21f05213ace03c859901853ac602785a501853a5e26782549d271bcc3a24e8f91fe252c4eac71d10b1260e02292ff0521249638e82e3056d10a641888c50851243603182e3266523ee37891e112d504760b9811d250d0e3e1c792c6838f05b40fe81c691ef01bc997475f8f561ba206bc75f01ad2276456883c90531ab446b892c904f05cc91946eb866e1ba208dc68d0bcd046608d80070231060e34785e282d74b4497a400d8d0a02fa002c00d0a7e00140b5818300ee4bdc7d34183860a3eca0b5cfaf000a05ac3c4807726d63eda0b5d3bf0009035e06b8338801b3e9c0068005277e05ac7d7800500ee4b84996416b9f5a16647d9411589e6146a002cfa7000a003408a85ad1f623ef430d87e71f7104562d28faa814f0f3c2464005814e00347d780050dd604547758ef51de63bc49b893610b463bbc2ad868502d605647588e8e82d71bc4477896b1d1e05ac4a291ab24a2151c05680751da223dc31d8eed0fca3bea0b5c78b25363bdc170835b1dfa2f2477641158dd60014053800d1f5e22742d78fa50ab63eb40c18115027a4de47d9878b1f6a0d6c41383ba822b156c9b8852524de23e448088fb257605ac7d9855b24de23ec95d88f923f201a49b8878b10520564486811b022a0dac001924721260d6c1da490d82b2156c93782291202228c034890d1ec606ec0dc8b8b057611c4492490d96621f947b1863b1f7520a693788f923f23eac4b5882882d708a4451806904ea01d4056937913aa05ac08a80cd10531fdc762416ba3f201a413a825b03de07c4943816b081e0aec088882b10523ad40218e92905325ac01d8f288307060c7d9926f1202228c9b88fa900d2243447b8f80830749bc47d92bb12021494034827500ea087c0569379105227541708183130532d628983b89793144c1dd490d8de20b843a28947128a47e4486896b00ea087c0568982913b168c7d846eb9da63e9400280a726e21bac44e49d580ea02b475d80cd022a096c0f7928702d63cbc01d8838924b0dac1dc46eb9f5e00342ad892513aa1984006855b1f5a4e4c7b1926f1f7a23f448f87df0fd63eec3758fb893ab01d405693791f5a149493788f911f64aec03482751d32033408a825b03de4a1c0b593691e0d24f62528256924b003410e822300d219842ad8fad1e0e4e4c7b1926f11fa103499584231f761f7c7de489d9f66001444e490d80d246ac92888f724de3e0a44ec00d0ab63eb47d4933f24dd00167d280051da51e6e21681f2816b01b447b4005801a165c05380051f6201e47d7879b016a24f49bc8fb300d23a64066896b007e)))) (q (q (ReplayFast.packedGroup 6 0xba6e2cdc505ce0b846da4dc59b6e0b746e04d6f800a0b5c6c98da305ce10d66c48dc91b1d001600282230452371421a827d29a6358221ac4351add3716039807700f237146b7c2d71b1e35bc6e48d889b8b1a3c6e24005800a363a6e2d4c70bd110d62538de0800b0b5c6e48005048208fc6c0807503de07b421a84311b1237146b74dc9809a370a6e2c68f0d2235dc6b687f90ca935de34786910b3216b432a4005800a01246c7804b009e0b5c2e3815d018e16a46b04d6d8e0242526b0cd611b4135563d9840a800b06c416b8d551ada363c49a8d77018a02b400285c69b77090412194dc800b1a3c34885a50b46534c2c6865704fa35bc0024db98482090c37086e3005d35de03c8d8f126a35540c14d6f9b160b746d14d6d85ae370c6c74d559aaa05746c74d6b8fea203a6b0cd690c3a365a6aac5bd05ae031c05f855b0b5216ac2c9805d00e601dca5d8d6d1ad61c346e182a706ba35546ec8d770c3a37aa6aac2750e3a35846aa8dcb1b923b346b74d6b9ad636e430e8dbb05ba37aa6dccdb905ba37626b5cd7705ba35aa6e1c357284935b66e28dc30c3a35b28d8c711236153de383830b0ea153d6448923ea9e746b492645458ac61512a78c051020d53be347923b25b217a2a76c241048609f4042802ea9d74b842f35263a4c64932a74c68f048608fc09d838b0bc1539e1758201000153861c1807d25c25382a72c2db013d538e1b7872326015386347905b0bc1532e8ca8502a0b7021482d50978ad2425aa63c02100461caca6352678eba1cdc25684b10e02532c93387c9088124fe2b6893ea9bf080c31a8546a9bb1b4c36a802ea95f52bc6cb54db9042146aa6cd1ef0a6d535e29685e0a9ab1d743958782a9a70904121852b009e00ba6abc2410486354c9138d569b0f02346c354d1830e20aaa67c7ab101d53363d587a2a99709f4a6354c982562d7aa63c70109621a443ae86e90fde1f8c3d14d57806600e46ab4d758c42186c6ba5245a48a03a2a52c4a709624dc4a528057080d37863fa87ef101d37566ea856d0ac6375a6eacdd50af237826a9c0370066354aa49c0572925531633189bca9871f6c3ea880ea60701ac98154c1848208f402b81a6a97f10040d654bd8eba499aa5dc241047a069aa5cc7190e8952d603282e5296952de16f94b5841a0282a59c3db08322b22a58c7ed0fe6203aa56d4ad051d52be6cd85611b4552b644a884d265d52ae29b9261013d52a6a54805b009e34e2a54cd3f009a36e297dc62f081e01840fd92faa94f1cc4168464b8c961102a52c24104860a9c13d86d3005d528e26f8502a9431c6c92e549f8fce204aa4ec73d258f021496343f987f20a92a4dc2bd08e60c8aa4cc6972735525e8ef80512891079e0f081e7005d525611b869711ad524e200945e8f6f0cd41cb47af8f5e1edc374549181260532a47c4f70d4607a44a4548d89ee0754133548b8d46075c13454898d46075c4a4548789ee079413354858d2e51baa41c69728de52068fa86aca8ff1a5ca3791f50d5d51f644186b0a8f71ac40a4886390c624daa3cc70f214614f4a3bc10104b151d6130834d91061ab21a4c34d09260d22a39d18d232613b4a1482610eee04242f454718d4217a2a37c4c301c60932a36d1531cf2158c8b0546b89ae203a35ec69b0cea1af2a34c60b0cce189aa33c7652819519611887dd0885518e0cf8408a8c312eca08545f8e220aaaa2ec49d07d1516e3d2862682cb0764164816487331a842aa85e8872b0e642558394a8b31a840e8867d0cb1515e15e8442a8ab06c40848262a8a74d7c1c9545182120582a27c12b076551364bb8818a89703ec8ef544989ae0952455c0dd1155511e26b91df0b822042a22c0fb04a51cee39d82cea8871d94a1b54418c1e05faa1fc0c9287b13c41da543b891250e64108518a3bb13c48ee541989125062a1bc4cb10214ed626593b4a86b208c35f5433898a11ec28c543180fa0b32a17c329055e0dcaa16d30d0bc950ae3be942989da206aa13c4f1074e1452a12c70d054d462e278918a8dbf1b6436f542388620204907521b8212486aa10c7b308095076a0e8376915712fc455538b890e4e2a455c3bf089a0a141f188ab0699447e83c911f283f1c34152541d911622daa0dc4c9275150662648518a82f1c443868812a82b03ec8f954138746146a9c9c4cb10424e4a8c5c3a723155046194834aa81b135c40844978976503447085010932125c1a583e7115722fc455540d923a22f4a06540f81ba477a2abc5570bc950361a5849d07cd502e40f94098f66203aa03c7651025501615687b90885500e164928ea80320d448453ff89c220629fec45724a54fee24493daa7f3246c32053f788da14529fac82127e7131c9ee93d0a7e31df440d53ef8242036a9f6c3c3080d4fae385853ca7d31ee40d88442a7cf135440f880ea7cb1a0c9f1c81f2789231e4638886a7c31cdc1674915910224529efc70d05514f768ef835b10214f6e41080c8a7b3067c20353d785264f544028360a7ab0a4c2025391898e0e7c9c853d381f2477a213c2af084d4f4624480c8a79f1a6c33b86bea79b060420452438cee490a9e5c77d12a54f2641293c78d064f1634e86bea7871a749e0c6010d814efe45a88c8a77303f41b253b5904a20424a9c95310354ece412851aa7630efc157883d116a) (q (ReplayFast.packedGroup 6 0x1bcc4b04d7782ea1e7a492c0631249260e90f89829aeb1c1432e4d738e0a35c62c5853c9ad71cc418287509acf01d40b9821703e5358e47b92cf1f0135866a8813f1ab9356e2e18da49ab30f841484d53860e101a6a7c5f70bc5353620b82b89a97365c6d0855f1b3534ee37e80451a75250e03889429a93251c90f80450dfa49326a3c241048629d453b802e9a7b008c9384d3b8a6e47bc9264d399a66081c96088949a6b1bf499f4d338dfa3e12577caef1652062c59d4aef8326063458f4aed911e219c0e447018e664a52259c6f10a6d12c63ae87350f05055e0ab8d8e87f3014c57741579b4a00141fc8157096234e43f781570962001469c87f5094e203a258c15705ae129c6e18057096235ac6a344b18e020d5c3d982a482af0b5c34781571b9235242588d3515d912c616b8d491a6612c43dc87e30faa12cc6e1835700265292576cd3305ae35246f280051b0a37245768ded02ae1a3c3488d670ab612c469d8d531b7e34f417282031b0e374a6a4c73125c20e14011808124ce0b3a69ec05f1ab637e409f8f8d25b534ee6e180571abe004c96c8ded1af218746ed4d338d1e1ddc16b8dc902ae34cc69ac5910bcd34ce16b81571a652bb6576815b0b8616c2699c68f0eee17a2576cd6100aa17042d844b39b7e37e417287e31ba512c600284b10fea353a258c2d70966372400281571b0a1a442588d35010210ec95792d929de1a3c91b85e689630b5c259873102ae1a3c258930d059e0e142f444b18362129c25684b129861102259c0051b0a351416b8d3b1ab212cc6998aed1a7a34e416c8dc30c3a52a2576cd351a6635140ff8d3b0d1e12b425886910fc619642238d4d084618dc1168bf4896700146ac8d351a7636146a282d709661a3c25684b10d22359469c87e30cb2111c6a684230c6e352c57694c71a921df467d81370735352e0028d851a8a01646a54d59800a0b5c6ac8d631a72359602b8dc29ac700146c28d450fc608646b18d651a9734fc3f7861b1a953596120823d00b211ac0d24d638d1e1a4411f920f03e2020c32a4d59800a0b5c2538d591abe378469c4d5f80b6370a6acc0051a7e00146c28d5e9a8f001416b84a7096234e4203835726e10fe66d28d590e1a0b5c1ab8d4707f236146e1805b00ae358c6eb8d751bdd358e6b18d7b0c3635ca6b1c61d0c3e37726afcd450c3a34ca6accd5929f9055ea70807d02ad35660028dc11ac635c4009807d1abe359409e813f1ac235626b2c2d71b0a351c0028dc11aca360c6b18deb1ae202146f186350ada36f401b820300c24c526b8c2d71b0a351c0028dc11aca360c6b18dbd006e37ac10180610d1e1a449768df70cb235c46bb8847013a156c2b689731bc535de31b820300c20b5c928885510ce4bcc6f1905b261a0dac1c1840f1abe4c940e44d71800a37046b1813d1aee357c09f81431ab217046f44d6584821a3c348823f010210ec21891f70caa07da0abc1571aed358e1748d889a8f00146b18d47212a53e26a3cd3d284a351a6b1c0051bea361416b8dc306ae015c02980130062016c9708db5212234dc0028df505ae358c6b2805f1ae237ac6e88d591bb215e410680cd027e02747c888471bc621549a4905a9ae30bac6b88dcd0c3a373a6dacdf505ae004c9708dba9b0b001416b84a7096236146db8db50e1a370c1ab8057054a101c3f68df529c2371a6fad4bb1a8e34ec1708d3c9b8f36146da82d71b86004c34794ea9acb374c1758df49ac735941758d629b6b36dc6c2800505ae1a3c69c94e11b8e34f4a128db51a8d371e6c282d7000a36dc69c94e10d1e371c6da94f89b8f361416b80051b6e34e4a70868f212a36d66e485950bc534e66da8d391a760b6469e4db79b0a00146db92490ff2371a924c2d7094e1c341ab83f91792203a6e3c2d70d1e3704a7094eb0d1e49246e04d61847a090c6b04db785ae36dc0098dc31b0a001434787f91b82021403e85e29b6f361400282d7094e36dc6e38dc306ae014c1fc880f0a26534e1d9812b02c1371e3fc82d7000a37049708d851b771a3ca7085e69b6f36143858db71b7537066e394d31a8d36de07b85c69b0b53742ff8db729fa0b5c6c2870d1b860d5c02b8dc10ff21fb4a524dc185ae090c12092271b2e368c6b482eb1b260fe43108daa9b0b53f4a7d94fd05ae36126dbd4fd05ae004c6e18dc09b0b1fe46db4d5f9aca0ba46af4d839b0a0ba46c154fd800a34daa6ec0051a6e0b5ca7e870d1b860d5c02b82a5077611f425384b1080e1fb46c982eb1b4552eea5d94dca9fb0b5c6e0d4fb0ff2169c6dbcdc91b6b36dc17282df1b6936de6e082db1b6d53ee6c482e91b4553e66e882e91b6d425617590949b8f53e46e382db1b7953e617182e91b6953766e882e31b81534e69d82dd1a7152ee17582df1b8d509617382eb1a7142566a382e51b79372e0ee822e9b931cc49624d77848608fc1c1813a9adf085c05f4d6186b6041a577c70d06ba0a9a21acae3032628fa002cd6f000a01d416b823f086a09f421d873129a64b146cb85ad1aee36849b3861d1ad100166b78d8f15de001416b8d61086b10d46c54d619b92012c12084a7047a12b425880770e6223cc22087d5080a06b2577c00505ae12b42588d6f086a362c13e80770e62534c47984410fc2358221ac0051b260b5c16c843495db09041218aed15de) (ReplayFast.packedGroup 6 0x1782adec0730186005409d55bb8c221a4aadcc4ed25e20714aa755b789d25662adad5b505ca0b7c7d255b59c420b6470f55b3ab660b8416f8e2eab673f2c1758e20a0632a3c54593d4a05f40bc8188785205956c61f784b4ab5f17c40a54ef589c610641b68ef4ab5b19f439d5067a1be39341729066ab570f1c20255a98cfa08c2ad3c74f0641569604a8d2cab471ee440e55a189de1462aa2c10f29f61df4aa28888ab3f01ec90b5597865e0e443b981090eee565c130559d80ee23ca8c8d19126cd566e2ad8744ab331df4a7d9597a32250a2acac3330dd24f54162843eab271d943ca55918cde08528dfc667237d563e3e781e90881562e9f0958aa8634f84900943128e156369aa86568e771cec90082cd0102196aac5d20128621792ac4cfd529c238daac3d58708ba114c65b558797ee11445e555858126025c6005583878a05cc20155818a0e141425e9563975a114c6264dd9a36e3762a0ec77d2839376624195772b0255ec270813d0a0a237c8c9918d1bb2558c62683c309ea54cc9bc8c14aac746348c992f118b255243508c151bee425412f94731b263f5c0d8842321720eec9ecc23105fa3f026ecd5772af6138428288e110f21344ab18dd907861ecc2034dd9aaee55ec270850511c221e4ab188df231a464cac084d10f664f64409840719c21dbc3b483c725e2546467587810aa6552435085e91bb255f2ac0d57b09c2141446f958118761df46f2558189c21414470887911be46349b3955eaaff1144651557d9bf231d2abdc4bd097630c2abcc135233155de3d991ceaaeb4d0412355738d4225ca3e8c7330fa14f6607184bb09a221e448e956327b155c62e694b92175155e3c0802f2662155aab7c3370ec555b60718e9caad70a64201556985321022ab3c283080955963b78812aac70604ab0c6990495557e6fc8ccea7b3204c204876527b155762558366aab70684201555989fe3e1425e8c30aaaf01cc03d822c844308844a45555866a12d2aa9c54b0bc9554684a954fa322097a9bcd09526f2097aaa6c2830811552e1409514a43750a490d8260aa93075c6bd4333866612d214fc4cd053e1ed4202535d83a64d72aa3c0730185551645a8378a523041412c51cba396222209ac135252154f646188b1055e1144a9e554380ea030aaa0c3bd11a14cc609b93308cf719ec118552582665492a3bc1a328ed54fe456887caa7b109c24e8370aa7754643748329158d54e604082d0aa6f066c0d1802eaa6b4724282553383aa35eaa98d1950a0954be8ca8260aa5b137426f8c80a79719e49e554c1880e1014a6084b4aa5746ac15a5529980607145de5527895e12942025525825a00baa91c949238e07caa90cbf71a5206ec648551f878e1e8aa8ec405080e546e02b82a6aa332a9c55586e8aa2f33842298bd8aa2b0f140175513833600baa88c4b5064e0d2a375d1d30dd612d2a87cbad23ca3052a86c4df09b63242a85c0531e0954268e48506aa0f3b5ca82ccbd1a06348ca189503855e3efaa80ce9d1fba050476b54ff828a3a72a7ec3c7096953ee0878260a9f3532c8f254efa4a24bd2a76c4cd07da4162a75d02b0b82095aa71c2570b823f72a70c0770599537624e8372a98f0eec7f554c381b20ce2a5dd1ad267152e62fb85caa96f134c0828364a96b237c27f54ad89ee12d2a54c1b1045d52961998762a8b303749ec4eeb80a63baaa1dc1c504bd50962a785e4a847117428353f18dd24f54165843ea7bb0d8c1b3832f07714f661418348a7ab1f243e686e8a797152c32d41c780da071a9dbc4eb2795418e17a90629ad716ac6b54d638e52358a9cdc06929c54e3e03194b6a71b15b4a5a5375807a52b283bc73d20ed4c5e035931691f7159c47d506585f2419275ec5611d794a7600a929ca6cf13ac9f84ddb89e6376a9b1c6ef2971356637d8d588a8b01942a253498c1e516299fc4cb28754cde26793d8a65f13549ee532589824e6a979c033265d48a61709228a15313349ea490d8b062432146c041051942663829098a137018c854479b807a426a11dc1790f3505c611d8170878309e41e048d58a4e2352469c52711a516ee29385ba9173149c45c52b383fa4aca978c4e727193e3634e8f8c9b7713446dd52ed808a426a6e4c2ff1b914b3e0389336a5831cbc97852978432508a94ac07526cd41861839060a3c3020c8f0435980a20d62491c06f1245475627993049beb08f48ea4d7b8d4a37d26bbc70d1af50fc61f88d76a4e314b4a764eef80b63bba933c31126c525ce0428972a493016c94b5237847a135c409876f0ed21a4c30686e8a3df13b48c9918d23dd47de2799488a3df425412f87b90362196284ac4ed1031424615e928e9f1b17e42f34f85897613fa6fcc69928dd37de8c9918d04be106c40c4df589f204e41374defa71e171a6f6c92b0d5937ae34b86ac9bd307a49db451f8a3e097a6f2d18d1035378e22885069bc306ec12f4ddd8cd21ac26edc3ad0a35233e357887312561ddc8c988cf1bb304241304dd7a39e1dd42e685cb06c61c3c02d92209ba71a946e8c1292331373e3568dcd88c220626e3c663237d370627a93749b7f13849e54dbd83aa13dc21e4dbb8f6620326dbc4cb09e650ea6dac5f90b95369602c93ea9b0f1dd44084d8580ee0bf40614d83809a0c246e14d7b80a60d741554d79806e))) (q (ReplayFast.packedGroup 6 0x5614917567581ae13c4b3056738316380ab30c4d108fa50e23dbc7b72ce6376464b8d232aee376467391b718a6038c2418e9f2ad359846fc47b7ace6376464b8d230f6e11fc6ec8b09027a46dcabb966509a2035c3d988132ad21dbc2e092932b7234bcaea86a12ace179a3dbd1b7027a55dc06b87b30906256cb3583bb09521edab39c0d72ce313c499f496daaaa25b2b37c4bb068d354e6a9840aacdb1a948e1566782721a948e195672ccd59ae268960b102553c62038057080925b6a78896cacd3582c40656679af61a942f486930ca225a2b32c0290036041ab31c8f3020e090c25a555b8532556ab30c4e71bee21dab2fc4ed04bd59769758df8acb701246c2565989da0982ac3d58707763f5ab2bcdf711bd561eac38d2317fa115465e56558b821792a82d5050735594e3448640aca30cd407880daac9f136c27f564d8e0e1c0c204558d8d425632b25c1bd03723272b24c77702120e529b4c14726d2098aa16d42d0729500e0f294028543068c1508408ac6f58dc6915647a34a206ab21c33501b55906420878e918f231c212562d8f862072ab5c3c30f6a1eb49f855678efe1e0437454d9a31a5364a81c777285153662728239232646341309363021223441938396a98307940ef802ea6c7139c84a842104bd256e0288053081123ce2578335020e0144ab547b7a526041c00e833511e61eda06bc0d708d6256a917c03710263f9c2e185c10df63f647ee857529b20a42717ce2f1c420b7470f495b81ae1204ab3950309a255dc06b83cf027a0ec43d98fe7245e477c74e880f10261f7c3fa876f1fd23f843cc86ef0f52256c4a393632c5a388a9b1c0c729c2156c9b19361249d48beabb80d7027a559c1d895030f663f9c1e794090fee1f7c3fa8fdf1fd23f843cc86ef0f5225644ad9251128e581471195e7245e160ca60809326c5581606395c50ab6017403c92db1fb548beb028be487f70feca3540d981b248bab16d5e701c62eb40498c22abf75714024801d020d579e5ec80931945540e06b9577027a376423f83b12a05559e23e80d6a98313acb205477899e51da41ec60f0d25035eabb962d2bce20f4267813d0f66204c1db95fb289246dc8ef94971fae36340cd80dd01ae530427595170652590c25d96452ace2382b21cb0d1612348c3be96371fca1a8c3ae87830e6a04d42e085e2aa2f545c67354c1878613dca60564197fa589eb0d9644ac1f583c46f55fb907a133c3d988130eca04f4b169577076e579c11e8ccf1a06376427084bb2c8a2f94470891d2c4e57ec67e56278786589aabcc6a5238655e2af3c13d107a58b48ef80dd2aee133cb2084eb2c860ca41db95e70f6612ecb2288e11b1a559ab22c4bb0a09590eb2084eb2aee566463a5641827a20f4b169577047a333c6408d0309da376425d850517ca237ca4b9193231a09846f09429021234243bb94710a96155468380c1012a19bc85c8e2cac5b2084b164371a32622c4131837103620ab421e563f8bee25cab1ec887011e084aa89c4cf047a46dc6fa929d2a2558ee1748290aa27544c74b56398f4a0604a34558f89ee563ab1bcbfd1a5e1f0c97886670c1606f49fc496d8e2225b4201563599022f948f28cfcac67143476b537989da464c8c693788e23100c3888406ac6313dc21f562789ee589ab17c08303e552b61e194acaacf2474ab38830ac47588ca7d562d907a58ae3d9946aac530604a245627880a12d41418327068d5896333851ea83b043ca0e94faac47222c24f560b880a1c34a8e555f910e023c107554d81ae12d2723d369028d20f6abb813d0f66134441e8c3118760ca4b098c531bb255ec26e850511c224741db8fd72ac60f0c2028283280e0d1a41ec4d10f6608dcb09955f2c46130c07183292a9a391c1de88130eca0d2c456960b09ba20f2b11d6132aee557c6739621897a587e26e961d8a0a586e72588deaabf584c68184bd2abe5866470961789c21412b0ac3b71d39584e4109408aabf55dc43c955eac23463484a540989a25022a9fd53f0695583e2758de4aad30684ab4560d80f607b2aa6c4c310ee229c123954d0689391e2618405080e0a0c0c08e46aacf0ef4ab383449c8f391c123554d83025532b05c3bd078623442718d22ab4b56945fe5609a516004c949560789d61df41bb5605812632aab01c6a523653b3e0848eceac03210c4bd4e4ba31a4d9a416c82d0141391ea9f83449c73391c71c82e71c9557fe63a80e3182956cead98e251f820b8c7fa55fd846608ac33e81f6abf7114c7eb55efa65e3faa1fdc3fb289121c64388214aa0f1a64af75505a61a17a2a81cd23197a340ca8295072a06043c1668c972bf3074c9bd55f782120522afad1df06b6204aaf9c4e51bed57c634c84bd2bdf062c12555ed85ba3f02479c78111e60e42af5c1d9280557a6655959918cd579e6819599192d57960c59468abc7006c01681a6abc313cc28c55df8e6e1e0a1aec35d080955463dc81b12aa157761579544abb71df461d55d9826a4deaaebc54d0bc9575630687c70f5a547a28fc60b0a3d553e276954f2851574e7ea84191ffd574633e865aab9f1584736559789da565aae6c94900f64662ae5c0bf2b8a012c12c55c99f7e3b5c1b78fe4ab8f08fc1358266ab8b012405f55c3826a099aac1d58300ea07b277ac4111de957062a595bf8d42) (q (ReplayFast.packedGroup 6 0x59fe0d887b90eee4762b3dc777073556ae23a909128ae128ca82c7cd2c1140c64109030a7ef0e8c27884cb27ed40c676784cb2062504c6115031aa763b3c265941318ce13b476784cb2a76504c6338df90996203c3d288110eca038c06b8cb1098613c443b887d10f6464c8c688ad117e596412f834b02120c9c24e819307ce40c465b937d0836330c40e86a10eee5412818d19304be06c4b2c8109099620443b78769101e2a3c54587ab2c1240c4ab382cb23b154ee9018ece9187230c4688425064e0ab41c8541389e2504a767cecf2a7631d4adb8cceaa7754ec76795ab190259ec61d567d8ede1ec4405567b9a06137c2619636ab5754ec7678329027a0edcad5941d18295826408880f0ed21dbc3af55ab827a363419480d701c63a74b048ed7021e322c64b952d2b56238444e8f84aa773b3ca9d8c152ab630eaa9dcecf01ae54ecaffcc8b19ea556e194941d89d25072a9dd5ff2cf637e441080e3046e3b3c64084ed2ab621dc65584cb10221dbc3b4880f19022b0c3d5953b09da464c12f81b1231a112484a8df70f7233f41628442acf737e4265882110f622fc43e88ad01c6130c408880f0eca1e941a5849d2c77064c1f34ecfac76333c7678ce709ba035c66c8c312cf31304b3bc5052ceb2384b31c87928752276aad889cacaf038cad5489d81c6130c11b889d048d58ee76780d72c76311468b8cf50986587ab1dcecf097e58ec61d961f18a558ee25f95ff1a061384b1bc50511c221e46fc55ff81c60ca427595feac57392c43b55ffab5625d49b3489d87b20f4c44e8344aab712fcaad4ecf9d9e57fc6514ecf9d9e57fc6115611917e2192767c4f301ae038caff8cb119560ca4275877d2b5622cc767560589d6139c67e55ff890e57fa767cecf06ed57fe41095fb89965782af6c765102156ae261823710f22474418824707aa0d12ac3d19526f9560e15e91d8a6cb01c49b292cea8a713d415e83a308da560c445897b212a50a43dc877728a5560e23683a309da596412f81090362560c6e055859916112c6485583895e4242ac0cce10896339aab4c44f08b2348a1c6c3c9212103661c680d8aac7138c3be93acaab721dc43e88d1115a556624e83d1068949fe27387c324fe4bc2aaac70705510dee1bd935e9d8f3b1c9529078aa4f464cb2c5517a5d659621bcd193231a4de4257921a86eb0de424c8374a9fb1f3c0ee930b20b65742a1dc4c10d32064c12553cd90f22384b27521b89da486a9bec4e5287547a63dc93fea28321e41254f7f85d2450277bc05b1ded376643d8bc9917e0f8a27fc4ff238a0f924b6c8bf110d0df61be8d1108b62fda1bec455089a2fba160c2c11a22115c69142c1889a114468b429ba3d20f9a14cc36506c2014c7bf40d7858211ac268829901ae0b0427a83c3047a12d4a2492e923a646dc4b69091057a10fcb1587b3080a0a6c3e787c90f9a2f2469e837d26b52f263e793d50fba2c7450386671fbd1edeaf68ff485330b0423580d705820f0c26887b712da42443d98407080a0a64905496daaee0b044afc3c30f6659aa3dbc13d2aee035c26882c1078613d43db895f23ba4244aad8dd903b2073c5868b09245e00bc6a8955492bf04f4abb80d709a20b041e184f50f6e5984abb813d077637649178e9c8f6f1edc0839663048625b23dbc05300a2100a160c0d724061ecc16091df2cea134406b9577079e04f4407895f0f6e1fd43fb87df09022f2474e8fe71fc23f7c7f495ff245e1bbc3cc871909da55643d488df12b2464c8c6925104c2097ca148109021a18dc3bb83950a924c347ed47b7aaee59d416091df0f6e134406b813d1d3e561c7eb95ff09da48bcaac88df232646341309429021204fc3bb8e2506120bf4a93840509520e6a917cce701c6314a4afc4d110261d94abb96750582477c3db84492a2e257cabd950d2ac6560491780e311c20d2443c8283279a091a4afd5772cea1edca8b82c123be325c62995691a45256e6fb883b90ee37e2160c2c12892066ca4b87b709a2035cabb87b3102603c43b787690b82257ca86883b19c22bcc57b8bf719225914017855711be34f48c995d51bc234a241dc95f2a1a13443d988130b861704abb9675107612043db895b1ff6141c7f88fed11be464c8c6937d0be2186c9788c9b1fe619e464e537d9fae1edc26885f104c2148c085810d0286389418495831f523da4139804525da06fc9be495f89a20b043d988130ed21dbc07894490336525c41d96750f6e035c5868b092c6e00bcaea82bf1a7a559c3a487cb0aa61cfa4add50d2a2e114cb229657177923ce64b8bfd0372348a1c4d61111bd0b0609e95772cca20ec06e96750f6e134406b87b30902204c4ad88f30ede1da42e085c3020e4a4c00e8025004e090c0f6895f071253f437482c12ace0e6a1c4c765095213641c4840505060c2c91783492a2e3fc47fc87891fe948be453891d23262384ac08c9717fa4794691495f89020b5c09e8fe71fae3f747ec8ed71ece1be40a180671c4603042ad874f1fc235347df82c105ee56ac374483bacea1edcabb813d245e13441e787b328d6204c1fc83bb2b0e3e9c7f387f50fee1f7c37d8fe11fbe3fa43cc87a912b2257c928883b2c0a388c01b963aa45f04f4abb87b72bf659d426883cf0f66204c40783bb2b0e0fe42e085c31c461fd43fb8fa70b72) (ReplayFast.packedGroup 6 0x23cead28709052e57bc06b963511e65a0625c84bb19b123ce06b9691057a5a044795691a8924bf40b99685879257fab3fd4972a4923ce27a823d09ae474c53788f2ac6b51ac3d587b109ea08f426b95f9a3a6599aad5c4af2d151c9e3918727102d5696384829709fa04f4941d2831fd555a63e3860d0ca9551609a95f9005d4be60c694688fb30ca425f8830822b132408a4709852e4be438487d909162c24586940d01ae50768ef9449292e35dc0cb941c91e7122c26b95ab2c1254143a48801043651223eccc9701ae345ca358bfd031a512497e801f02e605d40bb95452bfe348c479956923ca3da444387d90fe2023c7bb820f0f8656949578d2eabff11d48485545a3be325c09e8d032516043c76b9283a65e0eda384c29725061c22a8cc18107cd1c26a3584d72826121ca0d95ff2892065c06b940d23be35dca4b96050e122b0c563941d89ae03c4b1a4709a892065ca4b91df01ae50346bb946b0f561c2426b876901e259fca0e954506520ab45558aa72a3200bc3a480a9064159fe5358a6f2c6b582401796118e9202a41638320abff1e94aa695ff2c2233f46678be52c6a12fc0c6844f110a22f41f35611aa9a57fcb0284870f4a59fc63a8bbd192212fc194818d089e0f9c6c89610acff5074a7d8493065222145ec8ce1117a063422783e6abff12741df8c91283a33f2aa6c0d72bfe336297ed449292e06aa97ccd87052e11b4584940d28d61c2411e87ab2a9a599c97e41798f3e05e497c52fd81ae345c69183bf09ce339c25f8765027a340c1db832923be363497e554d88da2c2411e940d28d61c243d584d701ae599c5848b0d027a0edcb0484750e920b14191831d009a0aaa236d40d28d6135c11e84f32bc2477ca24851b08da0fc41d183a92a99595e084967eaaa313d415e84ed2122554421f52fd81ba4bf2acac91d10620f5c1a354cf8d4a08f48e98df5238e55e26c3c4d51b0d474622c95092649256e26a94ce90774654b27475f89aa12d214dc4c1053650ea1f4c10f1ab90a66013802102750a5e14b83e9053232f49018c6709da565214cc83b01ae0cbc1cf84d50eea0a648e7429787d220ecb4a96912cae035c4ad8c451916345c68884ed097a141406b95b91a3a13b456f8ae309aa0cbc46f9193231a097c8f29095285206c45f787b90eee57443ba91cf052e1d8c2a9875e92b7595c8e884b912b6112cb42887911c25a6ab42d43b1899256e25c84e10a06237c8c9918d12b64f6627084b927b14746b2b839d01ae314c64b8d23098213b48e8968509163f5c6fb96a390ee50ea8e8c4d501ba1dd48e8565789aa565c64b8a6f14d6035c645969d073a0cbc6e084f508ea363c7eb84b508b20f241e58bbd2662559c3a69656ad4306041f154f989da53e2b4fc3cb087d565e1ce82bd09ea565a1f2c3bf07c95a761ce82bd09ea1dcab23c4e12c8d5a6eb0b8d2289ff138427f5691a4060fa290dd193231a486aaf4c1b11af54f6e3bb881487d30fa49ed8cab09d657a29edc3e91076035cb488c451876305427594fb2326237c9ed8c532d3312e4282569190760fa406b9691191633d427494fb2326237ca938d172d2f12f4282569190760fa426096912d2a58746815695a7b620eaa98d53129f55a4e46f8504ad234f6c2759679192e53eca9dd66311094f6e1d4848727b50fa6a9d83e9195632f42759595984612f406b967719610fa6a9d80d707d25814aca8c3b19ea33f468184bd08964f62b07c4b92c1e1412b46d57106cd5656b4683e92c0a565227fc3bf089613fab47c18d1e415a36a9d80d718a6345cb43d62b28755a0e0d48f0c87d354ec06b83e9187633d4681967b897a5876b3a9616ac3321e4b0c43e9aa7620ec1f484eb2b2b035c9498c45097a5872949c4eb2cf50fa627b823f09aa474c23a80d718a6345c58684c10eea473c3d287ab0f625654a1d8193077a12bc1e4887b117e0fa4141929306cd59ee25c961cacbb11649a09324acaf0a540588324ac6f09ec13e831cab871a144b95581904255f62388516aa7720eca93c4c71042361a14dc1930535543e0d4818b1e194a4e08180f32982570a8edc4f323b540c60de927e9d9f0f24220483b907630c46518ecf2062480c63a8ce709c2035c66c84c1252656049ecd6750a054d96a9388dea5270af4b408ce6a06320ec6518ecf09962084a09483b9d9e035c818883b1846311462984bf2a76305426f850511be464c8c6895b982a137c84a96592852097c3dc81090eee06c4ac18c4d089656e4a87842318b2122c33e93d91fad20ee81884c3107632f4a9d8c6709be58da41dd031107654ec4ad84c32a1a58da4adcd23192e035c26180e32d0a1394245895b01c6035c6c98e9f2cba5a1a44ec52526c920eea9d8ecf107613d415e84c3113a4a4c26f850511be2384b2b83272d154a4e26184e10a0a238443c957c913b035cb41483ba06254ec7678c9701ae345c27a82bd01c6130c09e847509da4a4c44e83272d1620ea949cd1703263a7c27a82471e1a21dc028918d26f24a4ca1484af2cf55a2e8c9918d2cb250a4084967aad1315b43948962ad0f139412f937d036234bc350867d0d2608bc307805103595a1664b8d171a462ff48f28189110a21e4123489d81c608dc44e563f870a17a4b1f85e6ad07322cb40c4e1232e141408488df2326463412f90952852))))) (q (q (q (ReplayFast.packedGroup 6 0x32ae4b688db275621949e88cb7077e374463384ed098255341be967f1796519c278812b1186132cad2486591b625b46e893ab075a0e9c42196052a9a21946558c4d186230ecaed84bf276132ae46d896d1ba24eac1d683a72c0a210c4328cab19fa333c226828509964e1c244908a9957236c4b68dd127560eb41d39605108621943be8cab19c211341df82af084e33ac244867d0e763f02655c4cb0efa1304b028285065220443b283471bca229a432d54d1846328c6558cb709820ca43be83bf275a1f644328cc312ea22cc45f881d06e61ee420c84890cfa1ff43d2963a908758141be8843182a313461895a11875210eb3f88432d223202421c4c12a9a1df4b4a884319c25a6e4608bd8908713041428329286e1d941a388af108650eab4acc7527623242b48cbe5118233f2b3fcc67194632acad08cb6a887130ca834157a886055a88fc28520f125b646d8179170a2d8c88f896d089a116c5c68b3323f713bc99f496d82f22d545c2967f2d222e341df969509e247ea460c3bf031225b446382db11815a560bc8b8d16c62dec3be82af084e231c5cc8b330cfa122439d90c0ad235074b3fc17916aa2d145b18b8527562e34b3f839f09e22dbc142896d267e2cca6ecc1931bb250ea4b6c3bf098206248f2896d07c559fe6c383b4918f13b40dc88c6a23f236c0bc8b63170a1a9488f844d08b62e348d98b32a23f1a9446d911f240605e45c280c909e62d8c5bd877d09d611c45c683bf2cfd447e35288db223e480c0bc8b85171a0efc27384f316c62dec3be967f855e0dd288fd20311b6447c1da48db890e236ab33c77d1ee5374635284f31ba1569645d95a491b7236c06455a589820624ad283e6918f231c8f255fba4025742ad0c77d04720efc27387d9065225d4442966691b7121c0bc83af2bf62d5411c83a916de0e8c5bd832909d61df45c284bf2b422e341df849f11b620c4445897d2ccf22cc40e83730846097aa8cd46b28921e94a8c55a189965682afdc4872bf5592e1df87d8ac6b07641648442aa534a949c1825886fb0df46588bcb089e32da191c2c506455486a9495209a7300e469c557d853255f4374535f88ea0af49af8dc0ac1b020490855f98e922002af7c0372d1157b6ac0960caa53592ca9442c1858232dc658844b1979579e0ce8258abbb3a74711813f1dad5606012801f027555f669e8029027549f62ef85d90b5d20363b887b11019109e27387c32c5a49f4213424f8982093aab1d449032e59fca46555f850a32f2127c699049d553611b8239182922aea06944923be1d940c088aaaa230674b1a438d839e0e329dfd1a525e10dd64a491990362042421293bf06e954169f090dea9f70ca4ab154c7838a49fa948c4d3252105e66c38178a65f4cbc08a54679796319c0dc8cb6a87b139cb164f499e924f8479b536989d653ea917cc3b055e313288fc4c727513b1e3d2829a852f06340c98bac82f30a5c0bc813d09fa531a6fec4f506f10a5e0bc80d7052e345c6fe954d09e2035c658941917de024ca3593690f621eac688837d2abd37f606b8c451bfa2fbc0d4818b1e4137f606b8cd9099657b462284c301c637e443e88ad0696126443b91931b6e322c12f81b101ae336426595ed188a038c2618df910fa22b4a088cf509e232c40ab834b064e12d456f8ae32a0a37f2479c2851f790fc6a1e8518852f05e406b813d052e0fc465e83bb19ce0a14a33911e87e308f40bc80d709920fc4a3593870f621eaca0d8fbd050a2a9c6709581089a13c4a0c95e72a222f621f8c179194651aca0695810eca13c4a0d941907e10a5e0bc80d7027a0a5c47983bb19ce48bc1428ec691e70a5cabe84cb2756338422688f32b4b1e94407557d82f20a5c06b828509963ef49c3d387283e2032aafd55f191658a4460555fa8d62b7c11e9666aa9b04f41da81152a994da606b84c928d61eac3d88cb115be2b8c11e813d09de11c4abe94192bc20ed45f78c8b2b4a024c27684af07924da406e8259030248cca8281b104be221c04782110cde171c2fb8d1aa6d313bc06b8adf15c6559caaf936902120e6c1659608aabf2b7c57181b12a0954460c688c12cce31d2460c4e70372557a1f8c7a5097e132411e8cb717960efc227818d07ce2304456944923be0fc406e9510aabf557c12f55a5a3a64ba425a921d27e24d7c9478023005a1f3c0f75581899205e406b813d076a0454abe960528d64e1cac08ca3199e3384aee8c74ab035604ac2c2851f4d5606655955b18cd55f6277957c9bfb035c6888c4519b2132c6fc88772326038c14b813d101e1e7c1f88025002e007c0be81072b0236dc5f780bf0126062c6fe558181ae322c9be92891a39541626584712a0a58241658442a83b132c2779580a7630ca49d848f398623384384c3bf053505e616b8178892f12e41f341798e120a5cad288f302f257bc06b84e1052e51ac3d587b109ae08f4afc9585092e344466c8df711be591224bc0d7052e5034224845908962bdc579941d17ed05e614b88f32b4a1c247f5946b0f561ec426b84e1047a035c28388df23264634b4881790972125a0bccd1119164bc48f2825f212a34745f787b908461a8433e81790916487486f4497a8d650341ce87a50eca141c47088bd23be512406e818107ce125c1df8ce0ad23135c11e95f989f257e2b1ac10104a5) (q (ReplayFast.packedGroup 6 0x5bb6b6e853ca2e35b742ad91712dd7013c29e5171a2e21f6c3f090370ada407a8b8c7db1c6d232e46592e4a2c7156cb6e872d0ea139ee73d916322ce15a48b851638ada15fc8b14e7b9d0639ec2b28e749ebb3d74741820b1c313d7610682071eb9419e83382df05b2390a7b0c3d907b63d82b74c57922395b9eb738e830ac64562b73c55f0ada39aab72ca7d1502112c53c550b8616542aa72c03729c95b8e1aa8eeeaa170d54a8553278b564c9a935c72924d51f8e3ed87e31ffd5b86207959cadbf3ea47e082db1c495b4eb698e82a1f7440c30d90faadbb1f6cb3e56dbaa6a461ab6cc6631bd55b5e45993feadab1abc2309094ada742c4172913e96af2d5c04a8bbeada3158c10091670ca63e8ab67c1b909ca0d32b66c823101d4bae975825ea64b4c949758de0a0630efc81853b389964ecab65d3650a0d5b2622487fea86f2084a1b54678f66519ab63c791108224c23b1c7690ec54a06194928126cd5b16260824aad8701f4a535519aa321792b60c4eb1b9d57d626a95f49af30ba46bc538d806e4e3294ec23d2539203626a880c871b11cc1c6565b82b2596ab5fc4c92bc135660208d589bb7131c6ed549989825262b21c1312c8555be3bf956ea65b0b8c996489980e22262467c4ed119d534629194d0a7af13349eb4ecd80d63b3208ec07b02395af6335866d17f15aee2738cf6ad2b12f4b4a56b98d2a20ce41986acad6f1934b1d56b58cda19ac5e356b39cce15cc73e56b1880a428c20156af89860932b56c879245d5806b009186ad57128422056a9a5e23232b53c66b0cc62c3ab52cb0f15d656e4531569b8d0a19f42ac5695a6820932727c1991c9d5a4626f8de0acff1a8432b56418d1a17a2b1dc0830ab158b600e8013020d581644186aeabb7336cadc8ce4ab4b198c64a55199d761562a8ac58116bd4eb633593ac887710ec32a4a858cd62a1265fc66b0cc632fa9b0d16526c153fe25e9016a6c3399c9b08e7ca9bb130c12554ada4060ec2a33c4d1102522ce459897a9b9b3734357543189521284202542da40237a44b9541b89c2405aa02c6b11dba141a1b0c27b06c14fce2708872a20309f48805275898a49d29efc57b22a14ec611f94aca75b19b459753abaa6e0952917c4bd0499459691791570ac645921b0c27f06c14e469178e6726c31584737522f8ade15ec8a551018a5a1cf44b995d50dd13af60328ebc9c9f183c72750db8e061c1c20250818cda198c5fd505f8846436282bc4ef09e248027eec4d10f5e204a7b1c66d16413d26267954b080e101413d95369e4b09ec13e83209c7309ec71c4ea3908a0972746d37d1601396e07b802e9ca71c349b04e4f878a3d8a3dbc7b71f51391600a80130275390626684069c7b21e41264e3984fa0c6a6f2ced91fe2050474f496d92da3794751813f1c5537960a081431bfd32ae03c804d0185220e441825e92db3b7c74681451c010d361a6825e91b7336c5c39483188d23260368d4c918f231c46d88c905ba0ba471c48db918e0bac1708e38919338f41719056918f231c46482d905ca38e2464d0db05b6396a463d08120be0b7c72048c59fba53fc71148c39186430486582eb1c89230e4618e5305c2393a461c2e305be4402460c5590db2184245dc2d91f4d22de267823d23a6545425a48b391ba1aba455c0fb04ad22a6357888304c12196391886a9087137ca3a432388ee02dc3a48322903b04a4a454427803e004c0d6442582525232210d1c92c890df6a0888a926cd0dd68c9918d1162097c40e83730362501214bc4f71ba5098e0bc8263052e50545c24365ac8225e214bc2630992236c0bc836506fa0a5c9c88b8d077e2d8c22684e716f61df4157842717321a841ba8b55084210940dc93f3166510863be842086eb13cc1ba437d84c650541be4421918a232445e88b506e6124ca8c437d86ca098c0bc8b8d02f2236c5b188ab16dd0d96a0d8262852f03e41d6825923fe12ac1af836500ae4f7a131c8db12da3744aa693ab052e32c46458c451a2213b413193d1052e108466c896d1ba2553446d8cb1188a4eac6888c8b09da098c1be8bef23ca221443c884319ea13c4095832f07220ab446384912a0d210e8f28889116a1df415794dd118d10864b68dd12a9a0a5c46d8cb1188a4eac6888c8b09da098c21093d117dd108614b8c4512da3744aa688db19624eac6888c8b09da098c56f8ae323ca222445a85fb084233d4095942d0f02132cb0444218efa50ba131cdd119162b7c57183ad074e336467a84c30efa0abc1948373099622cc45b88b510f220c44458979288658b440e8bef1a3a1ee421084890cfa098c2fd9609100204243958eba852f21949e888432756230446d8865272231341df8c23089a30ecaed922f084e31640d4829728623cda421d3ab1182313446d8c23089a25b44328c31050a132c9c38843091241a2421cc31097e308c1428c4d077e11346e88c1509da55344218bad09e204ac0dc88c311760a5c1f148c190ca4f446f28cab10ca4eac4b68dd111b63c949c8837d11821df415781a9052e3d22792d3ab17ee21940c481a91e15230664088c117c9379643293d1195621949d5896d1ba2236c1be84cb270e06a414b8f251bca3382792c2851e493796b4d8c74995721949d5896d1ba2236c65584c727a232dc1df8c6706fa2f2c8f291932b49) (ReplayFast.packedGroup 6 0x3f5280ad0331fe60f6c7d84eb783621ee432d4e8ba06e403c30e8f209cfb56d4b6f4e6f9cde14b429586ad0d5e17ac2d894c52d4d39ce33186ac9cdf5a9c3564e6d8f723502230c4610d510c4618882a89bab50a44ca49818a5e26026a2c39f23d9260611f898090b713cc973478d83ae195a3aac85b022d001eae9878d000e35146ea852d0eaa15dc80a4dd58a56157c2b590069a8b1b6c369852b264e35142af8fd89a8b14b47ed4d43883245ba4c0c69f0d251e363c6902d000e260418b8fde8f1b350c295878c9a8714b480949818a5a404c2ad86db0da61d444c04d3f829e54624c0c52b205a1e362b090048e4b1c947454007a9ae001c2b696048eab14b429590008d6f45942b685830af2453230ac55f0ad639a2003d4d7000e34fc35b852d0abe15dc73887d51a823512003c6b7000e18bc6a294d68a430e94095935e800f39b473f8e731a7e185435b8b1d0d2a2604295852d272239f437c8dd50bd639bc6a185210b9e2334740892b12621c943cc89051082001c3ab87550f19001e49d890911f222e400385489ce739b4295852d272239f4296852f0d42173c32a4e6d8a5a34fc2af8e730c3634fa6a2c66b0cca2c726a0c52d0a5e3ada69fc52b1c4d1ade6a28d410abe15b42958e6d1a7e1adab82c5771ce135066a28e6d0a5a5c146a086b6ae0b3514b02c52b0a5a15e480054d78a5a14ac8a5d0052026158c7164d459a8a375435bc6b727893756296852b1baa399c737855d1ced3756296852b1baa15a42ba914a9bab14b429591510ac6457a6a2c52d0a5637546a244e589ca5812a5dc4f9233146b634e94d69b371a743494d4b8a5a14ac8d694bb1a96366c2ae9706a97752ec29786b72ba61ad434955d38a5a227cb7946b78a5e1adc34954bba35a14b480f97170abe5c1c81b51adae0a14b4295900f2002365c2b2970f2009227e296889f235a407c3f387f32036186c80951ad913e156c36d86d30ac6157ca5d90371c6e173c3f687f920a641443a88fff05ae0c441828fbd1faa574c02292e5235a4272a5dc89f0abe158c2ad86db0da6173c3f387f30fea38b481990351fe61c943a882d706220c147d88fc9008a01c420c94bb2139227e2ad86db0da614b4295900f20021d443f382d70b9e1fcc3fa900b201a40147f687990e4a15b471383051f8601c420c889f26715c66296852b2e3240042b39006ae3315742b99014ae2f14b4295900f0aba407ab81c18b1e29227e44f891f1eb939b6b81852d0a5639b2ae7c57b2b9d39b67368e630aca3992736c5710abe39b2b81c5792e055c5613b827910615c1eb838d9d2e1e40aab89c52d0a565c463a780bd0b695c16b8897050a561adc6cb91c2ae2314ac801570f8d6a470ab86c87b12261892b85c4e10a055c264e280d715c55316331866d0be6280405c94c4ae0f1ae46d986b323855c16295900e95d7298c8f28aeaae0714b4295857f0ada45229a9c42f26a55c0603b931aadff04fc04d56fd80be050c2c0809eadf70184b7d41cba35649440e59338a4c7019401b9262adf700dc10082e501415be6066813f262d5bde71c8a809f1f1a7c35f46f58dea3e3ab79d6f3205a40842b390128c6b18d47b68637203918d631a86331eed5bd6b7a8f0f0c363c72b7ac61f0c3a402a92ac16d24a95bceb7890230ad64042b78c57d0aca4052477c8ef25d95bbe2d2870512515bb611480c49adf01d46b74cab8b26057465556e9819a03a2b73c06b26695b76207862f1acd5b464a292510a8b1c6c2a256cd80ca00d410380a0a97f01c44a7540b8fe2146284fc057213d4db60ae80c6a6131df465452ef91460aea325d30d0c9625ca915c061040243c28bdc039248d45ce98980a087ef015c1fb41b5836a20aa8b8d07d266541ae031813f20d5459e9b6926aa2c74bbc1db49618dda25828acc05b297d44560198145013d43c62bd922aa1db1f2c32a50e789965b327d1c077009a0bdc0614fa18de2158494d4f5d8c661c943e24e8b80de18ec2a44e838e561d4273dc5130765393671782e905c63e9270ec4dd0a0a124c1bb4e198efa21ca6fdc4df202d37ce268940a9afb1a7c27989489ae706e48f2844f2c79358e16c8d628c9f01d402593088b9f1f6c8b1864f0b9e0c147ea45cf8fb61f842e7864f22c635cc6be82ff21ea15e47264d7da2c61f6c2e7864f0fc235ccb748e369ae7439c17f910a9123224484e464f8fb6173c8078d730fb61f843ea87e322c6173c32785791d160c5c8944d738fb61f843ea87e322c6173c30d864f85ae156c396915922f6193cb738e8322ce00e4b6886531f46105cb74934d29ee42c2327c3172239173e8b187d50fc21f6c2e7864f1ae643d417f911c9ae737cc2b28dfb1ae635f26fdce7b060a43b26b9cd750afe35cc02c861f1c3137ce87882ff2229193e2e787db20561f6c3f090370fb6193c2b2901e8c9f1f6c3f087d50b9e35f432791631be642c4185911c9be71f6c3f087d50b9e35f432791631be615fc7d7830b222937ce6ba87db0fc21f542e78d7d0c9e458c721830b1cad35f68bd91730afe35d4745464f8fb61f842e7855b0ca6193c7d08fa30afe35d470e464f8fc6105c3f1916305ae156cb6e87e10fb635d429e803100b23d749a645cfa2e21f543f087db0b9e35cc6f98dfb00b2187c6be45cf8ab645c42e7872d2dda004c2ac864f0d25))) (q (ReplayFast.packedGroup 6 0x1154a1f4029936a2a84b3280292e112a8635a84351542505450a869713b226d41b2852d2b824d1c2f28aa51492042433495d295d704ac2f24aa1acca26d455089c500512a86b3289b52e1203741b2852d0a562a84af185b095431ad421a83650a5a19849a385e502123754a4096af2ba62832519c92d0d5900a6265852d004614ac410946b0052504cae285b10fda16ca4dad66515ee2a844da8a332e12535c35a8435163a408435096a69467037435a84350a56505451986970986093443b887d099617148c988ad1a7e1d94a088ab9074e363c8e190032ce227eca0e8aeaa0070e9c35a8435024e1a8ca138167277608748b049b595ee2a84b3280dd0d6a10d433084cb296234fcb8489b5163a502c35a843506ca14b42958e2b200640448129023007212cc47694ef28f534fe06e86b5086a505451986970986093443c892d0d6a1ab421a4af78db61b4c0038af722de5b1c3a84af79a7e001c35a84352e122c7426494b115ed34fe00380231a7e5c2498793bcad8f1fcc9c556658a56171a69fc3650db6008c2958d3f0b8d578e0a785e4a817008ca0551f189e247c2ae9c4ed28e9502e98782548d6b0d9429693e328161ad435c85e0a977159c2c08e62a8170d948d690e709964f8c35991c3095a502a73ac1271bd139ae273887294e728bc5398ad0932b39ac4ca8e749c7b049ca5d49c58a5627124dec4df2c8926562b08e848bab137428243658db61b843c185d50a5a574c1b2452fad8e1ac21b2c52f086a17cc2ea83650cc21ddc3588931108214ac2e287650f2114be36d86e10f06175429783650cc21ddc296852b132a04ac2f185c70d3a037407d8435137a375634a8434937b20cca6286ad091e38f450649958eee0d9437086db0f061754297899509da578c21a8dd512f6222c46e89bd0d0a2c7446689b4937b19844c486b11bc22c7433c89bcabc714b4ae9c69d0bc60e2c6c791c29c7b38f449654c589da20caa57d2ef120117562fc86db0dc21e0c90184350bf617542f583650cc21ddc296852b0d6224ac8c68dd50bee53143f994d70fd2470c8e794af2cca4a5451980e31aa153166d991c2a52b14b4a398a4893a314ac08285c68a5f14b435281390bc50d963bb86e10db61e0c4e8852f24060d92739c6951ce5205641093a886cb4f8c21a852d0a5617dc2d885af0b8a171c3a0876501f6535ca2486a1252a0d946ea881528521ee453486350be64082297d203000e14b42978a6309da50a44bd897d111623a412f81b12cfe21fc58796a51542378427a964513f64cfc57e49d18dc21b6c3c1920327c610d400387770a5627445318a3309da50a434b887312ea17ac58e88790b8e574c06e96af1541274690193e3086a14b429585f70b625c4c09580b91a9e1a84af18695005a008c0f7852b0a5a16bc2d893e3086a39bc495918d13a24a843fa9037298a40aa4e8d42913a15c4e29597090eea1712b84c52b2cca171ab2ac4c90a29586626f9696a867112c25c883b90764df2962d691232a528a8f6c47528ad45868b089faa2df5c64296852b200640442b09022a2c319a458750698d2e402e25e8dfa9ae714ac8f6900e963b17cc2f689b495ef14b42958af728da1584586c56f1cc92bde296852b2292573c8b04871aa0e062c4384ac79dba140a53bc285142a52644ec4a738cc21a5c35588c3acc624b21fdc18d1ae500a61fd846d004600a4a06941502761b8436d852d0f0659548ef43fb9b0e50541da93d111860fec521c02d25f9230e011940d282a006ca358d87076a4f4405f81150db60b4426b852d005a14ac28b84ef155606ac12c85c11486230c96287ed0b61290e5398a7b14ee290cad08a7e95571ecc537c82128d51e36296852f0cfa1a8c3c64a3f850a41a248ad43b122a189a503c66f013208524e2c0fb0b8d10d621a8a3f289627148058aab02f210d451f94d710422c34270964511be1a943509193231a29bc58e825f04c24254a1493672d224bc40d881090f721ddc5638a0715ee40f627a84772b060de61dd8378a01710d443f8a3e88ab1a14b89443588aa2c3425e84350d325864125500789c25912547c02d003606b223cc3c316291156410826308aa2a3c803882108f1401e1e7970888ab208422a847d05ae13141e786d328665c2406484a9075a11963d9951c88ab11f416b84c5079e091436d802d0046006c50381a72e12509c168847d098a10d47868f0908aa0b8457b8f1727521f9c2324f6b89e6598221acf6b086a45ba23cc3af08f203227bac0fb04b13daeb148a3e962b1ecc571c4d1080d10d6b8f8ae30a5a19f43428b1d162a10d410f8f6b2e323dd480385610bf6408a803d01102ba3f6a7bac52b200605747ec4f6b8a5a14ac3f687e11eea18847b590010c76403221acae30d0a2c54296852b086a4004713856f113e401a21acae30d0a2c540c08621201651243d98434a0373fbc712856f1fe9402e296852b1c665c7480d4f758a5a14ac7ba900b2036158431d903d0fc2413ab8fc1812e12064ca248a3eae3b158c805571b857a515c3f08320ae2f20840bc56058bf61712ae9c52b0eea03f42e64ae3800e2c540c09449147e064c57184832e1202e411954d7847a470a9c8d1c9049511961e18465080d4b9e1e1846509de10f28f6c52d203e227c2b09040a2df062c503516589d620ca819ce3705b6) (q (ReplayFast.packedGroup 6 0xb433e802906f2464c270826102120d9429685fb0bc90de60038661003613843b9843514ee0d9453486950bda38646e786ad149a1f0c49b8a5711d213d4b22812b072e2922014c0070cc2156c3b9843514ee2c74358893711d200a41bc86db149100a63b98435000e19842ad8b1d0d6224ac49b88e9005a19f434080290db714ac003402986f2464c9b4801b00521b4e224850686f3401c00d4029a326006c8c281b1231a4ffc3dc8029154a2a54adc8a9b09ea47b41bc468180361dcc21a80070cc2156c58e86b1126e23a44de899d0a573a2c6c340238bca0424421401b803600b401180b90a5a14ac2ff8af68047006c4e28029005a2bf4003867d0d0610d458285ed119a24ac496918d10f24d9c9788ab515d200b423b8029145e001c6b9943b0fba2b447be83c304362c5200dc681086a00a434a89af005a006c582867d113d006e01489af13121e3452e84ed0d0210d434a823d005a0d9436d86d30a5a008c00d95b90cc62ba4a3a834d1b9e11dc084810f036218ec3dc8443156a404c80f95831df21fcc541800d25511e36014802d0f1a2c1434084350d2a198c356892b231a26824c4c681131210d2340c02d00524f8c3408d4b15f926260148a2f135e00b434b85f30d5e24ac8c6889f131229743c68b0513434bc4b018ae8931300a451786970be61abc4968879290a2a7c495918d23260d94296965926d2042455a85e90d421a3c58292f115d246f4539489f805217cc357892b231a14b444f8da12026470c3508b050d4a297427690950c760d3244fc029005a227c52e878d0cc62c1244fc4ed00520d942969193231a596412f9095021218dca388b048ee74f94016c02d086a4f8cb83802d086a0d948d6402d805a1dcc44f866d1395227e52187730cc2269444f89a1099e204c3b285f3131226a634a86ae931317cc4958931126e463442088e927fe1e5428387b90e825b2244fc89f0cda26224d2c7b3148526863b980290cda27d24c7c5f328091dce3b98029113e26bc0168a2f29ae17cc358892b23261a84352943e8ee71dcc44f802d131e262411e84e113a21ac44958937231a23a49b391810a0e59144d089a908b226748de89a493a327444ce89e189761a54904477389c227843b9964513b3239c46e947a8ee700b450a89d929ae17cc3b984e123261a843528aa51bc229224f0c4e1005a52044f08a1b125624dc8c688e927fe141425c8a11047a535c51389e70d4246f450087c313dd289e283918108ba289c53d91bd14fd289e1b2969d2aee2b2a508c50706ca272c8c0845d144e5a745084a1b8d2a1ab24e8c5eb13a127860168a1b29ae17cc358892b231a1a944f08abea903138434a946f8efa20ca6a0c6970d5a3b74940402d8052227c122802d0036069c6a089f5135e062c33694831e2a3c8454f8e8b8fd2473a6a0c245005a006c0d3852b28de198433696f50cc63a2c3e98d41140151f643c95f0a8f717cc358546f897a1a5c6c04397865e0e841cb54118972504275bd193231a461475b93fea87f00a44fa8a5d1c862c12a08c4590a0538f60c594dc93f71f3c8f6446188c24d9a44fd44b113d26063518e3c913f27ec21a889f1302156c00386870cc21a54356892b231a0d9429693671436502e350812b0bd1227e1228981005214b4016801b0a56069ca0589f503163c3c7888561113e3c5aa05c4bd13f6260400384350d2e19846c0c4e1241127ee6a58981805a008ca05843527c619fc33a89fb161e260453181ef03763604b878f78a81729dca0585fb14c627ec1b2852d005a008c2f085e50d4204ac0f78b0f157206ecb3349c58bf62712a05c52d06ca17fc2f2812b0212570434a93471256464c8c69659157d4d1e35686611cdd46b62f591aca52b0d9429685eb2b7d4a0625e970a9a730b9469c51618212572255fd367149927868c9852d13c213b4a398de10d422afa550d1912cb1088611095e094ef08fcb364a2189da3784334947c8ee724ac3584029aa4e00a2370c6970d6b13ac70c445589e20e7c3b9435f9fa6412c1b78ee681f303e41af40298d6a10d434a86e115421ad421a80290bd61154940934709961b4c016801b281624ac496918d10f2584c15581a514424d9c8b08821282628440c68a771e692a8635a8435005217ac22a86e125024d1c34b940b125a21e4550944313392a8635a8435005217ac22a86e125024d1c34b940b125a21e4495919328de2a8435086a5154a390c5244aa18d6a10d434b80290bd6502c496887928de24ac55083650a5a4a5409c85e8a8171ad421a80290bd61aba9a3c9d9139651fc4c452818bf600a293dc3a72839477649686aea2df20846dd503387465952721c4ed1bc12a3e8198fbc847708ec25a46e585d60b9c72144659d523edc1a1904288ab122422a8465099620841f8c3f10191115622a86e18052477c2e0943688ab2a3c23280290bd61ad421a83650dc21b6c369852d0dca11546db86952afa17a435096a70d5624ac496918d10f24d9c8b0c9a1152a51bc50d500389d64a026eac4cb24f534fe11c84ed2c452a86357892b125a463443c948526ce2a52547c4cb23b9119623289b590421212232c82100524fec0ad815d0da600b401184cb23be4dac244933f1b6e12a4afe8465151d00a6296852b136a00a455080b915ef1a142d84aa1805226d499f84891042) (ReplayFast.packedGroup 6 0x282412e8d3f251e556c50b4d3f88de52ac13e8281027a09ec2688403080a085c71c83211a7e1f5421f4d3f89de0f4e27a83b684bb503c071844904fa0a046de8a1d04ba34fc0d8821707a610fc3dc92b114110f4e69f81b1097e282411c813d09b213d412f8299142e2214087832910620f4c7654d3f897e2824224813d04fa0a0413d928f0532285c08783291da60f4469f425da81e112400c802b04ba06b4115425d88de503ca5580e3143a09ec13e8449064238e41408dbd003200ac0d894b706860f6412e81ad1c0509763a08a09027e051412e888910821e52a5bc0e3141204f4010827b004e387c09f8ed304ba04ec8c983a311be26f451554b184fa0a041298257042e128421e446fa96211ba287c4ef0992474a237c13d298252dc16b813d08de0b5c09e8019004202fca7784ef0a1e53cc0498d3723a553ce06e91f3276953be09e94d6a9cb13bc28791d2a9af0b5c1dd446f88de0eeaa65c1092cb153067eb831984fa3efc13d8fa704fa493c16b801900420b6c7118319017e3ac47ef82231fb2187478548bb84fa09ec45d8fbea9630b5c09e8019004209ec13e95b501860374a608fa505c252c47d954c185ae0064010827b04fa56d406180dd05b20b9c7e594b19d6252c2a5ec4f5073552de16b80dd027a09f400c802104f61edcb6f8eb1018652c62d585c6a95729c40718a0ea76b271c07189d6a767112c3844863857a48d20a5c14b10c61aba8eac0d7172d398e30a8e629afb1a842a58d4e847713cc34f95cd1afa475411f84cb276a208c9d9851906a208eaa4ed4cb04bd11a61e18469080d52063ba94b6a7831a7c9e0476389be54c219bc3370ec551a676e8a1aa8c717ec2e5543f8e920c82a02c1bb0cd20d32a00c12926f54fc627c812704cd4f56ac685e5275706c43bb954ea73319a435653918d3a17e43605033890e40ca012c025003e352a6f5c6691bd54d7627994cea52b51a494a8de0a68f198c30586ab268b4d143134131865e03bc09880daa66312f49c89280a647464c8c253178d3e4c140038948a623137c969d63d04bd4abe2708dce922b1a640c98914a55306ecb1252959226221a930c5751401497601b82db00c653cc99c52378836105c86952159f3610647c951c782f227028e1c0b3015600ba8ded355255d46b63e781dd2ba1466e378806305c64c8c87850b3807215d403194aa9fbb035402880069e93466425082569ca72b540c48a30953f13443d9966892b71b5c23583c30db21b3c54f45c99dde394c2e4480d8d3e135c12a8257292e4c144a480d5000d1cce26a895b101a20443b586e8835f1ccc408875d035d3be60c484592a12091a75ac75d0e6a1ba2745c05f00665bfa321c4e12732190a737d0291dce050c71a4e6d8a7604042e3499d8bf249e411e869d0cfe19d4341899d0d264c142f1937b02f613dcb174e5b89da464c8c69659103604243bb8f8c9b4b182c31f488391061aaa6d0c737070a4d4c1674007800e466a6b9c0072755352e0038f489a83001c7ee4cab800e552a45bc007116d2c760039536961f001ca604b05800e551257ec00726b92bde00395d895d3001cb044ad7800e558a568c0072ad52b2e0039566957f001ca894ab9800e4cc209ac0070269155e0038556956b001ca9246eb800e1baa552c00729792a7e00393f09537001c91b4a95800e4f520f3c00703cd1ebe00387ae9507001c969411d800e0472198c007066106be00381ae8dd3001c374402f800e00ba53fc71d00c61bcc172803714fe4ce454180a1089e3ad49904a838de642ca53fc71d0de60b9490a4a7b80c64cb44fa415582aa551a53bc14324b9209e0b9821b0c9a58bc041928709ee47844138a7388d648d2534c0571df5298e04082650872483a52ec2f32939295e1848caa862301341884a5194a238a42af8e2694a315e42b69000904f086c4134a4d80ee0bf498e4a49806e01840504a4382e6085c0258982945f112cb274a27841a5a2250ac45329f1284603b83052639283639883052b3928063cd9261222927d603194e493df018c15c49e78ef224ea4e8c15925ad272e1eb87d911c1271618096ec935f0c4c9b649a587b62b524cec0070bf208f434e8693133a040409a89a182ee471c2508254933b172c2e38da504a5262626f84bd0d2e54d412648cd88b24b1244fc18b04911e362e58da50b8d1dce2f990168db7154ca384681819a4c5a296c285069111e600380ed1cb503d600380f5262110d60c68f071e3a0f6c7864365a10234bc3338bfc805b17fc2dc402397da5b645f7401b88d23df2003c00712561dcc21a86950d5e4a549a340078a5a00b400d8773086a46349ff87b92326008c8c281b12ba2138453b881b000e0d9458796a50c6e11dc3be8ab90d2a3df456b8397897248221b2c52d0036464c01184e104c204241b285f70bc90de63d99462805309cc37e80452801008e8c68007003613843b9843514ee00b453186850d2a00a47378a69004624dc9788a0d11d2295c11e9645157e29248de850509722942014ca77005a001c53186850036463473693fe80471dcc21a8a77000e298c01686950d0a006c7378a69125a198c97888791a82295c8c3943b0892060423c8a50800f001c01680290cfa0de41cb80070cc21dcc21a801b06ca14b42f5869500450e5e00d8773086a001c33086b11256)))) (q (q (ReplayFast.packedGroup 6 0x22dc08483d3113a3e1c0ee87b709ea10fc3dc93a2916f0ad4140827d07a60ffc09e8019004203046de889d1f0e07743db827b0f4a405413f827d09ea0e6c3bb825d07220e8c1ff8317056a0a0421f87b900421b742ac813d003203046de80890012554452f8a592de2138440b918f02991ede13d87a5202a04f414c87b7116e043c45dca5f0cca299245bcab70cca2af244ec2b504fa0a041ff813d003200840608dbd07a6097416b86dd04e209ec21e928f09de0a643db88b7021e042c548930b0ab22af445d83db050e3f047b48fef0382227245dc27b117522de13d82b507a604f413e8281251e10f427784d9148a296452588b707b622ee1db8fa6916f3ea46c889cb1f091ede76c83db1da50ffe1e982b504ba002409e83fe876308f426b850f07610ffe13d827d06360c843d282d700320a04013874f07fe0edc1b584f5212210fc32987db0fc21edca3581068f6f09f413d8e991d363a7c7528dff1d420834af743ff84fa0064140827b004e103c277843f087a1f6c3f08653275213240838e991d363a7c7528dff1d420f6c10688ca87a70ad412e813d04fa09ec1ff84ef09ea22dc12e82b507a60ffc27784f5027a09f43db84430faa22ea3dbcd3f027a006401080c103f2103c004825d056a0ffc27b84f509420b5c36e828104f6085c0ee84030ab21edc6f28e9f1d223a8474c83d91195379600c802704aa041a3dbc13d053209f413d8fc11f4a3b543db8f089a7f04f41ff84ef09ea0ad412e874f11770edcb1b48b7876e0c6a3dbc3d906310ffe1e982b504ba002409e827d003209fc1408027081e10fc21e851f020e354425a8e9f04f63a6416b80190fae1f547528f251d4e117c74883ff042e4a7a22fc3d9247e082c22f451f850209fc11e84d709690f4e7f3813d0032009c0048eab020e143c6d584d707630f4c8e94319949e043c55642b588ea097609e800904ba0ad4538847129ae0c6215aca7104fa0064010827b004e0ad408383b10f6e5b7c7eb850f20e23ac499e85c487630064013810714e209f4010827b2b6a143cae28a9d236e115c54b425d801209fc14088bb0a3e354412e8a8109de132c25a425d8012097428f8e9f1aa222ec09e86dd0daa1b9c14084fd1d3a0ec427a86eb23be134413d8e99003200ac53c83d9035a3a4228fc25d027a1b7436a80190dce0a040138107047a147c7eb850f076213d426b86ea8a3f04f400c8027020e08f445d825d0dba1b5413f80210dce0a0413d850f1502147c7d38de5234e34fc27a86eb116e094453c83d91e15469e00c827f0042009c27b81d5116e274c22c8a789a7f29d409e8d3e9bcb04f413e8281087a4a3c27b8a751a7f0a648d38a408a3f006401381070a1e2a0413e828107624a3c28f8d6f2891147e140827d09ea10fc3dc928f036208f469f8251099e29e422c89d31b7a08cc0ee8a410cc22a2426f851e9a7f13d48e9450f847a143a45dc25d001204f400c8027056a041c11e846f0a1e0eea237c8bb1fad0ad613e827b1d323a6c16c8e9e84bb002412e813d08e20eec74e425d827a0064013810709ae04f400c8027020e11c411e86dd0daa1b9c140825d06320ad41d8425d847a097436e86d50dce0a0453a82b589ea1baa12ec471027a0064013800906d60974083823d0652112413f828107620c646c68a81097613747c288df2326234415a84b509ee4da452042b584f63e9c12884cf1e160f5453c425d9aa23a74a7283b0801303742378d3f276a04f415a825b05320024071825d01ba006401084751db2379409f810f1c4a285c2fb94b101810ad600480e301ba0ad425084f704ae282215ac00901c60374a60823f25624ed412e846f01ba04f48ef82b5076e3f5a9dac00901c6097423780dd24064ed49fb94b72983477c50454b789ea09f413f91df145613b45518f84a76b037469fd1df29552a8eb4588de856b11d4a55400988de29c423a825d027a002454882b509ee291414c8515821e3b6215ac00904ba364c09e91d31fae132c1db400984f609747d4803d04fa3f046c9846f14e21b7436a86e70502103c1b584f521221bac21f80091136487c147924d1fee1bec4048ffa80134b9415a82b31fde1c7400486531fea1664712425d88de0a0413d844904ba29c455184f50a2a2a7469f8a9709a2508269fc449050209f422c89d71b7a554452245158746132c28a4aa384ba112413e82811a7e291411f84f71b7a10fc21e89d703622a8c9588a9c95472a4422c8a97154637cc5534d3f84ba2a44087813d04b60a646ae8d3f153a13bc958c4cb23a534fe09e84fd1a7d3f8e05e95a695471ee43e793ff154625dc334883f2ca65b02765cfe306863e9a12ec25d08923b2ca5b827d050210f4071813d0032008401593b50bd653bc06094c12562474c11f8d5d03de152ca7454ef84ba11247658281276a0514071827f29dd4ed6a79950101c603748ef94c1276a474c04a8d9d0bee28c2a80c0e304fe0a04a77cd3729dd53ce071813d0032008406094c123a617dc6ce54b781c6050409f94b704fe0a04a77c4b52983134426b84cb143a4ed422c8a2aa96f04f400c80211a6e36742fb80c0a563363c8e94ecb88de037409e827d0032008413d84a109de13dc27a82991d960edc18d96372a0216ac0604ecb81ba095ca554d3f876e3b5a12ec0e3089209f41408dbd281e) (q (ReplayFast.packedGroup 6 0x269a0d2ca4f03492a5e3fb87f32c6d280e3f387eb2c6d0696501802b003206943208f0a95133f9c7ef861f1e15293e501848109a2051a501c0190042009c50184810f66352a501c02b25f927de25e93412be127beb2c964928510e4613e827f09f20e424f5cadf15e6280c53584b929f126c63368a1a8c8326c432049e381c63be24e9d10704fa09ec7ce90d520f23d34036841707b2010498f934d22561f5489449cd84f61f8c2e78ad51ec241e212ec25d15922b9422c89ea918f0f8446384a1050209ec23e9420922b245448b92151f2d245e21192372181245688292371f35231e1f084f3118e13c45258a45122e293c2778a53122a2904015802127f607b44e684f309de294c227827d090e4304b1b8f972206108c3ea9104922b09f413d82af050a4152463c91707c213c44638a9127f613bc2788aaf155a27740dc8915110a597a48ac4ef09e22abc22783bf097e22f41f381810312512450b48c793a621e41f084ef13de20849e8867f10f200ac41092fd118e2b7ca1d8a3a918f21e41f084d9118e1a5448a89e31c7a28724f7c02b159220849e8943b25fa288a4e9c3e109b209f44ba888504c2136440d877722c1272e0dc8f7892830efc80149178f4a20841f084a1101d24561df8239097e0ca43ec88d1110a21dca1d93d123ca271a463c3e109de13cc54b8a451532284ca1d8877232647949e889d687c309fc14084cb07c11f5e00c802b044606921c8c127072110d613f8281098e0f866c784b4856b09f413d80a30f4a0f8421a87d70466198433e87ed1e4a0ad44638a890fc3182c48a47d787c219fc3eb89c714760ad44d8866d0fda3c523ebc27d04f61a640c987e128763c347848e0310f6244c3eb8f152556280c4e9866b06421d3c4fb47d780c61e9433087ed0fae18b478b8f1f0af64e023f0c27d04f639f221ac0a307c21e9413e827b0fe21fbc21a8dff0326112413e827b05363c5c78a8f071e12380c1df86f30b0627ba21ac67f01461e941f087f10fde10d44e38a3b136219b478a443584fa09ec24584351bfe283a21ac4770916112413e827b053637fc1df8a7c87c319fc13e827b143a2b7c1f087f10fde10d44f1848b1bfe29e21f0c67f15be0f843f6823313c610d6336970287c309f413d8f25139507d611f84f32561028e05181f507c210d424586419c5e278a21ac0a303ea0f8436a827d003209ec190874f0a7a383cb7a84350c823fec3108fec8c8319fc13e83d913c6287456f8ad5046608ac34c85ed0cfa06c456d860b0d5624ac48b86411b4a25042b18fc2886b3ee43108faa87c309f413d84351cfa09ec13e8dff0ff20f847dc861f1f610f8613e83e11fa20b6c719443594f2064c50743e184fa09ec1f0861f14f237fc3fc8fc905b638b20fac27d04f63c1c7848f1d1c8e07d44e98a79141e0f6c1ef943b1e1a21e423b8d3f11c2593c53e41f584f609f47848e471c063c1c01b8f1d03ea11249a683db064210644f18f1f0fc208ca0facf1d04f63c1c786848b090e11d44f189c713e23a444f540a384fa26c478489b11c9a10d413e827b1e0e380c78e803700c63a3422481f5213a0c8444787e12356028c78f4e8d93623c7413d8f071c9a10d433f8f0d090e11d4746866d15be28ec5848af31d2350ec1ef93cc9d1b26c4729cf0d1ca63c5221ac9b10cfe09ec5458a79141e19b4b8184351ca71fdc7904e4d84f6391c13e8f089c8f3c1c16d8e029c5f064c4e34e1384fa0084015828103de58c40f94e0f9c4e380c3108e3294a329448a54e058dba1b5413e8019004209ec06187511bff39347178fcb05b63eca6f2c4df0a0936f613e827b00123fac7eb8fbf1f4e1f9c3ed8fe729663fa26c8d2250bd134fe245848915012af679f8f410c363cea55bc0b71c71297ea54965e8cff19fc518c81f278526c60c5818d143919fe9f186d5003219fc29e802b0d0606ac40f802104f6030497e88bb14be27dc72989b114623c3c7488e031e0e038c0498d3a94bf4f8c341802b25fa19fc00c802101821b7433a85590daa14f40d5827b14be278c4e38193156d297e13d8a5f031a2ade55b8f110ac63c3a55bce0f1c1a38142b08e130ff21fb470583db1c29297e4d18a1d012a59ca4e5c8c714f1232e04a959090e319bc43848bb8032009c6c38106916f113422b8ae4913b0edc13e95c9133d1ede7468ae487ff262cacc8a1687a707749854371903e4e5218cc4c12cb90ad613e827b118e0c84507425d84ba113c22589f084bb278c2298ace828f0064015828104f6069c2014009850209ec15a83d30f4a0024268840480130ad444e87b707fe022412e8009027a2a5c0a3823f06320064013851f23a6041c26596148633097415a87b7113a00241ff8089152e480c0a3c281149e55445278281155a0c6419484e9028e0dc442e489d8f6e0ffc04483d30f4a0ad4004827b09ee13d4a188a4f06322ab472393688f6f0ffc1e982b504ba002409e8019005609ec1e787b7017a227445b88bb094206ac6f248bb84fa0a043e7843e916f04f413d8009056a0f4c44e83ff04ba1edc00c80bd079e00ac0d580270032041c11e827d004200ac37382811bca128421e81ef0d4a56ea44ece9907b63a7a3dbc3ff07a61e9415a813d04fa0064010828104f603046de889d1f0e077480a88bb027a008415a827d05020ffc00c80c11b7a) (ReplayFast.packedGroup 6 0x1b8c09e91c70492147c26c91df001a49b41d88aa715e64df458c965f155a20c245dc13d0cfe471c124851f09b2009c56d43e9a39a3f4a004c24910fe0fa4124851f09b2002445d8a45153217cc34a8ac909ca46dc0dc89d69177092428f84d9116520c684a823904fa09ec9b1842310623f1c7d2833f0b823f32459c4bb108b17cc3eac695202d0fa61f484b789760ffe2f98de287d3092428f84f90cfe2a144e08a9084930ffc90184b707d2092425c8a1d097655dc50943e9896e092450483e90c0317cc28cc6951bf512de12483e9096e262428c44b784920fa413f827b01ba038c3ea84bd09be41a428281412a5d09261f4802704fe09ec51585f328fe2a7426a824901ba2692124c02707d217cc515947f153a135434b86af125a21e4140827b049a092426081811aaa2b3a1ffc3e9004e0ffc25b8ab11456296434b851ba6d217cc42244b787fe0fa428d84dd07d20ffc33f8027027a146c25b8a090d2e09fc13d860110be03743eaca4509aa269225bc13d053209fc140810f0ec6357476b8ee9096e12d400683b68a37285c5298a4a8a33282428ac5f30a1910d628a8da915610ffe21a83fe8a1b1a5c25e941a87ff08fc1f4827f0502285c28683ff096914360138a2b142e137409e84b709aa134428283b70012284c50e88e11b1a592c3ea4435847e1a94349802b0dce1844a47802707d21a5c2f988b30d2e17cc21a84e115ca34fc73544358d2e4d9ca7f8ab087d319fc0138a3b161212f406b961d15bd041e25d941a804f19fc0fa80270a3e041c2f984cb1042055e8ef813d29d63862083c13d09e20a6437186dd0f062b0c53591c7021e14343be8efe804f0fa421a88c7074604f400c8027020e132c27891d31aa252ac4108156886b13c41cf843487d307d433f83e9158656dc53543e983ea19fc09e86e30dba0fa426c84ef0f06146428d89d3141217ac51a451b83ea0fa42778519027a0a6408796331dd1146613e8a4b142e2abc34b85f309ca5b540dc8423083627742448fc087d3208426591d3027a07d414c8019004222ec0ab851b0a32358469b83131a8e0fa45204e33a76e2ac2717c4bd2db53866a0688ba95931abc49b88e91256405c28384b91bee2b22707c4b90ee52c06a4f8810910709f452c8ae52b722c043508ebb1afa17a42e08e0521721a54408881311065b543f5841b20bd2b6e27c8adb158526a62f989a89c0b19ac57c4dff8976378e34a941a916f22dc5678451159136fe3f7946a9b7b152c8de4da989d229626d2c4bd1df134fe3be8ab08cef19dc92181d72916174c32d467f9be619fa588c27d04fe52f256dc81f1612035c3be960f15bd2ab62f585f12b822c42542c3ff0a3d29962f98e18949f137470c49c1a7a613dc27c84d915862abc4cf86950be61dcc35784b9126e2ab447491b7230227721ffc5f309b21a5470c400d828e143426c800d09ea0ee428a8a4f07fe29ac4e0959915850ffe1ff8a4b132228242f98a358d2e38621ffca3507fe267c529c5f320d1293e23a827d003200acafa94490f661f4c3f381ab0886085c7924a3588ea09f43be954f0362110c4f5c7d3239d145655889ab2b322962006c50d09f6143437186dd24da051c28a84a1003200841ce8387146a265c4d589a7132224547028de32b72003446f89eb137128d651a8a8114b22b9470295b91afa2c0251aca351482294c7028de311be46349788d7d14c928d651a85f320d221fc5114a35850209ec51a844908a25084b724a358a0e237c473919311ba4df42f990690d62198452789eb10fe28d2527ce05150927ae2a58eb68a2b13645358b0915e6270406b8adf0972112c28289eb11be464c9be8b190d4219f428a839d070e2a2c8f78e050a96590228ac9c114d6008401383b902762b0c245851493a70084013813b04fa292c4c88a6b0be63b7c7e3836f2049180625e850511be23848c98879049a1a5c5358ac326d227020a3c4a104fe09ec0a380fd06cd0eae82190250f1640ea1adc27d04f63f3c7db82dd2075051e52783ab0a1a051c2f5860102ba4f4c48a8a811482283c8348a8a828f293c1ad89d307420eac37186dd24da14349e9814695ab08741148658828f1b742f28161004213ec0a380b90ab2190623b94fc828f05842f28019004200ac0628599034e051c3208f1b1e2e1e247894a4f89ee0d6c3b289d307420eac37186dd24da14345278ad50bd605746df891514e92b569bd86dd004200ac0b085e515aa07cc05c855895ab006401081d70a960312527c27d15622a04572877d055e3f3a4e9c4a102a2273613f827b134b1dd41b3491584fa09ec6ff87f51cf9191601586e70d3a4f8c34985e10c8a18420a3c4cd08d6051a431c27f050236a425a47e388ce218a2e7c23711be23844688879067a5aba0d2c8df232646344f7404585ae1b5413e801900420a0413d8027034a07e42458ab72c6e38e43a785cf079e14f40228d4b2862102410b930f087a1f5448a87db2252442c30d911c8fab006401381071446269cab68a98808b09f413d87e70faa435483c91072256442c20c86fd008a42222e7c1a5091658dc3a78e3905ae1f8c2e78181134a2a5c54449a583f2274c4e6821f0ff91f8e3f38fea8b9f069424596370e9e09ec52787db0fc6173c83c89a52251293e0d2848b156e58dc71c827d1e16085c22189151b7a))) (q (ReplayFast.packedGroup 6 0x1b8c36e802b24da00ac285827b209a3edc0b7835b05b21fd47fc416f801a00ac826814706ee38c40ac8ea902ba054c77280cd04f63edc01e850b00d2143c19f8da700121364250827105020db41c3880520920eac1a084930a0a2344470872707ae21e4449889510a6039c34c824b030205bc205897f10690eae01e86fc870f09ec2328a71062e0eaa1bbd04d04f63edc006802b0a160024250867f001a00ac826814703ea03748ef8377153a124c2618a2a86ef03748ef800d0056142c13d8fb7209a051c1bb82db06da0cfc6d384d9083d0dde13d8fb7006e00ac28582db209a143c00680091dca054475480cf001a00ac772815123be0e1c19f88b1209a051c6d381f509b20ddc558841f883e0a6446840cf867a033c37ed2452499107e13d8fb7006e00ac28582db209a143c19f88b1001a051c26c84a1093a124428288e51082107c7728377070e05445488ea906861c9c3c7888f2356249220fc27b1f6e41340068009083e19fe754815b204a143c33f86fc883f0424044904d04f63edc287800d01ba05842f5841e8a1f1bdc37d850f20850db619e836d14e20e94548441f84f63edc01b82db209a1c9c20f87928e4f0a3c148904307ae143e4029048883f1c74034888f112a46ac426933923c6107c20e855b0ade412c7b986532031124e015833f001a41340a38da704f63edc0fa84d909422a7424988052092143c7fc872715020e94558832911a20f5c2408ace8e4f1fd41ad467f82b2170c718900905b642ca249c00d005641340a381f5153a09ec2508726867f0034826814704f63edc28581f509b2128445388df12a20cfc2498505153a19fc3b2872788ca056c37ed49f075519fe6d3827b1f6e413400490430f1e0d2c3c8880505ba037401e85eb20922a042878ff9062638c40b080630b020424996809e8a1f0a0413d844907b61014567449383ea00342498a9d098622ac5154493801a22ac14c433f92a2237c2498505153a0ca419f8ab10f1e0e9416e8a808a171b8c36e827d24da3f3a18fc26114d6461c5044299897612f4509425d877e531a015cfeb005612840fa800d0dc61b7414c839109ee1e0c12e8fd70a160c7c53a425d84ba143c3d996e48a1f0a0413d844904ba1014b7243618dfa42ca14ccfeb005607d4006829915020d8418fc27d04f61fd43f587f709022a2418f944b0fad0d860fa8a81001a5bdc55b80bb0cfe2a5c4f88af9161219c47ef429984fa3efc7f5802b094207d4006850f05321c9c3db8a75008a1dd41b047b784fa13d409583950eee097453e84172a9d0976224827f05020972393c44904fe0a045258a4109ea09760228ab727ae097214cc50f04fa3efc01584d9001a002428388df231a0a64525812b0e4e3b5c034936e853319fc28388e110f2237c8c691931fae3fac287802b001a09f43f587f71512512c0c08299230e27bc561450f86d61b8c36e87830a171df47f2449794b24e84a15429989b209f45078a17141213d40958a23072a1ddca14954f12fa06e447489c70a062adc23f84b9143900ae14c8fea804f00640158026853309ec13e829908dd10d613e827b05331fd492741f59042132c13f828103ea36cc25a41f584fa09ec0fa8fd51f7a0b647f5850b1ffd07d600693a50dc61b743c184ef03ea0a6215ac67f15150a66826877d004200ac5258aaf14ea12140f689cb13b9055e13e8fd4804f06b415a400d8012009c4c58157135612f413e84e10532141446f9193231a10d424b89912cb2597c84a942b0212267c5888395134e47946fb8423130a3f0424583bb1faa207c0064497801213e49b3899e853300240ab89ab09c2009c4c584bd0a0a237c8c684350532267c3be88631fca13541db429984fa09fcb458298886b1b8c36e87770f0650a414cd2031321055e410800909961b8c36e827f050236cc25a84f1133e1e0c3be904c804f055c00481f51322147c278899f0a1e269c9b3897b1116009c8f28984804f002428f84f1133e4d9c4ba81f5132208e428789a709b246dc4d183bf0fb2009a0abc0090a3e0a644cf84f5134e26ac0ab899110fe0024adc89b90a3e13648ef823d133212ecb2288df11c2464c8c686a1230a0984a148693106204242f5877702350a66004867f02ae147c37186dd06d61df414c878325063f94006889c849346a4a154157801226ac28f84f7134e13e44cf94490302477c06e84d726ce25d445e81570eca204c3d287b30762268a0abd36712ea2474a30802790fe2662004c2490a3e009c09e800902ae13dc27a843482af19fc01380090492147c24b8acf02ae25d4442892d0f6e13e49b38ab08f6f2c2452c87b728521a5450d87770d5e38142f595c0892f1ecc24b4157917a19fc01380091612125c3d285f315ca0efc1e782492892060426b887f153a12fc1f388b71502055c013813d049221fc33f8009161217cc24b91df0a3e136426b823d0dc61b74501926d076e0e1c27c8882892f002401382490a3e19fc58484d710261d9424b85f323be037426c823d12a61ddc4c4885d117605224c4c009004e092428f867f161217cc8ef8a5909b2135c11e919304c222ee0848882892f17cc27c8e328763112c1df84968013092428f84d90cfe002406b8adf0972141446f918d2326238413d83b11f4e21fc06b8adf154e0a140228a8a876319fc45d8a6b0dba) (q (ReplayFast.packedGroup 6 0x487c2c58291165e1bdc542816090d73b9c02f85bf1d5a5bfc424921f051e21962de9044851b3b9c382828d0b7e167474192c11d5a412c80e856d1f590a367738089205239bc2bf80a525824072052c05f013a211c928926f1f223f4c96c904a810f3c7c81a8209006a175c773805f0112021c7bb8083010240747e9856d0e520a344328e6f0149219638285bf0b3a3a0c7568fad20950a362b6803500be0b5c18a830b266629dc7fe8fbb109240a490f85bf0b7a0a3475683432089021e78f9035041200d42eb8ee700be02240d8822d010e0b5c18a82ff1ffa3f4c0e38e8b01363ab42df8e6e810f022481a87971f76212c7e9808705b61cbc2c58bc7213215fc814484b9dce017c0448731010a426480e86351cde15b498a4797811240d4773950b1d5a04fc3a980870cb618d43988b31213205822ebcf1f0bae004c03d807300fe01f47bb8e35203a3f4c0fd803510963eec7f4830b1e0a55543239035139615b43cb925b24d5175e2eb90350c8f1fcc82945d79b5e175c7dd8753203a42947e9805b1e3e191c71a8035041215b47f4830b1e0a555483e879780c636bc9c7809d1ffa04f47da94ec8ea7162c85d4647926a3fa22ebcf1f0bae3f4c2eed23b1fd1175e7f489351c6a0b6c2eb901d0b1625bc2ef85d30c5e412c81487230f0e41146b683151ffa1774435857f14463dda2ebcfe9126a38d416d804104e636bc292872903e640a42df8ead0bb2412c43289630ada40d43fc8ffd0b7a411437b8343051e1d4c92e888f1272105c3cb8f770bae191c349496385b64b7a432c207041229ac7fe41f38e523fa449a8e3505b607cc2b4932a90973fa449a8e3505b600dc382801300f601fc7bb901d29be40d42d0853c83e73fa4385903f126a38d416d81f3062a3ff4425855b0ad215fc80e903512de177c971864d0c5e412c78f88651eed212e385903f1fd224d471a81f3062a3ff41ac82db006e018c0508849108e487c84e904f10963c7c851858b138d212e385903f1fd207cc18a8ffd126a38d401b806305b60d64050884b2426212490f83d9051a0a4419d86c512c60dac8b149c78f4240722eecfe9126a38d401b82db00c60d64050884724a246ac6d7862f24d640742ef85dd20961c8c7c092231eed0d661068207206a4b8c78f41f39fd21c2c81f89351c6a0b6c01b806314f62a5c2c585a1203a40d4a6f8f7715323c7c02c817303e618bc8b3926b0a8e103c48081f9241e213c13291151d5a0d64a6781a683e73fa4385903f126a38d416d8037152e162c80e85a1206a537c7bb8a7b15323c7c0b980631b5e2a74423911501423ab40fc89c706b24a1c0f984f723a52a767f4870b207e24d471a82db152e162c80e8a7b0f412a667f4870b207e24d471a82db206a018c8b84a978e1640fc7f489351c6a0b6c53d870516be051475680550a7929ee2ad85690afe407481a85df12de4ae497187f9209618bc7bb8f1f10ca3ff249ac07302a60c5c758470b8e163ab42e18a088e1704246d6870b1c6a16040a288c98f1229ea385c2dd0e3a1bcc7f4807302a6013c385901d0f12159c825838b152e168c81a88c9126a3ff46b18ec11eee3c7c0b98898919340d480e85671fd202f44648ffd196a414a54bc04f1fd2030c06083131ffa232481a92cb1f0e4c3c8278f7725663c7a464c2dd0e3a358c7608a968e17013c7f4815300e60b7438e86f30bbe163482580c301821e1c18990451ffa1c2c92c90350afa3b044648a979e3e085c7bb4a918ba64072544c5df1dcd2a162e1904494d71fe481a4a458ba240a2521c5d1209528ee84e8a358fda413a515c72900e2290c44d88f926725b749354a238c9a40d250ec2eb1c6928469cf8a2320950c3681a8741201a28442d7815d061a3f4c9cf904b143a288e7fe82e71f76360c3c29044943b28740258a16943b3ae41118a178c3a3c7a509c077009a418a186c2dd05c23eec7fe830d0c36413a508c5932052280c7e982dd1f76360c504c78b2089280e9cf8a018f12412a4f8c2e71f75275e4eb89dd8e363e8430e89451e3e494443188f71eed275e378831306120bf47fe8fbb1fa6155c30e92291eee3c7c521894693a7280469c8ead139b3f7478f49cb80f601fc31a49c78412080c78f8fdd1eed27063e483cb088126e626b88128d671a4c85c86b30d0d0f761ee8207178126ae00b801303e5269e39594f6934b0dbc83592bd259d268ea4c91f51bd5267e5878d7a933312f4904499188964cc24c5c4bd11be23848c98879230a07fc12549898eee0eaa4c2c2eb249513fe25c84fe8aaf01b42ab450f88d6143a4bfc4e32a7923362789032917712e4466489f8d32227a30ac56d0c2922de175922a913b15ccae74893889e40c2441c4d513990f4e23b83d290c7012c6b7480d8a3e2032012c01700490fde2d68a1086030c04b80421984320fda383c5672dcd0c4638383108edb1db4a52437589d60dd2418c4bf2b291f5e1b78ef48f6f5734a91478f80c64cb2393c23f2af11bf602194d08cff12fca7d455785c23532287c4f515a1142e2678d7287070e0cb1f449389225562232c6dd0aad107e1728d34875717ec75d438789ae473c3ba81052522497c9ee43778be60db626b94eb28190d6e56386ac868313543ba93b8867f363c13f828100561d7a07cc4d301f106960d294a284e306c41df927e82df) (ReplayFast.packedGroup 6 0x48fc44a884d0d8a413c9658e350ade5b32362c0351ffa021c81f8f1f10ce3eec91f921f128e010480e86c502aa3fa44c28bff1c6a159c0278f8710d7057481448678082407401a8ffd02aa3fa4043903f1e3e261471a830926a101060aa858900821e8685d8fba808305542c480351ffa3fa4043903f1e3e010417387a11c6a013c965904f10ce3ddc95981fd1fa64d3439e82fd2dc1219e7c396b702ba1cd450090288f431b1401a8ffd010e40fc3d08fd3139629fa3d0c1550b1236bc3c7d573216e25ca362c0351ffa05547f48087207e3c7c6d7871b0e3a1c5c80e8fd32096162452e91e112e64e7c1c28fbb1eee18bc71a9201247e01840fd816d081e2bb201acfe9010e40fc01a82658e36258c80e403582aa3fa4043903f1e3e36bc1328fd305f61e3c71a86c5006a3eec02d871320c229748318eeb054e407403e80811d5a0d3c2b78ee71eee368409f81fb10d51b167f482651fa60bec0aa878f1c6a021c81f82e90d891e3e02785a304523e22362c1550d8a1fc482746c59fd209947e982fb02aa021c81f8f1f1ab2223c433878f0f4238d402786c48f43156c17d856f203a4d0c986897325f63dda3c7cf1f1ab2487c4a380871d2640fa132c087207e3c7c13a82651f760b7453589d11c6a018c3c780551d5a25348278d59111e2254426911523c640a477387a1152125363f881548f1f09d41328fbb010e40fc16e8a6b13a238d40318f1f008205546d6895d1d5a2534827870f0a7a16242cd901d2052425c390878f222925360318087207e0b7478f8d59111e22544269115205225344e3495d84ea09947dd8087207e0b7453589d11c6a1bcc78f8a7b209e25746ac4a7b810e40fc16e8f1f00820554387853d0b7e1624814901d14ef1c2c3908ee693a33c7c02081551fd2013c2d192cb06264b241149351018a2744543904f1dce3ddc02e8ead1ab2033492a4a6b84ca3eec0aa8fe9010e40fc4e58e35009e0c4c36249cb810e40fc031856f0b024074814894d8b7a41144a68343134b16fc756494d810e40fc16e8f1f00820ab4475888f23560adc2e885d306bd0996132855b21751b162ad8229018a4db422fc0792052159c80e42658e260554043903f04ca0b8c92c8e3484cb3fa402d8713060e0a9c6d782a929da370c8228eeb1d5a46c48278155010e40fc78f82651c6a168c114936d06b10996377806300761d1415c89451296103c8d5884d056e028404f91e306d607e40fd813d1dce3ddc13295ec82ab3fa4043903f1e3e36bc81a81551c6a160c362901d08be3ff44b189a51f76016c8d88a5d209e3f4c37782e312992696043903f1fd21b1480e845f1ffa258c81a81551c6a160c78f86f305d226944a68fd2934b021c81f81551c6a0ba47f486c5203a117c7fe8f1f206a08242c19343010a0bec11692e1178e412c2c3896f8f1240a24b1c71d0e2e3f4c8258085121b0bec970445f8d8a4074043903f206a055471a85831fd23c7c175890d1f7629fc760845f1fa61c5c207904b070a4802486c087207e40d40aa8e3505d61b1480e85831fd23c7c6d78a5d1fa61c74486884d12962ffc966904f208a24e640290528d8b3c7c81a81551c6a021c81f858300ca1b147fe82eb0f6b49ccb6646c5810e40fc78f903502aa38d47f486c51f76016c8d886f78c3e413a362c2091af1055681a81551f761ed480e8087207e1c6c36286f31fd23c7c37b89291ffa24e447f894b0e8a0b747e9939f20961e243c28865205124e6043903f0e36013c7f488f71eee3ccc768859f02a640a43838ee692530b9c76046f785ae0c4c37b47b5a06a05547dd86c51fd2021c81f8f1f0f6a0b5c17e83131fa63b0c7fe47b5a06a05547dd8f1f010e40fc7f4804f0d8a163449489391ffa0b9c1ec8caf0ffe1ed432e493980f2030c0ac8ead02a63b9c06680c50de601041398f331eee05b4033893905ba3f4c9cf957312e6046c56a4939950e11dc415930d128e4c847e9492980f205742e880c320960b5c18987170def3b047fe46c5810e40fc2b5857d203a40a42de85d78ba241142d0c7852095055681a8fe9010e40fc0aa856b0afa407452b902882ab40d40aa901d0b1a42ea0aacfe91b064114043903f02aa0d663c5902882ab021c81f871b0e263fa41848eeb1d5a013c78f859f02ba05547d180c31dce3f4c03a82751d9a3dda0e3d26f1fa5021e7f485d70e0a3c7c04385a10dee071c71a8d752709071e78f85d7010e1bdc8148ee7038e0d6436293890b421c143a8486b9f22412a362cdaf0e5e1fe47fe82df05ca3f4c9638fba86b3021c2d08f1f0bae3b9c37b9029038e1fcc01a80890e0a0d6480e87f9257235b43f68ffd0456413c6dd83dc86b31c8438a8750838f050c01a805f05ae0c5418582ff1ffa3eec7e9835907b2026c42481c7243e3ddc14892b90d8a4074390c56914ed1bde2d08ee70b7e1fe47568ffd00761bdc71a83590e420b5c185886b1f751c862df8ead0e0a426474192c10e62412c80e8fd305be269237bc70524b1021e2eb8ee70e0a3c7c81a80871c6a35d402785a5062e24a480e904b0a4a01ac390828d0b7e35ac0ae8ead1fa6030c01d80cd04ea01d47bb863502da3afa146cd750e0a16949c24087a06a175c7738f1f0112017c01a8209010e0a3416b831506163ff41198fbb07b221ac8148e6f0afe02740528849203a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4000903f25c640d4044856d010e0b5c16d82e51fd23f4c7fe923b0e62023477390991eee39bc101884b0149021e01a8001207e4b8c81a856d00ca14fc01b80871eee18d41019172810f05547e98035000240fc97190350ada00dc044808d01023ff41068087209e428c2ce85dd1dce39bc0528fe882ab00d4000903f0e0a01640aa90290b3a14f20aac037006a000481f92e3206a537c3948f770e423b9c03d81f2810f1bec01b938d07b60b9497b400180023f4c043901d007a156c04480350a72055481481a71f76056c0e5807d01023ff47738e6f1eee1c1c92d94e6834f00047e98087203a1c6c17480370e423b9c03e815a82ab00f42ad80350b3616fc2de90351d5a41140aa8fbb05d24dd40fc826a82ab16fc01e859b0a7200047e98089006a01640ad81cb003e02041188955034d000601e855b006a1c741718001036a2124423921f24a205542cd85870b7e16f481a901d1d5a411447b828f1eee08647dd4155807a14e40008035044e05547dd4227a05206d442391ab124a0dac424921f00020b8c044803711d61c2c7f4833b0f16414c82285130b8605841db41b580c60b8c01e855b011200d40da8fbb006e27d405081f9044e166c81a826b84063ddc0b980590b7e25549054227a0521c2c73741b5800206d401a415582aa427a000c2e30e3a00f42ad80351ffa29fc7f48fbb04f609ac1138ead06aa524c82786ef17fe155c4a28f7724a23f742df855b011239bc9378001203a08342c4903484d71c7401e855b006a211c42691ab129602d45ff8f77209e05cca49887f22b1089e01980630ab644549c78226810f02140434227a052166c81a415b82b63fa20e5c2f5213d056e01a80591b5e056c17582e91ffa418c7dd415b810e407438d827d007a156c01a8daf0396412c39b838525c224341798ffd1f76056c01b90350b3640a43908ee7044e04f40a28ead1fba09ac16a928a844f00dca5041cb810e407438d8089007a156c3a0803500b236bc0e590350b6e056c7fe82fb20c63eec2df8ead044e3ddc10188f724b62922113c27d006a01640b9929708620b341b58ab52df23b9a0e5c03d0b3625ba0adc035041a35e47dd871305e63bac6b28ead208a00cc4b04087807a161c8148a01010e029e16b92e11fd1021e0438ffd121a3fa2043c03d0b0e40a42c490351b5e08347f48a5d070a3eec9008037081e4d348278a090e1e2a942ed9240807b00d402c90a3209e1bbc04380a7007a38d485d8fbb006e427490f894727d641143c2904b03964a6c3c5815a839715bc2c0815b948a407201ec03500b24fac822803d0f0a412c9cf8fe8807b00d4851904f014e1bbc7e990bb1f7600f42ab8a7f1eee38d410b815a807b00d40e590bb1f763f4c05380872146413c01e8e350ade00dc80e909d104e223c7bb91ab016900f67e98035039642ec7dd8fe900b24fac82280a7010e08940ad8f77016a226c90f828f007a3ab40ac80c682b7016429e86d502e601d40ad802e807b00d40e5822521763eec7f4805927d6411405380872146413c147803d1d5a03042df845e8397029c2248741006a428c3ff403d861205647dd8ead007a4272053c0351ffa029c7dd81b5808205561838fe8814f3ff405381551fa60bec7f4415b80b24a7490541559ffa05540538087006a428c82786ef1b5a1c747f483131c6a00dc031815b206a4c8415c8947128a252c90f91ab109a23ac14882b701420f5c1ef84e30652080c214415b814e3fa41898e3500c61c740aa8087006a01646d7822727d641141ac81b50b7e05dc0b98ead0d663ddc1479375203a072c4474155814e00d46d78fe9062638d42c1856f0b0240d480e9029044e06d40bb86b2814f029c7e981551c6a00d402c815b07ea14f43fb967c87eb021c01a8059206a1b147bb937f2575056e0fc8d7908ee4c3480e40a782aa38d401b8087006a428c82786ef00c6029c0fc8227206a160c9619320814f3fa40aa8e3500c600dc04380352146413c377874102b640d42c193210572251c20787fb243e144c053829082b7056c0aa8e35006a01646d7853d0d9e0fd42b7901d217215621fac03500b24fac82281551c6a018c38e80871b5e2f1c1ac81b50b7e05dc75686b3051e407444781cb02e63dda0adc1551c6a021c01a8059003e056c80e807f246606d40d383f5205239bc45595148d8b160c1018bc6836b016491981a707ea16fc12b415b803e018c38e8037010e00d4851904f0dde15bc5e381b52052056c773807b1eee072c44792ff2465056e7f4815b16be04fc4d2415b827a056c9318ead068621920dac71d006e29da0aac273010e00d402c83011e664c6c1118fd31eee01740398079018e3b9c80e8fe90a4a4db40ac90291d5a159c38380cd007a2f1c47c81b525b9021e01a82d702aa3ff40208fbb05d20b7471a83011fa50106389909e806b021c81f80351ffa1ed4020815585ce1e82020c041203a1ed43628f77129a00d47fe8fe9010e40fc78f8155209e26149598e351fa6013c9cf8d8510cf412c0ae896e82ab1ed4020901d006a3ff40aa8087207e3c7c9658e35217615bcb6694f51f751ed6020901d006a3ff40aa8087207e3c7c2ad85a31c6a0bac03287b48d8b00d47fe8087207e253443389f10d892536043903f0de61e82362c041203a00d47fe8155010e40fc78f88671f76) (ReplayFast.packedGroup 6 0xe42b185790aea407481a90292572174c7bb87ed082e413c84e888f23560acc2e8835e800f001c17f8fe8807b158cb6640078e62000480680071e3e00f471a80431f763fa491d8ee700be02fc7fe8d3905ca156c2b185790ea2407481a87032c9a0214827969b07b901863fc87ef0dee40d2021cfe9008600f471a923b2a163b9c09f8eac80870234037803d1c6a000480680071e3e010c3988fe924763b9c02f809b1092487c05f8ffd013a3eeca7b85a700c102761728d3281370004806809d0136156c2bc94f7206a3eec3fc82e51ff902b60428efa811b02347f440a58d0a08ca046c0071e3e0004806803d1c6a40a42ba80a5011a3ff420f8fbb00de010c91d950b1dce3ab402f80cd013a21248fc88510a6e039c36386fc814b1774737408d800240340038f1f0c42032a037c03d1c6a001c78f820703f63ff40468f76807b000480680071e3e010c3988daf1e5e01dc7dd94a706d600f475685dd1dce0334037902902823fa49cf904b014a03a41a190451b92156c2cc86812039029642988f10f0e1e6c822855b1b9101be7f48001201a4c9c381806b8c42413a01ec049007a00048068077000e3c7c30e90350b5a271406280071e3e08bc01ac035146900f6000900d00ee001c78f803d043e018630e9034807b02b47f440358002188480640078e6209f46d780070c5e00d471a83f700ee56740259359206a529c27a863502e6085c4318437005e047419a84b501b60944905403580d640a4000900d1b5e022401c8575007a3ddc03080351f760c3c534925f1ffa01f482782011cde1be404e884923f214da01ac03d1eee01ac814803500cb02fc7fe4035800240342ba803902aa00d201ec06b20521cc413e8daf02e6023404095391ffa29a41b5806f1f76019480e92b9206a083401e8001201a15d401c805f028649840508ead108e014442a9319005d01966d7808114d23eec0468ffd0e6254e403781730002403403590290aea00e4044827d0a7e019493089d31d5a3b9c7378051014a027c2d888490436260a035c0070e62000480681451c6a00e4035855b0b4e164481a901d0c6a019404680812a723ff4037820d0142211c9288fe924764b6477392f520950556b7d82e511210516003862f07ee16ac9ac90350c9e18d2065c7ef209d001e00380bf8fea414a052d02902860424000900d0aea02245af81671b920e1482287872095001e003806a810f53dc7f4406b8e62000480687510e06413c829861b0fe640d2003c007203a165481a8001201a186c01ad04f0fce414a003c55b000240340038e3500723ff4398853f00ca00d4b6194a72a720b3c7738f77290e08040358e6f262901ae2d382310cb62f8c5dd810f0bfe2cc201ac5dd1ffa001c71a806f0ab601ac01a406f9b5e0b947dd8fe900ae3c14aaa838107de46ea035c0071c6a01942ad8ffd000240342d390350a862404427861b271a413c92f8fba806b38d40328001201a00e47379313013d001e13e80770096529c1b580070c9e05cc431855b0b3200bc09e811f203a032c773806b24ee150a003c077294e1cc4ace84f51b5e3cbc7dd8f771efa1104003855b0b3240740378034807b17747734035800240342a188f923f24bb2003c04b04fa01dc398959d079200bc25794a709ea36bc9d78a8327dd00066d7803500b2000471a8007203a00f481f870525c6169481a90a3209e021c7e987311e5e35ac1808077060a0b44ace8fbb20523ff4062864f003646b41ed85650c6a3462043c035007a40fc9719035000238d42d28007203a0ab40388729010e193c7bb86351fd224d4b77828d06be4db411185491ffa240420b92ee810f00f481f8001008338d418b8fe8807b000471a803d0b3e001c0528fe900823bb47e94041807a021c47f894b00823eec379855b05ba4c82052c0411f76000471a803d0b3e40a47f4870b14063f4a043c087000238d401e859f2052168c81a855b000e407438d803511ee1c1c7bb8ee710c6054c7f4408780823eec0008e35007a167c8148007203a021c4a292510e0e3b9c3858fd305fa3fa2043c2d700823eec379803d0ab6001c94d901c808300f40008e35006a010482794930802497c43f80bd0351010601e855b000e407438d80011c6a168c81a80411eee23dc47f894b0b3e40a4499878b05ae41146af8fe880831c4c0008e35007a156c003901d0e3600d402c8daf02e601d410b9227019601047e982f7017e0a9c1549265027a0cc41f784b50872298ca708ee706d64c0a020c0011c6a00f401a8173042e225c82786ef00ea156c003901d11320b5c17080411ff9001e0008e351aea163401e903e8003000481f80871f76001c3a9901c800f00d4000903f010e3eec1878ffd1b5e01640528f7720ca3f4c16f806304ea4b8c81a820d04f606046d685250ada05547738fdd000e3ab4065803325e620b451385471092211c318885123564b9420a841102e242ec2ce9029028a039c07484c30652127a0aac0871f76000481f8daf006a01640528f7720ca3f4c39492e3206a15b41878ffd05be250c825872b1fd20c2ca8590991d5a40a40198720814b00d4000903f25c640d40438fbb061e3ff410680891b5e06c411880a5203a24fc7e98a6905f201f43cb8fe8814b000481f80870ea63eea043c035000240fc3828059010e35c480e4087806e)) (q (ReplayFast.packedGroup 6 0x1060038001003a403471a8039207e0194020894680cb001c0008fe900ca403400a8859207d018600e8e35002a00048068007207e1bc40308847109a49444a585450119018600e8e35002a00f4003903f00024034030858f0ba6152c2a790351dce017c30e90f11e3e07e4101935b1eed0186000900d003a38d400a8007019640fa01ac05f151100767f48007207e00d48228359002a00f4003903f0002007480640359b063eec030904b273e3f4c01a8001201a00f449c904f0c3640d42cb809c80c3001c81f8001201a005401e8789205200762d4815d0b2640d44eb901c802b00f4003903f00020074822806b2096005471a87891fd240a42d4830c802b01847e982d7000e40fc6d782eb05d23fa47fe80151f750186003903f05c60b7471a80611f7501ae003903f1fd201ac7e982e305ba38d46c18fba80d73fa416b8007207e36bc0358015273e3eec1748e34803b3fa401e8001000e40fc00e8fd305c638d418685a906b10076003903f003a3eec1748e35273e168200ec2d7000e40fc00e92e10b4101ae003903f1ffa284450e401d85ae001c81f8001201a36bc00e801300fa01dc0428ee71c6a40741758ffd20c2021c1aa834f1d5a368403586f4810f418415182a707da1b3c368921d059e0ce49a9403d807a38d40438daf05ae001c81f8fe905d63ff41718fd305d23eec00a90450f0a414c82580a7070a4f840098e7b085610bc8309058802b1c341ab8dc3054a005400983f307da0b4c90e86d706724d4c166408780024034003903f0de2026c062901d010e1d144b18fe8810f031480e8001201a00f471a8039000e40fc4a5884d010e02fc8144087800e40fc062901d0bae021c2e08eac810f001c81f8001201a00f471a894723f2252c42680c5203a25ac8f1808720510316000900d007a38d40038ebd207d026e01e8e35000e40fc000900d01360314065cebd2039026e04d90290002403401e8e350072001c81f884923f2491a062c09b20520004806803d1c6a00e4003903f017f5bf477385df1401026e7fe8001201a00f471a8007207e02fc4a2894b2da246ac80e884d116e3ddc2e885d31dce017c878809b041a288c4b940bf80024034003903f0de24a6c046c74500de4072043c5d31dcd01be003903f0e2e290a032c00704ca40fa01ecfe900de019480e803d1fa60bf4b2d8ead010e40d4003903f000240344ee88fb10d5021e003903f007a3f4c032901d010e3eec17e871b00ee4c7478f808d12523ff2046c03d1fa64e7c17e806504524b249b685e480df00f47e98007207e0b5c0468fbb05ce3fa47fe939f209601bc81a822926da25ba037c03d1fa6001c81f808d1f760b9c7fe830100de3c7a046c03d1fa63fa4043cfa3000e40fc9cf886680cb3fa401e8fd312e655cc03b827d0002403417e965b20b6590c0219035142e012c327802f02ee1962021d65b05fa416cb21838106d64c34207873d06d23b9c4b9862f00ee09f4003903f149a193478f8f7702da019c0218ffd0c9607f41e481c9005e21a4026921f247e3eea021d65b1d5a0334000900d007e148c6d78a1325ae3eec09e8273269d00f601e8fbb00864114030cd831fd1010e01e8fbb009a001c81f8001201a1e2c7f490290612295c0ae936d203a030c02191f90dea3ab41aa962d236e0a8a021c07111f24cd201ec007207e0b740468947007901068fc84b2807b00044ea900c806b00048068007207e0b747474007800240340038fd3007a38d40208065006a3eec7f480431e3e018411180872636031c03c8159203a3ab493792d10f35021e0038fd3006a3eec01e8e3500ca0004806859911de4072030c0431e3e00d47dd8065007a38d40038fd3000240347fe82d9010e40d40308599203a358c5158f7680c300d47dd80071fa63ff416c80431e3e0194020803d1c6a193c0304087806a3eec0038fd31ffa0b6401e8e3500863c7c0258065008216b495f8061a0f63dda021c0071fa600d47dd8065008200f471a8001201a01847fe82d91a661874447903524a216b4021809c80d705ac825403580d640d404380351e3d021e01e8e3500d640d47c18f770b5a499c0328041000e3f4c18782251ffa110c063841717e632cc22e8d1f075a3fa2037c0010c3a4032035c00100de4032032c041007a38d4000900d0c8e40d42af901d0ae240a43978fe902ba4c9c759870300965bd2020c03d0081010e000900d007a38d403c931d0fda01ac78f403d80ca001c7e980630002403401c82df008600f4450884d11fe4e3c050903504023ddc95c809c8087010c7dd8001201a156c2b1901d0e5e021a01ec0071fa60b7c0318001201a00e401e88ed11ea213c9c780a1206a08047bb92b9138d00f60038fd305be00048068039007a3ddc4938536807b0004806803d203a010c7dd92b9206a01be30d904f142e497c1858fe8807b010c7dd827b000e3f4c16f80630002403401c8921259e4b947bb836b081e01bc480884f271e00f4050809f206a3c7c0fc813d00ae05cc05f81352bd902fe0218fbb000e3f4c16f8063011239bc04d85a7134e3fa2037c007038d010e021806f109202368fc808c813b49bc80e409b9fa6412c1af9082811b0004976900c80df001c7e98001201a010c16f8039271e5bec81a8f77257240740038fd31dfa28ea021c0071fa60b7c0318001201a) (q (ReplayFast.packedGroup 6 0xc8e1414780063ad20a2c003035d050e00187328283000c98b41358006256a099c003133903d600180f4825b000c23c411d8006142a07cc0031a8103a60018b1c81cf000c58740cf80062c12066c00315f9032e0018af6818b000c57440c180062b5a05dc0030a1d028e0018aca813f000c55f409d80061c9a04dc0031571021e001813480f3000c55a406980062a6a031c0031529017e00181e6808b000c3d7402f80061ba2004c02f00070114001805f086a002202fc0031fd50116001846f001100de25c941a805713ac8d040098012000c19f8044801300ac00489968057000c01b8a0f0056147a01bc0371502017c001839114ea13740318237067e29c4194964511be2384468887900d21a5c15a406984f6000c19f8fa71fd629c4140824d04963b2c0c083d5100e20142058a78806f000c01b805f800601a402f8a8080d32904004899700c6137c001827d0a0a237c8c9918d13de206c3be8a7480c7000c13f827b097612f453880f9141d017e19f88c6806f13cc1f04021899e22aa00cd1e5232a4602006c3292c0d00162418a9e8007000c002827d04fe09ec0fa93911b0e026c0068a8115160ecc5388a0f05321a5c9018fbd09c2290428288df0b9e464c8c6968b26c613d453e400d800600342fd80050dc61b7413e827b074a3f547de902b0032008401b90470f0e1e0c8264021803200341d285fb0dc61b7401080bb0f06546201bd02b027a058471b85c306c2403a00cc003001a17ec8158db104f63ef413e8fd52722001409e810902a6054471b94631d5e171c00c8fff062a41042c088c8803309f47ea8e3700c600cc13d8fbd08920c8400c880f20a2134484e83db112a2b7c42685ed013d00666d986d5003220248e9816f212e35c480f402781f61a940948f48800707d400685fb00f2001409e86e30dba09f4010827b010e0544013926d0bca54642ad816f013a000c70f8e211c021c8c034836f056e226c8fc92ed0146389a001c55b04fa09ec0018fa51daa00dc02f809f109247e49768fc301471e1c3c485c30b1640e2001c55b01463b4c83a80032735028e2ad803706c241d476d85c30b163b8c3c58ee0813b09f413d8faf1c563b7c7e389f500d21c8c1b79072804f003404380fb02a217ec03c8005027a02748e984d1004d027636a827d003209ec0c18d8b1b12367469b809d06c214f46cb409d8ab609f413d8d8b1b12367469b89f5109247e49768d971ab6162c3c58da2810f00342fd8079000a518c403808715020e94558809d23a6058411f810914b213a424b409d810e00340028a81074a2ac4a3185fb0b8e01e426c809d021204a424b409d8dba1b8c93684ad001a0e942fd80210139021e00685fb0b8e518c03c86e30dba008406283a5010e12b493680a3013b179c04e95190d4a162c27d84751e49028e36e86e3010e49b426c84ad018a0034a318805100e17ec06080790502042409491df0c8a0a6428288df11c2464c43c831f0302354c0514087801a03141d29463100a201c2fd85c7018201e4002851f23a60a6411f8d37010e00846ab8235001a04f436a827d003209ec2828d511b56362c6c488df0df6033c46883d70522225442689f50ab614f2062c00d018217ec03c94d2818303f444140a78bf603ec2e540a191be4634a154079801a05640a9815d000a04f437186dd04fa01e434785c70bce362c6ae8d512dde01a40668da30e3a1e0c1b5930080f301e4006815902a60574050809d8dc61b742f2926d100e474a03cc00d02b205742e5400583ea0304053807904fa09ec04e84a71b8a001440987e71b4502760068079014e031414086dd0daa1b9c16b83b3013a1bac0ac880728c50276006815902a6057437186dd0daa49b404e85e4818b003413f8281028e1d7a060c2d700f20034053815302b2144c0ae86e30dba1b5437382811106172c1d980a1100e0014375926d0bc902fe0b6803b000d029e48a80788137512c006408da0ce437c84582db1cc101e616b800d0dba1b54046815d02b201e43a885a50b8d01e603c809a81431b5404ec65d0b8d026e13d8fbc811b09ec13e8a8e80f301e40ab408789ba137c525407985ba410203bd3652c8901be2758a6480c346348c9806104bd01ae331920880cb464c8c6965f00c34fa484a4043a61a10ea020c82109962ba201cc81f101500d6099812d005e2c3cb42401d887210dc25a401584f600bc19a83311ef60b42003c067019a4d3a000c001201a001c81f80150ab615842b9857b0aee40748148e35206a00747f4804314ae0fa200ec007207e000480680150af638d42b990290ac2407400e8fbb14ae3fa200ec01d1ffa00542ad8001201a001c81f85732052158480e806f0aee40d42bd8e35006a087c1128f771e3e48fc44791ab1f023f4c0218fe8806b00747fe80150ab600048068007207e15cc8148561203a01bc2bd8e3500f215dc81a8fe9008605747e9930f01823c7c00b923f111e46ac7c08f770c9a174c8da401d800e40fc000900d002a15ec71a8573205215dc81a855b045226bc7f4401580024034003903f003a38d40309029002a21248fc917a802b001c000801d007a01842d990291c6a40fc00a803514010056003803d0002007403085b30b7238d40208ffd201a40fc45b8f770c9a00e400a90292dfa3b9c050911503f2081c7568e131399) (ReplayFast.packedGroup 6 0x3d449e80da82cf065c07a415d81ce25220acc6a5010e08f44d0869282a713249ae40c3889e0efc76340718bf2178a026d1d51a3500f60b387470e621b3c3f987f50fce057401e81fd00e2072c02690d91ea6188489890bb2dd607d2026c7f30fea1f9c0e587470e621b3c0268f3f0c42439485d905d05ca5bac724404d8fe61fd43f381cb0e5a1cac38a82d9009a07d48578f2d02e2188420c908f126a3bcc1b78182809b0b7c3f987f50fce072c3a4872d009a3a0470886210832399c0f98158809b1f9c3fa87f30e8e1d24398872b0622499c026834f06a6054c9f6840702b212a41578451038e0e6c67f8075075a030a0e5c72d0e6243cc89e917905b20b7c20c90ad040e39fa038c1fd007a057429287e70fea059c3a3872d0e621cac367871503ce085c10c90dd228a01c496d88f90436421c30e81cb2dd644ca10dc61d217644ca10cc1e703fa00f40ae87e70fea1fcc0b387470e921cb4398872b043243e48be82d905be42fc744950b0622499c0268ec9069e0d4c0a984071e0212a41b78681038e04f4aa1421982ce1fd43f3803d03fa079c10b815d0e8e1cc4395871504323f420f9cef703e63bba10cc63300e20b6420c926b0c3a240445182bb0efa42f485d915c842f1cb43988f571e823d7c16c82df08323cc470a820782b20c4493381f386a64fb20f3c03d02ba1fd40b387470e5a1cc436787150c3e07ccb7581e71e72382c16d90bb1e4d079e0f38f4305be385a0f3c1e71c0e0b9485d8f2283cf01c431987990832079a0f9c61f03fa00f40ae85250fce1fd43f981670e5a1cc43958715040e3c2413a8071042e3d647aa8f4f0f324b6c37c81f2842f1cb416c861b1e523d6c188926708320d4c9f68158840f2af430d8e0d05be3d3a0fec03d0fce1fcc39881fd21a2432430f8f3683fb00f43f387f30e5a07f47a5911b0c3e449a0fec03d0fce1fd43f981fd1e8a43fc30f910283fb00f40ae87e70fea1fcc0b3872b0e2a0b6416f841902b207f4103906f0622499c1e18e40840f01c496d88fd1202247c4518f5d05761e643be912083fb3954728861f1c11079e4b292da839709d416d8e5d1cbe1e6437d89e6807b1fd40b387470e921cb439886cf034e546c0e581e70c9e110c0ac81fd007a108c7b441fd85b24dda0fac1f51cb20b6c83f41f585b20b7c71f41cb8d9e1d240d3951b0fea072c0f3c7f503ce059a0f9c9e711f1079e3988e7c83971d1c3a4872d0e62193c2218159007a3f0420d8f6482e344ec16c90aa82bb1cc43978fc502ba1fd40b3872f1fde0b7c714416b8952475a0aec7f502ce1cb4398872f02d605c40ae844302b23fbc20b8f6c82a7054caa341c7873608bc9508be082bb1f9c3fa87470e92193c03a815d0812499ca85834f053a1334061840702a6036c655415d80ea1d243a3864f0fce1fd4395872f062205740e382d921423cac310908c838f44d47a88621225905c60b3872f0e561cc43a487f50fce05ac3a390e902e2193c03a8f3d0c4243840aec9351d6205742f241718e5e1cb439890eb21ae3e54221841b02b105ae3f387f50e8e1d2439687310e5e43f4862910f05b2106483681590622499c22183c3099a193c20341678e921d1c0b381711971059e0e387490e8e05ac660872d0e621cac39781cb10421a54357892b125a464c8c6887926ce32a422a8ca103ce3194b6a965f2cb206c4211810923b2059a0f3c7470e9236dc5e39443184236fcb5f41cb8bd617cc5af81cb0bca37446548109154231920e3c7490e8e05c465c88210e921d1c0b58cc102e232e4398872b0e5e43dc98484f103961a54357892d10f2071c3f687b321ea32bcb5a943b283230820e3c4cb101d05ae3a48747103e05c465c816b21cd05c6395872f035e05c43a4874709c21cac39787411982071c650964511be239c8c688dd26ce32a40e587950d5e1d9434b8b0109ae30820e5c5eb0be653242f241c7834e361a0b8c7490e8e13844ab88e92c8a32840b887e71b0d05c64ab88e92c8a473c650416f8d063e3a0acc74702ce347c395872f02de1df467c81590fce207c69391cf19ba12ec34a84e102e106d6ac989b8835f1a742fc85e082b31d1c0d78d2702ce347c3a48cb302b237cc9f38d0d26e2337422b8285278a1fe484541af8e8e05bc3be8cf902ce347c270872b0e5e0564a358c49097a1a5c0b8c773202e2e242f58aea82df1d1c0b38d1f09c21d24395872f0e8206bc0b887e7103625e442087930bd605bc8e7944f0bc905c60b387490e621cac3978715224a43dc8b580711b0e0ecc1b5817082b31d1c0b38d1f0e9232cc39687310e561cbc38a87ed0fde1ecc0ac84571a1906be0b387490e621cac397871502de0ee41dd836b034e43dc0c1916a834f1f9c8e7416f8e5a1cc4395872f0e2a4494891910d219e1fcc3f3926f2232448447e863325a9059e3a3874919661cc4395816f08aa33e4410877d02ce376c6db8b8917e6031c0498e86830701c40b8d4af24dd05be3a3882119ba1d2465994091a1a4dc447941678e8e323c0b395b7171105ae3f693c482cf1d1c3be8749196620843958fe5075a3374a048d0d26e20a147db415b829e3c320acd1372286437c89f914700e21df4a5792da829f053c0c681931751053e620818b17d501060a795c48007000c0204035800600d20abc003133d05560018fdc82a3)))) (q (q (ReplayFast.packedGroup 6 0x2864a00877d0362190a0f9c0ab03aa059c16a8a3682cf02ac0a285290a4e2074505823909da235c4ba881b26ce09f450c41458156272433681d48157075405582f70cda0d4c26b8695028a273c167816709c217cc3b986af092a0e020a2c66b13f21a541a9866104b608e4276826b03e60e140d8888502ce596441086a10a96042432b9641028a196a1a9c66d06b10bde0ea80ab05ee1a542f9835306aa0e4e11c81f323b90d4e3318695236e36dc56e8353072312e4270877286df591419c88de86af19ac53042f7a892477c0cb82f70aaa0d7a17bd449032e0dbc17b83692ba10bde8ef85230a4a1f4c17b89b881570754055944b06ad0e1633089cf0d2a19ac331823913f227fc0f98975110a24b49ff96590d5e1ee408485eb1b790d5e336898682cf19b44f940ab83aa02ac1ab81670cd6152c4d94167a3be51242aa816686af512c1ab40ab83aa148c29280ab042e4002055c4d70cc2148c292944923be065c80085c30b7e02ac58085b6870307cc496437b8a4614a434a862a86df5034291852523be0bde2e19000842f135c10b947905ee094a1b4c1db06c102ae0558361a3be0d7e078810100110d6633189fe85ab14a42938239272e13b416a43578cc626ea1aac66314cd0d4e3318b0281ab03541169557009200221a8c81b0eee570218ac329005509462a9892b043f1a84a39421780b2428c9f589b883ab087c0ea96290a4614a41a941d5843e075417a8b1b04a2085c502831185ea11241888ae115561ecc585845308ba2bd454683c32b1e42a45368aa92aa226f4b0d8ac486230bd422c844f08b62c2c57a8a8d104250740bc83af1385085e17a944b1386035c12885232892477ca4b8181032e03c40048311042e243c35080cf0aaa51cc536431185ea2b8429187a507b626e46bb85c30cfa423a187c2f508b2112c50291b315e90c063d28a6e84a3477ca24852304a23fcc80290370fd60bda128c2510602170c182d40d0fd226e2180c523060e3fb217bc5c313710b3e351885b09e6477ca24815512910ad60848d7c83c3183c0f0819b274d087e17a8a3d0d2a087a13ec77702560eaa10fc27d043e28b213ec2f5147a0c5450581d5146e14a429392af10520c14224827d13920c3c2298a1f0502289213ec6a303ae46cc6bf841b1449087e17a8a3d0a52149c10f84f30622282a10fc82103aa28dc292821f0472379c6f88a0b0c9219344a4421f85ea0c0451e41d5856a087c0ea8a2d04fa36dc505427d856a07545168351043e08e413e81c523f628920eac35105ea0ad451e831506a20bd415a8a3d03aa239c46e86ac83ab0ad45058351043e138416782f70f7228940ea847709ee424cb4c8a1e86a30ad417a869514790bde294852505ed03aea2491df01d6525c151431784720baa15ad44b05690be627c807904cd0ad610f85230a520c5c27e944903020d4415a86950c4a244449686a9063e0be215ad449030208e429185290a4e1a5415a43538d2a18944888a3286a30bd41a7d71713850c5e10f82f5062e270c58584e110fe2aa425d831f14da56e43b189bd15ea2b1446f833f88ee0ce66fe8061057a0eea18fd44923be525c18f4317862e26b434a85f30d5224ac8c682eb26ce08e4559920314b50c5e27083170be621fc4f0899a862f21fc18b431f81e20a8a18bc4e10d6224ac49b918d11d24d9cb228a9324061a5418a8a46843f0bd410f8a0513921a5416782f5140a14a429387c313da0c5c41089f309c20c544e78297130e1dcc24a8828862f135c29185290a4e5034a3587a50c46243c12b89050b86377a091c123290d0c562948527062308e441442cf8a52149431e82cf107e126ca2643058a52149c356830512561254482430f89721164182430d8f4a473a182c5290a4e0d6c24d8828822b045427984c9047a5034236932f06a20ed425a817500f10be652d94150be6264a10fc2f5043e0be451e8a6d060a0bd429184d704aa477c0c085c310261e9410b890f231a4bc457a84f7299d0c1e3f887f7101d0c1617a82f9147a0bd4a2589c302f20bd4291900501ae1fdc57088211fda116458542f985f21a54180c5290a4e20a20fac46b03e90be631782f50a4614946cf8d991b2a162434342f789ce1f0c31e883f28990bd640f939085d714a42938904859f14a429282ce85d314a429386990e72510a171c98d145a3744505427d8a52149413e42e1903e4f0215cca370f860ae216fc81f0d750b7628e863e85b73df44f242d584d60b4e31b909480e308fc34e8d7b02723e340388781244658ea168c81f1b0d0b3e0f9925685730a5c51242b5920e1892159c7650f4a26e2154c1a92d1d0a8e0cb80ce853314a4293939725e10a463e78a54851b1a640c5970d2be10a061e1958e84ff1ddc09c811a84fb07cc48c863e84f71a7c3604275903e1b02139c8e91379087e2768de10cce087a135c2390a52149c345888d04bd0996113810904c2222c4bd95030bfa570210fc887107e087a11ac0b902c1089e2a593d48447396c46f421f8a5214940dd863e8437024c22d821484330af423a84f526be0dec1cd42178c521a24316420789ea0af41c981a5095e1124aa841fd83fa456c2b1916883fb15ec2b7914e83eb0f0c57141f38a4e14a446b41e78bf24ad20e5c4b9031255d20e3c769005d060e46e89b082e33fcc20d8f7081eb) (q (ReplayFast.packedGroup 6 0x1384b22941b11be17ac8c6936710362de43bb81390bcd09fe4108d8706aa2e442708b6d1686130c34a80bf16a608fcb22941b11be17ac8c686a526ce206c349827f16f10d565b684cb101e02fc5a984f3052202fc5a9823f06521df401581090d4a25a413342d5a31a4d9c148d20316f102fe148887f017e2de4a15897d11d213b45a182d52d2e2e4216ad527052302fc5bc8b6d05222e44050c4ed01425912148c0bf16f22db419484ed047250ac3be897512f2553c45a81b106e60ab416a8b4305222e2cad081b9170646dc598429196f22db427792e717061f641de829085ab0ab40d88b790986400c1de841d171613bc148c471087909662768239232646349b188d0840f0f0c2339550817f096405f829117220b54103881f1731081e12c80bf0522081c15fc32f070e0e74a404207801613b45c18b910972141446f918d11ca20648c9965f03625964084881b0eee1de438f87b900ce0dac11c89b716da081c1dd958317160efc0df87bd11a20cac08b869510ae506c49d882b0f0e1e243d382890a6a242a103cb6d1706135c1aa800b09da2e4425c850511be464c8c689ef2cb2206c3bb965f00ce0dac11c89b7040e0afc5c5801908960efc0df8b3111a2477c245832b06be045c0cb88571e8a065441542d589da2e0c25c850511be463440d87772326596408488e711ba0b5426b84b9018a1a5450d866b28362e542f595d6852302fc12c882105210d565b08285069f54a47d3429189922e0c1aa8b6d05220e8c1a7435589e20e7c8ff429189e247fa05fc259170613b45a184c1017e2e641488b9106a7088c282434f96c24e1c47940bf84b22e0c5a184c106d613b44db869705222e4428288df11c2464c43c965f2cb202fc917429184b22e0c5a1829116da132c2608821286e504c407876516c21e940c9943b050a21f443d88ad117e51741a3429189e20cbc1cf921b2d450966148825905b721fc5b6425985222aac5c884ed2c8a237c4709193231a2474b2f881903621ee426782db28ce3df43b28b8b00322cc40cf837928b20962148c2911be62e62148cb4305222d0c5b684c30d2e502427687b310420b6ca338b912c8a041c9518e2f0bd617b4330898b03022e545988409230608cc1fc85c885b711ac23e848317162e4400c8b3085230dac27689b705222e4425e850511be23848c988792cbe596414c80bf05ab396c5cc40bf801602fc8c342998d3248ba148c39f08fa49d2135c4ab26f1002e294852704d6002ca4a8975069e220434b82910302092c24788190f720a6416a8489046e20a43308905121e20843fe87a506f50a4614c82d5091209ac00586970a52149ca4a8237105219844428db70522297c1ab429185320b546db82db0a52149c135800b292a25d434b823710521ee484a881906aa139c14842db8532208416a8489001609ac34b85290a4e08dc414866110021d1c00142d58a52149c135800b292a25d416d82d50d2e24b435785eb046e20a41a9866b06a227e216dc2d505320d3c440800b04d61a5c2948527046e20a427684eb09ce273c4ef89ed08e20d4ca1d81e90f9e0b6a16ac26b00161a5c2948527046e19b4414429985320d64135800b0d2e14a42939495125a1abc2f58237105222144ba8a5b28520b54b2c877716060e060848eba85330a6414b826b00161a5c2948527292a24b435783590be626b21acc26b001614a4293949511c20ba214cc35904d6002c2948527292a2384174826b00161a5c2948527292a24b435785eb046e25d457389ad09ce0a642f78b0306a22bea1acc26b00161a5c2948527292a24b435785eb12ea1a940948dd309b2206c3bb85e6869f002c1358697046e14a4293868a862f0f2ca6643118f961f1c017430f81ba1d94a3142f78d4a04a42fd85e684d7002c34c826a85d71384b13426b85ea149c294800b046e241446f826b16160ba625e961685c7237cb4b426b85ea0d3c00582f505c6281434c82371ba229b427682e904d62aa40dc83ad283a2bd2171c00b0d320bd4171887728762b8406b89c305ea462c562800b046e14a4293877d1ba229b446c897b28510b8e005823705d50ae64108262856b1834a8f41d58ee2204a055c76b22fd01462a585f72b7d002e17a80ab147a002ca2589c2801f181411e86a11afa39b43498121024a183c004400b81560bd40ea800b140a199c58d866f162628f40288a6d02f220845858311056a5b2a005c0ab05ea28f40288a6d03aa1b2c007800b0d9207e4a2589c302f2208458584ed01ae21fc5708aa92c8a237c4709193231a0c5c45e965f212a186430b8637076221b2137c6a10aa643b432d94552c81059e351823d0bee35f43498e6d0c1e021a028c2f5015628f48ef82f50156014458582f5015628f40ea82cf1b6e09ba028c16700a20bd40558a3d03aa0ae4502866716361a8c078805f02b209a215cc2f5015628f40b391b715c21a948d98af5077e0c3c0cb805105ea46cc57a80cb0362075c93f8b1a84df2c6c3338a04816302c41c680a9001107ce351805f04dd059e17a80ab289228f2055c695015505168e283b0815702ac15c8a3703e6282c0b385f3028a1abc495918d26ce4bc450c953314490ae605581f31416059c2f981452a9247dc50c8a4f145907ce0b385f30725059e055898d0a5214940b38a3703e6282c17192030572) (ReplayFast.packedGroup 6 0xa8ea829142825f074400440cfa91212a4a4581d7025e033c151944088530fcc6c3440d8f724f6c1ca43f787e21224a24819723e6000cb08835e87e7208400543ad801650dc8f985c1104202fc1bb92ad02f10e8e1428e3a86b3007c00981aa86070c0c10d4115a92e4ef44108aab022a4bf40b993ba813b1a94842809c86ab1da403142ffa88e1b0a005c2f500150a468c984b908b252d20e4c2c923b1059625495aa801702fc0b2800b18b234bc06b967b1a39002e0b28d2f017e035c68e84b9162e002c270850511be464c8c681c924063274b2c965f28524254084810b021a06c43bb87790f720a446758289207a34a2144c4b909c2141446f918d212a464cb2f88e1117a0d643d3828909fd0a460b2800b057e072207fc0ff0011072605f8d092b6e0c7c64e416582ca02fc2f981c9052237fc1aa42db85fe1ffa148c5f30eea519c6f184bd0972310a0e4c165017e314434b947f0d5e33944968879239e1ecca1d8d1482cb02fc00581c9052205942f982db0d2a137c26b810728365b5435784b9125624dc66b919311d2067c3d9825f0a0e11a420d8cde85b702fc00581c9052205942f980cd1bfe31ca0b2cce515fe17cc34a86af125624b48c9918d123a22f49018c9509da5b5412f82612852019c084810b0eee1de4b28833705b634540b2825301ba0e8c1ac8d2109ea11dc17c4359a31a50a438f87bd037e0d641d6819507950e8e3b38289069105963dc8aff030206740cb800906b205946904359897e4634a14871f23261ef4af99363037e0f8c143c28705120e8a16dc19f28ee1ecc241946704a64cdc0128d4b0ede17041e384651a790a4615f81c8836b1d043f381b48393002c05f8359063e17cc34a84e10ee61abc25c892b126e464c474850708920b6c9b48cf32be6067c58a83c319f50536a24819d0522477a03cc1c9081a0042005c0bf07e6002c6018d2f01ae347467584bf00f2278c62c4079801634bc05f83f31806035c68e84590a0e238448e88df231a464c67584bf00f20fdc64e91df2b6e2854b2f9429212a03746848d2903621e1c3dc852d02990fde2f585f11a6239b411e86a50d26392c6848d7b027259440bd85e302ae58ba03ccd2f017e300c06b8d1d08b2141c472886111be46348c984bf00f232748ef95b7142a597c84a80dd1a1234a40d887b9292205368f68cc280f3035c68e823d08b2141c471808f11ca210446f86a51c9634246bd813912d226e40c6876511961e4469887772409002e05f83f3029a01e42f983f706aa10ac25d842909c251fcb22800b1826237c4739193231a2374b2f909528f606c43dc867123da31541dd9206885f138434b885e88570d54901842989761384b2288e110f25214b0f8c3886ab14346174079817e17cc1f9814d00f20d546ff8bd686ab13841aa84bb0fa90d568ef80bf18e60d5400c8cdf09ea19b44d8898f1256112417c4079817e17cc03c43578306239a03cc3f3029a01e45eb84bb2c3e0d5a03cc3f3029a01e411e86a51af604e4349817b12d226e43b284e112a61ddc2f485e7010617dc4604079817e01e41db84e12c8a237c473918d11ba51ec3389367240e341203cc355047a1a946bd89690d2a19b4a0d898f0972114c66b807919bd0d5634a8354883f5944073414d87e602fc67285f328fe31441ac841f017e32548ef85f317f610a40a690810d61053627a80dd125624c417c886108ea0532214cc9517f634840dc869509c9107e05f920306b110560c68212882317a4349840b82f658ba1acc69506b10fe60bd861087e702fc43f83f907e6300c69780d71a3a316464e845909be27da1f9c3f907e621fc05f840b0be60fdc34a84e1202e1abc25e84b9125624dc6098c4323264634474801927fe597c2838c4b0f7206c42248f7c88170fe41f9887f017e2fec6288c950be61a5cb6a86af0f7224ac496919310f24794b2f94991a4206c468a840188d63df21fcd20307e50fde2868baa87e70fcc43f80bf180634bc68480d71a3a316426e83f588b227da1f9c0bf0be621fc05f83f30eea519c1fa84b907ee587c5f143f788b219b44c743f599e61b8462143f390fe02fc628869706b105360a6809319750fbe3b8876b005d0fb63f58fd687d31d949db43e1898209321d4c4c70752476a1efc77d00550f7645c83b287470e8c1d943d786421f9c204400b9826285462540078016001a014c00b00510f56005882e8023002c00843cb801620e21d9c00b12110ec6005893a875b002c36643a3801620d21cec00b10550e4e04a95ae870b36d49f5920c86f7472cb2c4079a8ee133c1e1846b27da500c01280e900f259421acc06f1a010d5e9018be286ab1ad466642f9a31a42543dc91932cbe06c422182c926f20f241af42db80de31fa16ac81f02dd0556a24815523bd0a4607782a284ff473c3ba86930f3a17342e5870f2442005c308423b904a4e4205fc0bf16a609fc5cc8221172208ec5a1880d09ee13e45c58b792c3e4d9c25c897d170623a48db9181166108ee05f8b5304fe2e641108b91097a587c14842218d3e13cc265882304760884a1a427f84fe0b6c17c8b91017e2d4c270964505aa237a17cc27f017e054c5a940cda892065c8ef949705f203c4066427f96860d545b6877504fe2e4425e84e128ce2e0c0c996da86ab02fc5a986a50d2a2d0c261827f1722))) (q (ReplayFast.packedGroup 6 0x46fa233c5951a4110fe0de87c3237d07be21f83c903dd048e19a85a681eb049c09193f103be03d408e4403a7e2077c97e42938786119c14984032c7242a2199c92d10f2461c0c081f4853f124c3ec429da51a3b3c0d541f58f6607d200ac4f708d60f0c14f84cd047e0ccc031909303be07940d8923505ae024c108818108060a7400a93b0813b525c04e94488b471f0c9fc452d899620520a5c109029510361d282bd081a4d7a1a3c4bf08b60a14296834701ba12742d144018f86373a1b4d497251a5122150c4ed2809078e2f686b081771f3c27a823d099e11ac09a83c32baa10040f592e9005e078c05d871105420024202833506d1162e25e86970b164a8a30bc5f328fd17be33c82268bbf00ec2a041b38366039400345dd8bd60e0643c83808bb71e9425f8542882b113c20a45d98c1224122ebc4bb09722d9a2e7c1e913f5172635181390aa617a22d8d5f1185116b6af985068b5709a497e45a9857a0c822d3c4f524d11696b228c6a8b131624b3545a3ad42094a2d0c107180d162e25e85a10b16528c43b8205264516868c384bd0b16082ca51459f937a309a2cec4bb180d14e609585388b330a1479a459789c650ba2cac66d07f5036606c85e08b270a141a2454b8a96087a2c8c4a92c15163e08487770db513ee33684fa8b1b208481b41159b6e04520e5c4590395162e34b898a88631ee448b43fd88621cea1b4c3fd2b6107460e8836886f3120c1bc4429803a10a218bc7c9062d01060398040815b49c4056458989ea1f8a09ac4f50269161e3508d908adf130c2e745658d2a4d1a2b0c4df2939157e23a971a88c70b9c23145598efa19b4b5c4557821200aa2a4d1f51361151e34b84bd06b50e064ba8885285259643bb83808a8b13b42a586a123264634130825f021206c4aa993550eee568c32f4543889e47022a0c16d000d14e62ff95528a53114c940452780be252202bc4bb24a5014e155805700a6094a22fc04908bd14962bd919a88671904ad64431a0b610cc218865a8a471df48b2451f969a50ec59a451d8dca3a121b3c6a106cd143e88891130aee4422285d2ab1c0638941058e2c89ff57cc7f9401daa4e0072243c4872bf113ee3358be0898f4fac2e344b3862220020f5c2c903d64c2a234d2010fe61f6c398960d0cb50c0e0c6866d06061aaa1f7c5830aee39921e6c5af009e16da1b3c26901350cc62f993b6803b55dc00e422d990a07b6a1d8c0e83b7313ca1d8d12834f15848a8417b8cda2ee207fcb4128762e02055cb3f28762dfa00ecd87003a19f435083310156152cab491ad02f607440ed83cd034d02ae43f8331003a19f407f89eb045a4d240ee81db239e1e943d587b10f3e0d9c0d385ed0155069e4f586a10caa069c348921703da1d7c04d84fa86cf2d045c78b8127662e22198c01d0cfa075c11640ff803a19f407f4295810e0cc207fcd87003a03fc1164269848220f2116c9eb0cb611b435089eb0cb218341f786912692155411683310136174c23c928b0b9508b64f5846d0d42040c0ea86590b9a18341f741d5809e016411640ff803a075c0ed81d103ba1a840ea9569079a069cacf81ed013603fc12184fb0ebd07b608181ec834f1a840d3826883ab21fc00e81db03a219440ea829501fe0cc41219328852b040c02791fc83ab075c0ed81d103ba075407f8331035a03cc2e9809b0466231424583b883ab154c08181d5065e07b626a87752d19075608192111c8a57741dc848b052a069c190413b89aa1ec40ea407b8f6200ba00ec01d0cf200742a586a12ad201446be85f71b0e1dd48e785c50b9605ec3d8853b01e601ec051805f027505ee26a854b0d4255a432d87d30f9601561f78812803b21fc0f6852b10fe05ec8e787750d421f3c3d887ab003a196432d860f0aa61554017876d0ba2177c02a401d9b0e473c3f587cf000213543ba8b01291e06a435081eb03c60d9c0a78d691e323c5c78686930dda19447888269297e567c00e8f0886cf078c0f591cf0f561ec43e784d50eea2c04a4786a10bde02ac32a96f30d2209a42ec959f0eda00742344269a39e1eac6c387eb0f621dd426a85e90662028c08185cd2ae2013c9ee836706421d84aef40ab8d4219442a98693005e36742e880aa83db14ac259417b8a5621fc3508d8709aa1dd48e787b10fa605ec3d586590cb61a4430785530f3e00bcab7876d0666177c13484fa82f7361c8e787d30fd613543ba8b0103521a8431784c70caa05ec0f6814f1e2a3c4478c8f171e1a5af4376854108a2115c22e8be683db13543ba8b01239e13fc03d81ed010e040c2e6804f0cd640b4809856f1c5913fe27f8331235e01d452844ff82064adcab8955d2331131e35086510106154c8e787b10f561a4c017823f256e36e202ac5c50b96015419844b383524eb45778f1486630cc40798008895b11bc2d74417a1de105c89c44a789a6002407795e6893f138449589372be6468a24dc66b16a10a06235828086630cc4004449789c2504224ad46d113a2c348a4448f89c213acb5d4479810e183c994967e88df1d1c3a5802e88db154c3e5865a83fb07f44ca43318662036a234c73f005d117e025825288ab18343d1443dac8259fa21dc67d0a965c42097c4b9145d03fe0ed812e81df03bc07f443987921d7a21bc765060910d622c866d06b510ae06584a92881) (q (ReplayFast.packedGroup 6 0x314c68b82b305060efc0c9943b10ee21ecaf98bc885670e9405b848b2896314c192874d0e922c0406288050ed21f6c01795b91a5e115425482aba9b25a8a13ec3a5016e122c15e949b06460c6c3a69249055603dc12e83370eba173212ec635005d068604c80450572345c681944b0652314cad0877d1a4611dc1ba96a2813302640d080452c26339a0d0c04502bf0ae4673409982be584c04c415f857202660228bfd192e026469191e5111625ec0dc942b1a0656e4aa7827d1a5d026604c8045192e2ff432f8d0305e21df469781bb2a9d02660228c9717fa345c04c8d232b42340c8f2888b12f6113c12e8d2f28521ddc29c8d2d0cde0fea04cc045192e2ff40af81a1008a345c25f82f10f9e314c290812b197a0acc22d8d2d013221c2178cd0306521df42e5802a8343011468b804517fa06343e781a11a0604ac2908cbd08b60a141598d2d140e1d0c04c8875114a0bc2159c5ff0bdd068625f84ed065250ac3be897512f2553c48e88bd116a06c41b982ad2616112423a82b31979003e0078f7482bf325c68b8bfd1a5e390c445897b037613b41b2818d25524b4c3dc845b197a1484a158d0281431a841344045a89655ec0228c310142068467084db067a057c3388bd882bf13e4093948927e233ac0e981cd025a057cabf864e867b01140d08ce10142512cabd8c75142a56e45ec8ceb04fa591c224844b08a2336465194670f6619f4aea87690ede077e01783110e921ffa0d0c0a102ae0284022944b186255ec63a81a10cbe33620d0c4df2ced02860228ccf28960682022d44b008a028411f833d03be049c20694670ede18ac35185888c5707e427c81468b130eac24ec6930c1a028a206c4e1081a5914a3e88e0881b31346228893130231620efc0a1008a512cabd81df0817519c1a2c1290d4a17ec0f241dfa00e237c470887903be102c06e81290bf60d12205c2470312587c67a43458d4a518c0f2c5e70962178a0efce4b1875055e0938de90d4a35ec2fd85e703ca077c2f1812d26e6590c2e3853b02ad0d0e27b81290d4a099c2fd85e703ca077c2f1812d0962518a19ec29701430114a25834301425434b2288df11c2464c8c68879067a57c460a433d83f2102c33d40a186860114a25957b0142519c3b4876f052311ac2c440a189c25534b2288df11c2464c8c6891d05223054645845903120cf4095849d081a02841428c6685230a4409e836b068a102e095950307550d166f08d1d162e0d12148c64305210d16b2f96590366072a1a1c045289655ec27086892c8a237c8c983450d4209a4a658342868b13843448de10cb90c3e924941f0b990286b37830f06890116050944b0c56480c02242b58d2619442f141478d4a102a022cbbd182a13842fd812b2c8a237c470918d10f2195464892f1193a1a841348ebb0bc61ddc3bf87812876155440b8c8b025a1ee402280f91bde0ad40a346558256103423b895f2876322a315c0a1289655ec344862b0d1e2074270964511be1a44270964511be463497886548d23392c684468f85d62f92315d57b084a18aa344d61f1901102e11f812904ce17ec349840b26a9190e13e881a8b131ecc1e180630b11028605084df2c8a237c8c9918d04c2206c1f1c1091311028605084df07c61344b2288df23264634130825f0212206c40c87770f720cdc321946709061ecc3b781650d0317ec08d85e52a3e1cf40174165a31a464c4f783a502ca582a321c25b0cbe54821f1c4df00ee042432180a109be0f8c340964511be23848c9887928761a22340c47709ea137cb2288df0c83464c12f81b11382463427a85fb10364de4030877707920b2416583370c810f8e26f83e317dd190e05084df04b6512c5d686432c8a13d446f85fb2326463412f881b103206c43bb87b908ee0cdc8ec84412c6a270416583c90c8304b46f7802e8b970424210c6a107cf09a41a140a18142137c35082690686042403b43438d4217ec1d585e30962155434040a1a89655ec32e86410142587c67e40a1a89655ec1a184df014207d40c0964511c221e4ab040a1a89655ec1a183e701410d562e58def06a90f9e26f83e3884250ea1a1d61f187501e60c38078867b22f443c824707c60f9c1a1833d10611a26688937d1a391a0609685ca8cf75484b2f42b3868e0a14159400f81f617ec007878c87d71dbc07c42b385660faa338c45313ed197e1e187b308d6081cb35429189be31141488c588cbb587c68440a199ea028466c429185223782029c4d7282e014a32cc0b90cf512460928008887b531c248864e80874c34b20867d0d42010c21e4657a6ce320232ad36719f9193e27093be8c9b2014b05464b83ba56a2324c0dd28a1191e0eb95a88c8b54ecb2c4631897a18c2135c4af04d50686abd961e82bf02dc1d2815e814b02e405241998332068400442358bfe08d2321cc1518b230c46268641ab0e26f213cc27704f223421e0cb9b038a2e92008c3c10021149e35185268c7b2f743e18be28c6b13d415e847500c65a7a2ecc2390bb247ba318d43b08ae4d02316d1a527fd18aeb0f8be48c534e541104623874a3702310c44b174915e68a9916d0af239e221cc32f09ea10e230cd3610d6e398a2a0c5412cb10ebe1d78dd48b4f1a5c4cc45a38cd2139c3e185a30d12373a2d1d2f1037a168a266c93711d2125a249c977107e) (ReplayFast.packedGroup 6 0x21467982938d2a5012042c08117b6005463b8cef0b1630cc042817d89ae003a042c08119de00741918b708103584c042801517622f7c0408ba12aee1a5c25e8a5309be276c0be88df11c238bc8c98879230a59642ef824c834300ec0034081810a00540d084cf0102003c1fd41a197622f7cabb946902f9021600a81a12aee0214149858b06ae0c6a1bacedd2c89068600a8081099e3dd40cd94772aee5024a3380850d2a19b4abb96cf0d5a24ac49b88e901920f0c235864d09da0682042cc7b06ea31a2040c4cf10fe4a7412b83b7023a3fac3d994671fce1da4a7185c10b863f6402e8fdf09f60fecaea85510959017637c805d0fee1fcc3ee8fd71fc200042b98799129e1ea47df8959010202149288f6712463f6a1f3c5f3169503260648cf687c753141f19474879b12ec34a92a285272f7c2a48292863726f4612429397be3324a218c3482fb26f45e640c9937a331a00ac01503a6032418d801502fa36dc67741e5a8fe30d20becdb7236e2dd461a95770c2e332200ac31b019200542058dd119dd0056064817d16e217cc00a8115104230cc6c3947f198905f6b09801581920c6c6778bdf16ea05f40058669002a30d4a419577199100565ba85f302fa002c33486b1125e023c49689110b4633dc27b84cf0d2a0054a3393b10eca1dbc3b494c30a5e018c3bb842514e5005600a8293194d05f65ba85f3003a57541408cc9091e51fc61a946728ee07843b2876f0ed2254c21f802e819303246e880c903a6079418d8be926ce25ec46e80c9289630fc6f583e71a29036634b847e8193079418d84812a4e0c6c0f284810996208408a8003101e032436c84f3047e1a941f48693092217dc2a68d4f01b212d40be80870c2219e41e643e983ca17b418d84811042132c1f488108923124434b8c4081931d243f783b5019112460378b8080fb01f4a4344858cf212ca240c30f16fd11fe2f9850888f7510c66d43d789020f5a0f9c10903e5052e044814a88ab0d440054417882e3e7a228c2f1167d0796205831b1ed6079221fc777010e1b6a0f2d57728ce0bc43b28b690efa0ca49db802b0bd6042435281e4884b1a942f385e90bee50b2206c2af2191101e49689110c4e0fbe3d28821101d0d0e00e869709d60d0ca37866d281220845e9434389d61a5ca37834306524eb46be877d0aad0d0e34b806e86370c6c0e9834307de0c6c5ed8407289630ca203c4e1063612f4105877705ed0d0e18d834307de588440e80eb18864d9c212940112ee30f40d8883f0f86371a1a1d62107de0c6ca258ba3080e310c2d183431879101e18d83e78d4604a41f343fb8cda198c5f141e38cd6078a1f7c40b063508d61c488e683a7207409486a5280207340e985fb0bc604b42f3823526e50f16331883284171a5c41996471036082cb0043bd8d2a169c90484bb166d0e6e3e192f11236371a18dc39b077a0c6cabb8b7086370ef41cd831b2aee58840a68b3a877b0e6c18d830f2aee14540a68c3287370c6c11f839b077a2d945b884bb090613448db87b30d2a2ce427096451c5e506c46f81810bd617b4352918d080e2ddc34983c7078a0d4430843bd877a0bac5b343bda36e58841758b3687370c6c18783230be646dc2868dff18490e2646e8e7286370c6c1c48bdb2aee2c9c2f98dff17990e2618d8389061e55dc594438986360c3c1758b2486370c6c0c18b712aee2d941bac4e1067b0d5cb224183a6ce060c4bd431b8be60c3c18d8429239e55dc6ee87a5125a21e4af8856518660cc60c0929086370c3c18d8323896e331218dc5f309fa0c8c00586691bba24dc47484e10636169cb2284f7013a3092191d4670eca17cc14084e106362394473884111ba1e44a3d877700a213ea18dd6452302331a187c69500dd0bc6a33876506610b06aa09378846708cca498802856b4a9418741cf839e3b3a0b0c5fb27de12440b0415d89ee0572135c2ab04d5004e00b801303ed0aae15583ef0af10aae2b8857d0afe39a213ecf151e06080c701426bad6639da002c0fd0009077e21f891b287903f607e877528c506868c9826b00c259641618109025a036c004415f8d32130c46f88e1232621e4b2c965f245e092c03380e501be01e20a3d19d0b2d049e1c49280813320849c5404588ee192a002c045000a02646e88ce6813300149018005081600146e88098816f13e4093823f0d4a35ec2fd82b5028d02660029203008a345c25f8d030652512c62982370132348c1df84e311a25a8a04cc343000b011404c800519ce132c05b847b0f6620848b79661090a164205bc04502be001602281a1000a584c64b4005834202640228005231602dc24187b328ce59ac3b4876f095212bc1e183c71a4600bcadc8d2f0cfa0c443ff87310e5604ac1cd40b7a316011423f87b328ce1da43b7865f1a4656e469795d50cfa077a002c099034246dcaa68045090602dc13e88212cc212a4002427d8f6601146818c53098659ac1de9002816f02dc4da87b309a246dc6818c5310260ca426187650bf61df41be86490055068602281a10572325a0d0c099034209f41d393fa84fb011468b944b097e314c13e8cbd050a0aac69182c1077e3762159d58519790aae02284771a2e0aaca2596a318a50aae27a84ed0c8109f60228d1704fa348c15983a50942512c1558c528567011413e8d232896))))) (q (q (q (ReplayFast.packedGroup 6 0xcd4b2343d7991a139c34a866d10660cd63bb85530d42026c2f4411f823e0f041e7802509a21ecc40987690522584c4d8892b125a24dc8c9887911d2479419a89bd0b610cd623d8c4683cb24ac49b918d11d20792102c205192907968038c7325e231b208fc3c109a21ecc4098769079e0094148961305e226c449b88e9023e31b46378529180d047e49b88e9125a21e480381e481db130ca9f96ae81b70cd408f80ed01b50f4e0958d7c87831b3c36883ea87170d9c6be411da53a04721bcc5f70b6d0a9e6be838b00a103e66e182a70d9e03e2105c4e104150dce8a0892c86874d8430c86b70c2a5c12199d0db2a390c6e2618697049502de0ab80b685e30f3c9018024849317cc2304025ac260092092d5b917e103a63318522804b55dc0158081002a009407484e902d2198c092824905d62e7a124c5a7024b04945d3417b8d2a198c1a681c50782169c5f8416989d20bc2074c249173658845db4025805602040b4817b0cc611aca3384d128120f0c32684e90d2a0d34a3a81b1021211ac26887b307861014386802503ea1da40319093088612ac16180e906be036a0bdc08102d213a4015831b0d2a198c0bd431b810205a4274802b05e346446f041698056020400a8169049319a406f42058b4632320b4c66302d10796a218c0e82f71ab41a68937038a23a45f889bd17a105a65db8baf09ba27820a3d415075904b62758147103500aeb09802a824b1a5c29140a7814e03ec26340ad8cd605ea02ec66d175d00ee90485a70b3900ae02e8081002a02b401d802a8243464ca549184807755dc01d962102270bac617403ba36e00ec06fc6950a4500ee3be961f0492553c25d820517ad00ae57f84e9047255dc672832928561df44ba897912f600ac43c88b511ba044c1b9869501be314426194432a9e00ec20e900281bf46dc4d88bfa815b3254abb82eb18e50176040801500ba02b40f295d509a21eccabb8813101e1dbc3b48311005e154c06f84830cfa0ccc3ff83b70e921cac01e8fdb1fbe51c42b695bd1c45037e34a84d10f66204c3b495d50ede00bc2a983112aee079426e851b01be04842fd84212b7e0424a6a88432d961984b644121a75a0ef206fc00f076e4eb406f94e2815b02b433e84832baa13443d9957710260ccc407876f0ed20edc188802f0ffe00f43358fde815b575426887b32aee204c407876f0ed200bc05686a10bf610842a982692b7e049409095df025a00242e3805900b6013c20483d71cf605a2056c2f103062c8202ec01501020c6c02e80ad0667120c72785fb0f6610840928121033204b4004840900b6171a056c4e90bf61a84210826902120494090869528ea04b400496bd0a76171a007c4cf001d017600a80810636020400e83b72baa13443d98813101e1dbc3b48311005e154c02e84830cfa02b4ae887ff036211a401e94d50d2a17b48b08ea280bb00741db84d10f66204c3b795d50ed200bc407808106863f9c22885530d4209a46fa91df253a538c00485c30b8217b42f98fd92b7e178c5c7803d00ba49f218dc31b061e2d3a18dc4212aee042463782838efa0c520f2c4e91afa0144084877704c222248c988b511be387206fc5ed003a482442184bb021235f45b5408180c2037c67795270101037e06f80fd0101037e0308b7100c2005463b8a53186621fc040c06103ca33cc06f8cef002a31dc04084cb104239cc495919326fa4dac67641e58102018406f8cef198a0794619828316e219f424484cb1042026481b8ca5270e10cc335808d017233c2141c01500c231dca3f85dd2909079603080df19de020433e882127f6477ca0690370b8619ac678843b28960ed206fc061198a037c619806103ca33cc00a8c7709be198c2d341e5802a018463b89bd20d2237c2f585ed0a8a33c206fc061198a037ca258b70833f198c95140df89760054030860118ed0186b09957700c1032603c88de80c30324040801501be067c09e81f900c20794141831a815b19f43d984d109060f0c8d687cf07a653c420280ad0ffd0a0e3d984d110261dbc3b4828283cb1a5420584df1ce60ccc0f2431b89be1a5461c8ccd157626f446f807902bd0a0e26f84830cfa575418887ff005e1cbcae881b1230a464c46f9697063507963318e73069a24dc0e283fa80c31ecc26886950906204ca04876f0ed213b40f28d010cc639ccadc94751b9e20cc4958cf702121ee43bb868100c10796241867d2baa0214188802f0cd6068601e87fe833f1a5463d8c0918d212ec270941b2c8a169c2f585ed11be198c63e918d06a231fa06fd1b701010326abb801501be03241db86950f663f9c0d085f3033e33248058c2483432dd459c84df07d2187c717419f8d5e24dc47489bd03ca2dd2064c01501be02041db819f09061a540648cc916ca07d42f98cc72dae56e427287b90862002c0d895fa81931a541db819f09061ecc1bc825303ea26e414180dd0eca170c1a488a7115e247446e88e10d5a0324af990fa81bf31ec634869507ce041a03cd1932be646141309695266206fc0d0403b89865abc06f824b007601e2205c23506350fee47480c887d3137c2d383bd13b20c6a042c69509da0f8a040c081010a33cc0408bdb002a31dc191c6950541021600a808118ee02142768bdb00061a5433694c50b1e51d2042c08117b6005463b8cef09be) (q (ReplayFast.packedGroup 6 0x1a54b3185a0816b1984358892d10f224ac8c69193027a044400d80b5190a1a5461f8cd3159a597ca1594dd2d5e03942a040b5827a1984358892b23263b7c81587dd0fe61fdc3f4867d0d0a00048118ff1204e1e6437787a912b246ac92888550232461405a87251f8e25cc808411981be04620e2c1ad04824cea004c4772c6a13d40e78008834331045c0948519a9067634b861700de145466440d5817a1d3c19092010b69005e00b819d01aa094a088c31f03a61a540d081c5022250ec43b8879231a24b47398a1b0d5e19ac2f5920303ea47dc2f98b75171e13ac1a841f59b6e002a0e2c1a1240600540dcc19309c238ba0d0d6030342480c34a81d3037247dc61a806f167d06e60d0920303a636dc34a8c470016123c33184008343480c00a84e10972074c42284b92c3e2ce20bdc47328ad05c69788c4682cb4bc48c4812e82432704a2b844308820e3c16584a3066e00bc3d895648223480c00a40f9985201e60e2839a80c31a8424e839880371a5400d402b85d6303a00dc3cf003600ac3318060802313a41a681c128ea044400896c080c30f3c00d852300c100463dd80108037003c8db801a807b12ec951401ba406006c01e8695001e120c03c86610cc619ac0d08c7280f3480c007812118da139c3d984831b9e1ee43e18c730cfa1ff4410803b18dd00f60078483007a198400d80790cc619ac0d08c2e80f3003c090803d00360dac07c961302c6137c25e866319be01e4b4941638cc6339207cc03d001e120c330866b034100f600d800f007a1a5450d892b232646342418121185213b46e7965f25e206c40b88c2e807b1a5c356893711d20ba400781210d2e1ab4495801b007a03e4b098cda81f3464c9be961319c900f600781210d2e006cb098cdb001e19f424186ad09fe24aa00dd20300361a54007803d02ca303c0b186610cc619ac24181a1182500f600d8695098603e427081630cc205ec26887b310261da41e09409001e138424190071c5e237c0c0918d162a0f1c017803d23d21ffa0bdc5ed202d058e901803a81f3003c241920300361a5407c961302c656920b2d671001d058e330961302c619ac64940f9801e048490180f92c26323207cd20301f21ab44959613231a4bc464a40f9a406003c33e95d50f66120c26883c12c26204c3b484e7290600bc1888833169e1ffc3bb872f2815006e00d80f9001e04841b581238d2a137c25d82392c8a1dcc9518dfb11be238447486630cd6464c8c6918504c206c4a1490952e2a1de43bd87870f121ee408b8c4b2796312208bd18d212a019c11c8259037e1ef4195811710ae234c1ce83b10d1614d414586130dfd03e600d800f090603e2090c48309a2048c0fa40798d2e294c26f807904ee096207cc4df2c8a169c71788df0cc20604090401b81f21a540078165231604ac00d86610cc619ac62881b9189d006e007918b0d2a13b46e7834d0f7206c400d8c472b720f8c62841658f66003c24181650be61abc49591932ce25b54b2f87b90362006c62395b92be6108c6288fd71f8219f416d83ba82cb584c59f4163abaa1ecc26883c110261da4188846f0ffd03e6102866b0cc619843d9800f09061a5c268861702f6462c0d08d2b0782204c05c812b0ed203e443b918d02ca50a484a87770f721a0207cc4d110261da430296af29ba03740c085c702c6102429d83a501f10686aea87b309a250241e088130ed200bc18881a082f71ecc268800f017e393caea9613171e0f044098769005e11bc2a9817b06f10816261869729061ab449688792d5e537407281870d5a24ac8c9892d04720dac2769715033100ee270803a80231ab4496892b04720d34a3a971511a2019c00841b98bfe089a0b8c67d02e10666b2f80072cb105ee059809b1af9057e0af851d1cc1057e0af8f7f2115057e17286e52169048e1e195eb0332090c091411fa27e42c417382d922ea283487a40c987420cbc1a0400faaee003a02ec8331b9e51d4b2b834c801f1ecc26883cf004a584c1e088130ed20a4402e80c928ee3a5c0cd800f023e057c5eb95b917a1057e0dc84df137a237c4739193231a2374130942902121ddcb28800902be39cc005415f8bf65094053411f9d2e066ca3b83cf004a5754017809b0aa61a8405185e8801f0bc45db8baf09c212ec34a92090ee63d8c331800f1775032602e83c1079e009426887b310261da4148961305e20dac08f815f0372137c064817b17e9032626f95b900162f5c4fe8bab027a26f434b80c8837304945fd415f879e00941789613078213443d988130ed20a4402e811f2baa00bc0dc862f040a27a45e88ba502be26f2102c02f040a2e7c52985530d42028c59285fb0bc1081634a84df04720dac4de84bb11be238490497150ee619ac03c8b1f03cb0f4c5d441b98aa6028c10f805112565af450d411f976e2e6c5da8baf09c21a5c25e842f200e405c59088df0bda46340958bb925e235f45dd405d87820f3c01284d10f66204c3b482912c26047c74b818100ba079410281b909be1a544d89405126e09cc66f41b98372114c3369310840b1a9c1b2820506463482102c6952d9d0796aea802f04a226c202ec2f100ba08140f289b080bb0bc474b819b28ee0f3c01295d5005e0f5c19a845300b90cd6270833d18d90176178833500ba263c0078b48866b51dc1e780250976) (ReplayFast.packedGroup 6 0x24005818709b2139c64684770f9e07ac0e78360830f19f434a88730eee0cdc03d40098d2a1abc4968911123a24ac8c6860b0cc65aa423b8187093206643d287b10f56189c0518181066e094c031810101e200220ccc9b90eca503c1a5418789ea37343dc81cf2c6a0d820b6c0d90056001c26b816d125639cc50d81e3001619845c786a103a211b49e580c50fa601a20b6c0d9005604445a7800709da463440d942b0eee2dd419b8151170e56e4005867d00f50546276833e81b305444d4815101b20444495893711d205b42d6919326d2137c06c802b0036379425c8cd1067e02020b6c01b18d6058625c83fe82a30364015800702222d2434a801b0bae05443568e730d5e19ac0058b6b0bd6587c6be8b651cda0d9a0a8c4df0036175c7b740d9800e135c01580d9001619f4091c1d10d4201ec236806904d21da406287d301f74f2cae882170aaa0d7c2e640d981b208d44de40d98056044425b80d880f708f435081d108da1a4c034860d00f5036625d84e10d2a5914904810711be126c33185eb231a1152053c4e106b501de22683e48057001c45584a5288a065ca8880fb0bf64fbc0b08151014d001e03b802b000e0424088801b01b231bc3228cd281b301dc01580070212044400d80d902462d3ca8b80aa82470444003802b00ee0424095812309da0984442888910f222d4006811882470a0c63d4119a876020203bc02b0222303c03b8b3f0be6001c08484ed0d2a22a203bc02b000e30ac084812b050630d2015c0770056048c003810909be0984442887914a6046400d943b16cd01de09180070212137c03b41238232048c01581110a2a2d22091c11900561a5c088801b09c2217c09141198056001c084811909be09848c982e2823300ac25e8007022204ac08c961f18d1046609584e12c8a237c8c681b9005b4d9c040402b800e042400d802b09be09848c988df005900ae088802b166a17cc6ff8c06805700ac003810909be09848c988df003600b6b4c859e805704440038c07005604ac604400782321a5c003802d003605b45b48cd302f717cc46186ae82db0464003802d02da185c0bd892b1c9603920bdc6970d5e17b45c78d7d1ce602fa0b6c119000e04440168617169d04660888007181e30ac00d8c3f005a05b434a8b3f2b6e30d427685f30d5e373443988a9125624b43dc871f0ef2042c0869193117a597c08c81b102f505b66158c3f0776307c08dc2b52b0904668c9965f231a12fc5148c4702e257cc3de81bf00160a1c350867d07ca17643d383dc800f046c28a816d023600b400d800716ce03de25e961f09be1a5c7178505031e061446f88e101ee5ab2003c01b0232137c25e8697046e001a08cc4bd2c3e045c331866b023105b608d802d0222006c091c1b91699046e091811b003605b461385f3097214620b6c11b02461a5425d84df0ee5048e08884e1023622cc603411b822200b459a84df166e1a544de88df077a041c8c9918d0bd617b48c293ff168218dc22a41178d2e1ab429180e48227046c258935481cb24ac8c9965f125a21e434b84c306365abc072816d01ef464c11c803189da09e40cc402d806200b407b866b0cc6044c00d811710ee463421093671a01045e0ed943b1afa3452089cc4f1afa314207bc6950d5a24b443c81f52876148c04040dba3264634033c2d32cbd00c601880db06d600b434a813d0222006c335866300ce044c2fd81231afa34546728aff097e50ec43b88791102464c8c6892d2cb2597ca1490950d5e06c43bb877b0ef21e243c387b9066e575c08b8d2109ea11dc4e08009005e03dc6f7412383b60e04695411399260f4c64a40678cc619ac62783d318a100c601686950036044403386ad125a21e4495919300620dac09e943b19a62b3418d96af030e06440cc4067845a21e44968a1a8063036c0168695022228a46078239143624ac8c9918d09da5314b2c965f212a0f8c3bc80670f7231443058171038220a400480d111aa00c41ea40b588ae28fa01dc44b107500b601d80b5005a044c26f8250800f26f446f88e11c5e464c43c818f030a4614130824d2e2a587c00341138226006c09186630cd6335c6be8cd48247044c25e813d0036198c335961f023312f434b84df137a237c4708e2f232621e40c38191230a0984126800715a635f456c4113897a1a5c26f8547069a1ab422481b1125a21e49ab824a805b00ec08c802d0cc619ac6178d7d185900b601d80b50232081412184b909be1a5433186af0bd600b428288df231a206c3bb8ebb022630e2016c66b0cc6137c1b580db137a237c8c693ff10361ee43bb8ebb023631540918337017200b2121c4df06e9081600d86630cd6310c6be8c40823304441218118805b0c5c004846f0a7600b201dc111040a00ea128c1931c5d0816128967b0cc619ac10242518036198c3358c891afa321a102cc111afa304a0fac523186902d605a8661003607d410286950d5a24b443c85ed0d0a076a102c2050cc2090e34a84b925450816330803b82221a5401d41f5803602d40fa85ed0d0a344a0fac6610222046434b84bd254600ea08cc01b184e0f3460540b58cc204442fd86b1125a21e405a81190d2a07b4a1d86610d6224ac8c694290eee13b41f185e52856314461a81712b86017208cc5fb0cc202d4358893711d224b408884b91bca))) (q (ReplayFast.packedGroup 6 0x81634a8e730c16198c9a241f3820205620a6c14d000d052606e810101e207cc0a441fd90fe001a0fbc007175d07d6214800683d7003c594417b836205ea067c1911869005ea4580cf03ae005a0eec87907c1074e25c964e83334a949c18252832b0efc226829a8323198c3f0418789465aaa0bdc4410886128c16280c482db1a147d84119823230d20b1c23f0c5e1a94901940105ee1a4c36f83f882a319a4356893711d2268c1508497181d051607e800681c31a5c070411f89724ff205bc1d3016d03fe2608dd881eb03d420140f98d325792076c661055503663c085c881ab090421c40b9904218a2057c08119e902960fc800e804b0f3c012409989ea0be2048c7cb04dd023634a830280f708fc23c40798b3614f203bcb4b0c2e3022016c28520dd001e0168077000d00b605280068027130403c40118be619ac016400780221a54009808d000e006c99f84f1012201ec057851b184a026466540af966e2dac04cc4c10cd601e2048c007267e13c426c848909962054410809901221304a1d807902a221dc7ff86610cd606c4af9823101723372048c0070912305c6148c2501f211341578c2f0866437a046c0070996122400d933f102a13c466880812b721ad466b85ed011a3352009c01300ee0444008801b18d61a54603801302f62d22009c011000e044400d8c6b0912132c4108099102a509c62d8c6d18d21134157877d054500460098011000e006c03d408d9042132c001967d10221da43a3848480f701ec41086850912132c99f881507e213c405e91e70e9e460c1198321084e4a1203dc8210d0a1224265805323be5064a06881507e213c42e180d480f31a540c9812c80df01bc6054013802201dc003801b0222004424480130cd6198c33086950996208403c807b012217ccb6a808d0f7247c43fe87b109da17ccb6a86af10e61ee449587771002464c13787508123185c608408d8a36185c61b407b8c2e315203cc66101fe126c05f88772326597c0d8846d0005004e008801300ef001c410801b00a6132424483f680df520c5a6402d812e1d0c2c24013802616340034013800e4fec0038013005a01bc03c8821099612248f8869509fa07e499f8fff1b6241047de84d907a2118c1ed86ad1e4241444968225214621e43ec8077287630da03cc749000501de190905703f901be003882103f2006c92482f306120c2c048402d800e2084265848900220fc2009c695000e2084009911d000e004441080030db2132c244806f23e2121c3a487cb0f9a1f448ba802d0f1245da037d13f00364e1c1da90b100de01dc16c82cb21e901de08f96d28027001c410869527a2006c08880110cfa001c41084cb091201dc8f88081011a205403c802d0bd60ca40018811101e1d94009807b2596171c06e80ec811b09245a6402d8d5224ac8c6802c80f71d2436b8111000e122400d832124020b1caef807b0bca560472281ad2bf901ee00d85eb0b7a1aa40fe892d10f20682009c3092926517c009822a80ef001c41084cb09120fc2037cb5b0c2e306a008c0a5002219ac03d807700de001c05784890472006c265933f10420264a1384d9270e10cc06c80b90cb202340d8814502a34baca1d4145897e30744a08c1881b33ef41428ca92b4232ca03dc07b046e01dc03780110cc219ac00384cb097e044400d8489015e208404c9427270e1cec06c80b9011a31844a08c5c81b323cc632407b822201dc0038489015e132c04c942701b2301203bc06f000e0044088801b0996208404c8815270e01ec4798cbe80df006c0888007002201dc0a280110cc2001c05784890036132c4108099284e4e1c39d8081065208e403784c31ffe3ef47ea82d9195a1f5c1ef406f983601bc61e4145800e026400384890222006c2658821102a509c9c3807b197e3ffc7de82d905ca5622096c3730d5902be33e8489008a07743e784ef1b9602bc0e7923c81c3486c6f640d9981201bc60640118022001c410867d206d01de265848901322054a13807680230044052d415000d01ee24480a50d0a02e4213823102e607da008c007099604440fc801b09124cfc4108099102a509c26c93871b6240dc7ff8fbd0d0a01ec00883d907b63c84828842721464c743f682cd0123403c71b90410a4a3f52008c08100f20ca434b84c3069a1ab4495892d11a221e4209824b1a1e0644008407b8d2a01dc35683d1050a24b43ec8c5c80f3310c03c8c3c80ef020462f8c8300df1df4096406785ae0a141dd906e805712fc142807680130514517400781b200240158b69022231bc00385f32b6e332403786b100ce058a037c00901b200ac5b4811118de56dc66480071256019c00480d900562da40888c6f2b6e33240a895da808f11cc2d4400982da26a4495918d232600240158007008e002cb2c9095285204243dc877726920e641b040678cfa01ec3b4956e808f05b4004892b23264da48c6892d047218bc9be84ed2cbe425403381c10f7618e431d806f008e12fcb8a40479256464c9b4806f231a50a43bc90950e3e1ee4b2f81b12cb2043408585f3125e001c00d80530472036401582871f5e011c23b815108860edc2fb897320d9011e34a85f71052347c2dd83cb01c206542998091008d01be06c802b003602040a88d0a801305b408880d90056001c00d8c85097e17cc34a806f18f6) (q (ReplayFast.packedGroup 6 0x1d943b78769068e018c5ae82bd013211d412e845f287d019e317800f014a07e400a8695010239cc15087a5125a2d3c8e789b9123a22f426b8c6f0eca1dbc3b48f75068e018c1ac8c63250e47b2028c82106d900de497808f2bd21052007c0510be607f4033801500a204f406a800f006e37fc5e74037806e019e00a8051027a07f411e85f300ce03f427c811517e2139c08c83ad0d2a1abc43989310eee21840a481391af6059c12985870f1904665f884e70f861a546e640fd80ce03f4410837700a103f60fe800f00a204f407e817a80cf07f4007801500ce2fa408c8125a4062eca08cc01500a217cc238800305961a54032921880cf14b4033411182121ddc11a40678d2a019a04cc475006a107ca2b406780a217cc357893110c2019c00a81fd09ea003c8ef836901ba57dc133406780a204f40fe85f3001e08f45db91df289203741bd810925fa1a540bb80670d261a841d6406789da0054028813d01aa07f45e9800f00a6135c3578dcd10e624ac3dc877701b6026410c830700ce2f1207ec125176d037e901801481ab041415f87751a89023609d80d480d70f4cb5e4051a8960234028806b017e0b3c5908429164a13240f5800f002a2084029800328262c8c34a911f054e154c9d6821f1bd901ae046801501be02340f5806b164a005402895b91656514c591828508e213b4264800f0d2a198c02e882100a60b24a3590b12b961fb40af40dfa4062c82035c051002a0e7c19784f1011a39cc4958821265e486c5904051811a2cb4270806b085202fc592964511be239c8c688dd1036078c3bb8051165d01ae0468b2d03d6138425c869500d50356098832f09a608f427a80d524721d7c25380a3059204dc0b5408d800e00549fa82be804b001c0a28428802b03f401286a5011a009411f91b909961a5401280150cda063420389b0811b023408c808d01be1a5407e80250d4a005411f8111029604a41a286930c121084b028d01187214c4336828c82972dd48e88b388223037c34a8025002a268c9cc84cd18690236088802501fa054c013808d075a059c4d880df004a0054498892f126e218404788e9092e33fc0c688cb0726113c0848de919ed02360128015079e03f40a9811110fe009c1db80530cd2224c06f85f30d6224b4498893712222104474849719ee1a5497c808d0f4a329ca3589b908ea06d43b4831d064a577c0a584248223009407e8153004e037c00a80e916e903f601280df01fa05346e881690222060c214411182222f3430b8ba0830703f40a680251b6e037c0128015044a2e820b4c0251ba213cc35280df002a2c9c0b480070752580c5ac894916e61134138414d81fa053408cc0df0d2a009400a85f30d5e24b443c83910231053607e814d01be00940b48145025210845f1416981be07d4593414d81be009400a8163048103f6012815301be00940a68027164e17cc00a8bdf006f1a5401b40df83060c3c07e80df004a00546e88169163e130434a83cf15de58ac1254169804a36dc07ec30f01be03f4012801525262cb40b1812908422fea07ec025002a4a4c0a280070852089459f40df861e00940a98025004e009400a81fd25262cb2067c3b71e1502060c6820480ef1a5406f402580ee0514067802501022ec407e8169181103f6067802500ee05145d88081282a31ec074c357092d00960c180cf00ee05140128145176603a4b438b9a81d305145d9941525262eda067c0cf010203a407e81698d2e13040c4866d025903f603b80cf01d21a54276829301fa30e433683e281fb50540be808101be3402074c0cf00ee05140748ba101020514112801328762f8c27d88770c0a1512074c081028a50545ef84b90d2a05f40cf8be2819f01dc06780e901fa1a5c0b440fd828a00940ce968717d903a634b80e8819f033c03b84e90322156407e419d8842042455040fd828a2eac9b380fd084225e45cf8109116a00320c8c4e90efa1a541e240df897210d2067c077282a051401280df019e060c0a2817d25262fb2067d415028a05f406741698cda148a06fc14501be05a40a2961f097212ec07e8bce81bf18bc067c6a706ca037a03bc19d0be6033c0c88429000e0c3c0408c6917621a544d88077020e06344968c7b117a31a425f8bb1104214b4a358c790f4a150a0c8c0cf033a17cc0c88007061e02045d88c6911261a540838c790a5a31ea0c8c5f3239e1e941878081032215941988c08844f12e42ea419d819e2d2c9b3897b11ba0674214800713622c820cec0cf04662d2a067c0cf003755dc00d40cf819e089c12186950852001c2f984ed01021abc4548e0f10e624b4084877710f209240ce824d2932185c5e6424d846a30e20cec19d18690926214800702f70eb4050c0a125f9033e1138243019e1a5431785f309da02043578dcd280a383c49587b90c7a2f7c8c984ef08e25074a9388212cbe05ec1da40cf8d2a001c27680811c1e21fc8e787a50102549c0674243ab6e089e1138695048610a40038b27017e1a8427680810cda06344d88013106651d44968b390eee0424488823d0db61a4c034860928b5090e34a82a1164e001c040887f0483089459c42278466089a11ac6db0005089e34a84e926ce25ec44582610d6a148c2f58661021210a400380bf044e4eb2119d367071225ea115cbcf0b16309a112c6630025) (ReplayFast.packedGroup 6 0x7634b86ad125a21e4009800f0b160a8405584292906334a003c00700221a5c009801503d617cc30b8515179e2fa44678124800f004434b86ad002a001c197801d09e20e7c0708007002a0e7c0128013240624ac8c692f100575074641401d8026004434b86ad1256463401292f10056001c00e892d10f2003c00a9533005a00c65a68515045900b600a84f5065e1a5c356892b231a13b4a14805d24361ddc16583830eda1a3418b813b005d00ae685851516f90046009800f002219b4331802517450046009800f00562e8c016800f00261a5459d85f3003a309c0838c3f002a00440318c0a8023003c0098695167617cc00e8c27020e30fc3578931120624b443c892b002a5b3c2a5821f187a068429f94530022306a016c013001e2e8c34a8b3b0be61abc49591931886390c06f8c0a8057004c0078695167617cc0038d87239e1dd401687e90fce30fc9f98777205d004e0098015005613c42658031028a03241d38821075e507428b880f270e11243d2866d001e00dc01e911f0e122f0a01bcb9d223e2e7a018c02b104200542659413002601ac018866308524e1c296880f0f4a19b400780370c2e00f65e88195177d00de0d48b2516462bbc2cc4031802a00ac2658821282601ac009800f0cc659f421482a50cda2e744798b9e8057004c01580310cc600dc0428015016e051409e8080806f004c0158663007900c601b802b805606e4015801300ce198c0058429002a480c018402b802600ac03580768057003c033802a810b1a5c2708319028a04f400a80f7016e2eea040c08101ee02b2040c3d3002900de0098145006d01de3538365003a19b4596861717a501ae00980678cc6009201ec66d028a003c00a8bab0cd60792018c66d001e2e7c5cd89bd0d2a19ac46f8107175217ac2a2402b8cda2e9a009c0130056019c00a93930d2a01dc00a800f0d5a24dc4748497016e303a015c067027a00ac11c801506d61a5c260812d0d5a063c0c2892b125a00c40ee402b80ce005401584f109960e9c4108517060e4472015c06700d600ac00a80c90d2a003cb678c29007a311a015c015019205140078ba501021a540154081828a003c00a80c9173e12fc24f8a1a80d700541b58067027a01ac11b869709821ab4495892d10f20f84b62818f030a00c4a4c893711d2032493d8145002a02040b18e7517f6401c5eb4081976e401c0fb4031a32600c203bc145001e00545cd816313022eaa035c01500ce49ec040806b00ce003c00a80851cea31442708076810b0204033806b013213b404280768133003c34a8099181d01de007807718a10206033801524f6019c035801502ae003c34a815080d7019c0a2800f002a1a5404c927b174d019e007806700d6009400980810972028434a80a68143116431040818d2a003c033806b004a06a400984290056020426586ad125e023c49688bd10f224ac8c9800f00ce01ac0098429002a0634050821b1042504c4078c1d0bb6305a050cb3d23ca1054af4851e8103003c46d818d089e394a015c6ad125a22f40078015174a2e9c5cf84cb1042504c4078b9d0f4a00aa035c06b09c2169c0b2800f02c22cf2035c225001e39cc495892d231a01ac488817125e22e942658695010101ae003800f231a549c0b84067802601ac34a80670d5a028429686ad125e023c4968879004a003c00a800b174e523c0c681ed043613b402e82bd183d02864968879001e14b4055406780ce01ae25c806a813313841cb406b8d2a3602033c22500ce14b4035408187de4be2035c00f002a1a545d3920302a1019e0038775239e361c295813b0f561f9c00a80a3205d018e06c8002805b132c00a84f1000e0e7ca6d400fa896037c00780a503f2018c43f84e100ce05ec016800f014a19a4a3d892b126e464c47496910b49019e00780a5005a21fc5a68b670d2a19b401e4063801e018c05281f90142003c01680a5075a19a42d1947b1256464c7218c850a5a320a031c02d001e02945bf8b4d09da1a54336940528ea018ca6240518f021b6a016c00f01d2019c01685f300a1019e016800f00ce50540fc806b2759019e00a9203013200b4007823d00ce051c35091b90101026643f802d099250540078015169226c44109437125a504c3b2891d117a0d1c5a340818d2a13b411c801506d620a41a6883328ea1d5c06885bb036e1d52035c02d002a17dc73680670716051a033c02d001e0c0404040638222051a01bc0150d4e01ac1b2402d805a04f401b83ad001e02940fc80a0806f00dc016800f03f208f400a862f0cd2224c2f9808114421e9464689b90eca14bc3bb81390d4a10446bd403781be00b400781f9027a21fc00a84f5014a135c029949728924bf41b483c902ee00dc1d687cf053a0c1c9a54037827a0054aff83bb064631bcac28c62805b00b40078063289600545c3866d006e26c2031c02d00c6003c033817d08ce3252033cb4f0b2a2e1a016c063001e029400a806703f203d427a82bf16d202fc26b80530cda1f3c2e78de903d22d741dd8121060e00b2033d44b00c6003c05281f9047a00545a782bf16d202fc27684d700a61a5433692fd06d21f3c02e83c923da4874ac28b5c80c7003c449806328962e1a031c00f014a00540338099010239cc3d2892d123a22f40314099801e07e407a801480c70afc02989b916d2)))) (q (q (ReplayFast.packedGroup 6 0x4248cb839302d2175a018c16d0ab613f40fc80bb00620424b65839308b22d9a018c7cf02f200c405b4179a3da4eac10c40318776031c40f8e56802705c400984df0a96059c46f805b00621412009c4f509be328410382bd19aa12e422c9411002615840d288df06fe05de0d8918d23d2560a0b8c4fd0016390c0dd88bb1116553c4bd877727fe1ee40b48219193d05b627084fd10ba218419c88e50da505a66f9805b02d105ae34f867508ea0c1c25087b682d30014068416389264ffa054c0a9103e02a40b193c7173d059e33985fd04c9058e054881f03f2058c6f980a882c70aa4613415fa406041a007c00f02bd058690180fa801f058c0b08511001d05860b084f12871058e41084c50bea0586289847d001d057e002813f02af208401640b1819206ec05841518ace069a026c1f9048a543a001c0030099053600195208297000caa6414980062ef20a3c00317b1051600189be8287000c5c6413f80062dea09dc003190104c60018be4825b000c5c94129800633f2092c0031899048e0018d108243000c693411f8006348a08cc0031a61045e0018c58822b000c69741118006326a086c0031829041e0018c8a81fb000c64b40fb80062d5207bc00317f903d60018b0681df000c69640ed80063362074c003170903960018bee81c3000c68e40df8006345a06cc00317ed035e0018bac81ab000c60040d180062dba066c00319cd03260018bca8183000c65840b78006328a058c00318cd02b60018cb68157000c65e40a9800630c2053c00318a502960018c568147000c51c40a18006311204dc003168902660018c22811b000c5b1408580063302040c003166501e60018c3a80ef000c681406f80062e5a035c0031a3501a60018d0680cf000c674405980b20e12031c00317262e342258b8480b7000c06b40339c4a3fd46c9901b0b063fcc3c78e251fea16047f8901b0066174c76c4033ab663f047128ff50b063fcc2bd8fed0b023fc480d8063113600cc190871300b601e2031d09b0ba23fe2019c851243e00cc7d480630b7a3fda019d6e31dde3a7c19d813f00665ba2031c28f0b7e3a7a002c0030009017600186568047000c0118d1c808f00941d6867d09ae048a01ec025075a19f49f1401d800600941d6801d02f2074433e86a108da09a403487d3100a03ea01dc26b01da00ec2bc857522ad00ee2c093de806f000c673955f1a2d00c60019680805f1eac40294a5005d00b60018178804b46dc008401d8d06207c17f401180224f1c40f80108027137c55185048023000c009801124060074011c0231a2100760018013170a05e4410801c8047000cadc8c8a803b000c0098d17002211dc0608c8b011a00ac66c4013802659c40084013804600440098025019a014c001802d0006007425c803b15e233844de919711be2384472810d0216464c8c680db123a2104b2f9095285207043df87bb0ef20a1c0b6800302f2349c2f881b51f5e477c06e85c106920c143c290a6805b05946484025857e004200ec00316aa50cc5c640138006008c25c8011018211dc0128053002605e40168031071a00748ef4031800631d41dd80b518cd00b627083392d25004e0018b6f08ee00b40098b62805b477c23b838d01e20d7c05881d90abe467a015c4e106dd009604680108047004406680030046348cadc8c968047004404680530022000c64b808d19ce2e4c23b84ed0672254401183bb0565008e001817908ee0e3415e8fe31a5a17c40da804708be02c404d965080270eec05a4011a7ca004400991b7015d004e18f8011236e000c64595b71709004618f801100264f9400184b919022deca968505232e237c470810d0216464c8c6825f0382036c9ff87bf0f76503c8c694290ef213f448e887f00062b041e783b700a6333c1438349086e41ba009d3e5000600440098b5502f205949b38c9112fa477ca2488e9032e047c633801d803a0d7a009c00309ba12e411c876326ce05944ba897d23be51245c688e901ba065c23b811f24a62d8c0098b6f01de0764161801d08861f340a1401d88ee076416180a928c9006e410800e802300449e48011002b000c1e782b88027247414f401190fe4f940018c971726340caad8ce6801f000c1314007800605e45c940038036001c00a80b7002200740078013000e005409580510005004e0098015000e0e9c64485a30055004600e866d0046004434b84ed07c6001a011c0110d2e00741508007027a004c00a836b0192335c07289b0803b001c0a280131766001c0a2801300221a5c09e801506d61a9c0648bcf01ca1abc2f68beb07a6008a007c013000e004400a800f003a321427084bd04161ddc09583ab0b4e19a4644401d80221a5c0038145002600542c584ed054234541e996bd07c5003e0098007028a004434b813d001e00545f48bb3019213841159645022e17eca7f88df01b617b48c68bed06a22faa008c013001e001c00a8011272630fa008c013001e005400380c9184e05145d184e12c8a237c09580b723264634605881b1bc21ddc1d58c42800f004400380130cda198c012842903d6185c5e740078026003c00e800701be01bca938c6a800f007400380110d2e1ab400982a12d9e10a401694830a5a3342016c013002a0dac0728b66803b004400386970d5a24b443c8015003a480c009800f0061) (q (ReplayFast.packedGroup 6 0xc60188b8e81771a6c35d40ad815a117422d80de815b02ac22c80c0814b026c06b819301c9026e0c6818b014100e60528df3103e31040568b410136304434f80b902de1afc6278ba9035211640ad87f102d600e49f38c21283e031c04992a68137029440f93c7013502b651880a481372ea4052837118aa37cc620809b1176313a04dc0a51be606a45d483710a5a088402740638242207c09093c300c6347c11d812080c7048440f80ad01364f1c03140ad971202b466e81211be60b540998d0d17e631240718da4815b0b44090409b8bf20482031cbf30242018c22c809a80c70484031809b9be63432031cc8f17e6048425c92c50d7a349200ac0630136005409684bd015a04b200ac06309e60054b3080e8815b587c0564063818603ec04d811301d21304031813f2c3e04b4296952702865684068406381d20dac0a2812d0176018c9ec4145801e4fea05dc0d1017611dc27e802a817703a427680bb0285044e07d84ed0186026c1e095772c26120ca3380d1025a1da426190072c3e237c09f9193231a0ce412f88190286108c20d843d1f823f5c00582a72202087a031c0e9025a115c0a78062818703ec0898081013605142659613104214b4074880f0186050a0a2c09b0102054406884c3025a051450a96452c3e050c46f813f08d60ce20a2c12d013602040a880d1028a03a422c84c32c3e15840e581b32d950546a939577025a0fd4074414fab2e0232089c4ed01f503ce07980df097a0282079c4b90982029a065c00701c1021e003800a8097012c0e2406b9126047a027c1f1029e3e2c781400988a6116409140078012021c00386a30b5500ce06a806b08b203ba00bd20300f100260438007002e028406b81a9031a044ca4780a7024a12e4004830d02a1005e065815702ee021c00b8007020603cc293805f035210aa00bc0cb005a001ca479203010e005c07280af0246037c26e8670802f05dc04380070352032ca47920309aa473c3ba94b90b9a55c4095804f06c614ac3f587e7002e142c01980f7089603620bbc087000e06a40bb8113031605420bbc087000e032c01681a901ca064c4108151819604f4067d203019d044e0ab80cb800a032c04d80070102021c074801b025a480ca47848f07e9032e00380050102021c0748153025a11640658d7b09c212e428088df1c9604fa065c087000e0da2056d203027d021e0028f6b2406016c04380ad0135021ea24800701020a040a1812d08a604fc351823f015a026c0f081a3010e519c3b2877d0a0e239442087910bd6044c34940ad800e02041408143025a114c27089f680f71dbc0e3404d8226171200bc05b01de01a403580a52cea089a003d48b000e075c33e822f0462012c03d4007a3ee552440e844908ee122c24181d7009a19f433b8017015a4d2406581d5291213649e5865b2916174c1fe817d000e18c404e815102ee0abc057417d88ee01e409280a5055e05de7e48fc70ae23f0a056c0ab015a0264060943b2392074a0a8c0030c62029204ec1250c62048a026c7df279e522c3ef87b9091655242418477103a47dc084802d025a03a409f8143011a25fc46f812e800f047c0268025000a02740a8817702fa562c003417d813a03bc02691eb017a0d92003c00500ee001c05583b9055e432c86187e70c3643420bbc0ef023e05dcac5818282ef0b5c3a791eb22ae445c1848d3b214d054607780050016047c01280cd0e8216bc2dc92010a9e05443c5878902fa060c05e817701ed060e03b80ab077210320bec00b00ee0d9405980bd052a02ac1dc81cd055e43348678f930e0218dc869415181de1d042d792010b72002c08f807702a205f488490c7055e02ac30e80bd1e8e03dc6b381bd1f3105f607783b9017a199c07b4151a1de44448a882af05620ee418486f10e8a35247d7409d809a0014096855b0be202743a087430076143c055831305fa05f48778151082e44e48af86531a8505f62ad856b0aee438c8a4912f088a10648aa409d800a04b42f8804d001601dc978877d12e1013604e80a70d4a00940668005000e55dc8e7852b0fd609a402681d7045e191c02580ca809b037c07b844f00990276012887f01990096002812d004a03dc0be809d023e001401280f7047e5124a4b818301be224c00580b7816e4a220c1c00523be525ca24819b2406032c03b877d02ee002c078805e813b13dc04e8005025a009407b817d814e130c071805b01be06241238877231a4d9c0c14025804a5524a45807702120a0a012c00500160094053823702fa037c90180770efa0c5433f8109291a047a0bec005025a009405380e3098605f40c1d20300ed05f63d984d1280e0df20bdc0e508ae032209bc137092a2274a5d4179946200120bbc1df023d05c61068f7082cf09f40b381fb04123dc20b3ce2d03fe386a09bc495026e15d42ae8e70826f39a42b4914c82574fac8d7881281ff138431640bb88960efc07f86990ade04ba05bc60f035500c617080048027096c27081f909ea081c15e80ed016e00c45b3801319aa04249d196cb026e059c3dc844903de515a05bc2bd02560e943118395095e1ddcaa89429089246a2018c0b7017605c401880a882e3137c0b6c4bd02d3141447088792a0d02ee26f81f9012a2d5c1038b670bae1164a0896472d96158446f8777021205da05bc16d02e2) (ReplayFast.packedGroup 6 0x37a05cc00f024502d693c87f704f502761e387ad0665025e083937d0245025605081650249021e7128ff304063da202cc08500b20322014c0a72a0e03da005c00b04524f8a005c47700a6016c244813d001600a401b8ec500870eec7d34029805a1fac8e7400b812a0034023800b00b6138404e400b8016003427e844900b603cc01480970c9e032a014c00d00b613f4050802382ca021a005c00d012a13f4224808900b6141c07988df11ca464c8c688a500460284086816504b2597c84a96cb2852002c21181bf03861ef43e0810902161ddc3ac82ed00520e6475d80431de23f0a011c0950892003428388e5114a237c8c9805b043a022404b8107024e008cb2f87b908464f2c055c00305dd025e04a84db0c6102562418489000a011c04c80ab018211249ec408d8ab614da001c7430005021604b8002810317c4001407b8cca000a038c563000501be2c18002805f1ec4017401f803e0472035c179070d00461e78010803b04f400e40699be6015a019c23905810026004803280cf03940a380b50191018e0bc83b880c300b40064059812a000a01dc03b0b72000a02bc005001d014e002800c809f00b4410805b01be013c26e84df02be02ba027c05b01be09140798168809b3bbcb584039815a05ec07b403381b2112c0724031ac8e029a00dc0df00d6045200cc5b3026e000a00ac3430005003e02d800d801e04b400d80d10976003400c846b07860054267823d23be1ecca3380dd080a59ac3b2870d06fa04fc09a84f525d2097200dc00d003211ac1e18015099e477c3d9835d28cd00660a1800d002a003c8db812d010200643e181bd02c50066040812d010e006407d400f802a2aac006c01510fe006c09680e9002a011c04084590972003400780bf258a0582007c01b025a03a400a80470102116425c84e1001a140c470891d11be46348c984d701a208f400380fb212a50a450a965906d24bf48ef94490f721ddc0a1810902ea037427a9583096a02341938592801b034400d812d01d20054023808108b204fcb0d80568007003c0068033192603bc16a800f001a013c6958bf90cce000c01c818b006203bc026803319261a7c5c7881f1be60b7c06181a905a21f8467187a501c6202c2e08e94809b003c00680ef0d06003c006804f1a5603bc5fc804d00c6224c061404d809a00340078003006203bc0198c930d3e00e434c8b8f09ee4c14084852b0d82338c2f58508809b003c0264033801e00340198d2b009f0034007837101dd00ce27680030072003c006869901de00cc5fc93251be6344a018c00d001e013c03180531a5600c4adc8c928063003c006803080a7003c00680ef0c0e1af2027c00f001a0a5c64980ef0006207c6f981db10ee464c0198bf91c8634ac3038675017500ce006800f27ca03ba007c033017200cc00780032c26014c41184cb03524ea49ca804e80a7584c0078beb000600e4a1d805310f6244c43b91930066003c001803921ce02e43d28059177203e464c4059acb2042401984cb104a03147c6873503cd014e0198825272a00ca007d3c90065000e02c805302a65054037805b00060444264887f00ce56dc034800f119a0d3c142808480b308ec029d44b00a500c609e803080a70034077804d278a04cc64985f9171e00745fc84ed00c233fc0879369111222d402987772532338c082929100b2171a029c69d00a648b2030c00d01de08f46cd800d01de01349e2813319262e3c00e8bf900a61e0426b80c480a7182433085f90d3a08f40d785e70a7e42e408483ad2cb206ec16e404d801a207c0774033800a055c0374013a32a597a006c05309c200cc27e801305ae003408c8039097a141446f88e1231a21e42fc807101aa0ee43ba84d51bae1714081812a801b014c019800d16a2044c026400d80c200e40198053003a004c43f800d1cb6237c4de942317a901862708033097a141446f8e5b09c212f428288e110f200cc14c80dd01c636d43ba8c708027004c019806118ca01c4654807b05d6328203dc013006601846328071195221fcb10803880c3014c009803309fa396c46f9619137a00e41c38ca08027014c009803900c20ba446f88e1231a21e403d80d516a237e463840d5806601c4029936716ee37e4665407b85a200ca030c0d5006501361688b6a8027014c270803310fe048400e800d2b6e044c6658bd51cb6006446f80632822004a006c11910fe31c4270964511c2247446f88b1231a12ec0298033047a13f434e85f91b36018463e800d0212085c026406189ae08f410b85c50b8e1d943b780dd020203c41a5832700f6018c978800b06ce09a4030835e80f713d425a92390792119403d412190fe014c08c8b6b16a2044e270811300650466099803281ab12f4270835280a700cc40f93c3006700cc002800300a6018c0b2812080a700cc002800309fa01bc02d8145003a0354270941111be46349b38819103601a43dc877710fe04e410c806700a60eec04280c7074500ce002800309fa01bc02d8145003a0354270941111be46348c98033047a04449b48e432cbe5964a14909523ca01a408c81b102121ddc3dc8063043e560c8ec8085018e024c7118e2509ae41da0a2c03909c20014b3c80028243001c08c411384465912061cdf3103e344c06180390266321c6c38cd50446401a061c4e102d9))) (q (ReplayFast.packedGroup 6 0xac00f4009a31a50a43bb919300ae025c23b84f523b20724ac18187138237f41658026800304f4005802d00020fcc00494490042000a005c15700b6000400580fd001e006a005c0090016003ca24805b0019002e02d81570016141c47088790012512400c8002801707e405d8459001e041a004c15700b600240058013020e116407e4013827a055c005805b015a07e405d806100020fcc721919311be004c26f84592c8a56dc0769597015d004e09e806100020fcc0ab800b1c86222c4bd81bb00b602b40fc80bb002656dc84a954f00ee1ee43bb91ed02aa0862005c13d02ae0024030800107e6002c437808f2326238c2838e4301f9002e004818102ae016c09e806100020fcc005820f042a06ec31b810701fa12e407f400b827a018400083f3030207e40ab80090126005c0148213036206ec05880fd0a0e237c8c6847500ba002c3ee91ec805304f403080010cce0fca00bc13d00c200041f9818103f200240a686670425002601481f900b6055c0078009027a018400083f30036141c46f918d002e059412d93671af60052014c1f900b6003c00089ab2519005e97880b88027016c0fc81a88003001c09e80611042004c001804f000203f427083f4802707e411e80572892525c05b4001805e103c02d862f03f204f4030803100261f3c0008157035200a43fa87eb08ea3c5c78e87190f321f144b388a31e1607e40d48d69081e018c1dd836b09ea1354197875f26a610b4784801700da0aea014c05b0116000c260801303f206a47868459015a56dc014807710ee0af403240318d42016c2d5402f8d42016c0fc85ab001b07e4037400b8112021c1008170800b0dc4002800d00ae011400586a1003a19f40258dca801711cc0054015827604a4007c4f7000a580c007801500d20da4a2491df292e099c1ac80352b8d009601280cc801f580c296800500c2523c00783f3014a06a40178f150062473c3ba87e70fa63c6478b80010f0a1e2c3198f1b1e2617447884031ac0614b4002800f03520294067402f801e018420786870fee1f743f987e90a563c340008f171e3a00e438c86ef1e160b5c1db959b06d60af44a2952b1e11009e1dd92e1005e0152010c6670d32062c30581bb09da390c99292a9252a221444387bb10f22444047883f113e1894108863f0df200fc038808d106e1ea200fcdf901d90066a1d8106802f06a404d8f02802b005400b8021001d005e01380170bee21fc0a98015001a006406380590776388a00bc01710fe005400c8153003e031c006805900f1007e00a8019003e054c24684f700624a7401d825304aa040425180e702ba059c34687e502fe111c03e835e8077005400c801f02a6123427b8031001a00ec133896d02024a3201dc03b0a76056201dc0150032007c0a9848d09ee00c4024803b0fee0182018c015001a0104129807500e64c1a00fc87f0332054c00a80190776007a00bc87f002a005a00fcfd71f4e02b40338036803303ac00e800c802b05e401e817910fe1a7c11e8031010a37d412b825501e205042548091013e007c00a927904f602d400c804d0d263bbc3398611248250c200cc05f273a01fc00c405f8106006200ac87f02f2024400f809f010a09546fa825701e20504018823d0c0616fc00a86b9288d0056254869f0d7e017c9ce807f002a1fd43f3833280bf1a7c35f869300be020c30880150fea0272048c08504aa37d494681592739021613681f30d3e12844a484cf04a605cc919920c80931fd4030404180820124768826680f352b4711407584ce094c431896c80331fcc00c4031806201d443195c504a500c634f939d129201cc25095ca802f054c006801d028e03240cc80e5050a52b47d34013800606240274003800a02fc006805b01e6029c00180170219000e05f80a709c2003402d80f30142000c0548013024a02542258a15025e045c01880d711be19f4016877723260244015c02f239d004e00180a9017e029c006805b01e61d8c03c832f0142004cacb84f5022e026445d84570a0e035cb6580ff0062158446f847702121ee43bb81b10c6e18ecb4581c91fe63fbc165969a802702fc006805b01e6028400180a9014e1d8c03c9597065e13d404c84570a0e237c472854b2d16229404282ad0155000e0608005001a000c0d880bf014e12ec0098017ac3e005a009c0bf014e043400989bc8007000c05f80a71af64a4c03c4003827a028c09280bf014e12ec19d810d0006045c45d876301ae01e423b802a800702fc053810d137a237c8c6813d005a028c092833b0f9e4f2ca158079005647b43fa80990776000c7f040a3817e029c25d80a309b6015c05083bf025e237c8c98165022e001c0a5810d11a2597c196832b03860a22060c0570141002600480bb01ed022e02780a080df0294002800d005a208403780d701b203dc0728699132101be002800d005a208405281a901763c343fa8f170fee3c542468f0b0626380c0378005001a00b441080bb1e1a1f7c24687f50fd6000416b8f17239e3c7438c86ef1e16566c18982fb076e25147018f0906d646ac04582b6817f0014410823b00c101ae05f8069000a003407280c9005a208407b83bb08ae473c03587eb014a5a0a05fc06905ea001400680e5019200b441080f708ae02fc1f691ce817f0324072811b028d02ee004811f089e) (q (ReplayFast.packedGroup 4 0x6b2002c009027a001c03b920301fa002c1e7800101ee007401680f30006003408f800507e6003cb318974801f480c07e800d023e13d423b84ed046e206440d87790ef650ec43b88810066003c34c9230801f1eec07a800f00f61f843d380d307b9003e34285f72042036cb51400d89da03d41df95b9022a19f43508699287621dc8c695f304b2176440c829b01a61d6c45c87c10f7a1e9c1d940078012001cadb80fc800f0024012802d001e047c11f800b000203dc00e8003027a001c35283f325e225d443c824f01ba09fa005c057001200b441080de801313f4000813d00ae0024007800b01ca008c06c400b805a04f4004800707e6015c02384fd01e6138428288df231a096c978936724060052004c057000204f40048107029212e4023810d2c2e238443c80188013000426f80090972141446f9193231a003412f8763002600b409e83f309be12e428288e110f204f4008800a802706c40a6813100d64ffc3dc91ec801b137c00484b90a0a237c8c9918d001a0004350826900ae01acadb965f27fe04c40d887b923da4bf4037400d8012137c25c850511c221e409e8047001750ec001400989be13f409e8057000200b40728047014203ccb0c88df11c256dc8c9918d10f2465c057825f28524ffc08481b10eee1ee400480e100a2) (ReplayFast.packedGroup 2 0x6001413a8000800b1a7400040038bf20006029815700160f3c0048001005a04f407b801d000603cc0038077240603f40068005023e17ac04084f5001e06c4a9d965e801f1a1423b8231045e02cc05e800f0fa60d548e792a5006e010a007c477039e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40866 : (runProg 6 (evenMask 217) (s40866,get4 s40866 0) p40866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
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
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h42 h47 h56 h63 h64 h80 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s40866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3103 124),(R (R Z7444 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z573,Z4100,Z573,Z573⟩,⟨Z1353,Z5016,Z1353,Z1353⟩,⟨(R u103 Z2065 103),(R (R Z6733 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩⟩,⟨⟨(R u65 Z128 65),Z3458,Z7516,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4270,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u124 Z1454 124),Z5230,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2286,Z6867,Z2286,Z2286⟩⟩,⟨⟨(R u102 Z291 102),Z3651,(R Z7637 u24 24),(R u102 Z291 102)⟩,⟨Z1023,Z4530,Z1023,Z1023⟩,⟨(R (R Z1628 u24 24) u64 64),Z5536,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2549 113),Z7170,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3950,Z459,Z459⟩,⟨Z1179,Z4828,Z1179,Z1179⟩,⟨Z1837,(R (R Z6234 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u103 Z2832 103),Z7310,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 (R u124 Z3303 124) 126),(R (R Z7461 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z601,Z4140,Z601,Z601⟩,⟨Z1376,Z5078,Z1376,Z1376⟩,⟨(R u42 Z2156 42),(R (R Z6780 u16 16) u80 80),(R u42 Z2156 42),(R u42 Z2156 42)⟩⟩,⟨⟨Z165,Z3505,Z7536,Z165⟩,⟨Z929,Z4332,Z929,Z929⟩,⟨(R u93 Z1484 93),Z5317,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6937 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3735,(R Z7682 u24 24),(R u103 Z330 103)⟩,⟨Z1039,Z4734,Z1039,Z1039⟩,⟨Z1659,Z5657,Z1659,Z1659⟩,⟨(R u49 Z2587 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z499,Z3996,Z499,Z499⟩,⟨Z1230,Z4907,Z1230,Z1230⟩,⟨Z1858,(R (R Z6322 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2933 113),(R Z7376 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4190,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1409,Z5117,Z1409,Z1409⟩,⟨(R Z2212 u47 47),Z6800,(R Z2212 u47 47),(R Z2212 u47 47)⟩⟩,⟨⟨Z189,Z3568,(R Z7567 u24 24),Z189⟩,⟨Z969,Z4401,Z969,Z969⟩,⟨(R u29 Z1506 29),Z5377,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6956,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z357,Z3780,(R Z7722 u64 64),Z357⟩,⟨Z1112,Z4758,Z1112,Z1112⟩,⟨(R Z1786 u39 39),Z5994,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2628,Z7224,Z2628,Z2628⟩⟩,⟨⟨Z525,Z4030,Z525,Z525⟩,⟨Z1278,Z4939,Z1278,Z1278⟩,⟨(R u102 Z1966 102),Z6406,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 Z3017 63),(R (R Z7412 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3395,Z7496,(R u1 Z90 1)⟩,⟨(R (R Z748 u16 16) u47 47),Z4215,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1438 u60 60),Z5196,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2242,(R Z6838 u64 64),Z2242,Z2242⟩⟩,⟨⟨Z259,Z3615,Z7588,Z259⟩,⟨Z998,Z4451,Z998,Z998⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5449,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2516 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3854,Z7770,(R Z401 u80 80)⟩,⟨Z1143,Z4793,Z1143,Z1143⟩,⟨Z1821,(R Z6122 u24 24),Z1821,Z1821⟩,⟨(R u113 Z2720 113),(R Z7291 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z551,Z4068,Z551,Z551⟩,⟨Z1327,Z4969,Z1327,Z1327⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6574,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u124 Z3086 124),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u126 Z3202 126),(R (R Z7449 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z580,Z4122,Z580,Z580⟩,⟨Z1357,Z5059,Z1357,Z1357⟩,⟨Z2083,(R Z6752 u24 24),Z2083,Z2083⟩⟩,⟨⟨Z141,Z3464,Z7520,Z141⟩,⟨Z901,Z4290,Z901,Z901⟩,⟨(R u124 Z1458 124),Z5241,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2298 45),Z6881,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z300,Z3668,(R Z7644 u24 24),Z300⟩,⟨Z1027,Z4534,Z1027,Z1027⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5572,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z471,Z3976,Z471,Z471⟩,⟨Z1183,Z4839,Z1183,Z1183⟩,⟨Z1846,(R (R Z6294 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u56 Z2846 56),Z7315,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3318,(R (R Z7466 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z611,Z4145,Z611,Z611⟩,⟨Z1383,Z5090,Z1383,Z1383⟩,⟨(R u42 Z2160 42),(R (R Z6784 u16 16) u80 80),(R u42 Z2160 42),(R u42 Z2160 42)⟩⟩,⟨⟨Z175,Z3528,Z7547,Z175⟩,⟨Z933,Z4351,Z933,Z933⟩,⟨(R u93 Z1489 93),Z5330,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6942 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R u103 Z335 103),Z3756,(R (R Z7686 u24 24) u64 64),(R u103 Z335 103)⟩,⟨(R u29 Z1044 29),Z4738,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5693,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z7205,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z508 u106 106),Z4004,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1238,Z4911,Z1238,Z1238⟩,⟨Z1862,(R (R Z6334 u16 16) u80 80),Z1862,Z1862⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7400 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,(R (R Z7483 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z693 u16 16),Z4196,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1413,Z5128,Z1413,Z1413⟩,⟨Z2220,Z6811,Z2220,Z2220⟩⟩,⟨⟨Z193,Z3577,(R Z7571 u24 24),Z193⟩,⟨Z979,Z4422,Z979,Z979⟩,⟨(R u93 Z1529 93),Z5420,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),Z7034,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3797,Z7733,(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1118 u24 24),Z4769,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1791 u39 39),Z6014,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2663 124),(R Z7234 u24 24),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z536,Z4051,Z536,Z536⟩,⟨(R u93 Z1292 93),Z4946,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z6458 u24 24),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u124 Z3029 124),(R (R Z7416 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3424,(R Z7501 u24 24),(R u1 Z100 1)⟩,⟨(R Z772 u80 80),Z4232,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1442,Z5208,Z1442,Z1442⟩,⟨Z2249,Z6842,Z2249,Z2249⟩⟩,⟨⟨(R Z270 u38 38),Z3619,Z7602,(R Z270 u38 38)⟩,⟨Z1005,Z4472,Z1005,Z1005⟩,⟨(R u29 Z1567 29),Z5468,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3861,(R Z7786 u64 64),(R Z405 u80 80)⟩,⟨Z1147,Z4802,Z1147,Z1147⟩,⟨Z1825,(R (R Z6174 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u126 (R u102 Z2768 102) 126),(R (R Z7296 u16 16) u80 80),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z557,Z4073,Z557,Z557⟩,⟨Z1332,Z4980,Z1332,Z1332⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6606,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u124 Z3090 124),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R Z7453 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z587 u16 16),Z4128,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1362,Z5063,Z1362,Z1362⟩,⟨(R Z2133 u106 106),Z6757,(R Z2133 u106 106),(R Z2133 u106 106)⟩⟩,⟨⟨Z154,Z3489,Z7525,Z154⟩,⟨Z907,Z4314,Z907,Z907⟩,⟨(R u29 Z1469 29),Z5253,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z314,Z3708,(R Z7660 u24 24),Z314⟩,⟨Z1031,Z4570,Z1031,Z1031⟩,⟨Z1647,Z5593,Z1647,Z1647⟩,⟨(R u113 Z2557 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u42 Z477 42),Z3982,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1195,Z4853,Z1195,Z1195⟩,⟨Z1850,(R (R Z6305 u16 16) u80 80),Z1850,Z1850⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7319 u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3323,(R (R Z7470 u16 16) u80 80),Z35⟩,⟨(R Z616 u80 80),Z4150,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1394,Z5097,Z1394,Z1394⟩,⟨Z2191,(R (R Z6789 u16 16) u80 80),Z2191,Z2191⟩⟩,⟨⟨Z181,Z3536,(R Z7551 u64 64),Z181⟩,⟨Z954,Z4378,Z954,Z954⟩,⟨(R u93 Z1494 93),Z5347,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6946,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z3761,Z7690,(R u103 Z342 103)⟩,⟨(R u93 Z1076 93),Z4745,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1712,Z5774,Z1712,Z1712⟩,⟨(R u113 Z2605 113),Z7212,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z512,Z4010,Z512,Z512⟩,⟨Z1248,Z4923,Z1248,Z1248⟩,⟨Z1866,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1866,Z1866⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7404 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3373,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z714,Z4204,Z714,Z714⟩,⟨Z1418,Z5142,Z1418,Z1418⟩,⟨Z2230,(R Z6822 u24 24),Z2230,Z2230⟩⟩,⟨⟨(R u1 Z207 1),Z3589,(R Z7575 u24 24),(R u1 Z207 1)⟩,⟨Z985,Z4428,Z985,Z985⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5431,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2507 113),Z7054,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z382,Z3826,Z7741,Z382⟩,⟨Z1125,Z4774,Z1125,Z1125⟩,⟨Z1800,(R (R Z6042 u16 16) u80 80),Z1800,Z1800⟩,⟨(R Z2677 u120 120),Z7239,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z542,Z4056,Z542,Z542⟩,⟨Z1309,Z4954,Z1309,Z1309⟩,⟨(R u103 Z2009 103),Z6510,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z3051 u127 127),(R (R Z7420 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3433,(R Z7506 u24 24),(R u1 Z104 1)⟩,⟨Z830,Z4254,Z830,Z830⟩,⟨(R u124 Z1446 124),Z5212,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2260,Z6850,Z2260,Z2260⟩⟩,⟨⟨(R u102 Z282 102),Z3635,(R Z7611 u64 64),(R u102 Z282 102)⟩,⟨(R Z1015 u24 24),Z4493,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u93 Z1581 93),Z5511,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z7086,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z429,Z3880,(R Z7802 u64 64),Z429⟩,⟨(R Z1169 u24 24),Z4813,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1829,Z6190,Z1829,Z1829⟩,⟨(R u126 Z2778 126),(R (R Z7300 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z561,Z4078,Z561,Z561⟩,⟨Z1343,Z4991,Z1343,Z1343⟩,⟨(R u56 Z2049 56),(R Z6649 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3094 124),(R (R Z7436 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7457 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z594,Z4135,Z594,Z594⟩,⟨Z1369,Z5074,Z1369,Z1369⟩,⟨(R u42 Z2149 42),(R Z6763 u64 64),(R u42 Z2149 42),(R u42 Z2149 42)⟩⟩,⟨⟨Z161,Z3498,(R Z7530 u64 64),Z161⟩,⟨Z923,Z4322,Z923,Z923⟩,⟨(R u29 Z1474 29),Z5271,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u42 Z2336 42) 45),(R (R Z6932 u16 16) u80 80),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩⟩,⟨⟨(R Z324 u39 39),Z3718,(R Z7669 u24 24),(R Z324 u39 39)⟩,⟨Z1035,Z4674,Z1035,Z1035⟩,⟨(R Z1655 u80 80),Z5611,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z488,Z3990,Z488,Z488⟩,⟨Z1199,Z4889,Z1199,Z1199⟩,⟨Z1854,(R (R Z6313 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u49 Z2895 49),(R Z7335 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3327,(R (R Z7474 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4169,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1403,Z5109,Z1403,Z1403⟩,⟨Z2205,Z6793,Z2205,Z2205⟩⟩,⟨⟨Z185,Z3559,Z7559,Z185⟩,⟨Z960,Z4384,Z960,Z960⟩,⟨(R u29 Z1501 29),Z5363,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2478,Z6952,Z2478,Z2478⟩⟩,⟨⟨(R u103 Z346 103),Z3765,Z7705,(R u103 Z346 103)⟩,⟨Z1091,Z4754,Z1091,Z1091⟩,⟨(R u102 Z1750 102),Z5974,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2615 113),Z7216,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z518,Z4026,Z518,Z518⟩,⟨(R Z1252 u120 120),Z4927,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1870,Z6362,Z1870,Z1870⟩,⟨Z2999,(R (R Z7408 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,Z7491,(R u65 Z70 65)⟩,⟨(R Z722 u110 110),Z4210,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1425,Z5178,Z1425,Z1425⟩,⟨Z2238,Z6832,Z2238,Z2238⟩⟩,⟨⟨(R u65 Z232 65),Z3595,Z7581,(R u65 Z232 65)⟩,⟨Z991,Z4445,Z991,Z991⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z391,Z3842,(R Z7753 u64 64),Z391⟩,⟨Z1135,Z4785,Z1135,Z1135⟩,⟨Z1815,Z6078,Z1815,Z1815⟩,⟨(R u49 Z2694 49),Z7246,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z546,Z4064,Z546,Z546⟩,⟨Z1321,Z4961,Z1321,Z1321⟩,⟨(R u103 Z2013 103),Z6546,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3082 124),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3452,(R (R Z7511 u24 24) u64 64),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4262,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1450,Z5223,Z1450,Z1450⟩,⟨(R u124 Z2276 124),Z6857,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z287,Z3644,Z7630,Z287⟩,⟨Z1019,Z4514,Z1019,Z1019⟩,⟨(R u93 Z1593 93),Z5522,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z7092,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,Z7830,(R u65 Z446 65)⟩,⟨(R Z1173 u24 24),Z4820,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1833,Z6218,Z1833,Z1833⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z565,Z4083,Z565,Z565⟩,⟨Z1348,Z5002,Z1348,Z1348⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6694,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u124 Z3098 124),(R (R Z7440 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3104 124),(R (R Z7445 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z574,Z4102,Z574,Z574⟩,⟨Z1354,Z5042,Z1354,Z1354⟩,⟨(R u102 Z2067 102),(R (R Z6749 u16 16) u80 80),(R u102 Z2067 102),(R u102 Z2067 102)⟩⟩,⟨⟨(R u65 Z129 65),Z3460,Z7517,(R u65 Z129 65)⟩,⟨Z883,Z4272,Z883,Z883⟩,⟨(R u124 Z1455 124),Z5235,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2287 124),(R Z6868 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u102 Z292 102),Z3656,(R Z7640 u24 24),(R u102 Z292 102)⟩,⟨Z1024,Z4531,Z1024,Z1024⟩,⟨(R (R Z1629 u16 16) u64 64),Z5537,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z460,Z3973,Z460,Z460⟩,⟨Z1180,Z4832,Z1180,Z1180⟩,⟨Z1838,Z6238,Z1838,Z1838⟩,⟨(R (R Z2835 u120 120) u127 127),Z7311,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z3306 126),(R (R Z7462 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z605,Z4142,Z605,Z605⟩,⟨Z1380,Z5083,Z1380,Z1380⟩,⟨(R u42 Z2157 42),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u42 Z2157 42),(R u42 Z2157 42)⟩⟩,⟨⟨Z166,Z3506,Z7537,Z166⟩,⟨Z930,Z4346,Z930,Z930⟩,⟨(R u93 Z1485 93),Z5322,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z331,Z3737,(R Z7683 u24 24),Z331⟩,⟨Z1040,Z4735,Z1040,Z1040⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5658,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),Z7202,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z502,Z3998,Z502,Z502⟩,⟨Z1232,Z4908,Z1232,Z1232⟩,⟨Z1859,(R (R Z6326 u16 16) u80 80),Z1859,Z1859⟩,⟨(R Z2942 u125 125),(R Z7382 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,(R (R Z7479 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4192,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1410,Z5121,Z1410,Z1410⟩,⟨(R Z2215 u47 47),(R Z6805 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩⟩,⟨⟨Z190,Z3572,(R Z7568 u24 24),Z190⟩,⟨Z970,Z4402,Z970,Z970⟩,⟨(R u29 Z1508 29),Z5403,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6957,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨Z360,Z3783,(R Z7729 u64 64),Z360⟩,⟨Z1114,Z4762,Z1114,Z1114⟩,⟨(R Z1787 u39 39),Z6001,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u56 Z2647 56),Z7225,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z529,Z4031,Z529,Z529⟩,⟨(R u93 Z1281 93),Z4940,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z1969 102),Z6410,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3018 63),(R (R Z7413 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3399,Z7498,(R u1 Z91 1)⟩,⟨(R Z750 u47 47),Z4216,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1439 u60 60),Z5197,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u42 Z2243 42),Z6839,(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩,⟨⟨Z261,Z3616,Z7589,Z261⟩,⟨Z999,Z4452,Z999,Z999⟩,⟨(R u29 Z1564 29),Z5454,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z402,Z3855,(R Z7775 u64 64),Z402⟩,⟨Z1144,Z4794,Z1144,Z1144⟩,⟨Z1822,Z6126,Z1822,Z1822⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R Z7293 u16 16) u80 80),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z554,Z4070,Z554,Z554⟩,⟨Z1328,Z4973,Z1328,Z1328⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6578,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u124 Z3087 124),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z7450 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z581,Z4123,Z581,Z581⟩,⟨Z1358,Z5060,Z1358,Z1358⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6753,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩⟩,⟨⟨Z146,Z3465,(R Z7521 u64 64),Z146⟩,⟨Z902,Z4294,Z902,Z902⟩,⟨(R u124 Z1459 124),Z5242,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6882 u64 64),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨Z302,Z3670,(R (R Z7651 u24 24) u64 64),Z302⟩,⟨Z1028,Z4535,Z1028,Z1028⟩,⟨Z1637,Z5587,Z1637,Z1637⟩,⟨(R u113 Z2554 113),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u42 Z472 42),Z3978,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1184,Z4843,Z1184,Z1184⟩,⟨Z1847,(R (R Z6298 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u56 Z2852 56),Z7316,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R Z612 u80 80),Z4146,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1388,Z5091,Z1388,Z1388⟩,⟨(R u42 Z2161 42),(R (R Z6785 u16 16) u80 80),(R u42 Z2161 42),(R u42 Z2161 42)⟩⟩,⟨⟨Z176,Z3530,Z7548,Z176⟩,⟨Z934,Z4352,Z934,Z934⟩,⟨(R u93 Z1490 93),Z5335,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6943 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R u103 Z336 103),Z3758,(R (R Z7687 u24 24) u64 64),(R u103 Z336 103)⟩,⟨(R u29 Z1050 29),Z4739,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5711,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),Z7206,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4006,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1239,Z4915,Z1239,Z1239⟩,⟨Z1863,(R (R Z6338 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7401 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3355,(R (R Z7484 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z694 u16 16),Z4198,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1414,Z5132,Z1414,Z1414⟩,⟨Z2223,Z6812,Z2223,Z2223⟩⟩,⟨⟨Z194,Z3581,(R Z7572 u24 24),Z194⟩,⟨Z980,Z4424,Z980,Z980⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5421,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2502 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3799,Z7734,(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1119 u24 24),Z4770,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1796 103),Z6018,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2668 124),(R Z7236 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z538,Z4052,Z538,Z538⟩,⟨(R u93 Z1293 93),Z4947,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R Z6466 u24 24),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u124 Z3033 124),(R (R Z7417 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3427,(R Z7502 u24 24),(R u1 Z101 1)⟩,⟨(R Z773 u80 80),Z4234,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u124 Z1443 124),Z5209,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u42 Z2253 42),(R Z6847 u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩⟩,⟨⟨Z275,Z3620,Z7603,Z275⟩,⟨Z1009,Z4476,Z1009,Z1009⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5494,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2522,Z7082,Z2522,Z2522⟩⟩,⟨⟨Z406,Z3866,(R Z7793 u64 64),Z406⟩,⟨Z1148,Z4803,Z1148,Z1148⟩,⟨Z1826,Z6178,Z1826,Z1826⟩,⟨(R u126 Z2769 126),(R (R Z7297 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z558,Z4074,Z558,Z558⟩,⟨Z1333,Z4981,Z1333,Z1333⟩,⟨Z2030,Z6630,Z2030,Z2030⟩,⟨(R u124 Z3091 124),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R Z7454 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z588 u16 16),Z4130,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1363,Z5067,Z1363,Z1363⟩,⟨(R u42 Z2139 42),Z6758,(R u42 Z2139 42),(R u42 Z2139 42)⟩⟩,⟨⟨Z158,Z3491,Z7526,Z158⟩,⟨Z920,Z4315,Z920,Z920⟩,⟨(R u29 Z1470 29),Z5258,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z6903,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩⟩,⟨⟨Z317,Z3710,(R Z7661 u24 24),Z317⟩,⟨Z1032,Z4571,Z1032,Z1032⟩,⟨Z1650,Z5598,Z1650,Z1650⟩,⟨(R u113 Z2558 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u42 Z478 42),Z3983,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1196,Z4854,Z1196,Z1196⟩,⟨Z1851,(R (R Z6306 u16 16) u80 80),Z1851,Z1851⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7320 u24 24),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3324,(R (R Z7471 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z617 u80 80),Z4152,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1395,Z5102,Z1395,Z1395⟩,⟨Z2197,(R (R Z6790 u16 16) u80 80),Z2197,Z2197⟩⟩,⟨⟨Z182,Z3538,Z7555,Z182⟩,⟨Z957,Z4379,Z957,Z957⟩,⟨(R u93 Z1496 93),Z5353,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2466,Z6948,Z2466,Z2466⟩⟩,⟨⟨Z343,Z3762,Z7694,Z343⟩,⟨(R u93 Z1077 93),Z4746,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u42 Z1727 42),Z5962,(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u113 Z2612 113),Z7213,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z513,Z4011,Z513,Z513⟩,⟨(R Z1249 u120 120),Z4924,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1867,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1867,Z1867⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7405 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4206,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1419,Z5143,Z1419,Z1419⟩,⟨Z2235,(R Z6823 u24 24),Z2235,Z2235⟩⟩,⟨⟨(R u1 Z213 1),Z3591,(R Z7576 u24 24),(R u1 Z213 1)⟩,⟨Z986,Z4429,Z986,Z986⟩,⟨(R u93 Z1534 93),Z5432,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z385,Z3829,Z7742,Z385⟩,⟨Z1132,Z4778,Z1132,Z1132⟩,⟨(R u103 Z1808 103),Z6046,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2682 49),Z7241,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z543,Z4058,Z543,Z543⟩,⟨Z1310,Z4955,Z1310,Z1310⟩,⟨(R u103 Z2010 103),Z6518,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3079 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,(R Z7507 u24 24),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4256,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1447,Z5216,Z1447,Z1447⟩,⟨Z2273,Z6853,Z2273,Z2273⟩⟩,⟨⟨(R u102 Z283 102),Z3639,Z7615,(R u102 Z283 102)⟩,⟨Z1016,Z4494,Z1016,Z1016⟩,⟨(R u93 Z1582 93),Z5515,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),Z7088,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R Z7816 u64 64),(R u65 Z434 65)⟩,⟨(R Z1170 u24 24),Z4814,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1830,Z6194,Z1830,Z1830⟩,⟨(R u102 Z2779 102),(R (R Z7303 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z562,Z4079,Z562,Z562⟩,⟨Z1344,Z4992,Z1344,Z1344⟩,⟨(R u56 Z2050 56),(R Z6650 u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3095 124),(R (R Z7437 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7458 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z595,Z4136,Z595,Z595⟩,⟨Z1370,Z5075,Z1370,Z1370⟩,⟨(R u42 Z2150 42),(R (R Z6764 u16 16) u80 80),(R u42 Z2150 42),(R u42 Z2150 42)⟩⟩,⟨⟨Z162,Z3500,Z7532,Z162⟩,⟨Z924,Z4324,Z924,Z924⟩,⟨(R u29 Z1475 29),Z5272,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2409 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3719,(R Z7671 u24 24),(R Z325 u39 39)⟩,⟨Z1036,Z4675,Z1036,Z1036⟩,⟨(R Z1656 u80 80),Z5612,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2578 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z491,Z3991,Z491,Z491⟩,⟨Z1200,Z4904,Z1200,Z1200⟩,⟨Z1855,(R (R Z6314 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u113 Z2921 113),(R Z7341 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,(R (R Z7475 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4170,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1406,Z5110,Z1406,Z1406⟩,⟨Z2209,(R Z6794 u24 24),Z2209,Z2209⟩⟩,⟨⟨Z186,Z3563,(R Z7560 u64 64),Z186⟩,⟨Z962,Z4397,Z962,Z962⟩,⟨(R u29 Z1502 29),Z5367,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2482 u110 110),Z6953,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z347,Z3767,Z7714,Z347⟩,⟨Z1095,Z4755,Z1095,Z1095⟩,⟨(R u102 Z1751 102),Z5978,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2616 113),Z7217,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z519,Z4027,Z519,Z519⟩,⟨(R Z1253 u120 120),Z4931,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6374,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u63 Z3011 63),(R (R Z7409 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3390,Z7492,(R u65 Z71 65)⟩,⟨Z724,Z4211,Z724,Z724⟩,⟨Z1427,Z5193,Z1427,Z1427⟩,⟨Z2239,Z6833,Z2239,Z2239⟩⟩,⟨⟨(R Z244 u101 101),Z3596,Z7582,(R Z244 u101 101)⟩,⟨Z992,Z4446,Z992,Z992⟩,⟨(R u29 Z1554 29),Z5443,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z395,Z3843,(R Z7758 u64 64),Z395⟩,⟨Z1137,Z4786,Z1137,Z1137⟩,⟨Z1818,Z6086,Z1818,Z1818⟩,⟨(R u49 Z2700 49),Z7255,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z547,Z4065,Z547,Z547⟩,⟨Z1322,Z4966,Z1322,Z1322⟩,⟨(R u103 Z2020 103),Z6554,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 Z3083 124),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3454,Z7512,(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4264,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1451,Z5224,Z1451,Z1451⟩,⟨Z2277,(R Z6862 u64 64),Z2277,Z2277⟩⟩,⟨⟨(R u102 Z288 102),Z3645,(R Z7633 u24 24),(R u102 Z288 102)⟩,⟨Z1020,Z4515,Z1020,Z1020⟩,⟨(R Z1604 u127 127),Z5526,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2531 49),Z7093,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R Z7831 u64 64),(R u65 Z447 65)⟩,⟨Z1175,Z4821,Z1175,Z1175⟩,⟨Z1834,Z6222,Z1834,Z1834⟩,⟨(R u63 (R u56 Z2792 56) 63),Z7307,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z567,Z4084,Z567,Z567⟩,⟨Z1349,Z5006,Z1349,Z1349⟩,⟨(R u103 (R u102 Z2060 102) 103),(R Z6706 u64 64),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u124 Z3099 124),(R (R Z7441 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3195 126),(R (R Z7446 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z575,Z4103,Z575,Z575⟩,⟨Z1355,Z5057,Z1355,Z1355⟩,⟨(R u102 Z2069 102),Z6750,(R u102 Z2069 102),(R u102 Z2069 102)⟩⟩,⟨⟨(R u65 Z130 65),Z3462,Z7518,(R u65 Z130 65)⟩,⟨Z894,Z4274,Z894,Z894⟩,⟨Z1456,Z5236,Z1456,Z1456⟩,⟨(R u124 Z2288 124),(R Z6873 u64 64),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u102 Z293 102),Z3663,(R Z7641 u24 24),(R u102 Z293 102)⟩,⟨Z1025,Z4532,Z1025,Z1025⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5545,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),Z7174,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z465,Z3974,Z465,Z465⟩,⟨Z1181,Z4833,Z1181,Z1181⟩,⟨Z1843,Z6270,Z1843,Z1843⟩,⟨(R u56 Z2841 56),Z7313,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3309 124),(R (R Z7464 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z606,Z4143,Z606,Z606⟩,⟨Z1381,Z5088,Z1381,Z1381⟩,⟨(R u42 Z2158 42),(R (R Z6782 u16 16) u80 80),(R u42 Z2158 42),(R u42 Z2158 42)⟩⟩,⟨⟨Z167,Z3512,(R Z7538 u64 64),Z167⟩,⟨Z931,Z4348,Z931,Z931⟩,⟨(R u93 Z1486 93),Z5327,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6939 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3739,(R (R Z7684 u24 24) u64 64),(R u103 Z333 103)⟩,⟨Z1041,Z4736,Z1041,Z1041⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5666,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7203 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z506,Z4000,Z506,Z506⟩,⟨Z1233,Z4909,Z1233,Z1233⟩,⟨Z1860,(R (R Z6330 u16 16) u80 80),Z1860,Z1860⟩,⟨Z2946,(R (R Z7398 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,(R (R Z7481 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z671,Z4194,Z671,Z671⟩,⟨Z1411,Z5122,Z1411,Z1411⟩,⟨Z2217,(R Z6806 u24 24),Z2217,Z2217⟩⟩,⟨⟨Z191,Z3574,(R Z7569 u24 24),Z191⟩,⟨Z971,Z4403,Z971,Z971⟩,⟨(R u93 Z1527 93),Z5418,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),(R Z6958 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z366,Z3793,Z7730,Z366⟩,⟨(R Z1116 u24 24),Z4763,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1788 u39 39),Z6002,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2652 u60 60),(R Z7227 u24 24),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z531,Z4032,Z531,Z531⟩,⟨(R u93 Z1286 93),Z4941,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z6422,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R Z3023 u60 60),(R (R Z7414 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3408,Z7499,(R u1 Z92 1)⟩,⟨Z767,Z4230,Z767,Z767⟩,⟨Z1440,Z5198,Z1440,Z1440⟩,⟨(R u42 Z2244 42),Z6840,(R u42 Z2244 42),(R u42 Z2244 42)⟩⟩,⟨⟨Z264,Z3617,Z7590,Z264⟩,⟨Z1003,Z4470,Z1003,Z1003⟩,⟨(R u29 Z1565 29),Z5458,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3856,Z7776,(R Z403 u80 80)⟩,⟨Z1145,Z4799,Z1145,Z1145⟩,⟨Z1823,Z6146,Z1823,Z1823⟩,⟨Z2734,(R (R Z7294 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z555,Z4071,Z555,Z555⟩,⟨Z1329,Z4974,Z1329,Z1329⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6586,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u124 Z3088 124),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 (R Z3206 u125 125) 126),(R (R Z7451 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z585,Z4124,Z585,Z585⟩,⟨Z1359,Z5061,Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z6754,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z147,Z3467,Z7522,Z147⟩,⟨Z904,Z4295,Z904,Z904⟩,⟨Z1460,Z5247,Z1460,Z1460⟩,⟨(R u109 Z2318 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z305,Z3689,(R Z7656 u24 24),Z305⟩,⟨Z1029,Z4536,Z1029,Z1029⟩,⟨Z1641,Z5588,Z1641,Z1641⟩,⟨(R u113 Z2555 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u42 Z475 42),Z3979,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1190,Z4844,Z1190,Z1190⟩,⟨Z1848,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1848,Z1848⟩,⟨(R (R u56 Z2861 56) u64 64),Z7317,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3320,(R (R Z7468 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z613 u80 80),Z4147,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1389,Z5092,Z1389,Z1389⟩,⟨(R u42 Z2162 42),(R (R Z6786 u16 16) u80 80),(R u42 Z2162 42),(R u42 Z2162 42)⟩⟩,⟨⟨Z177,Z3531,Z7549,Z177⟩,⟨Z936,Z4370,Z936,Z936⟩,⟨(R u93 Z1491 93),Z5340,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6944 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z340,Z3759,Z7688,Z340⟩,⟨(R u29 Z1051 29),Z4740,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5712,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),Z7208,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4007,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1241,Z4916,Z1241,Z1241⟩,⟨Z1864,(R (R Z6341 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u124 Z2976 124),(R (R Z7402 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R Z695 u16 16),Z4200,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1415,Z5133,Z1415,Z1415⟩,⟨Z2224,(R Z6817 u64 64),Z2224,Z2224⟩⟩,⟨⟨(R u1 Z195 1),Z3582,(R Z7573 u24 24),(R u1 Z195 1)⟩,⟨Z983,Z4425,Z983,Z983⟩,⟨(R u93 Z1531 93),Z5425,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),Z7039,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3800,Z7735,(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1121 u24 24),Z4771,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z1797 103),Z6022,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2669 124),(R (R Z7237 u24 24) u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z539,Z4054,Z539,Z539⟩,⟨Z1304,Z4952,Z1304,Z1304⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z6494,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u124 Z3034 124),(R (R Z7418 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3430,(R Z7503 u24 24),(R u1 Z102 1)⟩,⟨(R Z774 u80 80),Z4235,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1444,Z5210,Z1444,Z1444⟩,⟨(R u42 Z2255 42),Z6848,(R u42 Z2255 42),(R u42 Z2255 42)⟩⟩,⟨⟨(R u102 Z277 102),Z3632,(R Z7604 u64 64),(R u102 Z277 102)⟩,⟨(R Z1010 u24 24),Z4490,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5509,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2523 49),Z7084,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,Z7797,(R u1 Z408 1)⟩,⟨Z1160,Z4807,Z1160,Z1160⟩,⟨Z1827,Z6182,Z1827,Z1827⟩,⟨(R u102 Z2770 102),(R (R Z7298 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z559,Z4075,Z559,Z559⟩,⟨Z1335,Z4985,Z1335,Z1335⟩,⟨(R u56 Z2047 56),Z6638,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3092 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7455 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z591 u16 16),Z4132,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1365,Z5068,Z1365,Z1365⟩,⟨(R u42 Z2144 42),Z6761,(R u42 Z2144 42),(R u42 Z2144 42)⟩⟩,⟨⟨Z159,Z3495,Z7528,Z159⟩,⟨Z921,Z4316,Z921,Z921⟩,⟨(R u29 Z1471 29),Z5262,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6910,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3715,(R (R Z7666 u24 24) u64 64),(R Z322 u39 39)⟩,⟨Z1033,Z4572,Z1033,Z1033⟩,⟨(R Z1653 u80 80),Z5602,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2575,(R (R Z7195 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u42 Z479 42),Z3984,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z1197,Z4862,Z1197,Z1197⟩,⟨Z1852,(R (R Z6309 u16 16) u80 80),Z1852,Z1852⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7323,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,(R (R Z7472 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z618,Z4166,Z618,Z618⟩,⟨Z1396,Z5104,Z1396,Z1396⟩,⟨Z2198,(R (R Z6791 u16 16) u80 80),Z2198,Z2198⟩⟩,⟨⟨Z183,Z3540,(R Z7556 u64 64),Z183⟩,⟨Z958,Z4380,Z958,Z958⟩,⟨(R (R u93 Z1499 93) u125 125),Z5357,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2467,Z6949,Z2467,Z2467⟩⟩,⟨⟨(R u103 Z344 103),Z3763,Z7702,(R u103 Z344 103)⟩,⟨(R u93 Z1082 93),Z4751,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u42 Z1732 42),Z5966,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u113 Z2613 113),(R Z7214 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z515,Z4012,Z515,Z515⟩,⟨(R Z1250 u120 120),Z4925,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1868,Z6350,Z1868,Z1868⟩,⟨(R u124 Z2987 124),(R (R Z7406 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,(R Z7489 u24 24),(R u65 Z68 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4207,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1421,Z5151,Z1421,Z1421⟩,⟨Z2236,(R Z6826 u24 24),Z2236,Z2236⟩⟩,⟨⟨(R u65 Z221 65),Z3593,(R (R Z7577 u24 24) u64 64),(R u65 Z221 65)⟩,⟨Z988,Z4430,Z988,Z988⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5433,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2510 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z386,Z3830,Z7746,Z386⟩,⟨Z1133,Z4779,Z1133,Z1133⟩,⟨(R u103 Z1809 103),(R Z6054 u24 24),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2687 49),Z7244,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z544,Z4059,Z544,Z544⟩,⟨Z1315,Z4956,Z1315,Z1315⟩,⟨(R u103 Z2011 103),Z6534,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 Z3080 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3436,(R Z7509 u24 24),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4258,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1448 124),Z5217,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 Z2274 124),(R Z6855 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z284,Z3641,(R Z7617 u64 64),Z284⟩,⟨Z1017,Z4495,Z1017,Z1017⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z7089,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R Z7822 u64 64),(R u65 Z440 65)⟩,⟨(R Z1171 u24 24),Z4815,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1831,Z6206,Z1831,Z1831⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R Z7304 u16 16) u80 80),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z563,Z4080,Z563,Z563⟩,⟨Z1345,Z4996,Z1345,Z1345⟩,⟨(R (R Z2052 u38 38) u39 39),Z6658,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u124 Z3096 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7459 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z599,Z4138,Z599,Z599⟩,⟨Z1374,Z5076,Z1374,Z1374⟩,⟨(R u42 Z2151 42),(R Z6778 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩⟩,⟨⟨Z163,Z3501,Z7533,Z163⟩,⟨Z926,Z4326,Z926,Z926⟩,⟨(R u29 Z1477 29),Z5298,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z328,Z3722,(R (R Z7672 u24 24) u64 64),Z328⟩,⟨Z1037,Z4676,Z1037,Z1037⟩,⟨(R Z1657 u80 80),Z5638,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2579 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z496,Z3992,Z496,Z496⟩,⟨Z1228,Z4905,Z1228,Z1228⟩,⟨Z1856,(R (R Z6318 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2927 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3332,(R (R Z7476 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4171,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1407,Z5115,Z1407,Z1407⟩,⟨(R Z2210 u47 47),Z6795,(R Z2210 u47 47),(R Z2210 u47 47)⟩⟩,⟨⟨Z187,Z3564,Z7561,Z187⟩,⟨Z967,Z4398,Z967,Z967⟩,⟨(R u29 Z1503 29),Z5368,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6954,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z353,Z3773,Z7715,Z353⟩,⟨Z1101,Z4756,Z1101,Z1101⟩,⟨(R Z1762 u106 106),Z5986,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2617 113),Z7218,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z522,Z4028,Z522,Z522⟩,⟨Z1254,Z4932,Z1254,Z1254⟩,⟨(R u102 Z1962 102),Z6378,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u63 Z3012 63),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨Z88,Z3392,Z7494,Z88⟩,⟨(R (R Z746 u16 16) u47 47),Z4212,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1430,Z5194,Z1430,Z1430⟩,⟨Z2240,Z6835,Z2240,Z2240⟩⟩,⟨⟨Z247,Z3613,Z7585,Z247⟩,⟨Z993,Z4447,Z993,Z993⟩,⟨(R u29 Z1555 29),Z5444,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z398,Z3848,Z7763,Z398⟩,⟨Z1140,Z4788,Z1140,Z1140⟩,⟨Z1819,(R (R Z6110 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2708 113),(R Z7277 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z548,Z4066,Z548,Z548⟩,⟨Z1323,Z4967,Z1323,Z1323⟩,⟨(R u103 Z2021 103),Z6558,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3084 124),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3455,Z7513,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4266,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1452 124),Z5225,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2278 124),Z6863,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u102 Z289 102),Z3647,(R Z7634 u24 24),(R u102 Z289 102)⟩,⟨Z1021,Z4516,Z1021,Z1021⟩,⟨Z1606,Z5527,Z1606,Z1606⟩,⟨(R u49 Z2532 49),(R Z7094 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,Z7849,(R u65 Z452 65)⟩,⟨Z1177,Z4826,Z1177,Z1177⟩,⟨Z1835,(R Z6230 u64 64),Z1835,Z1835⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z7308 u24 24),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z568,Z4097,Z568,Z568⟩,⟨Z1350,Z5007,Z1350,Z1350⟩,⟨(R u103 Z2061 103),Z6714,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3101 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z3199 126),(R (R Z7447 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z579,Z4104,Z579,Z579⟩,⟨Z1356,Z5058,Z1356,Z1356⟩,⟨(R u102 Z2071 102),Z6751,(R u102 Z2071 102),(R u102 Z2071 102)⟩⟩,⟨⟨Z139,Z3463,Z7519,Z139⟩,⟨Z900,Z4275,Z900,Z900⟩,⟨(R u124 Z1457 124),Z5237,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2290 u106 106),(R Z6880 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨Z294,Z3665,(R (R Z7642 u24 24) u64 64),Z294⟩,⟨Z1026,Z4533,Z1026,Z1026⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5546,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u42 Z466 42),Z3975,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1182,Z4838,Z1182,Z1182⟩,⟨Z1845,Z6278,Z1845,Z1845⟩,⟨(R u56 Z2843 56),Z7314,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,(R (R Z7465 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z607,Z4144,Z607,Z607⟩,⟨Z1382,Z5089,Z1382,Z1382⟩,⟨(R u42 Z2159 42),(R (R Z6783 u16 16) u80 80),(R u42 Z2159 42),(R u42 Z2159 42)⟩⟩,⟨⟨Z172,Z3527,Z7546,Z172⟩,⟨Z932,Z4350,Z932,Z932⟩,⟨(R u93 Z1487 93),Z5329,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R (R Z6940 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z334,Z3741,(R Z7685 u24 24),Z334⟩,⟨Z1042,Z4737,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5667,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),Z7204,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z507 u106 106),Z4002,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1235,Z4910,Z1235,Z1235⟩,⟨Z1861,(R (R Z6333 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u42 Z2966 42),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩⟩,⟨⟨⟨Z61,Z3351,(R (R (R Z7482 u16 16) u64 64) u80 80),Z61⟩,⟨(R Z692 u16 16),Z4195,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1412,Z5127,Z1412,Z1412⟩,⟨Z2219,Z6807,Z2219,Z2219⟩⟩,⟨⟨Z192,Z3575,(R Z7570 u24 24),Z192⟩,⟨Z972,Z4404,Z972,Z972⟩,⟨(R u93 Z1528 93),Z5419,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3794,(R Z7732 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1117 u24 24),Z4768,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1789,Z6006,Z1789,Z1789⟩,⟨(R u124 Z2662 124),(R Z7230 u24 24),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z533,Z4050,Z533,Z533⟩,⟨(R u93 Z1287 93),Z4942,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z6426,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R u124 Z3028 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3422,(R Z7500 u64 64),(R u1 Z99 1)⟩,⟨(R Z771 u80 80),Z4231,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1441,Z5203,Z1441,Z1441⟩,⟨(R u42 Z2246 42),Z6841,(R u42 Z2246 42),(R u42 Z2246 42)⟩⟩,⟨⟨(R Z269 u38 38),Z3618,(R Z7596 u64 64),(R Z269 u38 38)⟩,⟨Z1004,Z4471,Z1004,Z1004⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5459,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2519 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3857,(R Z7781 u64 64),(R Z404 u80 80)⟩,⟨Z1146,Z4800,Z1146,Z1146⟩,⟨Z1824,Z6154,Z1824,Z1824⟩,⟨(R u56 Z2747 56),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z556,Z4072,Z556,Z556⟩,⟨Z1330,Z4979,Z1330,Z1330⟩,⟨(R u103 (R Z2027 u101 101) 103),(R Z6597 u64 64),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u124 Z3089 124),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z16 1)⟩,⟨(R Z586 u16 16),Z4126,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1360,Z5062,Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z6755,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z148,Z3488,Z7524,Z148⟩,⟨Z906,Z4296,Z906,Z906⟩,⟨(R u29 Z1468 29),Z5248,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z6887,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z308,Z3707,(R Z7658 u24 24),Z308⟩,⟨Z1030,Z4568,Z1030,Z1030⟩,⟨Z1643,Z5592,Z1643,Z1643⟩,⟨(R u113 Z2556 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z476,Z3980,Z476,Z476⟩,⟨Z1193,Z4849,Z1193,Z1193⟩,⟨Z1849,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1849,Z1849⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7318,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,(R (R Z7469 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z614 u80 80),Z4148,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1391,Z5096,Z1391,Z1391⟩,⟨Z2189,(R (R Z6787 u16 16) u80 80),Z2189,Z2189⟩⟩,⟨⟨Z178,Z3533,Z7550,Z178⟩,⟨Z941,Z4374,Z941,Z941⟩,⟨(R u93 Z1493 93),Z5342,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u103 Z341 103),Z3760,Z7689,(R u103 Z341 103)⟩,⟨(R u93 Z1070 93),Z4741,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),Z7209,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z511 u106 106),Z4008,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1244,Z4922,Z1244,Z1244⟩,⟨Z1865,(R (R Z6342 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u126 Z2979 126),(R (R Z7403 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R (R Z7486 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z696,Z4202,Z696,Z696⟩,⟨Z1416,Z5138,Z1416,Z1416⟩,⟨Z2229,(R Z6818 u24 24),Z2229,Z2229⟩⟩,⟨⟨(R u1 Z200 1),Z3585,(R Z7574 u24 24),(R u1 Z200 1)⟩,⟨Z984,Z4426,Z984,Z984⟩,⟨(R u93 Z1532 93),Z5426,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z380,Z3823,(R Z7740 u64 64),Z380⟩,⟨Z1122,Z4773,Z1122,Z1122⟩,⟨(R u103 Z1798 103),(R Z6026 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 Z2674 124),Z7238,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z541,Z4055,Z541,Z541⟩,⟨Z1307,Z4953,Z1307,Z1307⟩,⟨(R u103 Z2008 103),Z6506,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z3035 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3432,(R Z7505 u24 24),(R u1 Z103 1)⟩,⟨Z776,Z4236,Z776,Z776⟩,⟨Z1445,Z5211,Z1445,Z1445⟩,⟨(R u42 Z2257 42),Z6849,(R u42 Z2257 42),(R u42 Z2257 42)⟩⟩,⟨⟨Z281,Z3633,Z7605,Z281⟩,⟨(R Z1014 u24 24),Z4492,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u93 Z1580 93),Z5510,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z7085,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,Z7801,(R u1 Z414 1)⟩,⟨Z1167,Z4808,Z1167,Z1167⟩,⟨Z1828,(R Z6186 u24 24),Z1828,Z1828⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z7299 u16 16) u80 80),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z560,Z4076,Z560,Z560⟩,⟨Z1341,Z4986,Z1341,Z1341⟩,⟨Z2048,Z6642,Z2048,Z2048⟩,⟨(R u124 Z3093 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7456 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z593,Z4134,Z593,Z593⟩,⟨Z1368,Z5073,Z1368,Z1368⟩,⟨(R u42 Z2148 42),Z6762,(R u42 Z2148 42),(R u42 Z2148 42)⟩⟩,⟨⟨Z160,Z3496,Z7529,Z160⟩,⟨Z922,Z4318,Z922,Z922⟩,⟨(R u29 Z1473 29),Z5263,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z6918,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3716,(R Z7667 u24 24),(R Z323 u39 39)⟩,⟨Z1034,Z4673,Z1034,Z1034⟩,⟨Z1654,Z5603,Z1654,Z1654⟩,⟨(R u49 Z2576 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z486,Z3986,Z486,Z486⟩,⟨Z1198,Z4863,Z1198,Z1198⟩,⟨Z1853,(R (R Z6310 u16 16) u80 80),Z1853,Z1853⟩,⟨Z2893,(R Z7332 u24 24),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3326,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4167,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1400,Z5105,Z1400,Z1400⟩,⟨Z2199,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2199,Z2199⟩⟩,⟨⟨Z184,Z3542,Z7558,Z184⟩,⟨Z959,Z4382,Z959,Z959⟩,⟨Z1500,Z5358,Z1500,Z1500⟩,⟨Z2469,Z6950,Z2469,Z2469⟩⟩,⟨⟨(R u103 Z345 103),Z3764,(R Z7704 u64 64),(R u103 Z345 103)⟩,⟨(R u93 Z1083 93),Z4753,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1735 u38 38),(R (R Z5970 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2614 113),(R Z7215 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z517,Z4025,Z517,Z517⟩,⟨(R Z1251 u120 120),Z4926,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1869,Z6358,Z1869,Z1869⟩,⟨(R u126 Z2990 126),(R (R Z7407 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3384,Z7490,(R u65 Z69 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4208,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1424,Z5152,Z1424,Z1424⟩,⟨Z2237,(R (R Z6828 u24 24) u64 64),Z2237,Z2237⟩⟩,⟨⟨(R u65 Z226 65),Z3594,Z7579,(R u65 Z226 65)⟩,⟨Z989,Z4432,Z989,Z989⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5437,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2511 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z389,Z3832,Z7748,Z389⟩,⟨Z1134,Z4784,Z1134,Z1134⟩,⟨(R u103 Z1810 103),Z6062,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2693 49),Z7245,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z545,Z4062,Z545,Z545⟩,⟨Z1316,Z4960,Z1316,Z1316⟩,⟨(R u103 Z2012 103),Z6542,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 Z3081 124),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,(R Z7510 u24 24),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4260,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u124 Z1449 124),Z5222,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2275,Z6856,Z2275,Z2275⟩⟩,⟨⟨(R u102 Z286 102),Z3642,(R Z7629 u64 64),(R u102 Z286 102)⟩,⟨Z1018,Z4496,Z1018,Z1018⟩,⟨(R u93 Z1591 93),Z5521,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),Z7090,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R Z7829 u64 64),(R u65 Z441 65)⟩,⟨(R Z1172 u24 24),Z4816,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1832,Z6210,Z1832,Z1832⟩,⟨Z2787,(R (R Z7305 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z564,Z4082,Z564,Z564⟩,⟨Z1347,Z4997,Z1347,Z1347⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6666,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u124 Z3097 124),(R (R Z7439 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 (R u124 Z3302 124) 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z600,Z4139,Z600,Z600⟩,⟨Z1375,Z5077,Z1375,Z1375⟩,⟨(R u42 Z2152 42),(R (R Z6779 u16 16) u80 80),(R u42 Z2152 42),(R u42 Z2152 42)⟩⟩,⟨⟨Z164,Z3503,Z7534,Z164⟩,⟨Z927,Z4328,Z927,Z927⟩,⟨(R (R u29 Z1483 29) u61 61),Z5314,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2412 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z329,Z3733,(R (R Z7681 u24 24) u64 64),Z329⟩,⟨Z1038,Z4733,Z1038,Z1038⟩,⟨(R Z1658 u80 80),Z5653,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2586 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z497,Z3994,Z497,Z497⟩,⟨Z1229,Z4906,Z1229,Z1229⟩,⟨Z1857,(R (R Z6321 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u113 Z2928 113),Z7370,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,(R (R Z7477 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4172,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1408,Z5116,Z1408,Z1408⟩,⟨(R Z2211 u47 47),Z6799,(R Z2211 u47 47),(R Z2211 u47 47)⟩⟩,⟨⟨Z188,Z3566,Z7564,Z188⟩,⟨Z968,Z4400,Z968,Z968⟩,⟨(R u29 Z1505 29),Z5376,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6955,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z354,Z3774,(R Z7717 u64 64),Z354⟩,⟨Z1102,Z4757,Z1102,Z1102⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨Z2626,Z7220,Z2626,Z2626⟩⟩,⟨⟨Z524,Z4029,Z524,Z524⟩,⟨(R u29 Z1255 29),Z4937,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z1963 102),Z6386,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z3016 63),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3393,Z7495,(R u1 Z89 1)⟩,⟨(R (R Z747 u16 16) u47 47),Z4214,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1437 u60 60),Z5195,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2241,Z6836,Z2241,Z2241⟩⟩,⟨⟨Z255,Z3614,(R Z7587 u64 64),Z255⟩,⟨Z997,Z4450,Z997,Z997⟩,⟨(R u29 Z1556 29),Z5448,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3849,Z7769,(R Z400 u80 80)⟩,⟨Z1142,Z4789,Z1142,Z1142⟩,⟨Z1820,Z6114,Z1820,Z1820⟩,⟨(R u113 Z2714 113),Z7290,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z550,Z4067,Z550,Z550⟩,⟨Z1325,Z4968,Z1325,Z1325⟩,⟨(R u103 Z2022 103),(R Z6565 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3085 124),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3456,Z7515,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4268,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1453,Z5229,Z1453,Z1453⟩,⟨(R u124 Z2285 124),Z6866,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z290,Z3649,(R Z7636 u24 24),Z290⟩,⟨Z1022,Z4529,Z1022,Z1022⟩,⟨(R (R Z1627 u16 16) u24 24),Z5532,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2548,(R Z7114 u24 24),Z2548,Z2548⟩⟩,⟨⟨Z455,Z3923,Z455,Z455⟩,⟨Z1178,Z4827,Z1178,Z1178⟩,⟨Z1836,(R (R Z6233 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u103 Z2829 103),Z7309,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z569,Z4099,Z569,Z569⟩,⟨Z1352,Z5015,Z1352,Z1352⟩,⟨(R u103 Z2063 103),(R (R Z6716 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3102 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40866 ok40866)
