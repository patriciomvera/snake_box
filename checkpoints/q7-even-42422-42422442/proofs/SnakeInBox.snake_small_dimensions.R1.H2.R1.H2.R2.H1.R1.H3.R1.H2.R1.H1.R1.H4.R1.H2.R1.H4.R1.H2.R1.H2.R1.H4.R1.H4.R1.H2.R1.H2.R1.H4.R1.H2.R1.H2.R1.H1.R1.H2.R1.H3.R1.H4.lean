import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s13017 : Store4 := (node (node (node (node (node (lf 57349) (lf 5436432397) (lf 3514795) (lf 100059182383148)) (node (lf 963870385950048390) (lf 1663131) (lf 3309923) (lf 136352864206894)) (node (lf 31339638579221) (lf 16712016101) (lf 98960543318068) (lf 138004547862540)) (node (lf 4228243487) (lf 13798732086116386390070) (lf 98959536537630) (lf 81369766494228))) (node (node (lf 4630585349) (lf 14430150867) (lf 3359007) (lf 100059853537324)) (node (lf 1351717) (lf 193520556818520) (lf 3375485) (lf 136351522226228)) (node (lf 93696104730989123407855638) (lf 69826438291503) (lf 138546787147840) (lf 140750776918086)) (node (lf 1630403) (lf 9372063017957968363734) (lf 117653516058654) (lf 1098968476817162276))) (node (node (lf 1188989884648439812) (lf 1098999269653250196) (lf 3391803) (lf 136352864206892)) (node (lf 31338833174565) (lf 7315726437) (lf 100060054863902) (lf 963886874261880896)) (node (lf 1007679) (lf 16577896691) (lf 116554675683395) (lf 1044925280483049480)) (node (lf 13490512007) (lf 2072701) (lf 3087368232) (lf 1044942872669356088))) (node (node (lf 5704425477) (lf 9076798001593970114710) (lf 3359063) (lf 1144052852273938476)) (node (lf 11068316684945203691532) (lf 7449927719) (lf 10939269160) (lf 1117010368754532424)) (node (lf 8389140541) (lf 136905641205973) (lf 3087335454) (lf 5906235400)) (node (lf 48933703852101) (lf 9445881521099734106334) (lf 98962489376808) (lf 140750776631366)))) (node (node (node (lf 548883) (lf 7315529741) (lf 3326217) (lf 117653515911212)) (node (lf 19059408916) (lf 1826911) (lf 3285391) (lf 1135023662652096558)) (node (lf 103915996881045) (lf 15906726091) (lf 136351521988660) (lf 1044926383417786406)) (node (lf 17047216310) (lf 136905775538359) (lf 116553870065694) (lf 747687704002871332))) (node (node (lf 13221798021) (lf 1744981) (lf 3522847) (lf 1135007169977434156)) (node (lf 55528894341157) (lf 827459) (lf 3506557) (lf 136351656181814)) (node (lf 1107989974220161190) (lf 2089199) (lf 963880277192015939) (lf 140753058619496)) (node (lf 125908377215173) (lf 1153058410315284712) (lf 139646432968734) (lf 1153049058962374692))) (node (node (lf 1006739467) (lf 65426915254295) (lf 3375425) (lf 136353669611564)) (node (lf 57728185999399) (lf 15638241445) (lf 109964249595934) (lf 1144030862041055296)) (node (lf 1548467) (lf 68727329169461) (lf 1144030862041055299) (lf 1044926379994693640)) (node (lf 14430036103) (lf 141304224719085) (lf 116553870049320) (lf 134148203872312))) (node (node (lf 12147925125) (lf 53332287332425) (lf 3391835) (lf 954863182198259758)) (node (lf 61026049777679) (lf 16040911047) (lf 139646432993320) (lf 136353669709908)) (node (lf 499757) (lf 139104664461493) (lf 16643325982) (lf 140753058463752)) (node (lf 48933166948361) (lf 9408965512754617893054) (lf 16643522600) (lf 48933166948361)))) (node (node (node (lf 1204357) (lf 14899822790) (lf 3293463) (lf 139646432821292)) (node (lf 1288081174635470862) (lf 8523604055) (lf 3342709) (lf 138546787385390)) (node (lf 1098981675319574676) (lf 1941613) (lf 136351656206390) (lf 138001863278660)) (node (lf 175926223028284) (lf 136905775440087) (lf 138546786975774) (lf 90165322645540))) (node (node (lf 2617319431) (lf 12544308436063486623812) (lf 3457321) (lf 117653516058668)) (node (lf 125355399856260) (lf 1892581) (lf 3408255) (lf 9298113876334496874550)) (node (lf 35737953558581) (lf 1958125) (lf 136352864206915) (lf 90162369511432)) (node (lf 954873085387358340) (lf 140754200477928) (lf 1144030862041055262) (lf 1153029267886997542))) (node (node (lf 368653) (lf 103367511432038939215151126) (lf 3522881) (lf 136353803845676)) (node (lf 57727112224777) (lf 16443547845) (lf 13087014942) (lf 1144031961552699456)) (node (lf 1564843) (lf 136905641320661) (lf 1144031961552699459) (lf 127550328602632)) (node (lf 48933166964805) (lf 9445872513900345000124) (lf 138546786959400) (lf 140753058463800))) (node (node (lf 47830836371475) (lf 1810635) (lf 3375457) (lf 116553870213166)) (node (lf 92487031301390908245950482) (lf 15503777959) (lf 116553870049315) (lf 1144050659156279382)) (node (lf 16912982196) (lf 9298276040563618382004) (lf 4295327774) (lf 5906038796)) (node (lf 128106595147973) (lf 17249050873) (lf 109957605818408) (lf 128106595147973)))) (node (node (node (lf 1335443) (lf 6510223433) (lf 3440925) (lf 963869282075574316)) (node (lf 1351843) (lf 17114587351) (lf 3342711) (lf 819754094670823476)) (node (lf 31339772698647) (lf 16980484325) (lf 6442999872) (lf 1107993268728021060)) (node (lf 581699) (lf 140204310421687) (lf 100059853537310) (lf 891802891542118436))) (node (node (lf 11208417415) (lf 990909030104334484) (lf 3424565) (lf 139646432968748)) (node (lf 100066766635142) (lf 1925351) (lf 4496621598) (lf 963880277192015936)) (node (lf 1405154423445291048) (lf 2105581) (lf 1144024264971190339) (lf 747687700647411720)) (node (lf 12027736542807803314182) (lf 2072827) (lf 16643784734) (lf 1153049059096592422))) (node (node (lf 1543675923) (lf 999917328870719638) (lf 3457357) (lf 138546787385388)) (node (lf 3154485291) (lf 7986815079) (lf 139651063988254) (lf 138555109113920)) (node (lf 1548349) (lf 134706483601589) (lf 138555109113923) (lf 107758045659144)) (node (lf 57729796874311) (lf 14093884496544902398014) (lf 116553870065704) (lf 891820483728162884))) (node (node (lf 12282159251) (lf 2056415) (lf 3514795) (lf 138546787123246)) (node (lf 16308953267) (lf 13282128667113555558440) (lf 139651063988268) (lf 127553751547912)) (node (lf 4362592287) (lf 69826975260759) (lf 6442811422) (lf 90165322481678)) (node (lf 15570903236) (lf 3260675) (lf 16643784744) (lf 15570903236))))) (node (node (node (node (lf 548869) (lf 7315480589) (lf 3547567) (lf 4295344172)) (node (lf 1237141) (lf 9224371956932425629850) (lf 3178857) (lf 1144024264971190318)) (node (lf 31339638464533) (lf 16712016073) (lf 954862082686738484) (lf 137999715598372)) (node (lf 8523341871) (lf 13798700558169410289718) (lf 100059182383134) (lf 738672807629848598))) (node (node (lf 1409392645) (lf 16309199059) (lf 3408159) (lf 954863182198259756)) (node (lf 29140078370853) (lf 193520556818512) (lf 3391869) (lf 1135006070466150452)) (node (lf 135801968418983) (lf 1648386740300103782) (lf 139646432993344) (lf 138004547862608)) (node (lf 1663171) (lf 9150697582724241866934) (lf 6442975262) (lf 1107975676206120996))) (node (node (lf 9740205152082650513412) (lf 1761367) (lf 3473723) (lf 1144024264971190316)) (node (lf 22542605918217) (lf 7852597349) (lf 4496818206) (lf 116554675683392)) (node (lf 417835) (lf 9224480056519836713138) (lf 136353670258772) (lf 140748494503944)) (node (lf 127008023060679) (lf 14020088513050675347516) (lf 100059182366760) (lf 1098986069003108408))) (node (node (lf 5704687637) (lf 53332287348821) (lf 3424599) (lf 98960341893166)) (node (lf 11068532865973856059428) (lf 7986798631) (lf 109962102112296) (lf 9298122893429356281928)) (node (lf 4094074925) (lf 136905641205941) (lf 4295295006) (lf 127550328799240)) (node (lf 57729796874309) (lf 9445881521099734106302) (lf 100062001020968) (lf 127550328864848)))) (node (node (node (lf 77978150488493595035746308) (lf 7315431437) (lf 3244303) (lf 6442827820)) (node (lf 19059408908) (lf 6510338135) (lf 3309935) (lf 1144030862041055278)) (node (lf 134702322458773) (lf 15906726059) (lf 1144013269854871604) (lf 140748629434406)) (node (lf 1441187619047702584) (lf 140204444672231) (lf 117653515911198) (lf 8560036937906308562980))) (node (node (lf 107763146588293) (lf 64327135158293) (lf 3162407) (lf 1144014369366392876)) (node (lf 125906229436549) (lf 843843) (lf 3539325) (lf 1135007169977516086)) (node (lf 1107989974220161174) (lf 17114718443) (lf 963880284506996808) (lf 140753863925876)) (node (lf 117111478853765) (lf 1153058410315284712) (lf 954873077803057182) (lf 1153051257985663012))) (node (node (lf 106507) (lf 65426781003799) (lf 3408193) (lf 1135023662652096556)) (node (lf 57727112241161) (lf 16443613413) (lf 116553870237726) (lf 117654187327552)) (node (lf 1548459) (lf 13724936101522781798484) (lf 117654187327555) (lf 140748628738056)) (node (lf 15503777927) (lf 141304224719069) (lf 117653515894824) (lf 17180524600))) (node (node (lf 14295670933) (lf 1558312547588390986) (lf 3490139) (lf 963870381587218478)) (node (lf 3691421747) (lf 16040911015) (lf 10939121708) (lf 1144050659022061652)) (node (lf 8389107757) (lf 139104664330421) (lf 3087368222) (lf 140753326931976)) (node (lf 57729259970569) (lf 141304359002361) (lf 138546787123240) (lf 57729259970569)))) (node (node (node (lf 1335429) (lf 15973564614) (lf 3326231) (lf 98960341893164)) (node (lf 319523) (lf 6376054815) (lf 3211639) (lf 139646433230894)) (node (lf 1098977826827436180) (lf 68726792429613) (lf 1135007169977540662) (lf 107762542116932)) (node (lf 175926223028280) (lf 136905775440055) (lf 139646432821278) (lf 1044925280483213348))) (node (node (lf 4764803079) (lf 12544182333624451366932) (lf 3375405) (lf 6442975276)) (node (lf 1026919682161262724) (lf 1925349) (lf 3441023) (lf 136351656443958)) (node (lf 31339772813353) (lf 1958121) (lf 136352865214536) (lf 3758211080)) (node (lf 1026930679425286276) (lf 140754200461544) (lf 136353803845662) (lf 91265371340838))) (node (node (lf 25840603750411) (lf 103367511432038389123694614) (lf 3547567) (lf 1135024762163740716)) (node (lf 57728185999369) (lf 16443547813) (lf 16643547166) (lf 16643784768)) (node (lf 1564827) (lf 136905641320629) (lf 16643784771) (lf 17180327944)) (node (lf 57729259987013) (lf 9445872513899808129212) (lf 139646432804904) (lf 1099008059235991608))) (node (node (lf 47832447049751) (lf 1810587) (lf 3408225) (lf 117653516058670)) (node (lf 12282405043) (lf 1908841) (lf 6442999852) (lf 138555109113952)) (node (lf 1564735) (lf 9298262528114529304756) (lf 109955994976286) (lf 17180327948)) (node (lf 127556839325892) (lf 141304291885304) (lf 963886874261880872) (lf 127556839325892)))) (node (node (node (lf 7158066364012550996100) (lf 184724396580936) (lf 3473693) (lf 98962489376812)) (node (lf 1368227) (lf 2089183) (lf 3449251) (lf 963869282075672628)) (node (lf 65424767508519) (lf 138554371817700) (lf 13087014976) (lf 140750642700356)) (node (lf 614467) (lf 140204310323415) (lf 136351656099870) (lf 90165859713060))) (node (node (lf 13355901063) (lf 1098999269653364884) (lf 3424567) (lf 954873077803057196)) (node (lf 126456052375714) (lf 1990891) (lf 4496670750) (lf 109957605818432)) (node (lf 516157) (lf 2105577) (lf 1144024269602144328) (lf 90163711868936)) (node (lf 98531217821732469624815622) (lf 2089211) (lf 139646433230878) (lf 1153051258119880742))) (node (node (lf 3422724115) (lf 1108007568553951382) (lf 3178833) (lf 139646433230892)) (node (lf 128654337392778) (lf 7047274567) (lf 10939105320) (lf 139654620758080)) (node (lf 4362575925) (lf 139104933028069) (lf 139654620758083) (lf 108857020432392)) (node (lf 44535120453641) (lf 14093884496544365527102) (lf 117653515911208) (lf 891820484265033796))) (node (node (lf 14429642899) (lf 1826971) (lf 3539297) (lf 139646432968750)) (node (lf 8929043885775664726162) (lf 1621353597059530792) (lf 6442999854) (lf 17180876808)) (node (lf 8523358271) (lf 69826975162455) (lf 16643358750) (lf 1044925280483049486)) (node (lf 1663051) (lf 3293443) (lf 138546787385384) (lf 1663051))))) (node (node (node (node (lf 548871) (lf 7315529797) (lf 3178761) (lf 109955994992684)) (node (lf 1228948) (lf 16980353237) (lf 3309929) (lf 963886874261880878)) (node (lf 93091568025198314593337364) (lf 7449976939) (lf 963869282075697204) (lf 140748495216676)) (node (lf 8523341855) (lf 140204444672243) (lf 4295344158) (lf 747687701855387684))) (node (node (lf 11074183301) (lf 16309215443) (lf 3440927) (lf 100062001020972)) (node (lf 55528894308389) (lf 193520556769360) (lf 3416479) (lf 954863182198341686)) (node (lf 135801968320663) (lf 17114718443) (lf 954873077803057219) (lf 134148673929304)) (node (lf 1728707) (lf 9372058511608756486326) (lf 16643522590) (lf 140748494864420))) (node (node (lf 1188989886728839174) (lf 48934106587159) (lf 3522875) (lf 963886874261880876)) (node (lf 57727112241189) (lf 7047258181) (lf 109962102112286) (lf 136353669611584)) (node (lf 11585104751533025017898) (lf 2007157) (lf 136353669611587) (lf 91263223513096)) (node (lf 118210990497927) (lf 1711436586065756220) (lf 4295327784) (lf 1044943972181000248))) (node (node (lf 10182981059645083369476) (lf 48934106603593) (lf 3539287) (lf 98962489376814)) (node (lf 11068532865973856059404) (lf 15638257863) (lf 138549404860456) (lf 1135017065582428232)) (node (lf 499765) (lf 136905641074869) (lf 116553870016542) (lf 17180524552)) (node (lf 44535120437257) (lf 9445881521099733975230) (lf 109955995140136) (lf 129749620555856)))) (node (node (node (lf 1106053) (lf 1495254455284170764) (lf 3195157) (lf 16643375148)) (node (lf 156134677839884) (lf 8523620447) (lf 3482023) (lf 136353803845678)) (node (lf 846776247694688404) (lf 16040943819) (lf 954863182198366262) (lf 127553751547960)) (node (lf 1441187619047702584) (lf 140204444672215) (lf 6442827806) (lf 1153012775078117412))) (node (node (lf 1006706695) (lf 64327403610133) (lf 3309863) (lf 109955995140140)) (node (lf 98967120789636) (lf 942147) (lf 3359103) (lf 1144014369366474806)) (node (lf 1107986125593821334) (lf 17114718439) (lf 109964249792584) (lf 140753998143606)) (node (lf 125907571875973) (lf 140754200477940) (lf 136353669611550) (lf 1044926379994841126))) (node (node (lf 3020005381) (lf 103367511432038939215151174) (lf 3473729) (lf 1144030862041055276)) (node (lf 31338833158153) (lf 15906676933) (lf 117653516083230) (lf 136353803845696)) (node (lf 1548443) (lf 13724936101522781798452) (lf 136353803845699) (lf 107756703383560)) (node (lf 8486466154191170060422) (lf 9445872513900345131228) (lf 6442811432) (lf 134148203937848))) (node (node (lf 1237015) (lf 1827037) (lf 3539291) (lf 100062001020974)) (node (lf 3557187603) (lf 16577781959) (lf 4295327779) (lf 9372081013107238862932)) (node (lf 1024061) (lf 134705544077493) (lf 98959536521246) (lf 140753461166088)) (node (lf 48933703852041) (lf 17249067261) (lf 954873077803057192) (lf 48933703852041)))) (node (node (node (lf 1597573) (lf 15973728458) (lf 3375389) (lf 900818886352863276)) (node (lf 352291) (lf 8523603999) (lf 3252619) (lf 138555109113902)) (node (lf 1098981675319459988) (lf 8389500973) (lf 116553870237760) (lf 138001863344196)) (node (lf 175926223011896) (lf 136905775308983) (lf 98960341893150) (lf 140748494667812))) (node (node (lf 1543626759) (lf 134704470204565) (lf 3457325) (lf 16643522604)) (node (lf 30239724216359) (lf 1990885) (lf 3506559) (lf 1135007169977778230)) (node (lf 35737953558569) (lf 2105583) (lf 1135017065582231619) (lf 127550328258568)) (node (lf 1026937276495052932) (lf 1024123) (lf 1135024762163740702) (lf 140748629082150))) (node (node (lf 25840603750407) (lf 135804116066455) (lf 3162439) (lf 1144031961552699436)) (node (lf 10920724715757726105608) (lf 15369543845) (lf 138546787147806) (lf 138546787385408)) (node (lf 1466539) (lf 139104664576213) (lf 138546787385411) (lf 891820483057057800)) (node (lf 40136939708425) (lf 9335178535360133824700) (lf 100059182383144) (lf 140753326932024))) (node (node (lf 10256632915856606773254) (lf 1827027) (lf 3473761) (lf 6442975278)) (node (lf 12148170899) (lf 57731139051561) (lf 138546787147820) (lf 91269867290632)) (node (lf 4362592311) (lf 9298276040562678857908) (lf 116553870049310) (lf 5906235404)) (node (lf 13490503876) (lf 3162371) (lf 116554675683368) (lf 13490503876)))) (node (node (node (lf 872488965) (lf 1728595) (lf 3490077) (lf 136351521865772)) (node (lf 1400995) (lf 1585320401457315920) (lf 3187075) (lf 98962489475124)) (node (lf 65424767508503) (lf 1957999) (lf 16643547200) (lf 108862053744710)) (node (lf 680003) (lf 140204310323383) (lf 109955995140126) (lf 1044925280483409956))) (node (node (lf 13356032135) (lf 1098995421161226388) (lf 3309881) (lf 963880277192015916)) (node (lf 126455045701766) (lf 8929278100447367282850) (lf 13086605342) (lf 136352864206912)) (node (lf 1007677) (lf 140753462198504) (lf 963886874261880899) (lf 90165322481672)) (node (lf 14430052551) (lf 2056435) (lf 138555109113886) (lf 891820483057057848))) (node (node (lf 7748434236364146507923) (lf 1108003719927611542) (lf 3391829) (lf 138555109113900)) (node (lf 59926403964941) (lf 7047274535) (lf 10939121704) (lf 1144052852273938496)) (node (lf 4362575917) (lf 139104933028053) (lf 1144052852273938499) (lf 108857557303304)) (node (lf 48933166964745) (lf 115457101795695841518534718) (lf 6442827816) (lf 107758045757508))) (node (node (lf 14429642887) (lf 1728715) (lf 3195235) (lf 963880277192015918)) (node (lf 1482805) (lf 1621353596925313064) (lf 16643375139) (lf 138001863180300)) (node (lf 4228309023) (lf 69826975031351) (lf 138546786959390) (lf 127550328602638)) (node (lf 1925323) (lf 3416479) (lf 139646433230888) (lf 1925323))))) (node (node (node (node (lf 286739) (lf 5436383245) (lf 3293449) (lf 116553870065708)) (node (lf 1269907) (lf 16913244372) (lf 3342697) (lf 136353669611566)) (node (lf 99517816152213) (lf 16040960235) (lf 98962489499700) (lf 91269867438118)) (node (lf 17114325175) (lf 136905775538391) (lf 109955994992670) (lf 747687703466000420))) (node (node (lf 13221666949) (lf 14430134419) (lf 3490079) (lf 136351656099884)) (node (lf 29140078338053) (lf 843877) (lf 3473789) (lf 100062001102902)) (node (lf 855784546461073558) (lf 17114718439) (lf 954873085252239432) (lf 17180876888)) (node (lf 5704851525) (lf 141303956300021) (lf 138546787123230) (lf 1044925280483475492))) (node (node (lf 1188989886728839172) (lf 48934106488855) (lf 3350935) (lf 116554675683372)) (node (lf 31338833174537) (lf 15638241477) (lf 109955995164702) (lf 1135023662652096576)) (node (lf 1564861) (lf 68727329415253) (lf 1135023662652096579) (lf 91265370996744)) (node (lf 15503909063) (lf 1711436586065690684) (lf 109955994976296) (lf 5906235448))) (node (node (lf 12147925139) (lf 53332287348809) (lf 3359067) (lf 100059853537326)) (node (lf 61026049810447) (lf 16577847527) (lf 139648916504616) (lf 9298122900026426048596)) (node (lf 8389107765) (lf 139104664461525) (lf 6442778654) (lf 127550328864776)) (node (lf 57730333745221) (lf 9445881521099197104318) (lf 6442975272) (lf 130849266401360)))) (node (node (node (lf 1138821) (lf 130856783528134) (lf 3277077) (lf 138546786975788)) (node (lf 1288081174635470870) (lf 6510338079) (lf 3195253) (lf 1144031961552699438)) (node (lf 1098981675319574692) (lf 9224444023324234301610) (lf 100062001127478) (lf 17180876856)) (node (lf 1441187619047702584) (lf 140204444672183) (lf 16643375134) (lf 891802890870915108))) (node (node (lf 1543577607) (lf 64327135043605) (lf 3326247) (lf 116553870213164)) (node (lf 125356406513826) (lf 106994141370981130044981282) (lf 3383707) (lf 1117002670965063734)) (node (lf 1107989974220062870) (lf 16040960233) (lf 136352864952392) (lf 17179967496)) (node (lf 1026937276696404162) (lf 136905708437736) (lf 1135023662652096542) (lf 140748628885542))) (node (node (lf 106501) (lf 103366625961301253300994070) (lf 3506497) (lf 117654187327532)) (node (lf 57728185999397) (lf 15906676901) (lf 6442999838) (lf 1135024762163740736)) (node (lf 1564851) (lf 139104933028083) (lf 1135024762163740739) (lf 108856349229064)) (node (lf 44535120453701) (lf 9445872513900345131196) (lf 16643358760) (lf 1099005860212703288))) (node (node (lf 30238650327059) (lf 1810643) (lf 3318163) (lf 136351656099886)) (node (lf 7717953587) (lf 16577781927) (lf 109955994976291) (lf 1135043459901522006)) (node (lf 16980091061) (lf 9298276040563618513076) (lf 100059182366750) (lf 140748494503948)) (node (lf 57730333745161) (lf 17249067257) (lf 963880277192015912) (lf 57730333745161)))) (node (node (node (lf 1138823) (lf 15973728454) (lf 3391773) (lf 954862082686615596)) (node (lf 417827) (lf 1827031) (lf 3309943) (lf 139654620758062)) (node (lf 1499191) (lf 16980484331) (lf 117653516083264) (lf 1130533261996294212)) (node (lf 565315) (lf 140204310421719) (lf 1135006070465789982) (lf 882795692287361060))) (node (node (lf 4764852231) (lf 1098999269653364932) (lf 3277107) (lf 138546787123244)) (node (lf 88859811120682653817520134) (lf 1876131) (lf 10939072542) (lf 954873077803057216)) (node (lf 35737953542185) (lf 1941737) (lf 1135017070347386952) (lf 17179983880)) (node (lf 1630279) (lf 1040507) (lf 1144031961552699422) (lf 1044926379995103270))) (node (node (lf 1215997189164187654) (lf 1108007568553951430) (lf 3342663) (lf 16643784748)) (node (lf 10920940896786378440740) (lf 9003074085041038983332) (lf 139646432993310) (lf 139646433230912)) (node (lf 9224227824150015983770) (lf 139104664576181) (lf 139646433230915) (lf 107757508788232)) (node (lf 48933703852103) (lf 2089087) (lf 4295344168) (lf 140753863868472))) (node (node (lf 10256777044238822162438) (lf 1827019) (lf 3490145) (lf 16643522606)) (node (lf 16308936883) (lf 1621353597059760200) (lf 139646432993324) (lf 10402332680)) (node (lf 4362592303) (lf 2023543) (lf 117653515894814) (lf 90163711868942)) (node (lf 15570903238) (lf 3227907) (lf 117654187327528) (lf 15570903238)))) (node (node (node (lf 1409359877) (lf 5839167571) (lf 3522845) (lf 1135006070465789996)) (node (lf 1466531) (lf 1585320401457315920) (lf 3219847) (lf 1135006070465888308)) (node (lf 65424633258007) (lf 69826438324271) (lf 138546787123235) (lf 138001997561926)) (node (lf 1614019) (lf 140204310192311) (lf 116553870213150) (lf 1062939679261327396))) (node (node (lf 1188972292462395396) (lf 9003002017000365523092) (lf 3359035) (lf 109957605818412)) (node (lf 1035927981061849222) (lf 1876069) (lf 98960543219742) (lf 1144024264971190336)) (node (lf 516139) (lf 7986896947) (lf 963886881576763476) (lf 90165859352584)) (node (lf 15503794375) (lf 2056427) (lf 1144052852273938462) (lf 107758045659192))) (node (node (lf 1220629) (lf 1108007568553853078) (lf 3424597) (lf 139654620758060)) (node (lf 59926403915789) (lf 7986864231) (lf 100066497314856) (lf 9298113886230101524552)) (node (lf 532541) (lf 139104933028021) (lf 2953117726) (lf 1044943972181000200)) (node (lf 57729259986953) (lf 141304358953151) (lf 139646432821288) (lf 108857557385286))) (node (node (lf 14429905047) (lf 2056395) (lf 3260771) (lf 109957605818414)) (node (lf 31339638579237) (lf 16712016103) (lf 138546786975779) (lf 16844980236)) (node (lf 8523341879) (lf 13798732086116386390102) (lf 139646432804894) (lf 738671708118220820)) (node (lf 1663115) (lf 3449251) (lf 98959536537644) (lf 1663115))))))
set_option maxRecDepth 524288 in
private def p13017 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa741e742ef85de02ea22ec0b707b204a222cc185052a0e0a22bc0ff00ed10be02f842e88ab0b3c057445381b20392223c345035d110e0b38349078911063fc83c4887f0ddc036812c887701ac11d44258876109221ec0bb05c60cb410942eb85d602ea21bc401070510ce11082588863071c15e442f868a044214ec4a906460a72216c49b01c510ae0c181850b0d109e0c283c7084e0242214c2db0969107e1be83c68827058c028806301190b4e16980ae88230094056440b80da0ddc09542c9859202ba204c0af015a0ac400680bc87f701dc21980e485ab0b54014880e858f0b1c1fd440780d604421fdc1f102710bc617880bc87f30ac405843f780d61fc202ec07b00b90fd616a80b080eb016403a4145886a05121f3c2a105b211ca160c2ef017908d613a827d0429045611a880e80af015c08a82c087871b8403986ae84370f0c10d43e584ea09f410843e183fe006a1eec14702510f5613683d487b7103c00543d985e206d2172c2e503690f56138821087a3067c24a43cf876a20921e6c3b910510f261db83dc878f0edc1ec43bd876a0f1a1c1c3b707b50dbe22984288687114c20f42db88f20b6a191c47908ed0c3e2238408854f11bc15342fd88de104217dc48d08b10be6246843085b3129416c42c3894a0b0a16ec4af05b903c624480f0857f127415f42af89020aba179c47f055d09ae236826a85bb119c13542db88d609aa16cc46904d505162218144858711040a240f1886e03c2005c3f900150b061fb800a857f0fd400542a787f6002a059c0990165088e1de822284bf0eec40a41b1833e06c212ac19f1015021e0cf880c80bb021c02e40db877a0d0a04ec09d01b5091e1dd83e0842f0eec1f241ef87760f9a05ec09b017902ee04d80ba815f026405740b1813202c205cc09b0171079e1df830e839b0ee41e841bb87720f3a0dcc3b9079906d60d081cc81f7027c07d40ad813202b20d9c3b907a906be0b683c48273067c0d94125833e06ba05bc2ed042d00ce0c38826805f067c403402d84e20852010c447085d00063ce873d10621cf43ce81ef0001007e252845c80031cf4016879d0f3600cc39e801f034200040da879d004202dc3cb40018e7a121423784070001007e019873d0f3a00bc3bf801f0812111c243808504aa1e8c16c82fa81271fec0c5402f805e020c0494021804210ac0f340938e7a024c3c380310f3a0b7401987910efe007c203846f085a01143d182ed0271024e39e8093005b00b43bc4093805e1cf412f879d01261e8c16c81bb0811024e092802f8e7a1e443ce8783005e06e43c382dd0816024a0ddc447090e0bea0dcc73d0372000209cc40708de10f42048447090e1e7417c82c1057e0b0c3cf87a106821e941d383c9074604e41b741b98812111c243879d05e600cc01e81a105e207340fc8085016e06d615382fc816f009c3ce82f9057e0b0c3d08235036900ce39e8799006602dc3c181b904bd02de3cc879b048e06ea049c09305ba02da0ddc79d05b6066439e80330376115424e84050001049601c809b024a202209cc117027106e6204844708ae1e74021c2db0371007e00f804284bf097c0214217834200ec12a81cc800f0b7c0034213842609dc10b4077895e10fc0a24007860a0e0c2498499093e111c23e8413055e001c03b42e38136200a120c395025908f611e826f0481046613e827704ad02de08c80b6808b024c022411b870a0af2023c407008e0c8a05fc09b017d011e237848a808b0b8c08d4001808a0004023479d90661e7241ac417084520ce19d87a4827303f409c483181a61e420f7c1ef0f350b0616082f884bf007c041877e84bb097413a825e892b0d0416882bc88571214021812f88de101a096c12d029e04ba205c42b05f5045624a840a822704540a48112905f0edc146818507b220b6213808e900700f4401481585360ca41f0461f82c2056c0ae861e89670e3c40a437582f20a3c410437186ea0ad41b8449b894e10d6246843481670b54059448f87760ee41f94445828a114c2224483824212cc21dc49b0875088e111834288b7127c247411b823602da0dcc199037110ae215848287870f0c22d445f8936117a251c17703190ff625183fd105711cc15043c3893a1152162c3b50785079e16281e705f120a61b583d090432084150482787760a641cf83e4902305dc408482582d60c541e34823854620860c8881f88ee11e4227425184a20ffe1ff8424903b0a841168088903707f41df829b06560f9c0a8830e87a70ee41e883d306820b2c15e41b1804e06c240cc3bb070a0f9413a8342902f10042384815830e0f8a409c0f3025120460b0819087d30eec1f4480f833e06d2406c2c7035d202e16681ae881b127c206480785aa00a40d94421900e1082404c2ef017d201e2578470881f1224207480587720f4a401c2f1017d118625784609003105c23944638fde11ca1ffc3ff08c510e621c849b08310f8e1dd83e28fff064c25447fd813a027c0ab43c5876a0f123fdc44b082f129420b47f98fe606323fbc1a3034a0a0a3fac05f068a08ea3f9c7ef089510ae24e842a88a30634201c40308a11fc6110823a8fdf129425147ed889212b62578420884f12d420ec479084d100625784ac832b113c04581938802107209dc1950276064a3f5c15f01111fa61478179011d) (ReplayFast.packedGroup 6 0x166c2b4402b80d200aa1cfc39f05c51ce60bb819488431084047439f873e00f2237c28f08de023a2d9c13b089e0c8c38685b2818b1d04064873b018a034439c40c98e82034c06487388e771cec06587848e831d043a380c1019a1ce23a3c7ad01861d423a0c7930f16031c3a0473f8f4e1cfc06280d10e8d1cfe39f80cb0f111e9e3d3876701861eda44bc1770f8d0e76194829b073e061c0da839d07d1200644b86cc8f471ff43d181568fe70c8c15147c782c2200442c45ad8b66098c2d6417582f205dc0ba46c58af61f1c3f988748d7b1b1413486bc8f8f15ec1e785bc8b3704d42cd429d851e0a723b8c7710f8e081c3df45838ac204d42c1417582ea160a44dc177102221d42be4899851e0a2c2d9489784c61b1223bc28f02f211da44ac6cf079e18c2449c28b04991df62f5816b0b890d8634c883508490d461a8836082030a1408045bb82f605e42dd41338266178c2f081310bcd1dee09b86d28e631cc4069877a8eef1ddc3be80d10e6122461ad81ba8947051c0e6448381d604860be812081ff1fcc25140e180e6120a046c0ff01c20232447c80b011d04160758104911b112443a488b852e096a082c165020a1a62444c1870536222419583e891130a6c15e8399065a0fa2016c26d005920560988814910f057c0c84885837a07da403c089035e017c40347ff8d321ffc22148738322205e3fd86988287105c0a14395872a0ec2370c2850dc104160318104832b05a440b848c828b0d741d64103832a0642080c35d037103860818101028a038207fc16301fd201e1a287f08f33061c4034143889621ca07fc415083601dc21a814301fe0382241c17f06fa120c1484241872a01fc12082f104b91dee066877a8d3305940318088884b05f43cc412180e60a4c0908425011d11060ba844088730584220413382661a6409b86a6826704cc09a869c820b10e4082436186c20af2162c16d058a0fd2441c1a5033e08da419c8330891038e0ae80e291030d7c1d9477982fe1de420a487f852a0614047487d82de0dac14281b290f706143bc44af830a12ba43cc0c90e9521de0ba818a81730a5c05c411f82fe0a5437c811f011d126e0b7835f093521d60ae81908863085410981fd0861102e14a8185095a10042054025821e0b3c012483388021be2072c83301c921ce0bd819090e30364070486f871e04aa1d9c303076521b617882128e93064c25a474590660382162c34305891ce63a28739019e1d22128c21f05260942434c32b10d121ae14d81ef042e0cac1cc4869865a11fa433c16d01110d4e0df8212844b08941c3835310051e963d282bc905b061414a882d08b1049e0798126858b12ac162485b80da218239ac1bd052e083a399c85b0e951cc63988733019e1cd208dc29b07b2046c0f748658526061414880731059218e1a283ae90c3017c04243c98f5e1d2c066878c85df0ddc1e442eb85d60bbc1f14857845a0f121cfc297030e0e7c42b485f830e20fa42ec209077902e61f2825880730bbc17180b90072097242dc743018a1da242cc1610789215e19483e8906320c4225485582be022a406c3651019214e1b2885180d6044a427c30303ed0c2e185809c87970f2c3fb847e909b1fdc1e9483f865220fa425c15f0f0521260408084908f06f4109440b8df2102c047484582f6128425584518ef21142421c303075d201e1c78806905305844144841902e022241fc29b03dd12ce1f784b2907b01cc149883b83161fb63f6808e906f0d1402f816d106e022241cc069022520de3ff81ae86e70dcc419c43508351ace2fc81350d6520c620b808890530644217844a904f10bc2114825807202f240bc7fb03212056225813a901b044c014823c901701b4042458d82ee05e42c6480981e610ba403c29b042d200e07b80da804b043c0888025016120063cd84aa8f4b07f40f347a381ea006a3d0c16b062a0ef4254819309190e661ce83988f3f05dc0ba866c83e7067c0d081f285af06a41b682d68f3b0ad415883a2893b068c24e439987320af23cdc40303211e660398293011d1e5e035823c8f2300a40fc439387120e4c15e4787852e0852078c09701e11dfe0b4848c8df30a543bf429182fe0a4237bc16f0df10fd60b6808a87b30a6c37b402785a2009a014c02907e900f601e83d8816700a4059425b830a12b420082950efe023c1bb806d04b51e0e0c787fb09191dfe0c283c6885f05b420b87ef011210bc0d7441f82de01ac1b5811085230a4420f4779852a12b4200808f023a0f1a39ec28d05411c3614582a084a309440474709826a04ea1edc04900460f6a383c2a1102e0f1a21dc36508751be61af81ba8def0cb41c582468deb0e341d6411b86560af208ac38b0235009e01381148dc30d740e646af8d5e1be437a80c90ded1abe357870d01961c1a357c0d3018e1c22257c295012112960b683bc85e300f4178449f886a11321edc3db00c90ade15b801a893b0684107449b87d60732213c295084d0ae615c831a892b0a3c23b43cd850a05bc1e6448d80a2022a245c2cd059608da244c3bf061b0c341414487851a0edc16c448186320c5c15e447f86ae0da415e447d90020a8a23cc27d04ee096a23bc09108df1084150446d851a0a3c2d4446b8392084a1b9c15d08a50aee15d837288d30e3414c821688cf0fbc1c6825e853b)) (q (ReplayFast.packedGroup 6 0x5e414788228217112c2278109882e1fbc191881d035d041e1e480c701821d0a05bc2090fa902c6131870c8157205c0c5409f81e6101a041c3f1020101ae0b2808880d31cc43bb40678306007202ec15f035900fe0af80668077060c25e402b851a0b5c150402782d2022a00ac33500290066035880c802b0cec19c801507e2006401682350876084c178802708d6090402e8787110a07f40ff8081013a00ac0c4803a80570894015403b8f0e07fc1408213034209e40e487a30132056406284df09b6139427084e7096e21141e7402b852e084c0d08013005602ac2184027805a08d421d821300760f7407982f1004e017c0418069025a049c0e08377028e05cc01f809f105210bc2588473078e0a8c10c86be807f0a84239847b082e100c01f815f10ea06c201fc1ad0111009e042803f00da02c407983af10260d141b1814702e6009c04f87c702aa209c047406980d2020c096812705da051c0da810f03f100fe042806d007e02c61d380b70f22044a01fc3af10260d140b9810708de042201dc02d046a10ec10982f1021a00fc00681cb038200ec1cf8085018a042c05883af056a0e9201fc02d046a10ec109803f036607e41a9880f056a0d8c1d283ae83670e7c0da83f9018904361ee82a108e211cc23d84ad0802105c3f7840303660e74086858302be04940d841b3858a0adc2128894835b05a4167410d8b42166414885a8813f027c37182630dbd027e13382690dcd011e023852b04c6149a023c26704d214fa01fc01100d2212200ac01906720cec1f9848f007e011c14b849d00fe21f4109802d0f0e027c17881c7037a06cc0fe8173025a02041b4847f002a0ddc058824d04961314062828f0e0e139a023c03f07e603cc43e816f042600b417881b306d20d5c0138047021a020c09682ed0741011e1ee80f3021602c4042800d00da11740b9804707a100fe1f9848f007d027e14b816f042600b43c381c7050207f43fe82d0807f21f40b78213005a06240d081b306d20d5c01f82970f0e10c414087fc807f0b8c01f8027073e0314058810b002200344244027834206fc3c881f9013e009a01fc3dd054211c423d84ad080606b42cd83df04fe00fc0c088750bd106b623d840308e212b41ce813b03590f7e2cd83df0e1205e40ca862687bf06b42cd40678126022a013c0270219011e40085ad008e1fa410c84ad089221d4320405d80ce01721eec28d051e0a2c2db43d78cce19ec4328672807b00f4109427f8bb6177c43285d4839306843c381c907c109e613c827f0429096614b8258821f0b5408740478b5a011c44c818508420a8a1e8c2a108de11ec2d2840310ea15ea1e5c6c704c61b3a1e1c62110ca18c20aac5a104c6167a07bc17910e9027e04f80f6821f203c01382b5075e043c07983a481ef055407b87a483a71d340e9874e87471f040ea87c4873f0e7c2f682630bdd0e7e13482670be50db60b48088836705bc0d943598fe612d21a0c15f10810b5e21b847085a305bc1e581b2859f05b431b427d82f60652125c7610fc61f7439f81eb09c5089e1e78590836306440bb817b0c2104e6167831a80bb089c02e412582ee21d2040c02f024a06c4168811280f3057c41040478de2098c3754015802600540b7847f036500fe2e185d30b9621942af401d851a1c1a00cc03f07da0fbc19c833b06520a6c00c821504e209f403c821305e207f424e83d700d6011c11c823b068a0db41ac8139002610c415e82ed07d205cc00e8081051e0d04047824b0dde1f1c366424b84ce0f0a00ec73f020e092c00e401985360854138827d03fa084c1788353038206f403c82d70536127403581f904760d6415e809f010a0314086801907ba0d141e884dd09ca225c270439d88e611ec20b840302760e663bf857081eb06042eb405d81ea017215cc2b1057102062d287c70b79006614d83a301020fa400c81510f490d0621184ad082e11240db830582be0b860bc8190858b057c1ba4079805208e40858236807f0ca414d821503fa07fc04e833b007e084c1cf828103f60fb41f7804700f21af40ba815f03221b14224844b095a105c3f4829d80da021402f87ea80f301e406282c50bca158c2e285eb04320a72162c15f06ea166c2af856102ee1e0a15bc6210d5605ac24641b78efe18d2084c5710b4e014418a82c4820f057c3e38375032a15f203cc2d5036e0a6c24e83bb0ee2166c03c808500da02dc237817307d101e604c806900ce0424083801b02ae11ac0b98078849b14bc1348542849708642f24079849601e42d2828f054211c425681ac808f061c1ce803b024d00fe1948213037a070414d83ed07de00fc1f4843d029e051c0b9833b008d092e09e815f0b4a0a3c23782a108e212b423082dd049618c40b586ce8497092c126404783f20b54023880102be064422484ad0b5a1fa4036873b0109011e39f804702be1df201fc32904260d4c14d821503fe07f41f783df067600fa126c24d084a087c35241ad8d521094366407986ea166c03c403f838210f40de829b093a07e416a803f07461e741a08839101d01e61ba85b2808f15a41ba85e8807f049c01f8079056e203a01fc013035a0e62018c4170efd00763ba87e50fce1ecc3f18761060a0b840658031003a011c01f44c58432131221ec29b087a0b040c383e88e77009c087459b8b4a) (q (ReplayFast.packedGroup 6 0x54c0a3821b05b215541dd8221050a0734402828306ce0d540fe811883b70eec0f780df028e076c141830910090e761c6855287370c940a542d98aa6133c16c829308ce152a16cc2d90a310e5e3cc850e82a30544287425380e610941ff8252872700a4062438388f21e1a17dc1bd07060f1c18e837705f50e2e40884ba87131544131854886e715341318544865706740cd8429030a0caa1b4c4cd04c6132a1b2c51704c61452119c197033a08ca1acc32704b10d5e0ce819b051e0f9c09e837481ff03fc1e74353833a066c14783e686a30fac291434f864e04e20e8c19d03360a840e88471027a0b720e8c19d033607440a083e686570cac12486f8866b1fe41e7432b833a066c135836f011d0bee08c873485d321fc04781790a450b9e1108197033206f438f84330e3a1f6c141807d00f606ac0ff801a85b305e40b083b505af06740cd879b04d50b1e0de87e0817306f405c4223833a0664039824f08ca0dbc21240c78fa21da406387b8827f066c0ce82d881831a8437483490de50116060804482070a3414785b081bb04fc06e81028027004c11141e78026079a13dc01305ad00ee009803a83fb004c0fe420b8026082a126c0130499062e009818a8473004c11c41e5802607920f0c01303c1046e009811a83bf004c0ef41db80260b9a08ac0130229076600981da8343004c0ec417380260682087c01302e5006e009801a820f061c05d40df82a609ec0f740c3826e212a05bc05106e61dfa04dc773016e1f2a04cc1070f5e1e54061875280270ba419a809b0026026417d80d10666084c16380df021d0ba619d8099066a026c062410f81320caa06fc09b05f6043c1a782e901be13aa1a7c0c30f7608143d8433589b6138439c84dc865b05ac1e783150859037e39780df0ed50cae000876f04121eaa17dc09b01320ce419b80d181a21ccc3c680cb0f510ba604d80990e661d2c39b833301d21db20d2c1a505450afe20084ad052a0afc04741e38f861f3c0f187c8857f10fc37c405780b200d415f4049806a012402b40f9871203e40954223850a0d741f8808306320c5c0e683a902920bfc111817283e70d941d9802e80770fbc259838f064a0c9c01d83ac83cf0fac0f3835d03e5052e1f6814a84e70a14139409f82de027a021c0430e0502360b4808c85cf0ee442641df830e077a16bc299049a085a168c3eb0dc107460e882a081eb05e407a40e181d60382167c37702a10af60af8872856f0fb441f428984c611ba143c86110810a0609a818e84ff057c0bc828f0216064213cc161088109de1318820824f20cc093413b826204ea139c35d0fe109c619c883e83cf0e2c1c281d901050546098848282970c5c0a881ef04da09dc402814b03cd05460a38151100a09c40f342598736086a082c131020905561b583f6805f05540178852817302e4109806d063a20b2126c39b072e05ca125c1bd04b108e61c6834f0416086a11bc15f1062049a116c4170fde201a115c4ad0fd1086e14c8246841f105c3f788670fea0f12105c32d065605ca103c1cd04da09cc10b87fd0229062e1738805060e062a0fec30705d205ca0f9c6e1010605240a3881907c60c9c0ec41eb90ce0f6c1fa41e9853607f41958214807700ec1a841e5807622220f0c03b10d1046e01d811a83bf00ec4354115807604520edc03b0725076601d8480834300ec23f418b80760f4a0b9c03b0579006e01d801a82730a641c68246806f076410d8036808f0a34023403b80760684109412d82f6221a093c15f0259034639980c301a21ee2087c76501861ed2023c3fd077900ee087804702e60a3418e835908b200ec1c14047827205cc146831d03420864264842b08b200ac25a841d0316023c03680b9008e220c299812706ba14da0b9c17303b6086429d833303e5076e0ed8173054611cc20b81de83b705cc0ed41df8efe13e20eec47d0efd076e14784d883ab0fac3cc41d385f611d20e8c81f031d073e018847283470fb442f41738342068c14d8172838f071c1d18750839705e442041c981e6061c43741c783a6077c0f587bc821f043c09c852c836705ec00e419f826e04ea0aac3650f2d043e08781a1033e05543ac875d039e1d820aac1a1033e071c0d0819f0fba07543ef410f821e06840cf81c8824f049c0d0819f02aa06cc0e4c1c90eaa075c3ab41c983c207443ad41b38ec206840d981cf0eb906ce0cf875882ab049c0d0819f03660554239810f054a071e0f281db0fb5043e0f4810e836705b4268851b05c2112c0aac127033e06b40aa810f0fb906c604a80970585055620b87ef07ea082c2524127824e04e60d0819f03e904b60bd818e824f14b409c812705460a3c2644127833e11c423984170fde049c43383f5035e129402f8345047a149c0aa822b0e2a04b209cc139035b05b420b87ef034b21741fa41398a5a06840d184730272149c058852b052e084209cc19f034a062c09c8236831706841ea41738652083a0aac4170fde219c11781ae827320dc11c412d84520f041da819f0e260a1c3fb828904060b72093c7ef082e067c0d78867068a017c116823d0a4d043e0d0819f03da07743ec409f86d6027a021c0290086049c087812d0087049c0218717040e1c02096c205024f1c4437f804304161c8a021c3bf077204e201bc0370085043e10486fc821b) (ReplayFast.packedGroup 6 0x29c0548100820b0fbc1d9410180ea036a069c463079d015e06988788007000c02b40498006012207cc00303d5002e001800a800f000c00340db80060aba043c00305e501d600182a680d70c4405b4063862a02da022c30305c900ce0c283b7095a100408f80768043061401f877910a9007e0a3840a80130fac06d4005882a11c425081a48007000c0968105033a066c26b8005001213341b4828b04ce134c00f844905ba0ed409e84d4803f000c261815f003e130443b81350971007e0018105000a00242668267098e134c1458369098604b426b819d03360e3c00f82dd082a04041c584d4803f000c09684d7032e06641da84d507d61c8438d81f10761002600184d3000604b423384d6800b000c261815f020a0014266800909aa007c225844f082e1fbc191885510ba0a9200fc003000a133400484d50716130a002c003098604b408282ad000a0674155819905161c340e8847108e6118420b824f11261fac08e807505fa125c1c04009825a000c26b810505320024142801f05ce008200fc0090006130c08282a508e6105c3f5805f04e6134a004c003025a135c1f680030996018c25f816f020a007c152800900430864263401f8006130c09684d700c612fc0cb819d08e6105c00f87eb0462017c1a284d30222053c234400983320b1a001c10500120d4c1da80030a4204141ab8009820a0a3c0ce819b006600241da816d04d60b6c09f8343095211cc0d7881d00421452004c0330012000c082854704c61564233854e8067000c01983b5008a1564001854f08ce0022022c033076a000c0358423082e0112035c033076a000c08282670a6a15640a08009051e065c047842500da09242898187071e03e438c81a903c900ce001803302be05b42904033820a0a3c0cd819d04d60d0c16d84a9000600cc25280458efe13d2019c105051e066c0ce826b0686022c09f847304120a8a010c19b033a0414147826b08060b82004c003020a0a3c096819d033615741da816d04d60b6c09f8343095211cc0d24003800600241108285004200cc14c8045091601ac0e68355010e086c12c81da810f062c0fe825680d70a640a3814d03de122413d40458532088414283b9037220141b38147029a09ec18681ee80670084096855b025a00241e6850b02ca000c139852300be072a010c12d07da0fc42ad400980120114019815f004101160048179004100ce0048105051e00cc20a84ad011e01b402240338112017c4058032808b0a1c01040338012008408287e9095a11241704021825a0d4428e4009820a0024393835280130414147800903360674135840300060c14035851c801306643908003020a00242a28269037a14c2004c1990e4204b4082800903321c840cb871b048604b4156800505560e34019872d05c60dfc38582d509321c1401080450e1d00262a48269037a14e2001c1050012046c1b28009020a046c0ea8159021a04141b9814907d61bec002800303da0104097848503321c840cb871b05560aa417b872903e2021a0eac159020a0a3c0ce819b04d6100c17081050012046c1b241598012041408d837302920fac0b281de829304b41c481048237046c082854d025a156c147819d0336056413581490282053c0c3851d0a22054c098841f0a11056608d854d025a156c1b784250a22061c0a4c12d056e156a08dc105051e04b40ce819b023609ac1b783430202148c14e82e882030d7414283eb05a204040a381590112017c11e823b059a09d410b81ef060e045208dc009020a046c133813d07e204b42918141079a142c27480c309ed04f61ae822907820ab4002800305520fac395834b09220c3c02086fa82370d7409681970aa20fac16881010e3605240a382cd1032046a004c105025a0d4c1198009045204141a9813d051e0a840a0847108c20f0409682ad033a0aac15481990446224c1c0849308b60d2c0ea88210a3907561ae8724801304141a9813d051e0a8423984170112007c2388461078204b4156819d05560664123822311260e04249840d08b6002434c85490a8a07542864009855a065c0048003033a0aa4032834d0461091e09682338aa215341f5872684171be41bb842310fe01b422c831d0705081e17f81a0825b04140ce819b090e112c0968105051a06740cd8487076e0f9c21184b109861164195887f0df20c7428b806d06ee0e0a035c19b033a0b7420a8207079a09cc280805f00d5081e28a86990a02078611286f706be06841c883ac81b70ee424d86f702de0d7c137826d06320c5c1038115029e036c12383270341077e08281df0a7a140c133835f076614920efc10504c609a428288810a51018e34c80630832117c119415180260c6418b8391070e043a08cc22111150416082855702320a5426741198a32057c082855702f60edc16b41058aa60b642aa83eb072e054416c855507d604142a584cf023215041b0850706be0eb20a8c1050a96133c149819d03320ddc1c782530a1d046616c8555050a04640a8415382be20f20a8c3ed094620fa08cc2d90aaa14641b3836b0a0e0d54105829b020a152c16c855507da091c0ef84cf06ee0542082c2d90aaa0fb41ce8299042e051c28c84fb020a0b642aa81bb062202dc2794105823215041ce85190066143c10d82d90aaa0d1408281e10a0d04661ce8299042e)))) (q (q (ReplayFast.packedGroup 6 0x2152010c35f051e05cc1f8802500120ecc37b831107ae00840348865008600c430040698c221a2c341805180a2086405440218d1e18243358051004101962c8856b02e60094004858b0b261dfc20b8042807f18343d0803e80c31e843014049806a03e4044403f80c2163c34a803f0d1a098c3438057013e1a5c432866e807f19dc0198111051e1a1c34b82690d0200fc337807f010a017c3f5814b082900fe34b84fd029e00fc22488750c1900fe14784ad10f61fa4048803f046e01bc024406180c2163a011c02300c9018616286768093008c024405b8cf203dc307405787da0f32025c183076e03640b4870d0056019c023847108e611ec18f837d062601dc20b81b1010e016c0444043896211cc14880b10cd100de0ae8870802f05dc03c40118c9209a4320400f82c2064422581ad1045003613180788003002c000833b066e0b2400685fb0b9a17842b385dd01ea02941da8167079e0c5406c84a108ae1eaa006c00105920ccc19d886d013100060058001001a17ec2e685e10ace177407a83b502ce04fc1e7400d801a028406482f1019a033c3af876303ee00dc0eb8766801b020c09b86a30c3601d43324001802e002c02580a5015616ec30f818d089210040308043000202cc05780ad08120ad415882b3001e00443578057013a0fcc034800b001a09040fc81b5038e00da034c18901f6026a030c5bb0016028c03086590cb6195c37c837710c610e2000c0c505e2000403440ab8c66028c041c0830c6502962fd85cd0bce03fc2ee409b82e2055a046c3ef03d2045412f406180c215e201bc6e50c7e19fc03186ba802f005c005808d067602942fc80370ef6026a052c08d0676005c18081d304bd023600b800b06520cf41f785f910da00dc3bd80c501660b4c208808d018208d4065408d8fa61f2410287c2806f02340254001806e0002041c6750daa01d606c832c80971a8c30d866501fe1a7201bc793006e1e3a00bc00b08aa0ce419b83310572005c03a803b027204cc05d83b106ee03142b385e3015604842fb401780160cc415c8017096604cc05d804b05960aec18d404b8016115419c83370766095406285fb0bc217d42f8834903c5005e005833906e2005c0c3804a802f002c2fc83390662037c19b83e308aa0eec06282eb0582048c00b81710616055a03ac00b08aa0cdc15c85f904e2041c062404b826603043eb400b80ea012c041802507e202940bf835f076605cc0b786e10016168c36586c30d7601cc1be81a8814b002c3534083809601d400480d4809f0ca4027407580ea002c319407580ea002c34e40758096035c041831103ce03541f880750016168c353867501d606141db816301b2029206bc16300161b0c04b8413083610d42f380a310e219d206ac00b0dad030e0b480e48097012c36940ab8bc203ac2f140a58c66025c1fd40618146159a02cc05900c20122046c1d50d41020606c8125093e038a025c6570b7201060bc81948017012c005869304fa182a005c00b00821ce4312861b02de195c1f8835f02e61b841d9864f0c8e18fc0408265034e1efc09a85cc8083002c02580410cb6189432b813102b605dc2bc80e10c9e04b40558646808303f400581770081002e025800b0e72186c32b802587e20092005c08d0015024e1f88074801705dc32b83f100ea191c00585cc811b05dc06c80c3011a0edc2fe4075810604ac0a2404b8096040432b404b83461e7c025404f87da0a6c12f8235005a084c17681da8097010400486b310950106099884a80670fb41ac81488017057c049400382be0a540bd83b70322050c224844b089a21543f584ad08020be4025804f10fe024422c86f900b200d40018321063e039c0748075001610141618033067e036c07880a5026e035c06a82f5008107563bd85f8827f03640ea412f88d20e3409c813f028e0ea419781ba812f01443194065825e019204ac095012e01da0ecc0f10015075619684570941074e40d811483170a541db818b04b507460bb8280839705b410740938d3204dc04941b980a21d143bf408d80a2023442541a984ca094207cc05901f1021e1db818300ce11141bc837b010d06960b6831501b20392012c16f06be1bdc0798024834320d40db419d8afe04942c9419b868a2162043c0f1010d06661f883cc82570c6418b81d882530ec4095812905fe209206ec17b111a0584422803301ba12920c5c21d05b900160b68004818f06f40c0808f00da084c063818b04b903963bf805101c9065e113856a82a705f40a9417387e207820b2c3ef03e504061f6810082b30fbc1a7415582da08b20a8c1791075042e0b6810a827f0fac09f414f82ee05ec0bc859282930fb41cd816f029205cc13781bb063206841268802829b12c4105414b830a06f414b84ad0802023c036884707ca0c741778260829305bc0b981cc82831dfc31c413f86b608e209ec6ab079e1882097c40f001504b60a8808281ff058407f411f83f60852087c22506c6043a08ec05d0115032e016823e8037006c12540c7837a0f5202bc0c700ae1d4c06587ae82370c0c1ca410982da12c408484b482230a140aa407d8b3e1a642ca407b82f611c4228847a80af015c063401b80fa01ec00d404587e2011419e4101865220fc12f83d90296051c1c2811503422242054c269034e0a7c0e9820c814f) (ReplayFast.packedGroup 6 0x74131802501fa00440118007001a036400480170516214c050802702ee05744118081041200ca013c32d0b4d009639c859e8047002407e801700220d7c00e826704c60fc40cc83b30b55007607e8091001b002400b801d001a05942ba400d801203f42b8800d0afa0584003817700220a2c13b400d81fa001c0048017003a15c40bb8011051605bc168800d0ae90076004801701fa0044003857f003a15c401180190ae9008e058847b0806226a00ec0070306002400b835f07e2066403583b306ee011c00e4009804a008c01380fd0022098c1338009000e005c145824300ba05940c08031010e06bc1a2802f020a1ada018c181006a0f2a013c023004a002407e80070302005c008828b08de0a84036807308e611ec0e487ef0806049409e4023804a002407e80070022009c08b80230f4203f4008800703020a2c0188035824a0d04224805f095a223a018c0fd0022002400b824300320f2a011c28b054211ec201812508e61fbc20b8471030211bc038849500aa014c06c805d023a008c02680310dba0ed40d78347006900c60c0846f00e2125402983b70136019a013c0250012005c07e8011000e006401382630092057c0248031005f04943fd8088804f0604145846f054201cc23d8403024a1ab402586aa804b03f40038181002e00441458243004a009c0e4806d08de023c2568449110e006403d4027801203f40038181002e00441458243004e099c131803702be006403f863b0c9613c4017403781fa0044013826304ce00240038181002e0a2c31b84ed0c7218b40b6802f80d200ba013c025001203f4003818100220a2c150807908e611c407986370c72007e00f8808804b002407e80070302005c008828b048600940b283ef004e099c131807b0c76192c0af83b3010e066a013c181051611bc03986290c460ed410f829b0652047c1f34025802e03f4008824300ea057c00c803706e9002600b80fd000e00440138199001200940e780b10e72012604286a4804f005c1af80fd0022009c133826303320fc41d9863a806f090c041807e804f03f40038181002e00442378073001201ac012837700ce18aa00bc01700b2001a00bc017000e009c3d087390db1009e07e8011002e001c0c0828b0cba003c31a402380ba01241b680270a3e008a00bc0fd000e005c008836b10fa0c4401b8057010202844284057813e1aa40d08424806f03f40088017013e189c43280570cbd00ce092849f006d005e07e8011048600cc2d6870d08e6105c3bf80fd00220a2c00380170ae100ce07e80070022090c01980990e72200204dc3790069026601980fd012300440e7870c806703f40088243006603f4008800703020a2c03c8634810f128425484ad0326021a045c7a10db102260bc828f111a01241154087811e012625683b501220254024408582fa219403982890d91020e13188650c4501fe32682630ca901ee31782630c6101d61e1863880d705bc1f8835f039a09bc0dd83ab1006081a034c377007d01960b684170fde215c0444035851e0a84239847108de12540d88077006a0762028c303110900fe421803f088d00be4178427005e1be2021c6bd01721b6a019c65104c61922018c6ed10ca1ac2017c749009100460108011005e00c40288043051e05dc39c8032808705bc1af83f1079a06ec1d98311016e191431e815f0085014602885b500c615da028c16f06be0fc40dd806b0aed00c62d0828f00621b3c3d08630806305bc1af83f1079a06ec1d986310d820c4402886b8805f00440108031005d00ce007865280631ce4328402f8d9a00460108011006600bc1478177006205cc0af8065076e05340d887390006003c2e84065851e05dc39c800f0cc100be0b98031005e019439c828d0aea15f4085889a80cb16fc3d0857e806700c40b9803308da018614b805b029a105c3f7805d0efe022c31b84a5000a080c0c5405b8dba1e8431c403382e6169c0d285708023016c0308021002206041478739002b003c32e401182220b1400a873900210056019816f03020a3c00a80c7095a107422484b5024a0bec32f406180b601843d0863480c31b6401986db029a105c0db405b8042016601585a4808f15d4134857280630fbc018404384d20dd2017c01b005d00fe25084a9095a064c047885b10cd006e1108297037a07d40d5801b03fe0842015c7390af500860038663000e16040bc81950bfd001e01f801900b200fc010804300c205e4147802b000e181c345868510ca19a4079888d095a100420587e90df2051c12488091055001e0b0800700d21822003c28f007e011c347800704d219f418181090df20ddc00a83b0808f0584034402b848209fc303868b01ba19a2003c17902c20a3c150847708de011c0d9802b08e601ec01a83130fde001c1a3885880b300fc01080430b0a15ac2c9814f00b200642c44059851a016a021c165008601640b0828f07de00c403780650d0a19a40398151026a1762037c3ef01e60e3c0c3812880cb0584032806984c60dd2032c179051e182402dc10b10e9016602c81650ce1016630183ef006219cc06980b08087010c0b2858880870f041f780310b1602c423987ef032d008601f8019004100c60ac86f502720c940874021807e019401086890cf205e427f828f00b6112422584ad082e0d043f4809100b2)) (q (ReplayFast.packedGroup 5 0xc7c124807703721a6c076801c800b0024001800f002611b40068011030a11b403a80930c6e001420082bf0df211641bb831d007e00f2006c46d0efe1e8420a8417095a100408c847310fe1be4150837704920032009c46d0282016c20a8417095a11cc15182190d7e006c36884250db6024c3564011825a0182007c46d0ae216a42c2818307321e8420a85a708020f1c1bb80130b49000e004800300220a3c0bc800f0e72013c00a8017865200b411a83ef011a0c04245833c801f05e41478041009e003c307401180060024003804f0652005c11a802d00221ce42be802b0076072c40a856e802315ac3d08020800700240a78023003600940af8011004e1ce432f83b70322112404a80030b9d009e013860c8023057c1ee814f000e0c0c0fc884f016606fc0e080bd00221ce401783b702860dd408688550402064422484ad012a0b743f48003048a172a017c0c50ba500461ee80270b82184430480c900221cfa012c0250e7200ac18181f9109e06fc0e080bd0726157a012c14f032a15aa011c023005e009439c815f021a08642e384ef000500960af8739004a190a017c15f004e00943024027829e0652012c2190219008e0a7815f00461ce42bf8573051a086441140238b2615ac2c3828d0432077200ec0ef014d005e2b687a10b2d00460af81510492049a004c011004a0a3c00e80090c5e1dfc3d08415082e1b1c256840108e60a8c10c86b7009e1b2405c887f0df209243604009803a0044012828f000e09a41318017082a105c1a184ab004600243ff86cf0db2119c0304023809e008c0a6804300a21afa011c4010c6219cc36686b90da20364181845903ee030c18e81c10622011200ec011004a0a3c1508473082e008c008801d004b001c2ca859f00fa1ffc20b85a70b4a11cc1f880b10b42009415082690b3a0c0c42781f9072a070c0e280b30ac602fc0684025825e11b2011c77f0c5d007614782a108e6105c00380178efe0092008c01100820074011801709e2181c00185c88047005c326864907de119c3cc825f0c8a0b3c311401d82be001c30b837504d2098c30a861900a2187200bc1790579004600880170aea1ce42c44017802e1a643ff8263082e112c09d801d0af6011c2be85770ade0fc408d401d8d32105c2258125033e1582008c017003a004438680230d321ffc20b844b0042049401584670aed007600e8699082e112c239873d0339009634c8612804715d43d0804f0b5d00860278590803b040c150847b06861dfc2ba4017800e15b439c8020802311cc23d841708061a640cf8564801b004c36740098d3e0f3c3094007801203f40088007001a) (q (ReplayFast.packedGroup 4 0x14001801102d6001c007c315079e0064253400780c60042001c005002200540078003005e04d401d4005806600740128013016a04d40038039000a1eba003c037003a0584003400d803a008c037800d0042007c1704019886a003c01a8452800f009c009801d006600940158021052601cc3f681d0800b057c0108005004a000400b8179006e064400f83ef00190016009801702f2002c01b813502a609e40c7802b068a112422587ef000a001c0aa822104da0fbc12d800c800b105c433805f0032044c00d802900ca0012011c16102d60072008c00b001200c4016801102be074422584170efe008a01dc15d0669009e0ba800f0302009a01bc00b0045007e0798449003e112a001c0030b19002e001800a806b000c04b40338006182a018c0030d2100be001866c805b000c35a402b8006193a013c0030b45009600186248047000c32c4021800615e200ec0030c65006e0018646802f000c32b401580061772009c0030b99004600185fa801f000c33a400d8006196a004c0030da900060018000800f000c30d86590886191a002c7bf0f9a08bc3c040038012000c002804f002e022c31a400580060024003846d001e004c0028635030a0edc0b4877f082a105c2568401012a11cc0a684af10fe1be422c82a10cee015402982df01ce) (ReplayFast.packedGroup 1 0x50016000c0188177032a0002001c7a10003000c0008017001a00da002c00b00120074011800e8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13017 : (runProg 6 (evenMask 217) (s13017,get4 s13017 0) p13017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h24 h38 h60 h64 h72 h76 h80 h88 h92 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s13017 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u38 Z1928 38),Z3337,(R (R Z5419 u86 86) u87 87)⟩,⟨(R Z564 u79 79),(R u109 Z2326 109),Z3773,(R (R Z5548 u60 60) u87 87)⟩,⟨Z1310,(R u120 Z2665 120),(R Z4427 u96 96),(R Z6084 u70 70)⟩,⟨(R u29 Z1567 29),(R Z3021 u60 60),(R (R Z5222 u79 79) u87 87),(R (R Z7241 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z39 1),(R u109 Z2110 109),Z3460,(R (R Z5443 u86 86) u96 96)⟩,⟨Z883,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3873,(R (R Z5644 u60 60) u112 112)⟩,⟨Z1383,Z2805,(R Z4547 u96 96),(R Z6599 u64 64)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3046,(R (R Z5262 u79 79) u96 96),(R Z7543 u104 104)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R Z2188 u108 108),Z3591,(R (R Z5470 u60 60) u86 86)⟩,⟨Z991,(R u49 Z2523 49),(R Z4207 u79 79),(R Z5732 u96 96)⟩,⟨(R u29 Z1476 29),(R u113 Z2921 113),(R Z4655 u112 112),(R Z6800 u68 68)⟩,⟨(R u103 Z1798 103),Z3158,(R (R (R Z5313 u84 84) u86 86) u87 87),(R Z7691 u92 92)⟩⟩,⟨⟨(R u14 Z477 14),Z2241,Z3716,(R Z5508 u86 86)⟩,⟨(R Z1116 u24 24),(R u49 Z2588 49),(R (R Z4270 u84 84) u96 96),(R Z5776 u60 60)⟩,⟨(R u29 Z1504 29),Z2986,(R (R (R Z5194 u79 79) u84 84) u87 87),(R (R (R Z6856 u68 68) u104 104) u108 108)⟩,⟨Z1829,Z3258,(R (R Z5347 u84 84) u112 112),(R (R Z7781 u64 64) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u38 Z1940 38),Z3359,(R (R Z5425 u86 86) u87 87)⟩,⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z2382,Z3823,(R Z5570 u87 87)⟩,⟨Z1350,(R u113 Z2713 113),(R Z4459 u60 60),Z6426⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z3029,(R (R Z5228 u79 79) u87 87),(R Z7494 u108 108)⟩⟩,⟨⟨(R u65 Z71 65),Z2136,Z3467,(R Z5452 u86 86)⟩,⟨Z901,(R u49 Z2493 49),Z3878,(R (R Z5660 u60 60) u96 96)⟩,⟨(R Z1408 u92 92),(R u120 (R u103 Z2821 103) 120),Z4567,(R Z6671 u64 64)⟩,⟨Z1752,(R Z3099 u108 108),(R (R Z5267 u79 79) u96 96),(R Z7556 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z2199,Z3614,(R (R Z5491 u60 60) u86 86)⟩,⟨Z998,(R u113 Z2552 113),(R Z4216 u79 79),(R Z5737 u96 96)⟩,⟨(R u93 Z1485 93),Z2965,Z4671,(R Z6812 u68 68)⟩,⟨(R u103 Z1809 103),Z3195,(R (R Z5320 u84 84) u86 86),(R (R Z7709 u92 92) u104 104)⟩⟩,⟨⟨(R u76 Z499 76),Z2253,Z3735,(R Z5525 u87 87)⟩,⟨Z1167,(R u113 Z2613 113),(R Z4311 u84 84),(R (R Z5844 u60 60) u112 112)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z2990,(R (R (R Z5205 u60 60) u79 79) u84 84),(R (R Z6873 u64 64) u68 68)⟩,⟨Z1833,Z3263,(R (R (R Z5370 u60 60) u84 84) u96 96),Z1833⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u103 (R Z2025 u71 71) 103) u104 104),Z3428,(R (R Z5430 u86 86) u87 87)⟩,⟨(R (R Z748 u13 13) u16 16),(R u45 Z2394 45),Z3849,(R (R Z5579 u87 87) u112 112)⟩,⟨(R Z1356 u92 92),Z2734,(R Z4503 u60 60),(R Z6540 u104 104)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z3033,(R (R Z5233 u79 79) u87 87),(R (R Z7514 u92 92) u104 104)⟩⟩,⟨⟨(R u1 Z91 1),(R Z2157 u46 46),Z3512,(R (R Z5458 u86 86) u96 96)⟩,⟨(R (R Z932 u84 84) u86 86),(R u113 Z2506 113),Z3882,Z5691⟩,⟨Z1414,(R u120 (R u88 Z2870 88) 120),(R Z4579 u60 60),(R (R Z6734 u68 68) u71 71)⟩,⟨(R Z1760 u102 102),(R (R Z3103 u92 92) u108 108),(R Z5297 u79 79),(R Z7596 u64 64)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z2212,Z3619,(R (R Z5496 u60 60) u86 86)⟩,⟨Z1005,(R u113 Z2556 113),(R (R Z4236 u79 79) u112 112),(R Z5742 u96 96)⟩,⟨(R u93 Z1490 93),Z2975,Z4691,(R (R Z6833 u68 68) u92 92)⟩,⟨Z1820,Z3207,(R (R Z5325 u84 84) u86 86),(R (R Z7722 u64 64) u92 92)⟩⟩,⟨⟨Z525,(R u109 Z2315 109),Z3758,(R (R Z5535 u87 87) u96 96)⟩,⟨Z1278,(R u113 Z2617 113),(R Z4341 u86 86),(R Z5861 u60 60)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z2995,(R (R (R Z5211 u79 79) u86 86) u96 96),(R (R (R Z6985 u70 70) u92 92) u108 108)⟩,⟨Z1847,(R u120 Z3301 120),(R (R Z5377 u84 84) u112 112),Z1847⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u38 Z2041 38),Z3454,(R Z5437 u86 86)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2420 109),Z3857,(R Z5593 u112 112)⟩,⟨Z1368,(R u120 Z2771 120),(R (R Z4535 u96 96) u112 112),Z6563⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3038,(R (R Z5247 u79 79) u96 96),(R Z7531 u104 104)⟩⟩,⟨⟨(R u65 Z128 65),(R Z2184 u108 108),Z3566,(R (R Z5463 u86 86) u96 96)⟩,⟨(R (R Z983 u84 84) u87 87),(R u113 Z2511 113),(R (R Z4191 u79 79) u84 84),(R Z5711 u96 96)⟩,⟨(R (R Z1437 u12 12) u60 60),(R u120 (R u88 Z2881 88) 120),Z4587,(R Z6793 u68 68)⟩,⟨(R Z1788 u39 39),(R u109 (R u93 Z3141 93) 109),(R (R (R Z5304 u60 60) u79 79) u112 112),(R Z7622 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z2237 u108 108),Z3675,(R (R Z5501 u86 86) u112 112)⟩,⟨(R u29 Z1044 29),(R u49 Z2577 49),(R Z4252 u79 79),(R (R Z5750 u60 60) u96 96)⟩,⟨Z1500,Z2982,(R Z4723 u60 60),(R (R Z6841 u68 68) u108 108)⟩,⟨Z1824,(R Z3234 u64 64),(R (R Z5333 u84 84) u87 87),(R Z7733 u104 104)⟩⟩,⟨⟨(R u76 Z541 76),(R u109 Z2320 109),Z3763,(R (R Z5540 u87 87) u96 96)⟩,⟨(R u93 Z1293 93),(R Z2652 u60 60),(R Z4368 u86 86),(R Z6006 u68 68)⟩,⟨(R u29 Z1556 29),Z3011,(R (R (R Z5217 u79 79) u86 86) u112 112),(R (R Z7087 u71 71) u104 104)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z3323,(R (R (R Z5409 u60 60) u84 84) u112 112),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u38 Z1934 38),Z3339,(R (R (R Z5420 u86 86) u87 87) u96 96)⟩,⟨(R u80 (R u76 Z592 76) 80),(R u109 Z2328 109),Z3793,(R Z5550 u87 87)⟩,⟨Z1321,(R u120 Z2671 120),Z4443,(R Z6360 u92 92)⟩,⟨(R u29 Z1568 29),(R Z3023 u60 60),(R (R Z5223 u79 79) u87 87),(R Z7312 u104 104)⟩⟩,⟨⟨(R u1 Z40 1),(R u109 Z2115 109),Z3462,(R Z5447 u86 86)⟩,⟨Z894,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3874,(R Z5645 u112 112)⟩,⟨Z1401,(R (R Z2808 u39 39) u56 56),(R Z4551 u96 96),(R Z6612 u104 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3049,(R (R (R Z5263 u79 79) u96 96) u112 112),(R Z7544 u104 104)⟩⟩,⟨⟨(R Z165 u12 12),Z2189,Z3594,(R Z5472 u86 86)⟩,⟨Z992,(R u49 Z2524 49),(R (R Z4211 u79 79) u96 96),(R (R Z5733 u96 96) u112 112)⟩,⟨(R u29 Z1477 29),Z2942,(R Z4662 u60 60),(R (R Z6805 u64 64) u68 68)⟩,⟨Z1799,(R Z3180 u64 64),(R (R Z5315 u84 84) u86 86),(R Z7694 u92 92)⟩⟩,⟨⟨(R u14 Z478 14),Z2243,Z3719,(R (R Z5510 u87 87) u96 96)⟩,⟨(R Z1117 u24 24),(R u49 Z2590 49),(R Z4274 u84 84),Z5777⟩,⟨(R u29 Z1505 29),Z2987,(R (R (R Z5197 u79 79) u84 84) u96 96),(R (R Z6857 u68 68) u104 104)⟩,⟨Z1830,Z3259,(R (R Z5358 u84 84) u112 112),(R (R Z7797 u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u38 Z1943 38),Z3385,(R (R (R Z5426 u86 86) u87 87) u112 112)⟩,⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R u45 Z2383 45),Z3824,(R Z5571 u87 87)⟩,⟨Z1353,(R u113 Z2714 113),Z4467,(R Z6447 u64 64)⟩,⟨(R (R Z1627 u16 16) u24 24),Z3030,(R (R Z5229 u79 79) u87 87),Z7495⟩⟩,⟨⟨(R (R Z87 u68 68) u70 70),Z2146,Z3498,(R Z5453 u86 86)⟩,⟨Z929,(R u49 Z2497 49),Z3879,(R Z5661 u96 96)⟩,⟨(R Z1409 u92 92),(R u103 Z2827 103),Z4568,(R Z6707 u64 64)⟩,⟨Z1753,(R Z3100 u92 92),(R Z5270 u79 79),(R Z7560 u64 64)⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z2205,Z3615,(R Z5492 u86 86)⟩,⟨Z999,(R u113 Z2553 113),(R Z4227 u79 79),(R (R Z5738 u96 96) u112 112)⟩,⟨(R u93 Z1486 93),(R Z2967 u60 60),(R Z4675 u112 112),(R (R Z6817 u64 64) u68 68)⟩,⟨(R u103 Z1810 103),Z3196,(R (R Z5321 u84 84) u86 86),(R (R (R Z7711 u64 64) u92 92) u104 104)⟩⟩,⟨⟨(R u76 Z501 76),(R (R u45 (R Z2312 u13 13) 45) u46 46),Z3739,(R Z5526 u87 87)⟩,⟨(R u29 Z1255 29),(R u113 Z2614 113),(R (R Z4314 u86 86) u87 87),(R Z5851 u60 60)⟩,⟨(R u29 Z1509 29),Z2991,(R (R (R Z5208 u79 79) u86 86) u87 87),(R (R Z6877 u64 64) u68 68)⟩,⟨Z1834,Z3291,(R (R Z5371 u84 84) u96 96),Z1834⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R u103 (R Z2026 u71 71) 103) u104 104),Z3430,(R (R Z5432 u86 86) u96 96)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2395 45),Z3852,(R (R Z5580 u87 87) u112 112)⟩,⟨(R Z1357 u92 92),Z2752,Z4507,(R Z6542 u108 108)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z3034,(R (R Z5234 u79 79) u87 87),(R Z7516 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),(R Z2158 u46 46),Z3527,(R (R (R Z5459 u86 86) u96 96) u112 112)⟩,⟨(R Z934 u86 86),(R u113 Z2507 113),Z3883,(R (R Z5699 u60 60) u112 112)⟩,⟨Z1415,(R u120 (R u88 Z2873 88) 120),(R Z4580 u60 60),(R (R (R Z6737 u68 68) u71 71) u92 92)⟩,⟨(R Z1761 u102 102),(R (R Z3104 u92 92) u108 108),(R (R Z5300 u60 60) u79 79),(R (R Z7605 u104 104) u108 108)⟩⟩,⟨⟨Z314,Z2215,Z3620,(R Z5497 u86 86)⟩,⟨Z1009,(R u113 Z2557 113),(R (R Z4243 u60 60) u79 79),(R (R (R Z5744 u60 60) u96 96) u112 112)⟩,⟨(R u93 Z1491 93),Z2976,(R (R Z4699 u60 60) u112 112),(R (R (R Z6838 u64 64) u68 68) u92 92)⟩,⟨Z1821,Z3208,(R (R Z5326 u84 84) u86 86),(R Z7724 u92 92)⟩⟩,⟨⟨Z531,(R u109 Z2317 109),Z3759,(R (R Z5536 u87 87) u96 96)⟩,⟨(R u93 Z1281 93),Z2628,(R (R Z4351 u86 86) u112 112),(R (R Z5866 u60 60) u112 112)⟩,⟨Z1553,Z2997,(R (R Z5212 u79 79) u86 86),(R (R (R Z6991 u64 64) u70 70) u92 92)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z3313 u96 96) u112 112),(R Z5397 u84 84),(R (R Z1865 u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z2055 u8 8) u39 39) u56 56),Z3455,(R (R Z5438 u86 86) u112 112)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 (R u103 Z2422 103) 109),Z3861,(R Z5602 u96 96)⟩,⟨Z1369,(R (R Z2785 u86 86) u102 102),(R (R Z4536 u96 96) u112 112),(R Z6567 u64 64)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3042,(R (R Z5255 u60 60) u79 79),(R (R Z7539 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z129 65),(R Z2185 u108 108),Z3575,(R Z5466 u86 86)⟩,⟨(R (R Z984 u84 84) u87 87),(R u113 Z2515 113),(R (R Z4199 u79 79) u87 87),(R (R Z5712 u96 96) u112 112)⟩,⟨(R u29 Z1468 29),(R u120 (R u88 Z2884 88) 120),Z4588,(R (R Z6795 u68 68) u92 92)⟩,⟨Z1789,(R u109 (R u93 Z3147 93) 109),(R (R Z5306 u79 79) u112 112),(R Z7626 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z2238 u108 108),Z3689,(R (R Z5502 u86 86) u112 112)⟩,⟨(R (R Z1091 u86 86) u87 87),(R u49 Z2578 49),(R (R Z4254 u84 84) u86 86),(R (R Z5751 u60 60) u96 96)⟩,⟨(R u29 Z1501 29),Z2983,(R Z4727 u60 60),(R (R Z6848 u68 68) u104 104)⟩,⟨Z1825,(R Z3235 u64 64),(R (R Z5334 u84 84) u87 87),(R Z7734 u108 108)⟩⟩,⟨⟨(R u76 Z542 76),(R u109 Z2321 109),Z3764,(R (R Z5541 u87 87) u96 96)⟩,⟨Z1304,(R (R Z2653 u56 56) u60 60),(R (R Z4403 u87 87) u112 112),(R (R Z6027 u64 64) u68 68)⟩,⟨(R u29 Z1557 29),Z3016,(R (R (R Z5219 u60 60) u79 79) u86 86),(R Z7089 u71 71)⟩,⟨Z1871,Z3325,(R (R Z5410 u84 84) u112 112),Z1871⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u38 Z1936 38),Z3351,(R (R Z5421 u86 86) u87 87)⟩,⟨(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),(R u109 Z2361 109),Z3799,(R Z5566 u87 87)⟩,⟨Z1330,(R u49 Z2682 49),Z4447,(R Z6399 u64 64)⟩,⟨(R u29 Z1569 29),Z3026,(R (R (R Z5224 u79 79) u87 87) u96 96),(R Z7490 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R u109 Z2121 109),Z3463,(R (R Z5449 u86 86) u112 112)⟩,⟨Z898,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3875,(R Z5656 u96 96)⟩,⟨Z1406,(R u120 Z2815 120),Z4563,(R Z6643 u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3051,(R (R (R Z5265 u60 60) u79 79) u96 96),(R (R Z7545 u64 64) u104 104)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z2193,Z3596,(R Z5488 u86 86)⟩,⟨Z993,(R u49 Z2525 49),(R Z4214 u79 79),(R (R Z5735 u60 60) u96 96)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z2946,(R Z4663 u60 60),(R (R Z6807 u68 68) u92 92)⟩,⟨Z1800,(R (R Z3181 u46 46) u64 64),(R (R (R Z5316 u84 84) u86 86) u96 96),(R Z7699 u92 92)⟩⟩,⟨⟨(R Z483 u12 12),Z2244,Z3724,(R (R Z5516 u87 87) u112 112)⟩,⟨(R Z1119 u24 24),(R u113 Z2604 113),(R Z4306 u84 84),(R Z5781 u112 112)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z2988,(R (R Z5201 u79 79) u84 84),(R (R (R Z6862 u64 64) u68 68) u104 104)⟩,⟨Z1831,Z3260,(R (R Z5363 u84 84) u96 96),(R (R Z7798 u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R u38 Z1950 38) u46 46),Z3413,(R (R (R Z5428 u60 60) u86 86) u87 87)⟩,⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R u45 Z2385 45),Z3830,(R (R Z5574 u60 60) u87 87)⟩,⟨(R Z1354 u92 92),(R u113 Z2719 113),Z4487,(R Z6510 u92 92)⟩,⟨(R (R Z1628 u24 24) u64 64),Z3031,(R (R (R Z5230 u79 79) u87 87) u112 112),(R Z7500 u64 64)⟩⟩,⟨⟨(R u1 Z89 1),Z2152,Z3505,(R (R Z5454 u86 86) u96 96)⟩,⟨(R (R Z930 u84 84) u86 86),(R u49 Z2502 49),Z3880,(R Z5662 u96 96)⟩,⟨(R Z1410 u92 92),(R u103 Z2830 103),(R Z4572 u112 112),(R Z6711 u64 64)⟩,⟨Z1754,(R (R Z3101 u92 92) u108 108),(R (R Z5295 u60 60) u79 79),(R Z7582 u92 92)⟩⟩,⟨⟨(R u14 Z264 14),Z2210,Z3617,(R Z5493 u86 86)⟩,⟨Z1003,(R u113 Z2554 113),(R Z4231 u79 79),(R (R Z5740 u60 60) u96 96)⟩,⟨(R u93 Z1487 93),(R Z2968 u60 60),(R Z4683 u60 60),(R (R Z6829 u68 68) u92 92)⟩,⟨Z1815,Z3205,(R (R (R Z5322 u84 84) u86 86) u112 112),(R (R Z7715 u92 92) u108 108)⟩⟩,⟨⟨Z512,(R u109 Z2313 109),Z3741,(R (R Z5527 u87 87) u112 112)⟩,⟨(R u29 Z1260 29),(R u113 Z2615 113),(R (R Z4325 u86 86) u96 96),Z5852⟩,⟨(R u29 (R u14 Z1510 14) 29),Z2992,(R (R Z5209 u79 79) u86 86),(R (R Z6880 u64 64) u68 68)⟩,⟨Z1836,(R u120 Z3292 120),(R Z5375 u84 84),Z1836⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u103 (R Z2027 u71 71) 103) u104 104),Z3451,(R Z5433 u86 86)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2398 45),Z3854,(R (R Z5584 u60 60) u87 87)⟩,⟨(R Z1359 u92 92),(R u38 Z2754 38),(R Z4527 u96 96),(R Z6544 u108 108)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z3035,(R (R Z5236 u79 79) u96 96),(R (R Z7521 u64 64) u92 92)⟩⟩,⟨⟨(R u1 Z99 1),Z2182,Z3531,(R (R (R Z5461 u60 60) u86 86) u96 96)⟩,⟨Z941,(R u113 Z2508 113),Z3885,(R Z5700 u112 112)⟩,⟨Z1418,(R u120 (R u88 Z2875 88) 120),Z4583,(R (R Z6742 u68 68) u71 71)⟩,⟨(R Z1763 u102 102),(R u45 (R u29 Z3115 29) 45),(R Z5301 u79 79),(R (R Z7611 u64 64) u104 104)⟩⟩,⟨⟨Z317,Z2235,Z3642,(R Z5498 u86 86)⟩,⟨(R Z1010 u24 24),(R u113 Z2558 113),(R Z4247 u79 79),(R (R Z5745 u96 96) u112 112)⟩,⟨(R u93 Z1493 93),Z2978,(R Z4703 u112 112),(R Z6839 u68 68)⟩,⟨Z1822,Z3209,(R (R Z5328 u84 84) u87 87),(R (R Z7726 u64 64) u92 92)⟩⟩,⟨⟨(R Z533 u12 12),(R u109 Z2318 109),Z3761,(R (R (R Z5537 u87 87) u96 96) u112 112)⟩,⟨(R u93 Z1286 93),Z2644,(R Z4363 u86 86),(R Z5978 u68 68)⟩,⟨(R u29 Z1554 29),Z2998,(R (R Z5215 u79 79) u86 86),(R (R (R Z7009 u70 70) u104 104) u108 108)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z3317,(R (R Z5398 u84 84) u112 112),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2083,Z3456,(R (R Z5440 u60 60) u86 86)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z2456 u46 46) u64 64),Z3866,(R (R Z5603 u96 96) u112 112)⟩,⟨Z1370,Z2787,(R (R Z4543 u60 60) u96 96),(R Z6574 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3043,(R (R Z5258 u79 79) u96 96),(R Z7540 u104 104)⟩⟩,⟨⟨(R u65 Z130 65),(R Z2186 u108 108),Z3586,(R Z5467 u86 86)⟩,⟨(R (R Z985 u84 84) u87 87),(R u113 Z2521 113),(R (R Z4200 u79 79) u87 87),(R (R Z5714 u60 60) u96 96)⟩,⟨(R u29 Z1472 29),(R u120 (R Z2887 u104 104) 120),Z4651,(R (R Z6798 u68 68) u104 104)⟩,⟨(R u103 Z1796 103),(R u109 (R u93 Z3150 93) 109),(R (R Z5310 u60 60) u79 79),(R Z7688 u92 92)⟩⟩,⟨⟨Z455,(R Z2239 u108 108),Z3708,(R (R Z5506 u60 60) u86 86)⟩,⟨Z1105,(R u49 Z2579 49),(R (R Z4258 u84 84) u87 87),(R Z5752 u96 96)⟩,⟨(R u29 Z1502 29),Z2984,Z4731,(R (R Z6849 u68 68) u108 108)⟩,⟨Z1827,Z3237,(R (R (R Z5335 u84 84) u87 87) u112 112),(R (R Z7741 u104 104) u108 108)⟩⟩,⟨⟨(R u76 Z547 76),(R u109 Z2322 109),Z3767,(R Z5545 u87 87)⟩,⟨Z1307,(R (R Z2654 u56 56) u60 60),(R (R Z4409 u60 60) u87 87),(R Z6064 u70 70)⟩,⟨(R u29 Z1565 29),Z3018,(R (R Z5220 u79 79) u86 86),(R (R Z7122 u71 71) u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z3331,(R (R Z5411 u84 84) u112 112),(R u109 (R u103 Z1911 103) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u38 Z1937 38),Z3357,(R (R Z5424 u86 86) u87 87)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z2381 u78 78) u102 102) u112 112),Z3800,(R (R Z5569 u60 60) u87 87)⟩,⟨Z1341,(R u113 Z2708 113),(R Z4451 u112 112),(R Z6406 u92 92)⟩,⟨(R u93 Z1592 93),Z3028,(R (R Z5225 u79 79) u87 87),(R Z7493 u104 104)⟩⟩,⟨⟨(R u65 Z70 65),(R u109 Z2122 109),Z3465,(R (R Z5451 u60 60) u86 86)⟩,⟨Z900,(R u49 Z2490 49),Z3877,(R (R Z5658 u96 96) u112 112)⟩,⟨(R Z1407 u92 92),(R u120 Z2818 120),Z4564,(R (R Z6651 u64 64) u108 108)⟩,⟨(R u38 Z1723 38),Z3079,(R (R Z5266 u79 79) u96 96),(R Z7546 u108 108)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z2198,Z3613,(R (R Z5489 u86 86) u112 112)⟩,⟨Z997,(R u113 Z2551 113),(R Z4215 u79 79),(R Z5736 u96 96)⟩,⟨(R u93 Z1484 93),Z2952,Z4667,(R (R Z6811 u68 68) u108 108)⟩,⟨(R u103 Z1808 103),(R (R Z3182 u46 46) u64 64),(R (R Z5317 u84 84) u86 86),(R (R (R Z7705 u92 92) u104 104) u108 108)⟩⟩,⟨⟨(R u76 Z488 76),Z2247,Z3733,(R (R Z5521 u87 87) u96 96)⟩,⟨Z1164,(R u113 Z2612 113),(R Z4310 u84 84),Z5841⟩,⟨(R u29 Z1507 29),Z2989,(R (R (R Z5203 u79 79) u84 84) u112 112),(R (R Z6863 u68 68) u108 108)⟩,⟨Z1832,Z3261,(R (R (R Z5368 u84 84) u96 96) u112 112),(R (R Z7799 u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R (R u103 Z2024 103) u104 104),Z3417,(R (R Z5429 u86 86) u87 87)⟩,⟨(R (R Z747 u13 13) u16 16),(R u45 Z2386 45),Z3843,(R Z5576 u87 87)⟩,⟨(R Z1355 u92 92),Z2731,(R Z4495 u112 112),(R (R Z6531 u64 64) u92 92)⟩,⟨(R (R Z1629 u16 16) u64 64),Z3032,(R (R (R Z5232 u60 60) u79 79) u87 87),(R Z7513 u92 92)⟩⟩,⟨⟨(R u1 Z90 1),Z2156,Z3506,(R (R Z5457 u86 86) u96 96)⟩,⟨(R (R Z931 u84 84) u86 86),(R u49 Z2505 49),Z3881,(R Z5669 u60 60)⟩,⟨(R Z1411 u92 92),(R u120 Z2867 120),(R Z4578 u60 60),(R (R (R Z6730 u64 64) u68 68) u70 70)⟩,⟨(R Z1759 u102 102),(R (R Z3102 u92 92) u108 108),(R Z5296 u79 79),(R (R Z7587 u64 64) u92 92)⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z2211,Z3618,(R (R Z5494 u86 86) u112 112)⟩,⟨Z1004,(R u113 Z2555 113),(R (R Z4235 u79 79) u112 112),(R Z5741 u96 96)⟩,⟨(R u93 Z1489 93),Z2973,Z4687,(R (R Z6830 u68 68) u92 92)⟩,⟨Z1819,Z3206,(R (R (R Z5324 u60 60) u84 84) u86 86),(R Z7720 u92 92)⟩⟩,⟨⟨Z524,(R u109 Z2314 109),Z3756,(R (R Z5529 u60 60) u87 87)⟩,⟨(R u29 Z1261 29),(R u113 Z2616 113),(R Z4329 u86 86),(R Z5860 u60 60)⟩,⟨(R u93 Z1533 93),Z2994,(R (R Z5210 u79 79) u86 86),(R (R Z6958 u64 64) u70 70)⟩,⟨Z1838,(R u120 Z3295 120),(R Z5376 u84 84),Z1838⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R u103 (R Z2028 u71 71) 103) u104 104),Z3452,(R Z5436 u86 86)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u109 (R u103 Z2419 103) 109),Z3856,(R (R Z5585 u60 60) u87 87)⟩,⟨Z1360,(R u120 Z2762 120),(R Z4531 u96 96),Z6552⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3037,(R Z5245 u79 79),(R Z7523 u104 104)⟩⟩,⟨⟨(R u1 Z101 1),(R Z2183 u108 108),Z3559,(R (R Z5462 u86 86) u96 96)⟩,⟨Z960,(R u113 Z2510 113),(R (R Z4190 u79 79) u84 84),(R Z5710 u96 96)⟩,⟨Z1424,(R u120 (R u88 Z2879 88) 120),Z4584,(R (R (R Z6747 u64 64) u68 68) u71 71)⟩,⟨Z1765,(R u45 (R u29 Z3121 29) 45),(R Z5302 u79 79),(R Z7612 u108 108)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z2236 u108 108),Z3651,(R (R (R Z5500 u60 60) u86 86) u112 112)⟩,⟨(R Z1011 u24 24),Z2574,(R Z4251 u79 79),(R (R Z5746 u96 96) u112 112)⟩,⟨(R u93 Z1499 93),Z2979,(R Z4707 u112 112),(R (R Z6840 u68 68) u104 104)⟩,⟨Z1823,Z3211,(R (R (R Z5329 u84 84) u87 87) u96 96),(R (R Z7731 u64 64) u92 92)⟩⟩,⟨⟨(R Z536 u12 12),(R u109 Z2319 109),Z3762,(R (R (R Z5539 u60 60) u87 87) u96 96)⟩,⟨(R u93 Z1287 93),(R (R Z2649 u56 56) u60 60),(R Z4367 u86 86),(R (R Z5986 u68 68) u92 92)⟩,⟨(R u29 Z1555 29),Z2999,(R (R Z5216 u79 79) u86 86),(R (R Z7084 u71 71) u92 92)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z3321,(R (R Z5403 u84 84) u112 112),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 Z2084 45),Z3458,(R Z5441 u86 86)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z2457 u16 16) u46 46),Z3868,(R Z5606 u96 96)⟩,⟨Z1376,Z2802,(R Z4545 u96 96),(R Z6576 u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3044,(R (R Z5261 u79 79) u96 96),(R Z7541 u104 104)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z2187,Z3589,(R (R Z5468 u86 86) u112 112)⟩,⟨(R Z986 u84 84),Z2522,(R Z4203 u79 79),(R Z5716 u96 96)⟩,⟨(R u29 Z1474 29),(R u49 Z2908 49),Z4652,(R (R Z6799 u68 68) u108 108)⟩,⟨(R u103 Z1797 103),(R u109 (R u93 Z3151 93) 109),(R Z5312 u79 79),(R (R Z7690 u92 92) u108 108)⟩⟩,⟨⟨Z459,(R Z2240 u108 108),Z3710,(R (R Z5507 u60 60) u86 86)⟩,⟨Z1114,(R u49 Z2586 49),(R Z4266 u84 84),Z5772⟩,⟨(R u29 (R u14 Z1503 14) 29),Z2985,(R (R (R Z5193 u79 79) u84 84) u86 86),(R Z6850 u68 68)⟩,⟨Z1828,Z3244,(R (R Z5339 u84 84) u87 87),(R (R Z7769 u104 104) u108 108)⟩⟩,⟨⟨(R u76 Z548 76),(R u109 Z2325 109),Z3771,(R (R Z5546 u87 87) u112 112)⟩,⟨Z1309,(R u120 Z2659 120),(R Z4413 u87 87),(R (R Z6072 u70 70) u104 104)⟩,⟨(R u29 Z1566 29),(R Z3020 u60 60),(R (R Z5221 u79 79) u86 86),(R Z7207 u104 104)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z3333,(R (R Z5418 u86 86) u87 87),(R u109 (R u103 Z1912 103) 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13017 ok13017)
