import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s24416 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100060793061406) (lf 57349) (lf 57349)) (node (lf 31339772698647) (lf 1071946881670430756) (lf 31339772698647) (lf 31339772698647)) (node (lf 843877) (lf 891813887195267128) (lf 843877) (lf 843877)) (lf 3244301)) (node (node (lf 1155085) (lf 810743596881182766) (lf 1155085) (lf 1155085)) (node (lf 16980091061) (lf 1044943975603830854) (lf 16980091061) (lf 16980091061)) (lf 15503777959) (lf 3318163)) (node (node (lf 1515671) (lf 1135019264605683788) (lf 1515671) (lf 1515671)) (node (lf 57730333745221) (lf 140754334695542) (lf 57730333745221) (lf 57730333745221)) (lf 9224480056519836713138) (lf 116559171977246)) (node (node (lf 59926403915789) (lf 140754333827084) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 140746884317196) (lf 1744981) (lf 1744981)) (lf 66528305946681) (lf 918844288233209928))) (node (node (node (lf 7158066364012550996100) (lf 116553870327838) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076626847213796245654) (lf 1130531060959739942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892547) (lf 9076689904751377694788) (lf 1892547) (lf 1892547)) (lf 3195173)) (node (node (lf 25840603750411) (lf 954858784151945262) (lf 25840603750411) (lf 25840603750411)) (node (lf 565315) (lf 1071971070926241872) (lf 565315) (lf 565315)) (lf 15906726059) (lf 3457393)) (node (node (lf 10773132750418740527108) (lf 85222217662472) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15772262603) (lf 90165859352584) (lf 15772262603) (lf 15772262603)) (lf 139104664576181) (lf 918841537910636588)) (node (node (lf 34637770711055) (lf 1107970730014720014) (lf 34637770711055) (lf 34637770711055)) (node (lf 9003002017000365523092) (lf 1062930883168370708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153058410315186360) (lf 963886881576763476))) (node (node (node (lf 13221666949) (lf 6715398563727063498796) (lf 13221666949) (lf 13221666949)) (node (lf 16711622837) (lf 101165472350264) (lf 16711622837) (lf 16711622837)) (node (lf 7852564549) (lf 1044943972181147718) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 10134659219) (lf 963869282746941492) (lf 10134659219) (lf 10134659219)) (node (lf 117111478853765) (lf 135250333057112) (lf 117111478853765) (lf 117111478853765)) (lf 1135037413930598572) (lf 3441021)) (node (node (lf 10847144907794593103878) (lf 129752774836232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724033677) (lf 1098986069003108360) (lf 114912724033677) (lf 114912724033677)) (lf 69827109511223) (lf 107214061289518)) (node (node (lf 12148170899) (lf 1098963531162615828) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 882795692824231972) (lf 66526426882133) (lf 66526426882133)) (lf 9335178535360133824700) (lf 5234737180))) (node (node (node (lf 11208417415) (lf 94564442964012) (lf 11208417415) (lf 11208417415)) (node (lf 2056371) (lf 1044942876092203076) (lf 2056371) (lf 2056371)) (node (lf 7047274567) (lf 1153051260938453072) (lf 7047274567) (lf 7047274567)) (lf 3178821)) (node (node (lf 30238650327059) (lf 112156629106752) (lf 30238650327059) (lf 30238650327059)) (node (lf 1035937878814244998) (lf 1099008061853302892) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 139654017630382) (lf 13086752796)) (node (node (lf 15570616484) (lf 828747552983023628) (lf 15570616484) (lf 15570616484)) (node (lf 1712209) (lf 134148203937800) (lf 1712209) (lf 1712209)) (lf 140204310323415) (lf 100066497658934)) (node (node (lf 134702322573477) (lf 1130531059885998102) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056395) (lf 140748494929956) (lf 2056395) (lf 2056395)) (lf 3187075) (lf 783720896249823262)))) (node (node (node (node (lf 155655) (lf 1144014369366392862) (lf 155655) (lf 155655)) (node (lf 93696104730989123407855654) (lf 140754334023716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942183) (lf 1107986671322464312) (lf 942183) (lf 942183)) (lf 3195157)) (node (node (lf 42334217805837) (lf 819750796135940142) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362592303) (lf 1071965573368102982) (lf 4362592303) (lf 4362592303)) (lf 13282196222757368004680) (lf 3514795)) (node (node (lf 1269899) (lf 139646433230926) (lf 1269899) (lf 1269899)) (node (lf 48933703852041) (lf 1062927584632881160) (lf 48933703852041) (lf 48933703852041)) (lf 68727597867093) (lf 10939531294)) (node (node (lf 846771849111306380) (lf 747682759824424974) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135043605) (lf 1153022669206519822) (lf 64327135043605) (lf 64327135043605)) (lf 141303956300021) (lf 109964249792584))) (node (node (node (lf 2483101701) (lf 138546787237918) (lf 2483101701) (lf 2483101701)) (node (lf 35737953558581) (lf 1130534359494672422) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925283) (lf 8781587035567761784900) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 9961593105863866925062) (lf 963865984212058158) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1663171) (lf 1107999867945271376) (lf 1663171) (lf 1663171)) (lf 1941613) (lf 3162487)) (node (node (lf 12148121765) (lf 101165472088072) (lf 12148121765) (lf 12148121765)) (node (lf 59928820162629) (lf 891803990382395400) (lf 59928820162629) (lf 59928820162629)) (lf 136905641205941) (lf 954870334929666092)) (node (node (lf 1071961176664260774) (lf 747682760227078164) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106488855) (lf 7674584207470803320854) (lf 48934106488855) (lf 48934106488855)) (lf 2056427) (lf 1135023665269669972))) (node (node (node (lf 1006706695) (lf 7822203208151649861676) (lf 1006706695) (lf 1006706695)) (node (lf 1414164371881738282) (lf 1071957876786708536) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16443580645) (lf 1107994367903858758) (lf 16443580645) (lf 16443580645)) (lf 3309881)) (node (node (lf 46731190509587) (lf 7896107283534492270646) (lf 46731190509587) (lf 46731190509587)) (node (lf 8412634141899923931268) (lf 1062977065811017832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1135037413527748780) (lf 3383707)) (node (node (lf 15503581351) (lf 134150821412872) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898132676) (lf 108857557303304) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 113039213253971786519593046) (lf 1144021519413788718)) (node (node (lf 8929043885775664726162) (lf 738675561106538518) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769429) (lf 1153029267752779812) (lf 66526963769429) (lf 66526963769429)) (lf 141304358953151) (lf 918828887084204060))) (node (node (node (lf 145136138895364) (lf 7822338316140471222316) (lf 145136138895364) (lf 145136138895364)) (node (lf 9224227824150015983770) (lf 1071964473856475204) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7986798663) (lf 140753326932056) (lf 7986798663) (lf 7986798663)) (lf 3342661)) (node (node (lf 10256777031044682629126) (lf 1117010363385823296) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 44535120453701) (lf 140753327317100) (lf 44535120453701) (lf 44535120453701)) (lf 909393) (lf 136350381572124)) (node (node (lf 1400875) (lf 85221547114508) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 1099008059235991560) (lf 6510223439) (lf 6510223439)) (lf 9372063017957968232630) (lf 1144021519950659638)) (node (node (lf 134702591025301) (lf 1130538756467507222) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353237) (lf 7674728331454972461094) (lf 16980353237) (lf 16980353237)) (lf 3449251) (lf 963864884028997662)))) (node (node (node (node (lf 1335429) (lf 138546787123230) (lf 1335429) (lf 1335429)) (node (lf 135802102669479) (lf 1130511269750145062) (lf 135802102669479) (lf 135802102669479)) (node (lf 106994141370981130044981282) (lf 9076897063737167347768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326231)) (node (node (lf 11610988683) (lf 918829986595995694) (lf 11610988683) (lf 11610988683)) (node (lf 4228309023) (lf 1107994370387132486) (lf 4228309023) (lf 4228309023)) (lf 16712016101) (lf 3309923)) (node (node (lf 303139) (lf 1117010363385905238) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 140747420631048) (lf 128106595147973) (lf 128106595147973)) (lf 112434676557187077582389300) (lf 138549404860446)) (node (node (lf 8707709974640019669132) (lf 936833944174329870) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134705007206597) (lf 936826793724870670) (lf 134705007206597) (lf 134705007206597)) (lf 141303956299961) (lf 112161125564492))) (node (node (node (lf 4630618117) (lf 117654187327518) (lf 4630618117) (lf 4630618117)) (node (lf 1405189058262908980) (lf 1130538757541249062) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1876069) (lf 1098986069003272260) (lf 1876069) (lf 1876069)) (lf 3260711)) (node (node (lf 1171597) (lf 1144009971320225838) (lf 1171597) (lf 1171597)) (node (lf 97926681115943860034904130) (lf 127553751547992) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 8389501005) (lf 3424633)) (node (node (lf 15369412773) (lf 108862053597192) (lf 15369412773) (lf 15369412773)) (node (lf 1495254455284244548) (lf 891813885987192840) (lf 1495254455284244548) (lf 1495254455284244548)) (lf 9298276040563618513108) (lf 1135001675037114412)) (node (node (lf 385069) (lf 1130511268542185492) (lf 385069) (lf 385069)) (node (lf 135804116066455) (lf 1153035863883120662) (lf 135804116066455) (lf 135804116066455)) (lf 208915598770236) (lf 1135024764781297750))) (node (node (node (lf 2617368583) (lf 7527082324569524437036) (lf 2617368583) (lf 2617368583)) (node (lf 1548443) (lf 1130538758749208632) (lf 1548443) (lf 1548443)) (node (lf 15906676933) (lf 1153055658313941062) (lf 15906676933) (lf 15906676933)) (lf 3350935)) (node (node (lf 12147925139) (lf 100062001217590) (lf 12147925139) (lf 12147925139)) (node (lf 47834058006599) (lf 1099005862830047336) (lf 47834058006599) (lf 47834058006599)) (lf 7449731119) (lf 94568939094044)) (node (node (lf 100617059360903) (lf 17181138952) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707854107422429315212) (lf 140750776483848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905775538391) (lf 98966986031156)) (node (node (lf 31339638464533) (lf 882790749182656534) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900407449987498056) (lf 936838888352776228) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1148555360443678910) (lf 100062001020956))) (node (node (node (lf 145140366778374) (lf 963864884029276204) (lf 145140366778374) (lf 145140366778374)) (node (lf 8389140541) (lf 1107993270875504708) (lf 8389140541) (lf 8389140541)) (node (lf 16577798375) (lf 9076870070726705397868) (lf 16577798375) (lf 16577798375)) (lf 3293511)) (node (node (lf 12282159251) (lf 1144052852273938496) (lf 12282159251) (lf 12282159251)) (node (lf 48933703852103) (lf 1108016360619688046) (lf 48933703852103) (lf 48933703852103)) (lf 1657385143260479568) (lf 107213926793246)) (node (node (lf 11611234443) (lf 1062934733606715404) (lf 11611234443) (lf 11611234443)) (node (lf 14027432137) (lf 140753863868424) (lf 14027432137) (lf 14027432137)) (lf 2039929) (lf 117658683621440)) (node (node (lf 9002857885867424759972) (lf 882795697320525860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1040481) (lf 1153030367398641702) (lf 1040481) (lf 1040481)) (lf 3178761) (lf 95663954444318)))) (node (node (node (node (lf 1597575) (lf 1144024264971190302) (lf 1597575) (lf 1597575)) (node (lf 135801968320663) (lf 1130517866820010022) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876163) (lf 8560181070686570725444) (lf 1876163) (lf 1876163)) (lf 3473693)) (node (node (lf 13758734477) (lf 7896107279136445759534) (lf 13758734477) (lf 13758734477)) (node (lf 17114325175) (lf 114359611883600) (lf 17114325175) (lf 17114325175)) (lf 1925227) (lf 3342697)) (node (node (lf 1368227) (lf 1144052852273938528) (lf 1368227) (lf 1368227)) (node (lf 1044949476249747652) (lf 1062931982679457800) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 112434676557187076642734132) (lf 878297596391964716)) (node (node (lf 3154436111) (lf 1062934733740933134) (lf 3154436111) (lf 3154436111)) (node (lf 1098999269653364932) (lf 7674584206371291693076) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905641238713) (lf 116561319460942))) (node (node (node (lf 10000375941) (lf 1135043453861691422) (lf 10000375941) (lf 10000375941)) (node (lf 1515703) (lf 1130511270958104632) (lf 1515703) (lf 1515703)) (node (lf 7047258149) (lf 1153051260133146692) (lf 7047258149) (lf 7047258149)) (lf 3244337)) (node (node (lf 13959807116) (lf 7527172400960118521908) (lf 13959807116) (lf 13959807116)) (node (lf 97926681115943859833552900) (lf 130852286480472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139104127639725) (lf 3219847)) (node (node (lf 8412526040113556504708) (lf 10402594824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871749) (lf 107758045659144) (lf 130305886871749) (lf 130305886871749)) (lf 9298262528114529304756) (lf 900815587817930787)) (node (node (lf 3691421747) (lf 1044920335634071572) (lf 3691421747) (lf 3691421747)) (node (lf 135254360244374) (lf 7674674287159932289060) (lf 135254360244374) (lf 135254360244374)) (lf 139104664527037) (lf 138551552344160))) (node (node (node (lf 4765048839) (lf 9297969755648862617644) (lf 4765048839) (lf 4765048839)) (node (lf 1564827) (lf 1130512371275055172) (lf 1564827) (lf 1564827)) (node (lf 15369543845) (lf 1098992666073038928) (lf 15369543845) (lf 15369543845)) (lf 3473729)) (node (node (lf 14295670933) (lf 1116992771199860790) (lf 14295670933) (lf 14295670933)) (node (lf 98531217821735768159698950) (lf 140753058881640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139654017663206) (lf 98966985670684)) (node (node (lf 15637733541) (lf 698140415009931276) (lf 15637733541) (lf 15637733541)) (node (lf 61028331806735) (lf 140751447654408) (lf 61028331806735) (lf 61028331806735)) (lf 140204444672183) (lf 100066497396790)) (node (node (lf 64324987297813) (lf 936833944711200790) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 9002947946860493013028) (lf 1810587) (lf 1810587)) (lf 17249059068) (lf 112156629106716))) (node (node (node (lf 2885787659) (lf 1116987273641721900) (lf 2885787659) (lf 2885787659)) (node (lf 4094009373) (lf 936857584546742342) (lf 4094009373) (lf 4094009373)) (lf 16040911047) (lf 3490125)) (node (node (lf 14429905047) (lf 9150548940839411433544) (lf 14429905047) (lf 14429905047)) (node (lf 57729259986953) (lf 1108019659154571380) (lf 57729259986953) (lf 57729259986953)) (lf 16443662547) (lf 10939269150)) (node (node (lf 59926403964941) (lf 1130537656284774412) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916691) (lf 1153012773467504652) (lf 14295916691) (lf 14295916691)) (lf 66528440295481) (lf 136350381572160)) (node (node (lf 9002857885867424645268) (lf 1130517866685792292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1040463) (lf 9076861025044543668262) (lf 1040463) (lf 1040463)) (lf 3293449) (lf 98962489376798))))) (node (node (node (node (node (lf 90117) (lf 954863182198259742) (lf 90117) (lf 90117)) (node (lf 65424767508519) (lf 1098968479434702884) (lf 65424767508519) (lf 65424767508519)) (node (lf 942181) (lf 1153030368606601272) (lf 942181) (lf 942181)) (lf 3162383)) (node (node (lf 24740957888523) (lf 7379517380278345973806) (lf 24740957888523) (lf 24740957888523)) (node (lf 16980091053) (lf 1130531063107223622) (lf 16980091053) (lf 16980091053)) (lf 9076870068535266164902) (lf 3375457)) (node (node (lf 1515669) (lf 117654187327566) (lf 1515669) (lf 1515669)) (node (lf 48933166948361) (lf 140746883694600) (lf 48933166948361) (lf 48933166948361)) (lf 2007157) (lf 116561319460894)) (node (node (lf 130303739125901) (lf 698139315632504846) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327403610181) (lf 9076861010750892507148) (lf 64327403610181) (lf 64327403610181)) (lf 66527500640313) (lf 109964249645128))) (node (node (node (lf 1089541) (lf 117653516173342) (lf 1089541) (lf 1089541)) (node (lf 9076653869361651826838) (lf 1062940781927301158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 1153030369411907652) (lf 1892515) (lf 1892515)) (lf 3227941)) (node (node (lf 43432789794827) (lf 963865983540903982) (lf 43432789794827) (lf 43432789794827)) (node (lf 581699) (lf 1130534362313244752) (lf 581699) (lf 581699)) (lf 16040943819) (lf 3482023)) (node (node (lf 10773348923200854310916) (lf 90170355646472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980235) (lf 1062939679260966920) (lf 13758980235) (lf 13758980235)) (lf 139104933028069) (lf 94568939372588)) (node (node (lf 61026049777679) (lf 140747891392526) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653250196) (lf 140747421188116) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2072827) (lf 116559172075604))) (node (node (node (lf 13221798021) (lf 783720897457799212) (lf 13221798021) (lf 13221798021)) (node (lf 16711622837) (lf 138001058037816) (lf 16711622837) (lf 16711622837)) (node (lf 7852564517) (lf 1062958370959065158) (lf 7852564517) (lf 7852564517)) (lf 3178809)) (node (node (lf 14161207443) (lf 1116991671688233012) (lf 14161207443) (lf 14161207443)) (node (lf 125908377247941) (lf 138005219033176) (lf 125908377247941) (lf 125908377247941)) (lf 1067481769849749676) (lf 3473789)) (node (node (lf 10847144912192639614982) (lf 138004547862536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306155323533) (lf 1107993268392067080) (lf 130306155323533) (lf 130306155323533)) (lf 66528440148023) (lf 107214061436974)) (node (node (lf 16308936883) (lf 1107970730417373204) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348809) (lf 8781532974780047196196) (lf 53332287348809) (lf 53332287348809)) (lf 2089087) (lf 6442696732))) (node (node (node (lf 13355901063) (lf 7527172396562072010796) (lf 13355901063) (lf 13355901063)) (node (lf 1400987) (lf 1130531062973005892) (lf 1400987) (lf 1400987)) (node (lf 7047274535) (lf 1153055658985029712) (lf 7047274535) (lf 7047274535)) (lf 3195205)) (node (node (lf 47830836371475) (lf 6443089984) (lf 47830836371475) (lf 47830836371475)) (node (lf 8486466154191170060422) (lf 1130537662727225452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1144045712696983726) (lf 116559171977244)) (node (node (lf 127555698213028) (lf 882790748511567884) (lf 127555698213028) (lf 127555698213028)) (node (lf 53331750412365) (lf 135247849783304) (lf 53331750412365) (lf 53331750412365)) (lf 140204310192311) (lf 107214598307894)) (node (node (lf 134702322573461) (lf 1062934734277804054) (lf 134702322573461) (lf 134702322573461)) (node (lf 1663131) (lf 9076861023945032040484) (lf 1663131) (lf 1663131)) (lf 3195139) (lf 94562295316510)))) (node (node (node (node (lf 155659) (lf 109955995140126) (lf 155659) (lf 155659)) (node (lf 93696104730989123407855638) (lf 828753601303609382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843843) (lf 140749837107256) (lf 843843) (lf 843843)) (lf 3277077)) (node (node (lf 9887797112474035109892) (lf 9150404811357684154414) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362592287) (lf 1130534361642156102) (lf 4362592287) (lf 4362592287)) (lf 16712016103) (lf 3539297)) (node (node (lf 1279055281468375052) (lf 1117009263874277460) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 57729796874249) (lf 1098956382188716040) (lf 57729796874249) (lf 57729796874249)) (lf 68727597867061) (lf 13087014942)) (node (node (lf 1062952877763674276) (lf 828747553117241358) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1531287650886656020) (lf 7674728318260832927758) (lf 1531287650886656020) (lf 1531287650886656020)) (lf 136905775554793) (lf 1117002671837872200))) (node (node (node (lf 4630585349) (lf 139646433083422) (lf 4630585349) (lf 4630585349)) (node (lf 66524279136309) (lf 1098969578946330662) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990851) (lf 1153035866970128452) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 11745222795) (lf 9150548926545760272430) (lf 11745222795) (lf 11745222795)) (node (lf 1728707) (lf 1130538760359821392) (lf 1728707) (lf 1728707)) (lf 8389501035) (lf 3252619)) (node (node (lf 11611185285) (lf 138001057775624) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 91265370996744) (lf 44535388872717) (lf 44535388872717)) (lf 136905641074869) (lf 963864889196724268)) (node (node (lf 1071961176664260750) (lf 1130494775867523092) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254295) (lf 7305658333195195957270) (lf 65426915254295) (lf 65426915254295)) (lf 2072701) (lf 117658683703382))) (node (node (node (lf 1543577607) (lf 7895990184446622285868) (lf 1543577607) (lf 1543577607)) (node (lf 1564861) (lf 1130534360702631992) (lf 1564861) (lf 1564861)) (node (lf 15638241477) (lf 140750776631366) (lf 15638241477) (lf 15638241477)) (lf 3359035)) (node (node (lf 29139004465157) (lf 9150485880549023481910) (lf 29139004465157) (lf 29139004465157)) (node (lf 8412670170696942895236) (lf 1130533264412213352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1957999) (lf 3408255)) (node (node (lf 12282290311) (lf 138005084798984) (lf 12282290311) (lf 12282290311)) (node (lf 8117504253868195217548) (lf 1044943972181000200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 113039213253971786519593014) (lf 98966985769012)) (node (node (lf 1482805) (lf 747682760361295894) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 7674737337554715590692) (lf 66526963769417) (lf 66526963769417)) (lf 1153061709118619886) (lf 95661806960668))) (node (node (node (lf 1188989884648439812) (lf 918828888426643500) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4362575925) (lf 1130534361507938372) (lf 4362575925) (lf 4362575925)) (node (lf 7986798631) (lf 1108019656671527000) (lf 7986798631) (lf 7986798631)) (lf 3162439)) (node (node (lf 10256777044239291965458) (lf 136347495694400) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 48933166964805) (lf 140754334613612) (lf 48933166964805) (lf 48933166964805)) (lf 893033) (lf 138549404860444)) (node (node (lf 3154485291) (lf 137998105247756) (lf 3154485291) (lf 3154485291)) (node (lf 5436448841) (lf 1108015258624950280) (lf 5436448841) (lf 5436448841)) (lf 9150697582724241866934) (lf 112161125400640)) (node (node (lf 134702859460757) (lf 140747891458070) (lf 134702859460757) (lf 134702859460757)) (node (lf 16980353229) (lf 882796792335859750) (lf 16980353229) (lf 16980353229)) (lf 3482023) (lf 94564442800158)))) (node (node (node (node (lf 1597573) (lf 139646432968734) (lf 1597573) (lf 1597573)) (node (lf 135802102669463) (lf 891803996086911014) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892581) (lf 1153055657374416952) (lf 1892581) (lf 1892581)) (lf 3375389)) (node (node (lf 13758472331) (lf 954858784151830574) (lf 13758472331) (lf 13758472331)) (node (lf 4228243487) (lf 1130538759688732742) (lf 4228243487) (lf 4228243487)) (lf 15638241481) (lf 3178857)) (node (node (lf 319523) (lf 1135024762163822678) (lf 319523) (lf 319523)) (node (lf 128107132035271) (lf 747680004065902600) (lf 128107132035271) (lf 128107132035271)) (lf 112434676557187077582258228) (lf 138551552344094)) (node (node (lf 1062952877763625100) (lf 85221681332238) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510330671253) (lf 1062927584633487374) (lf 121510330671253) (lf 121510330671253)) (lf 136905775456441) (lf 112163273048140))) (node (node (node (lf 2483200005) (lf 136347495694366) (lf 2483200005) (lf 2483200005)) (node (lf 1405189058732695604) (lf 140748629696550) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 7315726437) (lf 1107993268392230980) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 14026924173) (lf 9372062977818008420398) (lf 14026924173) (lf 14026924173)) (node (lf 97926090784102505085681668) (lf 138004279394392) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8389500973) (lf 3449251)) (node (node (lf 15369281669) (lf 138001997414408) (lf 15369281669) (lf 15369281669)) (node (lf 1495254455284244492) (lf 140749836845064) (lf 1495254455284244492) (lf 1495254455284244492)) (lf 9298276040563618513076) (lf 1135014320024813612)) (node (node (lf 532527) (lf 891797948303196180) (lf 532527) (lf 532527)) (node (lf 135254360342726) (lf 140747555405846) (lf 135254360342726) (lf 135254360342726)) (lf 141304224719085) (lf 1135024766928781398))) (node (node (node (lf 4764852231) (lf 7822230229749414133804) (lf 4764852231) (lf 4764852231)) (node (lf 2056381) (lf 140749837656120) (lf 2056381) (lf 2056381)) (node (lf 15906676901) (lf 1044949469739286608) (lf 15906676901) (lf 15906676901)) (lf 3375425)) (node (node (lf 14295408787) (lf 954863183003811894) (lf 14295408787) (lf 14295408787)) (node (lf 98530627489893313900199942) (lf 1130537662458789992) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 61030076637231) (lf 107213926793244)) (node (node (lf 127005875364007) (lf 17181925384) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898083468) (lf 114355115524104) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136905775538359) (lf 107214464090164)) (node (node (lf 64325255864357) (lf 1130511268676403222) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810643) (lf 8560226089090658467876) (lf 1810643) (lf 1810643)) (lf 141304359002361) (lf 5235015708))) (node (node (node (lf 145140366778372) (lf 94564443078700) (lf 145140366778372) (lf 145140366778372)) (node (lf 4094074925) (lf 1130538759554515012) (lf 4094074925) (lf 4094074925)) (node (lf 15638257863) (lf 9076897092324469669996) (lf 15638257863) (lf 15638257863)) (lf 3342663)) (node (node (lf 14429642899) (lf 918844280381472840) (lf 14429642899) (lf 14429642899)) (node (lf 44535120453641) (lf 1130538762373087342) (lf 44535120453641) (lf 44535120453641)) (lf 1990771) (lf 98966985670686)) (node (node (lf 11745452171) (lf 1071941932861472780) (lf 11745452171) (lf 11745452171)) (node (lf 14027423944) (lf 1153003977374351372) (lf 14027423944) (lf 14027423944)) (lf 66528440393833) (lf 117660831105088)) (node (node (lf 9002857885867424759956) (lf 891802896575283236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794655) (lf 936839987864404006) (lf 794655) (lf 794655)) (lf 3211529) (lf 819754091852234782)))) (node (node (node (node (lf 1204363) (lf 112155421147166) (lf 1204363) (lf 1204363)) (node (lf 7010591510958326464662) (lf 91269867700262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876131) (lf 8707755023276515573828) (lf 1876131) (lf 1876131)) (lf 3490077)) (node (node (lf 112711552835717) (lf 9150485876150976970798) (lf 112711552835717) (lf 112711552835717)) (node (lf 17114325167) (lf 1044949473161969744) (lf 17114325167) (lf 17114325167)) (lf 7449976939) (lf 3391851)) (node (node (lf 1400995) (lf 85221546491912) (lf 1400995) (lf 1400995)) (node (lf 127556839325892) (lf 140747554865160) (lf 127556839325892) (lf 127556839325892)) (lf 139104933028083) (lf 810742501865848876)) (node (node (lf 7449468967) (lf 1071941932995690510) (lf 7449468967) (lf 7449468967)) (node (lf 990909030104334484) (lf 1153022669609173012) (lf 990909030104334484) (lf 990909030104334484)) (lf 141303956185273) (lf 117660831105102))) (node (node (node (lf 11074117765) (lf 1144050653250650142) (lf 11074117765) (lf 11074117765)) (node (lf 16711622839) (lf 891813891691561016) (lf 16711622839) (lf 16711622839)) (node (lf 7852630117) (lf 1153055658179723332) (lf 7852630117) (lf 7852630117)) (lf 3424565)) (node (node (lf 1204243) (lf 918833286473154612) (lf 1204243) (lf 1204243)) (node (lf 117111747322053) (lf 138004682096728) (lf 117111747322053) (lf 117111747322053)) (lf 139104127590573) (lf 3375485)) (node (node (lf 1368103) (lf 16845045768) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1044942872669356040) (lf 112713566560397) (lf 112713566560397)) (lf 9298276040562678857908) (lf 900815593925050414)) (node (node (lf 3691405331) (lf 1130531059751780372) (lf 3691405331) (lf 3691405331)) (node (lf 1108003719927611542) (lf 1153022670682914852) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445872513900345131196) (lf 139651063988320))) (node (node (node (lf 10134610055) (lf 7527091331768779194412) (lf 10134610055) (lf 10134610055)) (node (lf 2056383) (lf 936856485035114564) (lf 2056383) (lf 2056383)) (node (lf 1892455) (lf 1107999865461997648) (lf 1892455) (lf 1892455)) (lf 3506497)) (node (node (lf 117110136283269) (lf 1135007169977778230) (lf 117110136283269) (lf 117110136283269)) (node (lf 127008023060679) (lf 140754334580840) (lf 127008023060679) (lf 127008023060679)) (lf 1144045712696983726) (lf 107214463729692)) (node (node (lf 15637880999) (lf 738675560435449868) (lf 15637880999) (lf 15637880999)) (node (lf 7449731143) (lf 127550328864776) (lf 7449731143) (lf 7449731143)) (lf 136905775308983) (lf 900827140072210486)) (node (node (lf 93091568025198314593337380) (lf 85222218203158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728715) (lf 9076734923155465437220) (lf 1728715) (lf 1728715)) (lf 17249059064) (lf 6443089948))) (node (node (node (lf 9597722763) (lf 1135001672419639340) (lf 9597722763) (lf 9597722763)) (node (lf 8389107757) (lf 1130517868967493702) (lf 8389107757) (lf 8389107757)) (lf 16040911015) (lf 3539285)) (node (node (lf 963870385950048390) (lf 9372062992111659581512) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 48933703852101) (lf 140753864188020) (lf 48933703852101) (lf 48933703852101)) (lf 16443662515) (lf 13086752798)) (node (node (lf 3020201997) (lf 1107970729880502284) (lf 3020201997) (lf 3020201997)) (node (lf 16309215443) (lf 1153022669072302092) (lf 16309215443) (lf 16309215443)) (lf 66528440164409) (lf 138549404860480)) (node (node (lf 1499191) (lf 90170356072484) (lf 1499191) (lf 1499191)) (node (lf 647199) (lf 7305793459875714990136) (lf 647199) (lf 647199)) (lf 3326217) (lf 1116991671687872542))))) (node (node (node (node (node (lf 155653) (lf 100062001020958) (lf 155653) (lf 155653)) (node (lf 65424767508503) (lf 1107975678689460260) (lf 65424767508503) (lf 65424767508503)) (node (lf 827459) (lf 1153035866164822072) (lf 827459) (lf 827459)) (lf 3244303)) (node (node (lf 42333143932939) (lf 819750794927980590) (lf 42333143932939) (lf 42333143932939)) (node (lf 1564735) (lf 1062958374113345606) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 3408225)) (node (node (lf 12349259924) (lf 136347495694414) (lf 12349259924) (lf 12349259924)) (node (lf 57729259970569) (lf 738668406630367240) (lf 57729259970569) (lf 57729259970569)) (lf 66528306159701) (lf 117658683621406)) (node (node (lf 130303739076749) (lf 698140415144149006) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 1153055654421626892) (lf 48933972254741) (lf 48933972254741)) (lf 13872496543863466164280) (lf 954873085252239432))) (node (node (node (lf 872488965) (lf 6443089950) (lf 872488965) (lf 872488965)) (node (lf 9076653868811560468630) (lf 1130533259983028262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 936856480538820676) (lf 1990891) (lf 1990891)) (lf 3260709)) (node (node (lf 43433863667727) (lf 95663954706478) (lf 43433863667727) (lf 43433863667727)) (node (lf 1614019) (lf 1098992668690514000) (lf 1614019) (lf 1614019)) (lf 16040943787) (lf 3195253)) (node (node (lf 10773348927598900822020) (lf 91269867290632) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053954476615417994) (lf 140748494503944) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139104933028053) (lf 107213927071788)) (node (node (lf 131403384938639) (lf 140754333843470) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 9076861015148939018260) (lf 1761367) (lf 1761367)) (lf 2089211) (lf 116561319559252))) (node (node (node (lf 882795696851353733) (lf 7379481350381815316524) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 2039993) (lf 1130531062167699512) (lf 2039993) (lf 2039993)) (node (lf 6778560549) (lf 1071965570348023878) (lf 6778560549) (lf 6778560549)) (lf 3211577)) (node (node (lf 7748434236364146507923) (lf 1135006070466150452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 117111747289221) (lf 17181139032) (lf 117111747289221) (lf 117111747289221)) (lf 1135037413930401964) (lf 3506557)) (node (node (lf 12282355879) (lf 130852286480392) (lf 12282355879) (lf 12282355879)) (node (lf 130306960629957) (lf 140750642249736) (lf 130306960629957) (lf 130306960629957)) (lf 65428660084791) (lf 1116988376039227438)) (node (node (lf 12282388627) (lf 140747891441684) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 9002893903664964468772) (lf 66526963769431) (lf 66526963769431)) (lf 1720444884563640382) (lf 783720896249823260))) (node (node (node (lf 13356032135) (lf 7822320301741961707564) (lf 13356032135) (lf 13356032135)) (node (lf 2056363) (lf 1062957274601717828) (lf 2056363) (lf 2056363)) (node (lf 7449927751) (lf 1099008059235991640) (lf 7449927751) (lf 7449927751)) (lf 3227973)) (node (node (lf 47832447049751) (lf 116554675683392) (lf 47832447049751) (lf 47832447049751)) (node (lf 1035945575395639430) (lf 1108015261108060268) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 909421) (lf 117658683621404)) (node (node (lf 15570763942) (lf 891797947766325260) (lf 15570763942) (lf 15570763942)) (node (lf 5436465229) (lf 17180590088) (lf 5436465229) (lf 5436465229)) (lf 9372063017957968363734) (lf 1116992771199623222)) (node (node (lf 101716973625493) (lf 1071941933532561430) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126020867216195738) (lf 1153022670817132582) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3219847) (lf 900814488306286622)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5235015710) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730988573316399126) (lf 1130504672680280102) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 843811) (lf 9076861034940148318264) (lf 843811) (lf 843811)) (lf 3162391)) (node (node (lf 9887797121270128132100) (lf 9371765740242601426990) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8523358271) (lf 1098987171132375110) (lf 8523358271) (lf 8523358271)) (lf 15638257865) (lf 3162467)) (node (node (lf 156134677913620) (lf 1135023662652194900) (lf 156134677913620) (lf 156134677913620)) (node (lf 57730333745161) (lf 140747017928712) (lf 57730333745161) (lf 57730333745161)) (lf 66528305913909) (lf 136350381572126)) (node (node (lf 1062944631225090188) (lf 882790748645785614) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704470319301) (lf 8707745986390446866446) (lf 134704470319301) (lf 134704470319301)) (lf 136905775554745) (lf 1144024269602144328))) (node (node (node (lf 1409392645) (lf 116554675683358) (lf 1409392645) (lf 1409392645)) (node (lf 66524816023607) (lf 1130537658029604902) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990819) (lf 1044942872669519940) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 11745222791) (lf 1116988373153349678) (lf 11745222791) (lf 11745222791)) (node (lf 1613893) (lf 140751448268880) (lf 1613893) (lf 1613893)) (lf 68726792478797) (lf 3277175)) (node (node (lf 15369347237) (lf 107762541953032) (lf 15369347237) (lf 15369347237)) (node (lf 59928820162573) (lf 1062940778772611080) (lf 59928820162573) (lf 59928820162573)) (lf 139104664461493) (lf 94568939520044)) (node (node (lf 8781505959233624260750) (lf 828747553519894548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 1153022669743390742) (lf 65426780905495) (lf 65426780905495)) (lf 1711436585663037500) (lf 117660831187030))) (node (node (node (lf 2617319431) (lf 783720899605282860) (lf 2617319431) (lf 2617319431)) (node (lf 1548467) (lf 1098979474550980664) (lf 1548467) (lf 1548467)) (node (lf 15638241445) (lf 9076861042636729712710) (lf 15638241445) (lf 15638241445)) (lf 3391803)) (node (node (lf 46732801187861) (lf 9371846809433940754486) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412670172895966150788) (lf 1071984265065775208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8523735119) (lf 10938990620)) (node (node (lf 15503646887) (lf 135250333057032) (lf 15503646887) (lf 15503646887)) (node (lf 8707800064226900869260) (lf 1062958370958917640) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 113038991888536552793096246) (lf 918841538447507508)) (node (node (lf 29140480991253) (lf 1130494776001740822) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987498068) (lf 891802892078989348) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 1153061709118619838) (lf 95663954444316))) (node (node (node (lf 1188989884648439812) (lf 9150503889449974857772) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4362575917) (lf 1098986071620747332) (lf 4362575917) (lf 4362575917)) (node (lf 6912794663) (lf 140753863868504) (lf 6912794663) (lf 6912794663)) (lf 3227975)) (node (node (lf 10256777044238822162438) (lf 138546787385408) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57729259987013) (lf 1099009161364930670) (lf 57729259987013) (lf 57729259987013)) (lf 893009) (lf 139648916504604)) (node (node (lf 90068884478223274941366282) (lf 1044920335097200652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223437) (lf 140753326931976) (lf 6510223437) (lf 6510223437)) (lf 9372063017957162926262) (lf 116559171977280)) (node (node (lf 134702322458773) (lf 747687708499165220) (lf 134702322458773) (lf 134702322458773)) (node (lf 794711) (lf 1153029267886997542) (lf 794711) (lf 794711)) (lf 3514795) (lf 900815587817930782)))) (node (node (node (node (lf 1204359) (lf 109956397858846) (lf 1204359) (lf 1204359)) (node (lf 135801968418983) (lf 1130512369261789222) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925349) (lf 7674737355146901635140) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 11610988677) (lf 95663954591790) (lf 11610988677) (lf 11610988677)) (node (lf 8523341855) (lf 140750777180230) (lf 8523341855) (lf 8523341855)) (lf 16712016073) (lf 3211625)) (node (node (lf 352291) (lf 1144031961552781398) (lf 352291) (lf 352291)) (node (lf 128107132035269) (lf 891795194289242120) (lf 128107132035269) (lf 128107132035269)) (lf 112434528969722038816768052) (lf 139651063988254)) (node (node (lf 1433647) (lf 1044920335231418382) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 140747018534926) (lf 134705007206549) (lf 134705007206549)) (lf 141303956283625) (lf 1117004870861127756))) (node (node (node (lf 4630683653) (lf 138546787385374) (lf 4630683653) (lf 4630683653)) (node (lf 12416639157) (lf 140754334040102) (lf 12416639157) (lf 12416639157)) (node (lf 7852597349) (lf 140750642413636) (lf 7852597349) (lf 7852597349)) (lf 3326247)) (node (node (lf 1712271) (lf 819754094670823476) (lf 1712271) (lf 1712271)) (node (lf 97926681079912863791333380) (lf 129752774836312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315497005) (lf 3539321)) (node (node (lf 99517413499013) (lf 114359611817992) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124497688531337228) (lf 891820483057057800) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 9298276040563618382004) (lf 819750800632234030)) (node (node (lf 532525) (lf 936833944576983060) (lf 532525) (lf 532525)) (node (lf 118211594469526) (lf 9076861016248450646038) (lf 118211594469526) (lf 118211594469526)) (lf 141304224719069) (lf 136350381572192))) (node (node (node (lf 2617434119) (lf 810742497369554988) (lf 2617434119) (lf 2617434119)) (node (lf 1564851) (lf 140754334187576) (lf 1564851) (lf 1564851)) (node (lf 16443547845) (lf 1062963868517204048) (lf 16443547845) (lf 16443547845)) (lf 3408193)) (node (node (lf 12147925125) (lf 9150548930943806783542) (lf 12147925125) (lf 12147925125)) (node (lf 98531217785703672605851654) (lf 1108013062084804712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203773485231) (lf 95668450738204)) (node (node (lf 8486322024707295297670) (lf 698136016963354636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806791) (lf 1062963868517138440) (lf 61028331806791) (lf 61028331806791)) (lf 140204444672231) (lf 1135006073083625524)) (node (node (lf 64325255864341) (lf 891797948437413910) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810635) (lf 8707800041680603316260) (lf 1810635) (lf 1810635)) (lf 141304291885304) (lf 918844280247222300))) (node (node (node (lf 1138699) (lf 954857685445673004) (lf 1138699) (lf 1138699)) (node (lf 4094074909) (lf 140750642962500) (lf 4094074909) (lf 4094074909)) (node (lf 15638257831) (lf 1153056760375722092) (lf 15638257831) (lf 15638257831)) (lf 3391821)) (node (node (lf 12282159239) (lf 963880277192065096) (lf 12282159239) (lf 12282159239)) (node (lf 57730333745223) (lf 140753461534830) (lf 57730333745223) (lf 57730333745223)) (lf 7986913395) (lf 100066497314846)) (node (node (lf 15772016811) (lf 1130534357749841932) (lf 15772016811) (lf 15772016811)) (node (lf 14430150867) (lf 7674584201973245181964) (lf 14430150867) (lf 14430150867)) (lf 66528440393785) (lf 10939531328)) (node (node (lf 9002839869819446395028) (lf 1130512369127571492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 712783) (lf 1153035864956862502) (lf 712783) (lf 712783)) (lf 3227913) (lf 98960341893150)))) (node (node (node (node (lf 1597579) (lf 112156629106718) (lf 1597579) (lf 1597579)) (node (lf 9076653869361651925158) (lf 137999850078246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925351) (lf 8781541999571487998020) (lf 1925351) (lf 1925351)) (lf 3522845)) (node (node (lf 918828891447050372) (lf 9371846805035894243374) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362575929) (lf 1130531063778312272) (lf 4362575929) (lf 4362575929)) (lf 1630363545496281130) (lf 3285391)) (node (node (lf 1466531) (lf 85221680726024) (lf 1466531) (lf 1466531)) (node (lf 127557309112518) (lf 891802890870751240) (lf 127557309112518) (lf 127557309112518)) (lf 136905641320661) (lf 900814494413422636)) (node (node (lf 7449468943) (lf 1130534357884059662) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269653364884) (lf 1153030366190682132) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153058410315284664) (lf 13087014990))) (node (node (node (lf 13221601413) (lf 1144052852273938462) (lf 13221601413) (lf 13221601413)) (node (lf 16711622839) (lf 1130512370469748792) (lf 16711622839) (lf 16711622839)) (node (lf 7315693637) (lf 936857580050448454) (lf 7315693637) (lf 7315693637)) (lf 3359031)) (node (node (lf 1543675923) (lf 98962489589812) (lf 1543675923) (lf 1543675923)) (node (lf 112713432342661) (lf 134150821412952) (lf 112713432342661) (lf 112713432342661)) (lf 139104127393965) (lf 3391869)) (node (node (lf 10846928735012479320070) (lf 127553751547912) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121510062301381) (lf 1062957271447273480) (lf 121510062301381) (lf 121510062301381)) (lf 2023543) (lf 900815587818102830)) (node (node (lf 7717969971) (lf 1062934734143586324) (lf 7717969971) (lf 7717969971)) (node (lf 53332287348821) (lf 7305793448880598712356) (lf 53332287348821) (lf 53332287348821)) (lf 9445872513900345000124) (lf 1144050657881211000))) (node (node (node (lf 11208351879) (lf 819749696624312364) (lf 11208351879) (lf 11208351879)) (node (lf 1466539) (lf 107762542116932) (lf 1466539) (lf 1466539)) (node (lf 7449944167) (lf 140751447720016) (lf 7449944167) (lf 7449944167)) (lf 3522881)) (node (node (lf 954862087049461892) (lf 1144014369366736950) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 118210990497927) (lf 1071986464089030764) (lf 118210990497927) (lf 118210990497927)) (lf 131407344877742) (lf 100066497314844)) (node (node (lf 15637880997) (lf 747682759690207244) (lf 15637880997) (lf 15637880997)) (node (lf 5302181903) (lf 129749620555784) (lf 5302181903) (lf 5302181903)) (lf 140204310421719) (lf 954863187500105782)) (node (node (lf 93091568025198314593337364) (lf 137998776336406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056403) (lf 1153035864822644772) (lf 2056403) (lf 2056403)) (lf 17249042680) (lf 116554675683356))) (node (node (node (lf 13624270987) (lf 810743594733699118) (lf 13624270987) (lf 13624270987)) (node (lf 8389107741) (lf 108862053744710) (lf 8389107741) (lf 8389107741)) (lf 16577781959) (lf 3277145)) (node (node (lf 1237141) (lf 112156629123148) (lf 1237141) (lf 1237141)) (node (lf 57729796874309) (lf 140754334679156) (lf 57729796874309) (lf 57729796874309)) (lf 16577880275) (lf 109964249595934)) (node (node (lf 7315234853) (lf 1130538755796418572) (lf 7315234853) (lf 7315234853)) (node (lf 14430134419) (lf 1153030365653811212) (lf 14430134419) (lf 14430134419)) (lf 66528306077785) (lf 138551552344128)) (node (node (lf 31339772796967) (lf 1044925283906158628) (lf 31339772796967) (lf 31339772796967)) (node (lf 1040415) (lf 882806687940509752) (lf 1040415) (lf 1040415)) (lf 3178765) (lf 1144013269854748702))))) (node (node (node (node (node (lf 90119) (lf 1135007169977434142) (lf 90119) (lf 90119)) (node (lf 65424633159703) (lf 140748495478820) (lf 65424633159703) (lf 65424633159703)) (node (lf 827427) (lf 1098979471933505592) (lf 827427) (lf 827427)) (lf 3424531)) (node (node (lf 42333143932933) (lf 7896026214343152943150) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362592311) (lf 1130533262130511942) (lf 4362592311) (lf 4362592311)) (lf 8121032777) (lf 3490145)) (node (node (lf 1269907) (lf 138546787385422) (lf 1269907) (lf 1269907)) (node (lf 57730333810761) (lf 78071231266824) (lf 57730333810761) (lf 57730333810761)) (lf 68727329415253) (lf 117660831105054)) (node (node (lf 130304812884109) (lf 738675560569667598) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327403610133) (lf 7674584203072756809742) (lf 64327403610133) (lf 64327403610133)) (lf 13872496543862660726840) (lf 963880284506996808))) (node (node (node (lf 1409359877) (lf 136347495546910) (lf 1409359877) (lf 1409359877)) (node (lf 1515577) (lf 1071947981182058534) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 8707800059272789360708) (lf 1925315) (lf 1925315)) (lf 3309861)) (node (node (lf 9961448981879698046982) (lf 954858784957300782) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1630403) (lf 1130537660848177232) (lf 1630403) (lf 1630403)) (lf 9224444023324234301610) (lf 3277173)) (node (node (lf 88255274414894044026257412) (lf 137999849668616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1679437) (lf 882796790993436680) (lf 1679437) (lf 1679437)) (lf 136905641205973) (lf 954857689941966892)) (node (node (lf 855780147877691534) (lf 738675560972320788) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254343) (lf 1153055654958497812) (lf 65426915254343) (lf 65426915254343)) (lf 2056435) (lf 1117009268907638868))) (node (node (node (lf 1105927) (lf 7527055302971760164908) (lf 1105927) (lf 1105927)) (node (lf 499763) (lf 1062950677531951160) (lf 499763) (lf 499763)) (node (lf 15906709733) (lf 1098987168514900038) (lf 15906709733) (lf 15906709733)) (lf 3277113)) (node (node (lf 1220629) (lf 100062001102902) (lf 1220629) (lf 1220629)) (node (lf 8412670172896167502018) (lf 17181925464) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9298226494919463764140) (lf 3539325)) (node (node (lf 11745419399) (lf 138004682096648) (lf 11745419399) (lf 11745419399)) (node (lf 130305886822541) (lf 936857579513495560) (lf 130305886822541) (lf 130305886822541)) (lf 69826975031351) (lf 1135002774548742190)) (node (node (lf 16308953267) (lf 140754333892628) (lf 16308953267) (lf 16308953267)) (node (lf 53332287332425) (lf 9076680879959936892964) (lf 53332287332425) (lf 53332287332425)) (lf 141304358953199) (lf 900814488306286620))) (node (node (node (lf 891803995751956615) (lf 918828887218683948) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 2056347) (lf 1130533261996294212) (lf 2056347) (lf 2056347)) (node (lf 7449927719) (lf 1108015258624950360) (lf 7449927719) (lf 7449927719)) (lf 3293509)) (node (node (lf 10256632915856606773254) (lf 117654187327552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1646665) (lf 1130538762238869612) (lf 1646665) (lf 1646665)) (lf 909417) (lf 10939531292)) (node (node (lf 15570763940) (lf 936833944040112140) (lf 15570763940) (lf 15570763940)) (node (lf 5436465225) (lf 1071986461069115400) (lf 5436465225) (lf 5436465225)) (lf 9372063017957968363702) (lf 1116999922186387510)) (node (node (lf 134702591025317) (lf 1130534358420930582) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832804045) (lf 7305793449980110340134) (lf 14832804045) (lf 14832804045)) (lf 3350935) (lf 94563234840606)))) (node (node (node (node (lf 1106053) (lf 6442975262) (lf 1106053) (lf 1106053)) (node (lf 101717107859607) (lf 882796796832153638) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 1153051259327840312) (lf 942187) (lf 942187)) (lf 3277079)) (node (node (lf 9887797121271134789636) (lf 900815587818078254) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 4228309039) (lf 1130537660177088582) (lf 4228309039) (lf 4228309039)) (lf 136904835899593) (lf 3195235)) (node (node (lf 156134677913612) (lf 9298276022413756923988) (lf 156134677913612) (lf 156134677913612)) (node (lf 114912455614661) (lf 81369766199304) (lf 114912455614661) (lf 114912455614661)) (lf 68727329169461) (lf 136352529055774)) (node (node (lf 1062952877763674252) (lf 891797947900542990) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 117112149942421) (lf 1153029266276384782) (lf 117112149942421) (lf 117112149942421)) (lf 141303956300009) (lf 963882483530252364))) (node (node (node (lf 2483134469) (lf 1135023662652096542) (lf 2483134469) (lf 2483134469)) (node (lf 66524816023605) (lf 1107976778201088038) (lf 66524816023605) (lf 66524816023605)) (node (lf 8929278100447367282850) (lf 1062957271447437380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227943)) (node (node (lf 95667109314694) (lf 1135002771931267118) (lf 95667109314694) (lf 95667109314694)) (node (lf 46734412161093) (lf 140754334384208) (lf 46734412161093) (lf 46734412161093)) (lf 7315693645) (lf 3342711)) (node (node (lf 12148056197) (lf 138001863180296) (lf 12148056197) (lf 12148056197)) (node (lf 59928551661581) (lf 140748628738056) (lf 59928551661581) (lf 59928551661581)) (lf 139104664330421) (lf 107213927219244)) (node (node (lf 4362461229) (lf 882790749048438804) (lf 4362461229) (lf 4362461229)) (node (lf 135804116164807) (lf 1153029266813255702) (lf 135804116164807) (lf 135804116164807)) (lf 208915598835772) (lf 1117010368419266646))) (node (node (node (lf 4764803079) (lf 7379508371979579588652) (lf 4764803079) (lf 4764803079)) (node (lf 1548459) (lf 1107986673805738040) (lf 1548459) (lf 1548459)) (node (lf 16443613413) (lf 1153051260267364422) (lf 16443613413) (lf 16443613413)) (lf 3440955)) (node (node (lf 10182981059645083369476) (lf 918834385984782390) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1630279) (lf 1130534363923857512) (lf 1630279) (lf 1630279)) (lf 8523735087) (lf 13086474268)) (node (node (lf 15503515783) (lf 138005219033096) (lf 15503515783) (lf 15503515783)) (node (lf 8707854109071898132620) (lf 1098987168514752520) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140204444672243) (lf 107214463942708)) (node (node (lf 64324987412501) (lf 1130504671606538262) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900403601495457864) (lf 1153030367264423972) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 1153061709118554302) (lf 98962489376796))) (node (node (node (lf 1188989884648439812) (lf 9298077842039919706156) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4362575901) (lf 1130537660042870852) (lf 4362575901) (lf 4362575901)) (node (lf 16040927463) (lf 9076861061328427384936) (lf 16040927463) (lf 16040927463)) (lf 3260743)) (node (node (lf 10256777044239291965446) (lf 139646433230912) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 40136939708425) (lf 1130537662861443182) (lf 40136939708425) (lf 40136939708425)) (lf 860241) (lf 94568939094046)) (node (node (lf 11745468587) (lf 1130531059214909452) (lf 11745468587) (lf 11745468587)) (node (lf 6510223433) (lf 140753461166088) (lf 6510223433) (lf 6510223433)) (lf 9372058511608756486326) (lf 116561319460928)) (node (node (lf 6936804533563976614036) (lf 828752501791981604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 794703) (lf 891803991590617126) (lf 794703) (lf 794703)) (lf 3547567) (lf 95662746484766)))) (node (node (node (node (lf 1335431) (lf 109957605818398) (lf 1335431) (lf 1335431)) (node (lf 135802505322663) (lf 936839992360697894) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990885) (lf 891820484265033796) (lf 1990885) (lf 1990885)) (lf 3440925)) (node (node (lf 13758472325) (lf 900815588220796974) (lf 13758472325) (lf 13758472325)) (node (lf 12819292335) (lf 140754334302278) (lf 12819292335) (lf 12819292335)) (lf 1117020816129425608) (lf 3309929)) (node (node (lf 1351843) (lf 1135043453861691488) (lf 1351843) (lf 1351843)) (node (lf 114362699792580) (lf 82469277843464) (lf 114362699792580) (lf 114362699792580)) (lf 112434676543674628493180980) (lf 783720904101576748)) (node (node (lf 3154468903) (lf 1130531059349127182) (lf 3154468903) (lf 3154468903)) (node (lf 134704470204565) (lf 9076861011850404134926) (lf 134704470204565) (lf 134704470204565)) (lf 141303956283577) (lf 1135019267223158860))) (node (node (node (lf 4630814725) (lf 139646433230878) (lf 4630814725) (lf 4630814725)) (node (lf 12416639157) (lf 882806692436803640) (lf 12416639157) (lf 12416639157)) (node (lf 7047258181) (lf 9076861041537218084932) (lf 7047258181) (lf 7047258181)) (lf 3162411)) (node (node (lf 1712269) (lf 98962489475124) (lf 1712269) (lf 1712269)) (node (lf 97926681115941660810297348) (lf 138004547862616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68726792233005) (lf 3187075)) (node (node (lf 125906229502117) (lf 138002668584968) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082885) (lf 936856480001851400) (lf 114912724082885) (lf 114912724082885)) (lf 9150688575524852891828) (lf 107214061174830)) (node (node (lf 167130062766124) (lf 85222083985428) (lf 167130062766124) (lf 167130062766124)) (node (lf 135254360342678) (lf 7674593222366639472676) (lf 135254360342678) (lf 135254360342678)) (lf 141304224653533) (lf 138549404860512))) (node (node (node (lf 4764917767) (lf 9150395803058917769260) (lf 4764917767) (lf 4764917767)) (node (lf 1564843) (lf 891820488761327684) (lf 1564843) (lf 1564843)) (node (lf 16443547813) (lf 1071971067906162768) (lf 16443547813) (lf 16443547813)) (lf 3440961)) (node (node (lf 14295408773) (lf 9371909859828724056118) (lf 14295408773) (lf 14295408773)) (node (lf 98531217821732469624815622) (lf 1130538761970434152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 140203773452463) (lf 107214061027356)) (node (node (lf 12416508069) (lf 698139315498287116) (lf 12416508069) (lf 12416508069)) (node (lf 44535523106831) (lf 1098992666072973320) (lf 44535523106831) (lf 44535523106831)) (lf 140204444672215) (lf 1135014320561684532)) (node (node (lf 64325524299813) (lf 1130512368188047382) (lf 64325524299813) (lf 64325524299813)) (node (lf 2056413) (lf 8781587017975575740452) (lf 2056413) (lf 2056413)) (lf 141304291885304) (lf 954873077803057180))) (node (node (node (lf 1006739467) (lf 963864884700430380) (lf 1006739467) (lf 1006739467)) (node (lf 8389107765) (lf 140754334285892) (lf 8389107765) (lf 8389107765)) (lf 16577847527) (lf 3457357)) (node (node (lf 14429642887) (lf 109957605867592) (lf 14429642887) (lf 14429642887)) (node (lf 48933166964745) (lf 140754334629998) (lf 48933166964745) (lf 48933166964745)) (lf 16577896691) (lf 107214597963806)) (node (node (lf 1417261) (lf 1098963530625744908) (lf 1417261) (lf 1417261)) (node (lf 16309199059) (lf 1153011673955860492) (lf 16309199059) (lf 16309199059)) (lf 66528440295513) (lf 13087014976)) (node (node (lf 9002857884217955877012) (lf 936838892849070116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 712735) (lf 140748629147686) (lf 712735) (lf 712735)) (lf 3260681) (lf 98961281417246)))) (node (node (node (node (lf 1597587) (lf 1135019264605519902) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925142) (lf 1044926383417786406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990887) (lf 9002902928456405270596) (lf 1990887) (lf 1990887)) (lf 3178789)) (node (node (lf 1171471) (lf 918829987938271278) (lf 1171471) (lf 1171471)) (node (lf 1441187619047702584) (lf 1062963871671484496) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040960235) (lf 3408241)) (node (node (lf 1351717) (lf 85222083428360) (lf 1351717) (lf 1351717)) (node (lf 127557309112516) (lf 936838887815544840) (lf 127557309112516) (lf 127557309112516)) (lf 136905641320629) (lf 918828892922937388)) (node (node (lf 25841409253391) (lf 1098963530759962638) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098995421161226388) (lf 1153035863748902932) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1121531563521933496) (lf 136352529055822))) (node (node (node (lf 11074183301) (lf 6641611587432091074604) (lf 11074183301) (lf 11074183301)) (node (lf 1515701) (lf 936849887965347896) (lf 1515701) (lf 1515701)) (node (lf 7315693605) (lf 1153035867104346182) (lf 7315693605) (lf 7315693605)) (lf 3408183)) (node (node (lf 1234013787166769171) (lf 954862083492184116) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 125908377215173) (lf 138005084799064) (lf 125908377215173) (lf 125908377215173)) (lf 1135037413930598604) (lf 3416479)) (node (node (lf 10847144912193109418018) (lf 138004279394312) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130306155323589) (lf 1071964470836232200) (lf 130306155323589) (lf 130306155323589)) (lf 69827109511255) (lf 918841538044854318)) (node (node (lf 12282405043) (lf 1071941933398343700) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 7674728330355460833316) (lf 48934106603593) (lf 48934106603593)) (lf 9445872513899808129212) (lf 4295213084))) (node (node (node (lf 13355835527) (lf 94563235004460) (lf 13355835527) (lf 13355835527)) (node (lf 1466523) (lf 138001863344196) (lf 1466523) (lf 1466523)) (node (lf 7986815079) (lf 9076861048134287851600) (lf 7986815079) (lf 7986815079)) (lf 3547567)) (node (node (lf 1237015) (lf 1144024264971190336) (lf 1237015) (lf 1237015)) (node (lf 1035945575462789314) (lf 1130534364192292972) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139654017663150) (lf 10939269148)) (node (node (lf 12349391012) (lf 1130494775330652172) (lf 12349391012) (lf 12349391012)) (node (lf 61028197523471) (lf 130849266401288) (lf 61028197523471) (lf 61028197523471)) (lf 140204310421687) (lf 963877534855512118)) (node (node (lf 99517816152213) (lf 1044920335768289302) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728667) (lf 1062939679261392932) (lf 1728667) (lf 1728667)) (lf 3162371) (lf 117654187327516))) (node (node (node (lf 7453250302387237781643) (lf 7822230230848925761582) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685058221) (lf 138001997561926) (lf 12685058221) (lf 12685058221)) (lf 16577781927) (lf 3342681)) (node (node (lf 12416376981) (lf 1117004865827766348) (lf 12416376981) (lf 12416376981)) (node (lf 44535120437257) (lf 140753998405750) (lf 44535120437257) (lf 44535120437257)) (lf 16309182643) (lf 13086867486)) (node (node (lf 7315234829) (lf 140747891376140) (lf 7315234829) (lf 7315234829)) (node (lf 8929188018558074372242) (lf 1062926485121859596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 66528306077753) (lf 918844280247222307)) (node (node (lf 34638441930791) (lf 1062939682415673380) (lf 34638441930791) (lf 34638441930791)) (node (lf 193520556769360) (lf 1153029269094957112) (lf 193520556769360) (lf 193520556769360)) (lf 3195149) (lf 918834384642424862))))))
set_option maxRecDepth 524288 in
private def p24416 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x128c6bd4395872a16d42984d8986222efa6c3c11308d6081c0a1435d86ba2f4a6c1c4dd17ad35fe089846d0285358608982010937050c6b0862a86bb2f2c5ea8bd106ba360c5dc849b02b62eda24dcbd11796013c151846d1ade35fc6c18bb9042611c42b8804f093601c26c2c1990281360e2b8804f054615ec2c0807117ba2f6c5ec85fb0bf211c427b86510d0219cc3198d81176e360c10c8ba907520b5c2328bd70b8e051426f4d83854615ac69983a517ae119416b4d818546044c236814305ae07ec1d2856a9aff2ea41d48d629afb0654057449b88da044c15185f30bf617e435c86510d021a3c339863305ae05041d28195093615aa6b7cbcb1a5b2f440278bdb1a5a35e2669c6711ae605021aecbcb17aa0d745db846d02262f4402782a300e217ec2fc86510d0219cc3198d7905ae050c0a08bdb074a07ec0ca819b19a5126e21284f309ba104424d8bd699a72f5c6af8d6e86bb056c5e5804f17a201c42fd86510ce635e45ed867f08ea04641ae8b8719a62ea410c8155034a35ee2728bd699a70a8c1d482d307de0f421aecbcb009e2f445dc80710bf619443398d7917b619fc2f986b90cc611d408c82a3013e0d745d4821902aa32ac05c8cd3177e00ac6b5c2b7070a35aa669c21908ea0464152844b007a0b2c164838107ce024c1e78021074a0304061839d0b16334a6bcc2a308d20e9c16b435d9796013c5e880710bf6194433982a307520d741694d77808204126bac58f17b935ce34086329ae310cc2444d6f88ee15bc21284e29adb009c6b5c0fd173135a60cd81409acf16cc6b2c4c1084a14c26aec2a108820e0c15b4cab8292051c0a28317063a112c24a8b1f05ce0c445e58bd119562f5c5e58465009e0a8c6ae8d639a5a0b5a6b0c6b70be201c26aecbcb009e0e941d483a717522f6c2b584f717b201c4304c5f30d72182407d80fd01762e641c3802703aa033a655cb1f17a2013c152811900e217ec328867319560e941d38bdb1abe107a655c2a305ae11a45ed8d5d1956357e2e38bdc9abb159c26a842e9ab7019427d4d5986ea0eda6abc4f708aa10ba6aac385056d320e1528c829a8b081c6a24d53805200945ba4d5188d20eb416b4d4f9a82013c34b8d4d80de088e34085f88443088412a82229a9714c40e184c89a8b044c6a246ab8c5e181635586049a93044c0a08d479a4601ba6a2c46300aa050a6a1c4f70b1a15aa16fc2a705bd14ee34e860e83f3017c17041f583f209340fa4535862a112c24b44c98a76105c29a44c5899210542624d4188c2122269fc459027134f61c783e49a770a5c10d4d398ca21a62091c111005e06040914d37818215b603d80208ad313dc29b441f8ad2107c2b64d3588fe0552320c6b30c8134ce23b85c70acd34c62b3856504320ed2352c6b90d4934be16a8d2d9a3201c268ec04f1a3934ae101814298d7005c2174c1188da0b5615182d4981330442bf857d18113046608858318d5145e151805905ad049e22181270a2e34a631286a78d3a1a9a693c25104c60622692c11908f610ba691c4e10be1344e1798d129a4301b4310c6211a3f1ae42f946398d5618e268bc4e10d25344e6898d1700d9347615182d51a3701b468cc66b1a2f1adc2f84d15885e169c27e83e49a270a8c089862b0cd6050c2a182d69a23010416546b184de0a7a2f4c5e90d61343e15082b49a1b1adc3354d0b87b20f8c1a54d098222048a683c1a709b93416237849699ff169c67f4d03854210dc17e82b49a0318043114cff89f20f9267ec4370602122267dc2310c561adc321452f8a5e16f267cc3e705760d2a67bc5a50ac6173267ac27b096e16c2679c5a307d214942e045bf8b4616f42df84f7089e10ba2f2c00d0bca178a678c29b0ba133be22582c699db01cc1e7867d0bed33ae21c812299d31534201848899cf071c1344ce599ae1912671c2a701f20b922e8c5a50ba1191e34e864699c30a9408b80430041337e188862899bb1ae43044cdb933a266c1f24cd988b2010c16446678d02199a66bc6b90c4133561d283ce99a713dc2b54cd1862618a62398cce8bcf179c314407f821201fa33ec69d0cf9333e15382e0999312040d444fb854e33220f0c1e108ae13ec29c4ccd82560082665c3f307f621ca664c48105c1331e08c815481af034c06b8020998b05bc0d54cc387ce0e6a660c2a705c932fe24082e4997b046424081548ccb1994300c6ab0c01182e34e860a9977168c2df4cb98d72198a65bc6670d02189a30bc63b0d66185a65ac6630d721a52659c50b04ee16ba658c63b0d661b02657c16f035132b623884969957107c21284d89953104c20a84d8994f17b43624ca5810212a464f46a188ee159a2f5c5eb0d41328e13c8c8c993709d464d4ca1823604741344c9f82de063a64ec5a3050612f42e04c9b8a1616ba64ccc87053d18de32a86158d7e18522f0c27f02de04a464b8343031505b62f0863702d9325e094827f0311325615482ab07c9324e16280209923031c281839c991f018c1704c8d896616c2645c1bf191305bc13f8268990f1af432a4c858372082a641c4550595197630f84e18d6e18aa26fc4df083a13822f7c5ef0cb91a362f0868d0821320614d85d698ff03040104c7d86ea0e7235ec6bf0d7931ee13f818a8c370fbc1f988268bdb17b430d4c7984de043263bc3210691) (q (ReplayFast.packedGroup 6 0xac2208bd909ee10bc24f84a1080a085465e85670536173c2d985dc842b085410b8268880b10c420285b90a6614c413f8381098a0c9c159415588762f2c1ae843102aa2edc0278001080e10042fc86810c6605040ca864882ab172408c8bd11796013c0aa435d97aa10f45df82a506ba11cc6c9435d97960d7421dc4711add0d760278bd508762f645e880010bf619443398d7917b613dc20284010bf617e432886810ce618cc16b8d81074a0ea41ae8bb685cb0e941724cab8ca21aba347c6b90d1e1042354c6b70d5132065ec859517b9134e2f9806a875f01ac00280ec83c7006c04e418797a6078c0c384d2856b0ad45dc41eb854e0b8c0f58cd4830f061c23982a7092a0b820f5c38103d5061e1d78bdb030e2ee40ad8bb702260134235807180e217e43408633028206542398649833613cc5eb4187875e2f6c00085f90d0218cc0c38bb70c13044c02685b588d634aa0c3cbd1000217cc35c8663075e2f6c2bd8473088e27e44fb85b503f632f46678311177e0a840158d5d056e2f641c0807317b9060e24f84c280e7360c6b385b3030e060c6a58c8104d10006038800100e516d623984470be617e435c86810cc6192411881cb092e16d418882a1177d16d62398447092e0c445df802b1aba0adc5ec838117ba16cc26443af97a211cc15385b5176e013403885f30bf21ae434086630c6619241d78bb916ea36521d7cd6b0c1201340898473088e08c40a181cb08160ebc5df87658622125a2dac5c917a216d4000804b00e62ea42f983b104321ae43318d968b6b2f44239844700e217cc2fd86b90ca2198c33f86090b6a365c1d283cf0702125c1888bbf005635745ec856917b916d65e880710be21adc30685f90d0219242fd86510cfe17cc35c8663044e07ec10c8ba90462072c2da8bbf05420eba304c473088e16045ee8bd90ad2125c1c08311177e1516150802b056d134e5e98bcb0546013c3b28bb708da134c6b785930b162ee45ec8d61175201c42fd85f90ca21a04339863305ae35fc1d281fb0c122f42279c49f09b9134e5e5846d009e0a8c6558bb909a6009c5cc8bd11ac60ea46bd44d388da044c02782a300da34742f985fb0bf21ae432886810d1e19cc31982d71afe05040ca84f317b61514208849909a62f5c688c46f09b913ce23681130282065415184f299572f2c236804f1ac22ea46b6846d0226013c151806d1a3a17cc2fd85f90d721944340868f0ce618cc6bf814104060654688476597a632ac5e5804f17a201c42fd86510ce635e43b24cab97a617245e9847502322f2c02781e3088e2f440aac0710bf619443398d8902aa32ac24b4d899af22f6c23a82a304322ea41d482d708ca2f5c24f814509b9360e6b385b302de325c2644d1197b613ce2388d81084a13cc20884d31b0515a627b85b30a610d762b582191751078e5e98bd506ba2f440f18bb7009a15a45dc8071056a17cc35c86631a2218a41888bbf054200ac15b838516ea2e645ed82071af703fc5d44b7585422dd2688c04d022617cc2fc86b90d02198c3198143081611ac5ed862906222efc5bac02b056e35741c283af17b207a45cc4569809a2f4423982a700e217cc2fc86b90d02198c319856916ea08041018ba917b60ec46c64b758226050c23587659aea2f6a2b4cb7517a2013403885f30d72198c2fc86810c663444324856917521d941018bdb0762365a3b2c04d0226050c3b28231119611ac0e5831117b60ebc5df456997a2013403885f30d72198c2fc86810c6634442f886b70c1a19242fd86510cfe080411881cb0ad12dd65e8804d00e217cc35c86630bf21a043198d110c92044c23981fb1b22050c1188ba9081611ac0e58bdb1b1e2dd41d78d889a2301342b8857b17ba2f6c6888d6b83f608046cb83b1175134460898143027a119c0ca8bd70b8e137a0f1c1e30b93056c5dc439582062e6215ac59b17b9078e5ea82b5072a078a0f5c383070e2efc6888b9883c7078c5d48bd108e6333c1888bbf005601cc2f986b90cc60a846b541e382320ad465e8bd108e60a9c4fc89f7009601c42f985fb0d721944331867f17ba35ec1028bdb0b1e365c1d283cf199e0c442498bbf054200ac1d78d5d070a2f645cc84f703d6078c2ed842f0b9205d41344d9788e60a9c171856b062213dc5df8d8b17b135ee02580710bf21a042f886b70c1a19242fd86510cfe17cc35c86630462072c2b484951ab50e565ea8bd10ae215ec2c08bdd17b62f6427b8d331af50ad65e88473054e07ec1ca8d9117520ad46cacbbf1b270c4417042b580560ad40398d1f9a3e198a5bac2a701f20b8a15ac2a100560adc15a838500e60e041978b990bf22dd406086810072192411881cb01b936460fd8bd1009601c42f985fb0bf217c435c86510d021adc331867f0c92183411881cb0ad2363c5ed83ab07a20fcc0774d8f88e60a9c2ad8d8d8b160b8c5ec8311177e362e0158d5c8ad3012c5e882270b6a2efc150802b056e0ad41d78381070a0cbc5ed8b9916ea0eac01c856901d916d606f8473054e0c4417183a5020a0f3c0768041070215a605d80dc875f00ac15b8d5d07022f642248568872b07ec5e8811908e60a9c2b8857b0b022f6c5ec8219089213dc5d4842f009601c42f886b70c1a2f6c5ec84f708922f7423989f913ee33041d283af01da02f45cc839507ca) (ReplayFast.packedGroup 6 0x1343fd464980aa1922343c2a51aad16e602c85b88d030a8c6a8467980b234b233bc11119d514be2d1852e82430444090412582220492158c2a105610ace15082b285730a8415c413d822604f216bc2a305ad05060898140827f044c09f42d385460b4a16cc2a305b1197e1808bd880e71624039461d8cbe187233ac6890d0d194634486788bf719442fd46718d0219c2327c6a30ced02fe35980be8c771acc31d449d8d7e12722efc6bf0bbd193635f86748c7b1b2431e46078d3a1ab22ffc6b90bfd003635b800c893b1a6c24e44118d221042124c64f0491177e3268248817f181c05f400d8bbe003266cc5b3089e3592669c46d00b232fe1ab82d48bc7014c2f14cbd80b235fa0aac2f702a907e615381f89957045c69f4123887e048a608c0591821173e1528cee818b041c06245018b4e14022e5c5a50b9517362d285cc864b16942e742a985520c9209cc11702710b3615282cc894f16a425345bd8b4616f22ddc5a30b750b8e15382e2839304740e445c18b46170264ec27d0b5d0b2615282c8858f0a9416343b188fa0ec2647c29919ed322e0328cbc97bb0a9466c43eb87d632725edc34105912efe12e82570439064e1808bbe831b06341278192963f0c0458f4bd9806a2c7a5eac479199d2f4e24f84be842f114410b4bd1852e322a31ac6510c692f2e2e3841e8ad311dc2b44549880615225dfc03519fa32d458fc2a1086e35524fcc02b00dd27de1518bd286ff11fc1088d42818733fc1f280c306fd0e4e1c98d3c8d5f044c0d18140856f0a8415b41438226050a34cc28104d119ae08985e30346334a2b4c5c70ac908660308119043234d2039c44f0ad101c65df8b1f17a219ac038848500e60582325c04100410eae32885fb000101ce038830d00020e941d58bcb00ca01c418689f913ee17ec328867f0d321abc65e864b17b6117c2bb84891ae20f3c218843517aa0e04039464b874a0eac5e584810c951abe357869900e207ec1088bdb08be15dc67443ab80e20c341518461009e0eac16b4bd7886a15f46a0466b8cd60a9c038848517ae0582039cbd917ba165c0394bd780ca32fa335c071163e2f442428bcb02c2013c038830d075635e43354bd387520b5a5dfc071090a059a5dcc1131ad12ea623187fa970f017c660466b97b611fc325c07109d6139c5ea8bdd17ae184624f85c709b117e624f85b3097d153669c85fa875701c417c82e585ca19aa038c5f900e20b9c5e98473054e2e1c30880550c962f4c5d4859317b611ac08982070b322f6427a857117a20eac2a686ad0d3a18c40a14ba997522c7a5dbcd2300d12ea65e985f900e22f441818bbe973311cc170c2a705c12e1e6478ba887630a9c03183b105c518465e985f908e60a9c03882e70c222eda5bac3e707390b8617382e08c97192c0af4663809a11ac2ba8caa8c972f4c2fc8473054e01c4173861180ca0b82301c6b70c05183e00d80ae8bf32f2c5e8807105ee2c7a1d7c6c90c960922051c60f0d3a17da038cbd300e2011c051806500c62edc5d48b1f177217e42b885930b322f445ed8bd9040e11ac1d584f50a9a1ab4357869d0ca217dc30883ae8bf32ee402f8b87163e018c5d48065176e011c5e88b990002081c2f985f917b61ae434086630c661fec2008b75177f061c5df4bb980ca017c5c38b1f00c6011c5db8bb91752352e1008b98830f11cc0c34b99822606640008d230279028e5e980a300e11fee0898d848ad713dc2b240a38ad604040518bb70ad6011c5d48b1f179611b41518bd107520b5c33586b70be2040c5cc8395804e01ba051c56b008e018402e8bcb17522c7c5c38bd107520e5401380bd014601aa336c3a90cd9183622381828bc711941af82d4814717c435b860d0bf6194433985f30d72178c15182d701d20b4c20680a3001915ae5dc8bcb008e352c030805b01ee03d45db8bd10c562f6c6ba8bb9163e2e1c5e8862b17b611c42b584f717b2160407e8bd908da2ee45cc81f5004e07543fd8d491abf029468e466d854619b26a5cbcb17522c7c5dc82a3008e352c0008bb70bf6051c32886731aa22f6c5e883a905ae11945eb8d5f09bd352e2368d608cdb11b43368d2d840235fa038c071163d32ae2da84f50a9a32ac31a43a38ab608821cfc39f07a60e8a315c0590c5534ae2ad83b899db11c46a142cb854a0b2a336c4a105ad181605486050cd9335620a84dc990300d41c280bd056e03b433087658d6e1832324c407080208040a14217854a00f410b462b9af212842dac1130b69175e1d2841e8b93108421180208b730a8c1038d511afe12866b986708937013c037443b809a01ba202c6630d72134a15ac2a7088e00f41888217868e0b220f5c04b00dd061e225876480e32f4c0c38407080201c410b8bdb03d62edc15a804d0406126a1aec62b05cb1adc2f8800083d701c41728bcb17a200042fd86510cfe11d42b88431092a07ac64042e59a5a085e6ba8070842b153c2174155809e35e2038c40708020d740aa807108620d740aa8bd108e608540ad8bb9000217ec32886af17b615ec4fc89f7092e0c445df844117b2085c0fd8cbd17ba00ac153807307020b946764217880610042a585c317ba16cc2eb421588020d740aa8407042a01c65db804d00e1085600085f30d72198c08c843106ba055423982a713f227dc24b8311177e))) (q (ReplayFast.packedGroup 6 0x2f8c054846f004e2e5c02485f30be232e427087fb03c610042368c73189a11242cc8c6707a20b9c24b43d196d6009c0548d57186e0c4468241e38886076403486210249030e0618c6f172e02a423d86c9176a078c61b815b181a369c5b5844b009200a41e881d11b32074c5d285f118e60e5c0208d0d18ce0b2c1738311062a313462f83a906ae0b4a0f1c0c318de2e5c054847b02b630340ac8be307a22dac0158b970092030c6378c7500d617cc66b815917c611146b48b83018631bc0f184451b4d078e0e58b6b00562e5c02480c318de31d403585f319ae32e415b8d0f07020c9c6338d57174a00e40ac8be31a1205dc0f180dc98eb35fc5b546c9818631bc5cb80a908f6056c606815917c60f440e8840781fa2e921e8cb6b0052012403485f319ae363463985f11a1a04940908401088a05ec61b8b8306b6317c0e6820f9b3631d20e6cb6b00920b9c1888cbf1899030e054847b0186313403282e116d62e5c02481cd186e00ac03682230d2e083c63384370be632e415b8cc1074a2c7c5d283d1079233f42068d5d18e60e041508485080e059c01f81ed016e2e0c06e80770d91101e0e68c37015211ec0618c4d00ca0b845b5802b172e012403685f31972319c58f810317490f465b5804900da17dc33e83d10b06040c606420f839a02a423d80c3189a0194242831f199d07360618c4d00ca0734277830f18bd030e633846116d60be45cb80491b7a17cc2f882231972343434b82d7018630dc015843719fa0f0415b40c396d60be42308b97009236f42f88d0d0c0a2ed403082d506ae317c16b83a50be6335c15180c3181a055c1078be3022200a433b8dbb02ee2e0c01e83411b7e02ec07d40c396d62e5c02482f91b7a088c34b869b18e611842f88d0d05aa0d5c62f8605176a0b5c1d285f305461214113858302ce122420380c307220e341cb8ba5004e02dc0308b6b172e02a423d804915ce2b945c180770bca02ec1f284a309ba051407d40c395ce2b946dc833d066e030a6dfc5e500ea02726dec00116d536ee21c8d689b73116402182cc9b6f177c32a829e9b6b0094024806c9b67010c1654db180de17cc66b8d689b5f0c9c6874dad861e36a26c2c6971a87088c00040a98152350a69fc4451aad0d6e22583151b5102a65b580a9189a0d6c638c2f718cd0d6e63880a9189a11945b5804f06b630dc2258d8517f2066c69f814118be18cc18a82231b5201b40128b829b0b0d6c61b8c71015231342328b6b009e05645f18dad0052361462f4dad88960c546d48b8316d62f8c014806d0be6335c0bd8d690242110c0ad8c73181a07445d28dab8082320a6d4c03d0d390d6e63880a9189a11945b5802b06b634726d3c15917c5369666f8c369b472dac1848c669b07112c6b94bb988ce2ee2054cc71015235ec6c140a998e22dac5cb80a9181a368c2708d9d02b62fe26d1c0a9181a365c5b580491b3f17c40344d9796d600a40ae8be281532dac63880a91706365c011802900562f8c61b844d18ce367c2f8800105ce0c2434e8c5e9b3f2dac2708d0d1b3a367c5fc8c4d1b43019466f4d9781522e0c5b58c71009236642f985f119ae13846868d9d17f211d46cf8c4d1b2e056463a8be31b3636346394d9f9aaa178a6cec4670d1136360e98d8c9b3711242ca84969b2f31c41898d8389d2317a054cb6b18e20674024802500ee36642f8860301520d641af8d971b06317a6ccc06916d5365e5b5804918e20d7c626862900ca01a45fc85f108ce13843444d95844601a26c9c0630c5136461938d8f888a343a6bdc4731af5360623380251b013636221812499df11146774d8988ca00946c2c3551a39129e19084a699cb33941184d83862631326aacb6b1aaa0bbc01e8c369b03068c6a44d7f8606319a6bdc31303f135d66688c5f065634d46334d7386220b226b7c0251ad935565b582e705e60bbc6aa4d6d8092346c2f14d6b864e0dca6b4c02f02f6342201ac03503a204926b3c6470465359602a82010285358e13f8c9e81e703cc06245e7806e11146ab81d10cd2179c0924d4f82f6353a6abc385056d073627381cc9aab317c61b844b0d3935461d482f105ad350e6a18c6e9a9f11146848cb7056d350e2738c70839b2f54638416b8be617c466b84e1024a34240a0814304e607340b5828f0bbe18fc1054353809a0e521a6c34d07aa0d4a69fc46d00b2066c1aa86349a6b00d469a49f7834a11ec66340e7817a039a302c05713ed014e02985e3033a181269ec1bf03dd34e61cb82cc8ccb10f403b803102fe02343328d0e9a6b0e141594d318b2a33625e5c29904d11afe02886be8b2316445e54d2d89ee16242b44d13893e1a1a2bfc4350afe12225edc03117b5340e22082b68ce70664339488591460394442456b88e2162c2b54cff8802343a67bc39b07b60d2a47ac3a911e9320e1cb8c8293eb27cc4fa83e499df0cac6874ba980a22ea2675c463028133a62508cbc97b70cac6814bd988da066431ac63518212f5e22882c88d9302ec2f246bf99a611b40cc86348d5732a4682467381521aac0a046358ce618d40a042e389020b8a050c0a10bc91ae62278d828d6f11ac68940c3992a030a359c47f1a611ab60268d488d470be46a741278222049a335c4650cd519b602c866c8d3b0a945ed469b85ea2f5a348c0491751198e10186628d13) (q (ReplayFast.packedGroup 6 0xd446aa817d0e42365c6a583d907c60a941a8817d0e42365c4b18037054e259421f847b04a212c44bf87330b82366c1738d091236189c0278d4c9b2f05f421f82a7054a11ec12883d9005e0cbc52b84eb14c212c453a87330b82366c173892d1aff013c6d84d55854a35540bf8721065e27c40ac8d7589d629826aac95b02b2352e275896c8e33041c08487190e2e008268cc17d12b514be1f482810a5d3396044810e99c7051411c81648caf0aac15383b48c83190432b4cb186ea0e6a63fc1ed18fd14b6290852d085d32061f9881296d7093c125814716d531fe22b813898eb051c0af4c738472052c0af4c718536319e2ab85cc981b158c6064c5f828a2efc0d44c4d889a04e261bc29b0649303607c821e9627031c5894bf983d214ca2e2c4cf0b89076e0dc822b03b51a66287869897c7054469d4b838a162e0a5ebc2770a1e16ba5dac129038207ba048c095012200825d5c45105952e9625885b10adb15b41984b8383721a6613b86990b5d03161bc80c496d702b40d3467b8c3a19ea594c12903e12c561ba83b49627140c0f94ae780ba00823b2c099031d1ab623e82de8d3332c40ee465184ba062a19ac5090b5d09ce04482af04e6186419a427384e60224066810a8c33193c30c456d8ca21b122a6c6c30c9e0cca27cc04117ad12962278533084a12fa20ac145034d101e203841500b2015c5894415880e2ca402a8b14880f012c026804f17550e3602682f708da01bc68c82d6841f11146b440c19b1a074c67240bb809201a2054c3d10069028601c80dc811702a404580bb04923134050820f181a101c0608ce308de2dac03785f109c2129426e8415048a125a107c407071a030405480bb19c602842378b6b00de17cc66b8d8d041e31ca203c0a9011602ec1248c4d18e22daa1c6c0a9011602ec1248c4d16d631c40508be302ba30345b580a9011602ec1248c4d02b22fe423680c119c631d435685f1032a138468684f8818302a404580bb049231340508b6b004600a40158027004a365c5f18c37174a2e0c606811702b20a9403d8d5517f2319c3368bb500b631fa05dc0bb05ce36f205dc0a101760c44626808b16d617c4270838d0052009c0128d9717c62e945c18c0d02b201ec5fc8679176a016c0608ce0871b028405d8311189a17c427084a51a1a0c5462f8c6705ce338c045838d181a056c5fc846d197a354420344a599c6022c0548195034a2fe41c8c46d02810e3605080bb0be234342708311189a0b9c67180a908de022c26e84df084a128c252838d17c605642a68bf8871b028405d82270be6335c24a8493011602a45738ae5023e36340af8c731a060a642b68391071a0f922b6c5370a6206fc34c454d88da13e633c8cbd080f0b5c2038bb4817730dc5b5802b05ce338c04580bb17c611146d8854c817730dc05d8c4d16d600ac05082e719c6022c0ac815d18ea2fe460685f108da13846868d650282050c16b8bb5032a101e0fd83a50c1d02ee5b5802b01420b9c67180a908de022c153805f062631d46608c6718be17cc2f883a51972335c270876509f22f8c05d8bb50ada2e0c6ba84068adb02840ac8bf9022e2dac0158ce3011600ec03d802101822e940578d57032a10040a040bb81420574606815917f2045c5b5802b0542338c04586490402320468780ed174a0cac05d803f0ada2e0a27ccb6b0056319c1738d5d18e6028424a84930116111467781251aae0adc5c181cb174a0e0403d8537007210b427c802101820eda671c0a9014211bc0458b6b008e012c026804f176a2fe462681a519c6322a6a1c2f91b09340e02e89f6990707ec637c1950c1f016c30780fa814331bc050808a98eb01bc5b54b97805234846dd454d81622e0a1e8cd430c4d092602f8bd4839b361424441a1804e0e5468f8b1e81870e2468140a189de02d462f408b8142040c606808b16d62e5c02480c317f206846a58bb4834303f4050419f80ee04f4073c0a701c21792045c08b18ea30da045c08b18cd02fe2f884e10d21022e0458b8301ce31bc1ad8c5f1b4602fa073cb6b061a02fe6de80c317f22dac5cb85f109c202fc3488c6e817f17dc33e85f11a1a022c5c180a10082030c5fc8b97015211bc225835b18be368c6698c4d06220b2c1c082df074a0f3c2b88d048117028402080c317f22e5c5b5808b18de118c05f8c8318e610d4633830d0afa36d42a68488817f030c5fc8b6b011631bc2318b9705ce36d42f884e10092050c07380bf1819039e0618bf90142080407e8bb4817f040c050408b972e2dac01280c317f2012463380e7189a11b417b808b062a317c68d81cc811702846338b6b01ce313417b80c317f211b4151844b172e01dc0128041018e044c02482c9064e36d42f985f10bfe17942708d0d011a022c0a08cbd0c0a09e40cf81a1037602fc12440e788960284054846f00820c44165838f0c520b7c03183b68143030c5fc8b6b172e01245d2802707a2303403485f3014232e45da80e7080211b42318c4d18de018c6338da519fb009c1818d5681cf2e5c5b5804901862fe45d2802719f902862f8876509c217cc0898d65040202f4205813d0142039a67ec0690be213843fd46c983a204821e8cba507a21b246374cbf88b236ca364c0c317f22dac0138b9700922edc5d443d196d6009c5cb804900d2030c5fc8b6b02ba) (ReplayFast.packedGroup 6 0x216e027802309d6216c530804313fa048c4e0cd950c4d216e17786648daf1b5c2758a808daf11e466782e7061e1b5c05a84eb13291b5e3328d74880b348c6da43d1809a118c257432d85ce0c2c1248a8086530f446dd41f7800e13b42758a9a800f1bc40438023080a10fc6b48627044607dc429843f1ad2189c11186230c0205fc011832905ce01a40038049011a0cb442d4329887e35a431382230c4618040bf8db11b6a001c046832d0652264453c8311049107de202843f1ad2189c11186f1010e008c0848cd103ee36c46da804f009a263c6d38a1283ef1b5c21f8d690c4e088c01181f710a7013c03441f784a205fc131818f151a047c12883d904be0f7c53e830314ae01040fb89b3073a07641c388528daf10fc6b486270446188c300817f00461b5c4d6c08d000e01a2437c86f14f20c2453e486f85e60bdc54c46d7887e008c1288263031e0cb436b804110de0b9c18a83111b62013c53c486f865a10fc6b48627044605fc2958a99000202ec17b885b9322092453c452b864e173c23782510a6a366c2cc852b19e636f452981d113891b5e197843f08de0ca436b8d9b14e91b5e17383131b62013c52b44058de205fc043802304a2098c0c783e3020e0f641ef81091a9a36e4670803f089a04bc0ae835110de10141978a37141e013403485f109c216d453884f70b160e6c29b440588de09441ec885110b632ec6cd82e70dae26a44d7804d08091b5e3e483d907be1b5a42dc7c910a20f641ef86d710a2096412f89af135a27044368533045613dc10e885a938312544318303136d21be1ec83e306a209441ef85c1074236fc42887c910de21a428780cd138136fe1978a3714da26bc0ea8dbd896221626dcc17f00460944131818f07b20f7c4f6815f009a36f42e08a031b7e0c9c1978db913e21254020839d0b9d36fe23783e307b236fc6e083510a6a166c5034dc190de281c2cd886d0a6a142c284804510a2036c4344dbd889216646dc8dbd1b7f13b40384dbd88de14d424b89f105ce101621e84051a1d36e6237832f065a27c429a80709a9b1bc40ac8d4d1b6704246d3c1a5015d35360bf80870046261c05c80771a9a17cc2ff808d065e27c418a8d6a9a9b008c05d4665865e1992378c6f109ca251239fc92d0086248a378c26304b21cfc0d5808700461bc46a6843f09d613942768acd12e62a846bd8a89009e36c417b8ab89a9b1394500473f810e1bc42728a0112e6008c0918627044625141f183d907be042405d8721815e336a378c08704a2098c0c783e3020e0f641ef810919c200fc1a884e514d225cc4df832f02fe1f2409788510daf03341cd8868810f041c08480870e42045c67080210de21b5c0bf8db28daf0f641f1835104c609644b88add1a9a06a4511819b0e7e022436b4d4d82b2139c56446f184a2098c0c787210212041c1ec83e319c20d4404382590dde1bc44b88add14ca0cac54f8d4d0e32355605a81aa9a9b0674395c0b513311bc61288263031e0f641f18109020e1c846708351022e008408f808704b235540d486f08e43021c1288263031e041c12c81090e5634643778da7035606a408c8021054a1c846a64db389ca25ca6a6c9711a9a27fa6d3cd19020e042438c8da70de22b744ff819b144604646a680208de31c6408480af020e04246cc811900420a943784da78e3204244b9819d015e255268ccda71a3225c2395c08704a2098c0c783e3020e09641ec810906a20a9401081190352352c6cc87191b4e1cac4b84da782f605fc4ff4d999b3206740cc8a269b330f8c1ec83df1312066c66d4d4b821202ba395c95d12aa256c0cc817d0e31021e395825104c6063c6a581070212021c0be817f12b6045c6cc80209b4713b44b34d9982fe0a9c4b28109020e05f44ad8ce112c625746cc805908da246c01582ef095d366621384211aff098c12c8d06895f042405781951a91021e1288263031e352c395808707b20f8c1a884af0dde1c8605a83288e3f0a2c14f46ef820e042438f872100410ca6377832d0652258a377c967065e296a257c263020e096408481a70e321bc401087230dde12bc38f46f18e4a1c8437884af814a26341978954810f1cac1288263031e352c1f1810707b204241528ce10042108c3918d991b660d3c38f8da505ce1b44257836512ce24d40388a79010e35fa6ccc25104c6063c0848107054a008420d8d4b07c60f64164834f0212041c15280210852108c6cbc26304b2137405a81a68e570944131818f1a96041c12c810912e2288c6cc8021022e106c211842913fe05ec6d18a651b4a2a143918da70e3a0b446cb872b0c5a335c6dd8d691592110c24b8ae109b2155c2ca85cc9b4f045c1288263031e0f8c1ec8da70e3e0d3c6d9c31502c1369e08b8161062a0d9454f4da5999e0c440b04da384a2098c0c78a23022e27fc4b8817b07c60f64156820f06a2187c38f84e106562a7c6cb8a8519a205826cbc10908da01646cb4d9984a2098c0c78d4b12e2288c1538a8500b211b41528a65006204244a082ef00da17c42708d978ff635f60a08d7d1331352e0838109023211ec01082a5054e109c6a5897114ca2a140188d4d13fe055c0ac8a4712822b24182804f08c210dc03682230d2e12242bc84d915d2171c5724d4d854a29942228031054e2a144a082ef1afd352e1ec83e3054a)))) (q (q (ReplayFast.packedGroup 6 0xc1452e4bf992620bb449642fd80e60bf449a830712710bf6084810700e60bf46708a0505ce0c2c17c89671aa601c453c8dbb0492189c4c88af9844602ea17ec2fd060a0c2c52d42fd926a0bf44964a0580e628141868af883f3139c53441cd84c6096408480af199207e2039c1cd00e62be62738ab88a93139c54441cd800e01cc2a48bf919b23534084810719c2297421b848514fa11e45ea861115f22b04520845f0af207326a6c49f08a6045c12c8a7d054e11e42178cc109b215742e64cd980e62fe4084810719c229742a4807319b22fe44b48025009e01b42f98cb9059e04240838ce1090a10dc687832706360dca5fcc07317f225a24e2c45113892fe62a4807317f227ea676c4fb02c1336603984ef1531324e0ca8d4a97f32e5c273804d00922ae450d8db31325293605a8934940b139c4a246a980ee0d7c029454980e624e222ec4770c210ca6277893480e7001c131810704a2042422e8073123624b42288ce10312248c6dd84e719ae251434a849f065215f44a489510b661302194c109020e338449184391a8213bc4988a05126901ce00380730652258c6c284e709de29a452d8a75093e29342f88d0d0d522fe452b84791982184426c83a514e2170c22f85490e7d2fe623081550d362bec5388a6d074a34b257cc00708a6045c24f810707b2097c1ef81090fae0c6c0108479007e10bc308839b0a02165c2e74a4d9b6a02d44c64329800e098c0838251021233840c483291b0a04240838ce112b610e42738d4109de25cc4b28967140b0c3c5ea4329865204240838ce108a2139c2778a0100e2271619f818280e7001c131810704a204242b885830afa15dc57c8ce1031227140398977149a280c5cb84e7009a01245768a2b133e08444fb49c592f628145cb84e7009a01245788a2f1b662682039c109020e33841528bf900e625fc5038b9709ce01344e24bf98212041c6708bf912fe0ca45034bf98b661144152810702121304262842919252be61ec83df146e29b453a8bf914e1117600382ad08ba15c42c1857d0aee2be41ec83df125225244a8894d17f3113c03984f70b662fe41cd4aff95fe11ec23b8a2e95ff2bc423f8a2695f3001c22e8001005615dc2be84370be632e415b84e707822bfc22d846108c600ac21b82b7070221441538af895ff139c01584370be632e415b838119b217c46868afb15fe214266ccaf115ea01cc5764aff88f2127c15384e70be213842f98cb9086e2be4348804d028206546a584db1346171c4d04afb809e0b5a527ca49149e1844529445d886e041c22e848903261a5434b8cb919ae088c000891b123e00c410782b71aba248c1c08949007e1e2e0f680dc88bb116c22e845f0f1617cc57f800115f51e2e65c878a95ff00044a2478b88c6118422f845d08b610dc242878b15f2251457dc94d0c22254257cc02b1b16343c15b8327070217e62fc8aed15f2184457d45f9889e271457885f915fd271622784f700e62bd4519885b893e3492428ca91152a01cc546478b854e1f5c3c5893115222a546c5858915191f5e15282a7063514ae228852a8e7f117c2bb84888b9f16cc131825119b213242e4c135031114ae19f82c887a3041c08485c8810f14941ce4007800e2504003825104c6063c043852b14ca25c4011873f13fe00fc2e78ac9060a1f5c1e884e715b90f466a581a507a2288a3ebc00704a2098c0c780870a56299401189710e7e27fc01f85cf15920c144de89990092068455a45cf94ca173c17382ef0c522a122e7ca650e7e27fc2e785f30be232e4270885b0fae2a14428886d821211b43448d7c8faf26f453283d907be2ad41cd8d35070a0cac54f831310ca02243eb485b809a21460ac8a228e7f083c313822310a22b2439f8a85009e0bbc0364851841e189c11183051b6a01b42738999009a2b746a581a514451cfe10786270cce088c5cc8db519de26646bd8a9e8a57008c02180411a3227fc4a089bd0a56173e2e78ab48de3012c03445cf800202ec17b8309061a26645428a9f1af62b22295c9710be617c466b8d0d1a1236ec364840108862b245238ae10b322ad42958187150914ae02782f702aa0b5c5728239074a33b2197c25104be1f2443480cd10a208fc0f7400784a2098c0c780870de2001c48d817f087a216c4e2832f0e7e24b4020886d064e0f641ef85cf0a560e724e2c0070de2021c1288263031e246c21e885b17aa24c449c817f0046271439f81230c46180458f80b512392c7e03b808c938b0f8c1ec82ad05d60d44431485b800e246c21e83e307b22714156832f06a2216a4e2c92d062a21b6275893c90b70b9c043800704a2098c0c7891b087a24e40bf80b5123a19943e4825104be1cfc496811f0082247c1608869019a21440f7824310d60f24436443d89da24d2003c6f1010e008c003843d12ca11e44e2896d08662c7c42d8627199e088c1738000963f008c083810919c200fc4b18957060a25a458f8cf3875619a24e2c007087a25946688da2887b001c043843d05ee25a221ec023009e01b42f98cb919ae10f44ad843f10b510f6083810919c200fc4b18957087a33f44b4485b9a3234244ad46d7809e042405781a512ba07de23684ae800f1bc40438023000e07dc36b804f10b613ac4ca8d4b032a069450f846d028212bc31682ef19ae2984091804313f9) (q (ReplayFast.packedGroup 6 0x287c0888a6119c20582088c04d004a0cac17f806d0be617c465c84e11a1e1004344814119262652018c07308ba00c44b68acd127a009408881270426287c0268bb90c5a18cc66b822300da0b9c0e6899503e60f44020803f14c2083c4fe4213854e041c084811909020084020803f14c227f41078627044607cc05a899483e70b846da4127822201cc018893d08ba041c084812703e6338467641f380e600c449e811108ba049c0e6896d132a2b3453081f309f6287a0f9c0491b0206f61818ab0824f26e41ec83df061e0e6c4b682e7061e29845588385024e27f40128007000217cc2fb8cb90cfa030c69a8ad1064e06f40bb84c50b662b620dec109020e0a9c08b802115620b9c56681bd1a9626540ce812b109106f6003826304b206a42408cc1074a2b641e785710b9d049e0128d4e822301cc018845d04c609645408d5500e600c449e845d159a25b40848ab105ee1aa40578994810f25745138a130d522622018c45d016a098c12c81ab0212041c12880310312045c0958159004236643a083ef0e8502160d48d4a808b009401589628063117413182591aaa01146a5845d000e0214018837119a2021c17e81bc810f06cc0d8885f0fc61344052899a808b001c0428447020e04242618427085200840228007098a0f6412880870b7a042408384470986109c214802100461074042803108ba0d84254826304b2097c1ef811102b200fc09781a90742049c24b858f016a08746cc81bd03e6210c448887d112609cc3e541f3836a211c420883f109208a41578a36837b21140da888e824f0b9c1898d4b000217cc65c81bd12c6049c4bb41bd837a049c5348a571ade26320deca8d15da35bc4cf41278186362c4db4111800e021c0848107088e130c21384290042008c042803102220b9c09389f113f6280c0008d1f1b1504461288087000e02140848107088e130c2138429004213141ec85bd083a11741318259092e057c2c780b503560442093c313024e00042f98cd71b1a29b41078976810f02d4043412792c228ec51b89ef009e03ee2228db0810f021c189845d04b2001c26285b3064a042408384470986109c2148021083a109404283d907be125407d85670ad61acc1da821302be00fc0978cb10a6d03ee131845d04b206ac0438313000e042408384470986109c2148021083a021412f83df076603ec022c15d0206011207dc111043a057c07d803f0209044612c825f02b2331c0888044810f001c26285b30212041c22384c3084e10a40108023083a021422e826304b2097c24b858b0b32021c0ac8045016a06ac663811181fa087a043c007010a00c422e80b502222bc4513899b08d6021a088ca3308ce268c043c0490d1218cc1118cd105fa01b2042c44707b20f7c19f831509f20b1c26184c5083a021c29a403188ba251448d826304b200c449281a908ce352c48e807700a219cc1af8cd1126100c622e8007088e246c04284c50982126408481070852109c0108111125a00c40848107000e111c2608429084e00842128159008a25442ca86b901b614ca018c3270062352c0ac891d124601dc0bd84451ad234040464111925a25141318259024e044448e81ab033a06f2088c3271af624c4232815b02b224a44a4844100620a84128825f124607c4088817b03a635a442c861f0c4e1a343338507057106f64a4825104be05640ad8923125207c40bd81d3107d049e496894908822514131825104b20f6412f83df124a06a40cd8d4b123a0144093803f02ba247c1d081f3037a24a2093c925124635a432e8bb8810b24b44a2826304b202140ac81a902ba0564492819b12a216cc4948117125a0f641ef8949024e00fc097891f074206f61c481d510fd049e083810900421c640da8736810b25142238923140a0c9c2618499010a111c4918a05064e130c24c844502f604442d580310542094412f820f0c3e056c49489510b6606f44a481f10d1a074c232812712620abc189884e837b24a4491825104be16cc4a481f109ea074c4a6858f10ae160449c4085924611140bd8111054225141318259124a06a40cd8467041e1f843e2861f0c46057c04284e10d1a18e411381b702da04fc0de828b04de36da502ca05041d29f62cd85990b792816222817b0062188c31386010cce2c7c687891d1af62814498445d800e127c22e8c7f14f93536014802512b531fe2238183098211bc128825907b213641b884970ba616f42c585cc94fb001c22e89c500e625b449e8a61004a29f44fe820f088a189c1118c7f1b6236d402689951b66287a63fc2e705de2f545404a7d927a29f422981831a9a31fc0248db3132931fe2298183064e2714530806d0be632e4687844115a231fc4dc8d35156131fe01f8c7e9a9b287c1b8804d17aa01b454085f1016a11b45fcc4e10d12265222ec00700e6098c128818908ba2fe44b68a7d004a353423b861115b135365588109020e045c56a8cd915020a9c6664cd9809e346c0aa4bf9800e0944131818902b2127c2378d9688bb01cc003825104c6062453e893d19a211740ac892488bb24c449c815d125218ac4a6845d12a129f6084810719c20b9c5ea82fd126224b4502c2eb12710bf617e82ef060629f217eca5705ee2972039c00704c6041c128810900e6281417e8bf919c206244e24bf985ce2f545fc8cc9861a) (ReplayFast.packedGroup 6 0x20c1f1810707b204240888121124633841a582e108de045c2238135093e12fc12f83df06d225442d986110a021e4c2174135926204240838ce1125a0ba418b88f282430944131811f0312044448d817b000e01cc01880db0106111c1f18107026a247c0db849f08de18342608d0b058e01040908cf901ba09ce11f815e836f24c40838109128a0d5443387230e4a192c685413585c20944131811f0312246c0bd800700e600c406d8083088e0f8c0838109093e11bc30684c11a160b1c152812119f20af449c80210e4e0e1c4a885b31291048612883d9092e29f40af41118062036c437803100e6036c041811112ca013c08381090242256c670804512c601b42f98cb91a1e13a420089731a3a0d5c36b89548243013c003844704c6094408f8029031201b42f985f1197234346c7896309d225cc24f860d09820b1c4ae8cd308da12bc4aa411180e600c406d8083000e0f8c131825107b2009409a811f03e60624088834b14ae18346c48a68822300c4088813504a2098c08f818901b604843e486ef10c602e402082c110d20cbc0db89b282430a941288263023e0624018800700e6036c041844707c6041c08481210042046421486d10e3a057c05c8cf90e4e13041398103036d09ce0128a13152a01342d98db108862a32090c25104c6047c0c480250062036c02082bd058a1f1c43280b9036e26cc06680010c4204820dbc0250212013c6c48db100da10042f98cd7024202bc25780cd135226fc0a289f6826b00c403980db0106001c1f1826304a20f641ef81b7031227d40278025088e36240368a010be2127c3068d0d0982342c1638134836f04440128031000e01cc06d808307c6041c1ec810919c20d2c139815902ba284c51d804d00da17cc2f885f50bfe138431c8b1f177206da139c025009e346c02783e300620f64084810719c20d2c088802500e6036c041800704e601b46c485f30bea17fc31c8b1f036f056408b810702120b8c24f846f0c1a13740958129032a00843a681b70f0208bc24a879484e7009413942e387c6098c12c83d907be04240d4872084e7013c0ac815d1416334c23684af131504d602782e2822300042f88d0d09c217cc0bd8177004a00c4003807301b6020c2238111026a36241398a01093e18342608d0b058e0b8e4f68cd308da12bc4c342c7854a11bc083825107b2097c1ef81090232349401082bd058e125a139cd89197205dc01283e3020e0f641ef810919c20d2c3068a691a1e100468e835719b612bc0ac8a26826b05ec0bb83e3020e0f6408489f319c20d2c306812795122ee40ac8a12822300c403980db0106013c0268a1302b227ca064c02500d5020e1f1810707b204244b6893d15362a0401282f30546013c088812702f627f408b8ce106960c6453087d50efe1e040418021007e26e42698cb90bca0324159412792da24f454d8a810222013c179802507c6041c1ec8109024e27f408b8ce106960c6453087d510c61e04010803f026a26e445c80cd00d6347c15941278222013c1798025021236240368db1159a17cc20085ff163e265425780af034a287a088c04f05e6009408381090656298467089fd1b6210041b28d1c81b700c403980db153604442748acc822300c403980db127a2a6c4b68109020e0a9c08881190042008c00383e307b2049c1a58a6103e627f424f8453093107ce17f8272824f001c24f8109020e0a9c0888119004200c4131825108a233840c484c3057a049a06dc109020e0a9c0888119004200c4003826304a2097c1ef844701b6127c69281590312130c2608d0b057a061c17185510a36140206dc11102b62e6406d41cd839a297417f8a98839b0c0c1848a5a81b700c406d8aad09d22bd206dc42507c600c41ec8cdf0696042408382a7022204640108023000e0f7c0e6896312d200042f98cb91aba25dc2ca85b30b9e129406d839a839b109466f81110062073452d80010be6335c107815900e10736018842507c60f6466f834b0212041c1538111023200840118007039a28dc00085f319ae05641318251031227c42628d8d0b6629b20e6c1cd09d22ae20e6c32b004613a400085f3197233bc69a8a01007e26fa088c0310222001c22382a707c6041c1ec810903e6127c0e6811719c200841a584998256130a0e6c007022207cc24f8031088e0f8c131825107b206240e6834b098507ce0f984258062107649a82e189d225120f9c0310222001c22382a707c6098c083825107b204240f9895d009a109420e834b008a01b42f884e117720b844b9441d884a07cc4ae804d0222041c0848ce1062210746a6897308bb01b46918bb8884b07cc4ae803112ce041c08482e705fe258c670841d1a9a084c4b941f382222e640f9441d8062049a1e8c0411369084e0268bb7177107ce0188111000e111c15383e304c6041c12883d9021207cc1a5821305c3127c2618189022e3332163c51b0a02163c2de4213804a0a9c08381090426045c010803f058e013403685f30be232e42708bb9154229a44df832b1a6a2ae2163c2130212041c1538117004200fc50b8a0f13520cac00085f3197234d450d4213804a084c50b8a0f13da09ce1078cb719dd084e012804d00da17cc2f88cd709c22ee4500820f14d107ce66f8110839b0c44093c249017104460188073020e04244b6893d1536))) (q (ReplayFast.packedGroup 6 0x25041818ab4830f066410080bb1a4604f2053c00700e602dc54f4073858e26644a0804900e627fc01480a700da061c2f985f1148e335c6868d8d15c207cc54283571a3a178c169846915ba0e945728d2d15d107ce0398941014e07cc4b8818709a600f415284fb02bd061e27c8187150913ee083810902320194010418789a613bc5648ae90b36061a27cc07313fe00a41638999009201b42f88d0d06ae2f6468e85e305a6288c2348add074a2b9457482110b21134e03989ff14ca111401b836107b20f8c1a482c7133207cc4b8810912820bfc024806d093217cc0bb8cb9013a00e44de8cfd1569126622280371a423422039c1f312e2041c08481170076126451184d309f233840108a65054e2a1402c846d00e6250401584ae80e707cc4b881090076041c27c811700420a9c54284991446098c12c8999034e01ca27cc4f90a0e278a27cc4f90932037c16384fb1331141e27c8a8509a61264511805b0d7e266227dc09f00cd13e602384d30932288c02f8063128226644f184f914ca00ac0cc84ef00da2b242f884e1027a08040ae8a4689f3018c02f84d3093213e42778ac889f3278c4cc8a2304c6096412f831102ba069c523821b0332080444144d3814e250224cc9410932041c08482f305fe2a14532806519c1126624c804700ba01944cc8941150a0d5c0ac8ac908c234ba24cc1f312e200ec08b8361020e04246708021054e2a14163899906ae1e0c0ac8318858f07cc058897083e702042698999093213e40f9894109a626641b0808109f62b24003804d0276017c02d815d058d13ee4a08025009a01b42f98cb903e6134c4cc836107c60f64040834f020e04242428bdb14ca33845ee805f063907ce4a089ff03e62b2418584fb144601345cb44fb89a62664040805d000d07ce2698999010207cc27cca2300ba00c20f9c9ff03e6299427c84999282020424c44f992820134225802509a626641b083e307b202041a7806d0be2138468684f9087a0b2227cc311150a2ad42368cbd1aa20b5c0a081fb13c60e9463741f3928200940f944d3813e0d8404080b889330d841f183d9069e0bcc18582ff150a2b24532844b1ae610f60078006881717c40cc800c814f0c2455a400d8226180c2708141027a029c20580e10019109602f8d4a865b0bcc196441d95422ee450b43d195120e364f28a27057a2ae21aac27d0b610d2e195835906ae2a22195c3e307b20f7c4c88cdb06aa263a163ca2313c62a145238a9f08da0bcc6b04225858e247411280b5087a2502112c32b00620b1c48e805f12620174492846d00b62484023826304b2111c1a589450352066c112895108e2163c24b82e712722ee4250860486970cac01882c7069624721b4c6110b7d0d2e24f846f015a1372195c2c7123a24f42778a4c844b2484492893104b2097c1ef894d044a0eec1d68207110d0b1e01882c71262019412c809f04c6069c03183df065611cc1a5894101720c4c272894512a2137c16f85c7076d0d2e1638931065611cc018806504b2027c13181a706960c4c279841c86970cac22382c7126211cc0188063092e11cc1ef82df12a2163c1db432f88f213ca195c32900620b1c4988065124a24f45d4862d197205940b08263001e0944081823f1272247c32f892d061e32ac5ee833f031d0ca6194893c858f24e404f80b900620cac492806112420ea41ef82cf076a246c1318251058e06540ce894505c6063c4a0817f0fd2029443842e388f613ca163c031065624940a3803100c224841d483df059e0ed4163894506be228a163c47b058e24f427984eb12810b1e23d83df059e00c403083b512420ea4451892107520f7c16783b512360b8c16388988657027c018813b04b2098c0d3819908da246c03b80470ff619cc319835706be19c449a894505c635e44a684df0b8e2542171c2cf1236098c12883df05ea0bac168893d125a11bc26f853509e6063c4a0817f10960b862ab83b2858f0c5449684f30cca2502160c2f70cd90af61d4838c83ef009c0818956836f139c4b9413587c60f641ef896502f627d2088c9950332287a07dc9ed0332261a06dc49f1a2102164f68ba913f9020e1318259010901ce1ab81990e8100c61318259021200c409a8073035202bc05c40738062044449a80db14f2013c0db896700e6020c0838109023207dc038817b02b628fc16082bd00420a9452d82ef01f50af602782bd00820bbc52d42c1947e26d44e086c8857b05ec0368db10be6111466b8a5b0d920f420fbc03100e6036c0ac8082826b04d4003849f00e600c406d808308de1374088893514f2013c0db826304b20af40d381f7142d0af600380730062036c041826304a20af40ac8188857b127c223860d09820b1c68541358062036c088886f1269048652b804f06aa0d5c534898d093e11bc26e81a503ee283a088c111024206dc1b28134836f041c0848d4d19c2011209ac12101b604d44b282f30062347423289730dae02e209ac0730062036c0418111065604d4193800704c6041c128810909d20db4534860d0312045c3ce8ccc826b0484012803102220c9c03980db0106001c131810704a2042467081890c1a13a41b58a011512013c68e84011b610486088832700e600c406d8083000e098c08382510212246c195892d19c2062430682e08223001c039803101b6) (q (ReplayFast.packedGroup 6 0x29e2033c00d026a019c1088a8089f30c2c28d85be8617096412f83df0a0216cc2e64211931e2594003814f1b6a17c42708ba9142600c427c8548829f0c2c53c82e7060a05ac52b4067826a0034018804700ce0be4230856b00c21604012806d1a3a17cc2f882231972343434b8211029e139c4cd414f80c2261426584ef029d08460188061000e0d5c1af814f09f227920a7c461008e0b5c1d2813b000e114c00b801904a20f64340860515fe16641088ab914ba2b0424f833f029d084609d8aff08c2001c52d8aa11552127c3438aa50afe28fc10885911559166609d8aff08c2001c00c84371a1e0adc19383810b32055c527459995fe001c2bf85f88b03118417c8959000217c4686860512d115ae23082f90062011c003826304b2069c2b5802512aa2574348866b0c6625cc338849f05ae01cc4b483a712f515ae12c8263034e00c417c8047000e0f8c1ec83df00da17c4270856b13122ee466d8581134211dc28d89a28b0333644c9456b85f200c4023806d0be23434270825904c6069c2f182f9000e2ea4043849f09ba2bfc66c8a1a8a6b10dc68740678062011c4b68995004a102c03685f109c2019c4ef8061143e141e236868880cf26544b68031001a037c28380668a37127c2e384da8a0f001c20586a9159a13e623d849f03d3051c26e414f86d212fa09ac00d0062011c003826304b2353421e806d0be6335c09a814f028e069a09aca81026a19dc4f9414f806205840a780471a9a001c006843d00da17c468684f903d210145cb81b689f300c40b0814f00c2011c6a68007001a10f403685f11a1a17cc66b801713fa25b44ca89df041e36c4354868114c2110c5668ad509a7344c568443d9a4e102c540830b060a29e452b89c50a91102e17c82f7156110164c385e314010dfe1af8d1c8547158c1dd400d80620194006816083430c3c295400d84b200c402f826300ca069c0318047000e0594151832f001a06844cd84e7132906860d085f109c20b1c3488d9d15990b1e50f84e7144d0446187816a801b001c173816b008a0b1c0068305141e2744348863304461bc2006c2c7008a25b44ef8a1f02220032163c995060a2632151c03103ef017c05c400d80ee00320f9c99113b2259c50b81a1004a01dc20541e989e6001a0d0c06d1b6a07da0b5c33f17b9038e22882a513f60c3408c83e3020e0f641ef8109008213ec01089f500c211844e483a90c0a19bc33e80e317560b3419f831c81c70e041cb83cf0afa280a06ec8850fdd029e12883d9098a130c22785bc814b041c084842708520082039c47709b9001e4a08ab5000e2a1402780a714ca01cc4ff8037014a0b9c1ef80dd13c60ed403780a5000e029c18d8a8514ca01cc4ff8445006e0b9c12883d90be617c465c8d0d1b160adc0aa860515c20e045728465089213dc2c5856b15ba14c42e38cba81bb001c542804f014e299403989ff088a00dc05282e701fa26f46ab8d1f0729001e0538a6500e627fc01b80a505ce001c03780e3137a01cc4ff80a5014e2994222803705ce041c2f98cb919ae0adc092838103960374050843c800f038c4de82a7008e013451184fb0072001a071c07313fe029455a80a714ca111401b82e719e6355a039c073001e00ec0034073814e299405282e700e62a7c0718ac90626250455a8a850056013c0ac806f144617c416384e110d9038e4a080a714ca10dc08b80a505ce041c084802b01c62a141538021156a011c0d089bd00de17cc65c82b71b160e043c58ae081c70294053804f08c2299401582e701c301b468e85f11a1a0fd457d40a780e62a7c05380b712e1029e0398a9f014a250455a80a713fe04240838ce1004a0c3c542804f062a2b2423082e700de17c4686860513c6016c0308999080a288a053c941004a029c4de804100e62a7c0528941004a0c545648439061e2a1455a80e115c215f435140e1814e26f40398a9f014a250418a8ac908722ad41878a85020e0e5c06e81e9148e160c35140a780e62a7c0528941062a2b2421c830f150a013c2308ab505ce0e5435185f10afa160c2bb8d0d15c2291c5728afb0c0a0e940b5837f1445029605380a501c6266402f80e081c7029405380e313c6018c07040e383e62994053800f00e62a7c0718941005200944ff897108b21a72071c0e3144607cc53280a7008e003c0398a9f12820a8c4b8840d80ee066400642a386b61a7422c8160801b00346cf40e3814a029c03280e1950a250417b8ab4814b029c0398a9f04c609444a084d300ba01940308999150a278c05b818f12e200946da80770be617c46868147014a1fb43f281af1015029615180470296051c05285e5081a357c39c40a581c2038c44180a505a5134e0398a9f0e56288c4a080a709a6278c0318a8508da10160398a9f016e25c4202868889a7288c4a080a7008e01cc54f80b712e206640128db500ee00342f841f3814e134c4a0802b00ca2a140f98047001e098c128810900da17cc65c8cd709f210042308d0f15920c9c0ac89ff0316342404e8d1889f3029c2698065150a07cc4a0802b008e01b42f88d0d00c2278c3028ab489a707cc05389410056134c5118941150a0b1c55a44d39446250401581f3014e011c0398a9f00be018c4cc89e3033201b42f880b7001a01dc4b842c7808e11b415e89e300b626646a3868883e7) (ReplayFast.packedGroup 6 0x8c513808308ca0dfc4c440c380ca003c018803d001a001c09d804d05fa030c0418d9901c617c42708bb9028211b454440e3804601ba061c00f006200440098447014f127c237842f012f029c04b40a988da18d2053c49f0022004c04dc25107b21364039c3690615019e026813b00da17c42708d0d177210746698a8880cb003c018800d000e019409d8067009a11cc01d8039007a008c008800f0026001c22381cd00e6026c4d3806d093217cc2f88177197213846c78bb9064e18344df409b807a0734026803b0046001c1ca85f30be232e42708bb9013633f468789fb15720c9c24c81770c19026e01d8007080211140a08a01032a0044009844704a20f6424f842f09b613e404bc4bf01361302039c1cd009a001c4d789f1072a084c0f185f114d229b4270849f085e13dc538846b0d1212bc4c64065801a003c668800d001e00c401d806500e600f4011809702b6029c00085f31972335c0548a371a7e27ba054c00f006200f401c803b04a2097c0f783df07b20e6c0118007015227c40618d3514060c9c50385950b661292054c007006a1b246c6817714da34c453a40a794ba27ec520809f888a02a201ac4450069025e032800f006200ec01c89a7007a26bc22289b50046003400380010be632e466b8d8f1a120c9c0bb860d001e00c401c84e9137d01ce032800f006200ec01c803d0046283c4d489ed088a00042f98cb91aae286a033c473001e00c401d84470626125c122815e80cb003c5cc800d800e003403282e7042e3324032800d000e0b9c10b81bd14c10196006806500ce298401580a7143e027c540809708da0134036807317f217c204bc065014e287c026800d00ce29840158007012e01b44fe85f308a6061409c8cb902ca07940f389b901862b4204fc065014e287c026800d00ce298401580070212027c007805f012e265403689fd0be617c40c28cb909c202743fd80e1864e33fa04fc2a700ca00340838109013e27f408b803b0041027e00680a700ca287c026806714c200ac03685f31972111404b8039013e26e2053c065001a019c53080a7054e13ec01c803b137227f42228001156217cc65c8cfc814f019c530802b000e0424540804f014e27f40c2803b013a0c9c1a1806d153617cc65c8d0f016210044ca80bf86ae3472053c04f00ce298404b803913721114027802b00da17cc65c809f9aae2ac204bc06714c20216222802b021201b424c85f302ee32e46d7809c80cf001c0838109054a00f41a38217013a05dc0c289fd0052019c50f811909f60084540804700ba0184036899513be17cc2f88cd71a1a34242f1868108862b3456a8aff09a5019e014804d00da17cc2f88cd709c234242008689028226540ca80b3084a0c72032c00d000e042404282a709de0194011802b0052009c27d832d012e0274033835c80cb13bc042800d000e029c032809f04220194003832d054e13ec6d9803d007200ec4c689af13e2012403685f303c6335c0c18a6c813f003404280a7054e027c27d803d03f1019e2288dac80cb001c007804700ca017c03381a100da283c05f898c814f13bc042800d000e098c12c8109014e0384007804700be069c0338343065e02740bb818500da126407d80e280cf019c50b40e1814e13bc042800d000e0384108c2c7142e013410842c784c6096419780b3034d0846231821080cf019c4c84211800e098c12c832f095e069a070c0a7013f13bc006809f1b320384024806d01c717c42708ceb058d029e0068085054e13ec01d80390902019421b84ef000e361407189a7136a139c1a189bf093e36cc4c189b700921cfc24c89c302ee184405340e3810a0a9c27d800d007613bc00380010be632e466b843d0186197c071800713f62af40c1c677089e05dc0c140e3854e13ec01d826304b2027c0d58c8b0472059a04fc09f01c3139c1f183d907be336c0598aa0812f27c44d78453030a04e40f28164810b00340038211012e008c0158029004e053c277800702120cb41e8809d030a27c44d38451059a0e5c4fd80e31406021468b869a812f13bc04b80e1087110f61938535065910e6003810914f20d0c059809d131e05dc0c2804913e601b4310867688170124058898e812f001c24f8095012e00ec01c803d081617cc000440b800e335c20589af13e210e409284c303b2113c536440b9972001c07089b301862a3422784c284230034108854901c3013c23080e087a30cb408481b7013a02cc1aec18500e10cb61a1834714b508460038023005600a42738210829f0f8c1ec83df021227d40a78a5684230424534814f140106de084898d130e053e1a38135830a0272039c04d001e008c2574067817e01b2006c03100ce017403982c70062019c02e8073000e003409a814f042200940db42118062011c03685f109c233ac0cd803100ba016c1e8414f8062011c4b68a1f159a009422e4135887a102c0a78a8080e7019c05a8007093e00c4033805b00ba003409a8211065a2a0450f89df0b7201cc56a432d801a019c09a835d001a019c09a8211000e127c018805b00ba01cc1968a1313aa3514548432d8062019c02d805d09de285c4ec85b915510846018805d008e06541088a8114260d7467542118062011c108896d143e00942368d48842300c402384ef12ce285c0128d4719d504d61968a9b05f2))))) (q (q (q (ReplayFast.packedGroup 6 0x51c023888480bf24e449a82f1059e0f7c156831702b624a42f3891f01fa24841da88f480a700040068328808f06540ce8199128a0b8c4924045800202c41124035813212fa018c0590151003600080b70449000e01b84451a11000600380350002000c00682fd00ca21ba001c0030062017c05c82a7006a13ec003800d000201940228a0f0606286a022c00d00020a9c01a84fb000600c4031805f000e096413181a701060194022844708e60b9c24b8053008e0f7c0338593076e0b7a033c0670606084c534406793b6061c52040539312084c4cd400380020b9c0038217016e0732000c035000e00342238263020e09640848003008a0004153847309f60c4c6bd81a7092e0cbc6cc873b0042011c03180b704b2098c0d38d990e721cf412f806d0be617c4270860300a62ee44ae8989139628cc053859b0436220a029c3e307b20f7c4b98a2719b6067c4f24001800e003401a8003008a0194000844714ae014c0188019002e011c03685f30be232e4270806700ba284c5dc8a89093e11bc26c842f09ba01cc0ca84bf01c20502033c00107b20f8c1ef8007001a00d4001806514ae014c4b280450062011c03685f319ae083c4fa85f109c2027c0934053800e04241a180b3013a263c0c28049010a27ca001c00100ce29e400180670002001c0068053010e05644f98475023200d4223849f012e295c1528347085e026c25f409788160212043c00100ce014c01a8007001a0424509804d010e047c0c2814f02ba02740158a3b064e01b42f985f1197213841598d0f0b6a0e042208850810f019c0008a13009a014c003800d13e600a403685f109c22ee4544849f08de02c46bf406780a602c4153803509f6019c02680491311019e12c82a7006a13ec13181a70212041c0438021022e0294029800d000e0ad423984dd00cd021e029800d000e0ad4153803509f6098c12c8109008e018c02f81a701063664033818502ba02741938097005601b42f985f1197213841598d0f010e0e042008d31028228ca04bc9d1141e29a451b84671ac1021e0158d0f080211040a08a2a810711cc279406780ce13a452d841d0056351a033c109140229a4014849900da05dc2f9809d19723642029c03103ee00d4000803100ce014c02380170032001c006844712ca009403685f109c202e402e8a1317722a2424f846f012d019e023801914f2259c27d806300be009450b89d903e626440c38a3e80a700c402981f70062000400680070106000a029cd0b0062011c000800d000e0c444b2802500da17c4270800308de027c02e805b1426275454a86111b0e2a42001c4e91511000601a800d000e013c0338025008a000c4b38969000217c46868d7912f611c427489730c2225fa001c007001a00d40338045005200ac0018447010e01c44f882a5068e02c40db86bf06ae014c4f68a01023211d424f809789b212fc039842e810f001c006803500ce00ac084818502b202741a3832d141e1afc058898c808b00a4015810900ca01144f883430269019e0278035001a001c0848087017e019c0328343016602740bb818500da17c46868405093226342f18a6880cf02fc043804f059e00d4006806702b202c403685f11a1a101404b832b0696178c5504097809e01b42f98cb9000e042468e80fb08ca05dc04e8327068e363c53440678162025c1678d1d06560d2c0338a16817f021c003800d088e127c23780bf097e13041938343068e05dc0c28121000e0d1c1a1846f093e13740ca8183028e039a0c1c007068e013c03684990be2283c27083908243013c03889f100da17cc2f88cb909c2343c2008d1d06ae13744c38195034a0e444f640bf801a11bc003849f010e013c01a844704c60964084809b01c601b42f98cb909ba02c40d38d25030602740ac8327068604846c78d0f130e01c420080be82430a94027806d0be234340038447093e11bc07182cf14b6048468e82d30f0611a41d2849514e215a453a4183800e021c0bb8185016e0a94167800d01ce261c0388357062e1e0a073c04f00da17cc66b82cf000e342424c840114b6048468e40e3803231aa04dc46f093e10ac216809a80e7127c12883d900e5021e0188007001a021c04f805b00ba11bc24f804f00da17c468684e109ba13640ca839113961a0451785c71465027e237849f04c6096404f8d06814f01dc073409f88de127c0f48030810f013c03685f11a1a1384018800d013e021c03080a7080211944b98db102b21012053c04f00da17c46868d1d05ae029c4f283a91571029e1af89850752264a04fc04f00da17c468684e10062017402d809705ae027c5dc89cb0752286a04fc03100ba016c1c6409788ca11b45134087859e021c6cc83908107005c00c8447093e11bc217849709b2096412f83df0a9e17346cd850080cb0c542954035801e00c401d8039007a008c00680650106025c05380e302b6027c0278183037a07e403780350be2343420241f994d235b44c641bd801e00c401c8023137e35b44c14183949235b44c540359a4200d204fca57136627cc04f8a3a81f717cc2f88cd71a1a0b5420084651a122802071c00f018702c401840a7801e00c401e82fc812f00340418475001e00c40098007088e127c04b8d248107030c032800f006200440098007001a111c053800f006200f45078a1305de) (q (ReplayFast.packedGroup 6 0x3f45cd43cf87520f3a2dec58f0b262ffc605858b18262ccc09a86690bf600ac2de806b009e012c6018bad092a0ec228bc46d0a2d16f62c9858f17fe16f460545cf98560bac61f45c58a2a10246b2400382fa000a28dc0370a3516fe6008bfb06062cc22dec303166516ee063839e87b70bbc5e043d587b60f541cc45ad813206322ccc0371b1a146e65b82b884c714d432d41f384ea0432039c04f00e506f601481bc82eb0a0c28d40bf847202fa022c17503e500ce019804484a3098c00084a904a2063a1f1c02900e101ee1f1807a8b2b016435b435d84de0d722c8c0f91a550ef62c08787077a1e122c0c3c3078e1e821aec35d021d03a606880e88ad7329c67a40dd8c2a053c040827f031e097406e456985161ac22b1c481085d0df60798b3906fa2d6a2afc1170abd038613c80e081e703cc61682ef1881157e08d818a8ab703cc59c837d85da2d22079c2f9060a305a074c37d01e5028e05180e886a703e41a9452d8a82151c4744281850214b42e04555822e15520e0c2c9002210ba079c1c101e5155608c815e8a9f0a642af84f88a9716940df8bca80bb016c02e83528a9320e41e4882e84e704a4139409d813a09c464c45358cea0ffa295c28d051620da27dc27d0c2a1af40a785b1010213ea0eec50d03b9149e07a81510441144e22b853289fb144c27e88c48a27142c2894523847605145df80a48a3f115c29c451d80c2331a108cc9504220f9228dc4bb0a4616ea097c23f025e057a28cc3e9073102fe07880be8a27142445f4501910208a4444447d88fa345214ac291052a237212fc25f120212d443d425f8962097a104c1b9050e10e4320820885530a0c13441dd84ea0774228407d80fa0aa227fc6070a9513f6286890c89f712a40c644c38ac635620e4c4ff06fa0722257c4af116e130c45a44af89f6130c25744fb91d608ac46344f9838e0872077c145052e32ba075c0ef001203aa13bc27702cd13de2288ca717ad134e2ad85a083bb03340ee44c3845208b446144af845e23620bcc179075d129e1fb891486730a6419c44a588e610ba24dc46b028102fe0e280be893305440d3448f838a09a223dc44d03191156293851d03f1114613a80cd021911160668698887b195421cc287053d109613e86150d7a053c65285b083bb185c0ee441d85560a941cc4039807600e40f744038a32100c28941f989aa07e220ac47b09b1102e3dd84cd0f3907d6226844903e910161ba82bb19850f8e08d811903510f4622984c087830dd41f382bb07310e463c8879300410e3625885ac86ff156410f437b990e32721b4c47d0acd0d46237835086bb18dc14f432d81ea2f8a147c28f06590d66210842709b10d5e13e810c856b0dec2a8851f05690c4e13e831286a706fc10d434b81020d2a18ac27d06290d4623885d0869717b40a74225853608921a4c3e718f90d166948514868709c42d743398ac61742197c3f910490cb62a085c481b303640fa432b82520632194c4d719e1089626b84d504490c761e983db06a10c562d88ca7029d0c4e35e8615029e16c404084a91ac50c2e13f81370a5207c217ec48502c90b8e08381c119110b5613e82d502190b5e24785290b3d0b566538c9c85a70a2414587f083bf09fc12e81df03110b362098cd4858f097412781f0856b070c28042b38e5a1cbc217425f896621aa12cc55719e1089613f8c891942070c21741e987ce0aec0f48398842b0a2c1438804842704a40b0421189fa10ba0fcc4d7085d07de1438c9883e7135425341e987b60d220b3c4b10b6104c6098816683c704a40b341d982de062a0e6c03303c501ce176807280cf00cc0334187809a061a0dec2f7093506de17b8cd8808f10d40234045888601120d2c2991819067e13f8b28833b0c341a9416d80a21fea08ac11502d9060e13c8ce4829f09f4087414780b20e4209ac3031b15049e02b8680824330242b985790aee301a043c453010d017e22a805e81f7010c65540e78536135c0a48cae81c30a7c31b8ce481bb09f430a86bd021a2c4c64e40bf828a34ea054c96b12d20f92053c2570496062a052c297082901ee0d481ab00f62b9a04fc27f048204a43288b28813b09c419a409b8aae167204bc5550429021e01d81850271021619c834507c9020e227885a80e700ac21b846100de1a8c2f985f11972343415b83c115f5019e1c381d9019d018e0268cea80bf010469c405388f21362023c45f0ae61222022c1d90249003e0078cce807b15f4244400d89b2155c3564007867e12fa000c00704c6096400082251272011448e800d126a014c01e893108e60ad449682fb008e24940d3819900c6017c44b406386b213cc4a2405f8002011448e8047124a066412c8263034e00f449882a700a6001c083825f0212019c02f811702ba008403182dd1242086c06e405f800200f44988053044a001c15a8259008a098c02381a7123a24940cc805f0206057a02fc92d12720f641ef805e80cf2474492819904b2098c0d38225056a24b449c83d907be00e402fc91f07360e144504047800224e4006893500a60894003803d12620ad449682fb054e13ec0ac80391246247c2f3815b125100f60298001001a24d4022891d12720894003810707be0424167835705e21afc492811902b2248c02f892d054a00f4010806112420ed41d488230296) (ReplayFast.packedGroup 6 0x10602084e71339010668684e1175228a42f18a14806710dc21a8a6e805f05f4684402d886e0bb46a0402388c61222007c057075a0b62006c5a5044900261168438800b163c00480050017021410b8b50800b163c2c5806b05ce0024002808501c6002c6bd800d1ab62cba006c02b060606846368bf7017605642f98be119ae3632005cc3b17da2d1461181591af62f245c78029017618846c640058b1e01ac004800d001630ac173800f171e01440cc8085168a308c1d88baf0402061c09e80050c6214ec07683a50d59003e6bd8085184500362c7806b0012002c00682e706060bac00783b116a1003e2c7806b0012002c00682eb06060b9c00784410706038c58d8b511af6080402a8b0d033204f43168631197214ec35683a501da00146b582b8801f163c2c5806b0012002c006830316e1003609d82e7186a31740428b6518960ec46bd83110341002e1b080e28013163c004800b001e00345fb400f801e0d3c1848da1165d003e5fa800d9b420d3a005c0090b1e0d3c004858f00162ab4562830912a1002e2c7858b0012002c017800d05ce0ec4011806b092211c42b8803317c2045c65f8bdd070200b40ea800f174500ce2c7858b0012002c017800d05ce0ec4011806b092211c42b88033061201c408b8cbf17ba0e0401681d5173e003e16f82a5001d00ce005858f0b160024017800d05ce0ec401182a500d612442388571164a045c65f8bdd070200b40ea8b1105be003e2a8800f085d00b610082310c8600b42708648805f31b4631830916e10036035858f00120b9c1d88023040212442b881d3088600341658381046200b632286430d4a13842e2402397622ecc1848b1a801f0c841c9400d80460302005c0090b1e2b1c557830912a5002615282e7092211c42c7835b001235ec016800b04b6094c2d382650b522694006842f03822bdc08b8119067e06445048a35035a2bac0c081a30e2d002e01680091af60b9c1d8806b0b1e002c4f589a31b4228cc4a88025030d002e1738009001600241738471001d00b6004835b0b1e00b46d08b78805b0d6c2c7806b05ce00241d88b7312fe162c5c289810ae208040058023008603045bb400b8922162c23882cb05920cf419b839309d900262b8858f0b161244035800906b600b4019804d008a00945db802d0b1e0d6c02285710b161244035800900160094019804d071e0b9c65f833b13823632005c02d0b1e0d6c02280250ae2162c248806b001200cc017833f066e0c9c026838f07020b1402080690be617dc2ff8cdd19ae1a943238d8d0676002c0e5813902ee094458f808d00ea019417b81470cf22ecc5ca819500b602ba032ca970725002e00581410802102428a400b846207fc0fe8197001501061c0858f0b160e3c0358065004a013403382f70082313a033c02518d2010603481d5008217ca032cba305ee2e72005c403046609c40d7808d011e002c1d780cf0c260432022cb8105ee2df2017c38f05ce0b245ee8023067636343138223005d00ce5fb82f717e100be011804d00d100b62c7858b071e15c4248806b00120d6c2c9847116a22cbc2368b0312a2254c5b282e70ae2057c2aa816b197e2f745b68381064e0cf419b817f005e2c6c07e8b1116ea31f401681d506ee084401981fb0ade0114032860f161901960b68b1f0c0218ba020c02d02fe17fc66e80cf00160232019ccfb197900be1d48679040218c429d867d01d60fcc1e6400986b60b9c0ac833b071e002402082c900ca0c9c01780291b1a188c31386010446214c0148b7d02f626b2017cb0316da048c0bd802f0c46030430081fb163e2c3468184e516dd00260e881bb00122c44581802d0066030431280671acd002601480091b1906ee5b28c4b1746013c0e64067850e1894353860b0c3e110c09d853d00122c44581829d070e019c0bd8515001602f40dd840f1636083410c863f032a04542ef40098c4e088c312860b037a2e74033800903990e3e6368b7105ee31421a7c34f071e312c1798c5c871f0bdc1848c3e869f2d945ac82f116a10cee5928be105ee2f3a03bc077187e308c17d8c4a83a307440e98ba686230c0c0158bf7030e2eca10bcc230606312a0d0cb9506062e3a071c0e3168a2d9417d8b5881c7038c18483031855038e61a82ff18b902160428b6505de30d2042c2eb05ee2d1203bc077186a0ba462e4077859e0bc42e7406b80d616f42c9858f181612441738b3306120bdc6028c031b5a35ec1d88da116f62e245d68be5004a0124206406b8b26163c599858f0b2616f46058217175a01ac601858b182612442b88495072a0f3c1d5867e80d7163c2c985bd042e2eb46bb8d83064e012c2488085180a36b40d08d7b16f6303c5c4802500ee01ac2f985ff02fe0232042c58f08e2162c2c984910b7a085c1888d771b060d842e882cb14a62954042833b072502162de84910622163c2c58593042e35dc16584711b0617441c783e714a62954042849108e20d3c35686290642154407145d19aee0b2c1f384ed98fa0b7a1cac381070e0b2c0208b9a842f16f42c9858f042e300c18883b0842f163c2c9804f042e0e545f242178b7a164c2c5858f182612540ac8bbb088600a46d88b7b06b6085c60284ed181d0e562c9858f072a17c42708d0d0a2e0e9423685930b1e05b465e814719062e221cac04f072a))) (q (ReplayFast.packedGroup 6 0x12242b880af008e02cc01582a100c606cc0cb804d1772118c0a18113087617cc1118cb900b61512059c5a70b4a29cc3508a6a815f169426f8aee80b7168c2d285090a0a104424e86cb051e23c2022c4370b4e168c0f384570a72144c1c08571056e32d40114043809a00ec5dc804300b60112033c4590b52168c0f3812915c625e41a384c680b7016c01d405383ce144a021c03b175201345dc80430d2e088c064805300b7018c0ca806680a726740598974808701345dc808508b20a9401d800f02ba16a41f085a704ce0f5c2d1811709d6010c23b847d15be2a2c19f8abb098e1a6c1098aef0b1a144a021c4eb009a2ee4042805308f2010a029c0850906044456f4043810a018c0ca85a509be120a01dc00f02ba045c49f8a21024602bc01d80e3054a010c042845b08f211dc5418ad70b7227840a086330d12265c02d8052828319c40864053809a16a42d2805315ae11ac0a0819509c611e45418d1b021b055455940538b52169c2d284770d42138c0fd805281c7003c0ae8a63015e048c49f823f0056288402685a70b46144c56980e300dd014e0ca813c8077014c057800f02ba24fc510804d159e2ee43198223007627e4531403b944201345678bb90c66088c064896f007619c42338117054a11646d68ab3150630441af8605132e278402d810c80a7003c0ae8a9d00a613a456740fb83ca03ea029c00f02ba2a740578123144216a42d281a100a6057454181ad010a00c40d18ad6835b0574541893f022e108423b8ad70b7227840d1804300b606dc559405b80b60094013896f1a6e26ea0d1ca8308da24fc54e804d0b4a298c18c802b087616542f888fb09c234340a185470a2d068651085a904ca096c2d281a7132e138c35f8479150502be007815d127e02bc5318303156505ee2d4826504b6169423c8249034e138a057c00f02ba05ec54180af047e03ea0bdc15d127e04e617b8ab282470914007410d9442013422e8ace815f021423c8acf015e25bc0c284e5159502be0428479159e09941298081031e04442748a9c801f003c0b240318b4e16942b28567074a07ec0d0400f821a00c412d826107ba045c22680af001e122c238848d08de087409183b30b4a03b409c817b119a232429f8b0082f7169411688df0a5a2c0209cc5a5119623ec47c85471601048e130825b043a045c22680af07ba048c54983b302f5048e17b8ac701db168c2d285d4801f045c22680af021a00c400785a90b4e0214217812314b200ac07685a70b4a04e40d6858f152d04e650a8a930c1218cc111843a8247096c2d2826107ba04e417781bd043a068c09184950f1a1d6c2a383b30f0d048e130825b043a16940dd85a5024607043de857b143907061ee85470a820ecc3d7412384c2096c10e85a507ba0ecc09141bb84061da43b3853f0341068e132825b0b4a28c40dd81a903462bca0dec13905de0f5c1ee81bd0b1e162c24a83990f0a2b1c1c18afc837b169c2d281ad8aca03e42b341a199d2145a09cc5a70b4a2844236813914e606842b28567074a07ec0768cbd09422bea0d0c58f14ed04e650886090c6619c40aa8a5e821b0bf40188117127e1134057893302720214086892e8273249c236805904ca096c2d28261091611c4237821d129e06a44a385b50406066c3198139111a19c41d284cd05b1043605785a90b4e10bc49989270b5216940d081ad0219068615680ec815f16a42d382a7094900c60188a39010a02bc51e847302c902be0188a39010a24ac16782fd148a11c42378a51015e18cc3388155148500c60b2892b034228f41778a0d04ca096c2d28117089a06f4246846f0352292c0cd8031099a22720deca0d0b5209942d3825b0b4a10bc0dd81a91496068e0cd81a3006106ee2d28358835b099412d85a50996066c01881a9034713343a441a18b52169c08b82a705fa291422684a483231a5c11180ea830f16a42d28052830329fc52f8abb08f20212086c4d9128d03ae18289f881c717cc5598cb90269003e130825b04360f7408b8165089a03ac086845b091611bc23983bb001e253c5288a3113d22a4c1608ac2801f101c12d82610436038c007817b84ca096c0d485a5142a2a2c101817a801f099412d81a90b4a003c4e68a29040a0eb409c84cf11ad003e2d285b5040618cc338800f13ce05ee0cd81399116221c29f888c801f080c2d283ad001e235446b857b099a2aea071c26504b606a4130821b141a273c51e8a4b040e0eb4071410d822e098412d821b02ca113407585a90b4e0214086842e82471da43af853f0ecd0436153826104b6086c076810d092a04e44958a0d139e290c51e8123147104e61ee82a7077604e44e68a15143a28c41d382050ebd04e615380ed07ba0eec09c89e913ba18ac4eb4139854e169410087690ebe1d9c29f894f152629cc561812380560af2086c3dd054e0eec130825b043616943ad87870f1a151c5288a31040227a2076c0ed127629fc1778a5e81db03b449782f714b103b61758303126503ae2d485a70b4a11c42b78657085d02be5068a4b015e2ee2071c19b110d033e2738aa28183139c57b408f8b52169404740af947a0164506408f88f2138a042c5a90b4e045c1528459085d01d62738ade80d713ac512406988ee136a033c5a509bd01962778a1880af139c545404589de2a8a018c19b0061) (q (ReplayFast.packedGroup 6 0x11425484b706560aca022c56d06a900f605a80b706c200cc2d5842708421064153842b054a1e7401e82b3098212cc6518b3d18362e3436182f906be17ac278403d8f3a1084213836100660a9c15285e102520cac3a184dd09f612a42688c1d0d3e13c417c8b3e805b0d8401e802d0d0a0ffc021c79d07f61c2a019c0330086011402380630f4a00f4016869f008216ac2138419054e007c00c8013003a0dc405a83910f3a12fc3eb84b1188612145c9835f09e1018e009801f003a006402380650722010c13e85ab084e108420c842b054a018c25f816709621b0c362864f0bda0ccc1ab81830102031c159839f065614ca032c2a50556330c01d805a80c7015c019405f854e0aac170405b87ce107202bc2a7054a125418d405387661eb2022c045008f0fcc1f786fe808b010c01982a7054a0c5c13e801f0032004c00e8371174a0e42021c03306c2010615282a7062d00f630a86bd06ae0e2464e403b8a06031c16a40338dfa0fcc3c4403181020c52016c383070a0b52013c2a7054a0c2417b8c14804b001424b402384f63232007c27d19320d52003c00f00460b9c6ad8023000e003c0ac893315060c3453f4023801e056400380231506009402b4023801e05640118117004e114c22b802d090216a42d2803109d6139c26c8ade806300ac5698ab319e63572016c02d000e003c0ac811714b2298c013845309d6299a016c007001e05642d485a7022e0a9422c8d25004e2a2c2738a82804f16a42d382a70ac5001e0038023801e056449f85a90b4a139c20a8946800f003c0ac800702720b94003800f02b2008c042847f15ae16a42d382a508b23494567814d0292116c57d85e3024e0e944cb860f13c1008e0278007001e0564531802b00de17c468685f31972008c559813502aa2b4c56b858915b5008e2f88d0d0046043456b40258b52169420a40238b52169c2d2847f0046159c1d2814515f611942718ace800f003c2d485a708c20be401282a508b20214692847f004e350c00385830af22b0a003c5a90b4635c427784e71546001c56f4027801e00942d485a708b20a94692815709ce292a012c025004e00b421b802b0d4615c40768afc805b10dc015804f0b4e168c22b80eb0d4617cc2b88cb90a620e0402d4027804a29bc22b800f0b4e16942758a6709ce29ac1ac885a804b0be4230800f02ae009451c8d850afd0096007815705f2013c03981910049008e2d385a500450096230857f1485008e23f8564801f003c01d8023124e00945088027142a01cc50e4027943a0a9c2d483e104ce0f5c08b8027146211f4229806a804f0c1421b802b0b4e168c22f85770e7e064c34a89ab1972079402d8d5d0702147c5164025804600ec0428025142a11e40164025804600ec03280230076249c50e82f9059e02140188025004e257c4d5834100be28b434d86931a1a05545188477016a0102018c0230076249c50e8085036e28c423b802d89ce28a2011c00f048a00ec2318023001e00b434984e1007a07ec0188d0d0d2a00cc4a5843512760114499804305ce0c04183892f126e05ac0344043929607ec023894f09ea0a9c49d8cb9022616a42d383d70b460f7408b8043010a10bc497839908a60a841c189430d1e243c25682b0808707ec023894f04ca096c23c81a9128e010c0cd82db1135011e2d385a506d101162d2805905ea35e428b85d7129d010e132825b0b4a06a44a3819b1166151c455403d827e32f40ca819b1266023c4a34031801e008c01d85710066252c2be893a805b008c01d802d125e116401840338b4e168c02940318b52168c27784eb126e001c4a1402d804600ec2318437006200b4244893305ce139c0bd8946806315c40768952804700ec00780430c5a32e401e80630076010c270869300460be401e84eb0c66088c02680c90b52168c0198031008e25e40228ae2806300ec02184e10d26008c17c8d410ae2013400784e709d618cc11180c90ce2145c1d285a50062019c20f8477046a01d4043897480cf16a42d1808b12fa01160c283d0806316a42d284d900622bca01ec00f0076010c319822309c21a4c01182f9007a19c428b83a5009a032427580450d3625e4033806c808b0f841eb83dd008a02bc55b8087015102be2b88085059e00ec007815d0b4a08d40948067083e15cc24184ef01162714555406d810e2b8a022c03b1a8210d455f403d88b2169c2d181e70a72144c1cb859700da2b1a011c04309c21a4c31982230c5a32e401d800f007a0114011406d833a271a022c045010900f601e802380c600cc026802301d629bc2be8a5e8047008c186830509ce0602031c5a70b46079c22b85390a260e042cb8a7700b710dc1828544807b0d842d385a3007a018c02d403d8b4e168c01e806383ce144c2cb8062807b118c036811102d62a3c53f82e7007901b6034830f09d62a1a034c45904ca094c1eb83dd197e36a41ce818f01f501162778a7b08f2033a021c04d0076010c186830505f20112031c0c1030e2a5a02dc433086a2b8c5538111151d01165dc8180808700ec00785a70b46010c02d81e70a26165c53b802b0089016e026803b0086016c34b822301d60134007803b00861a5c1118bb900c606540348d4513a603fc0368027136101a653585a90b4a01a4539405b806601345dc8463028607ec031819509d6) (ReplayFast.packedGroup 6 0x195430a8065001d0276371809d0dd5004606485550ef21be411381190022045c11c823f0202040c3ac81610e961b7c0dc83f703ba1dc43b68375073e2dd46c18b1481bf09ac136871a81bb161c35a85ef00121c7c37a40d7897a0a0c2af40cf8e9609dc3b540c9848a1552060c22909f610f205ec1b9088902ce11d80af892a167a054c0f90745028e1f983fd07f6242204fc12b02bd025e2398b8680df06ac03781a68123014c59a408f81ca08ac2a182911909021e2b0855d00ad00660b78cc5034e327c00c8188810b185435e8357192216ba019c0cd006500160028280810700140fc407b800a1152006c005001901d6002807a80e7001404b406f800a216a035c005010501a600280d680c70014048405d800a349202bc005085d008600280208097012c05e80a300ad016e2ab85ca80af00a40f540438bde010611484388073001414b816f037e2f44171810904a200e4010805d0931008e12e824f03dd0066002845310b5004e002854f03f1001600280690e0e0fb4021400580c6016c009804300ae006415382ab000a0ecc1da853d01be01a438786fd0dee0104143822d06c20ffc341868b0c7a17bc1058247053d004e021806300ae0a9c15580690e1e0f141e487070e060ed400980fd004501a61f9804280c7018c021406784de0022032c27902fe043a031c3f107e61c5202fc27102cd015e002805f00ae0fb43c34025847a009202dc2a7055603e415140138d9e004c389404786ca1532019c4510cf60e2a017c3650665009e643871e804b06fc14c837e80470a94155801d87d20e6a00cc77707e61bea005c43f005d001600582a5054e007403682e70842106424b857100e600640348d9b0b1e00942e1803302b2001401181d3188e0bbc61840238016007415382a507b62f32002c2a5054e0074036841908420b9c24b857100e600640348d9b0b1e00942e1803302b2174c01380050efa1d5c0da82c70e6602dc64b4005800a002c0138361004614d43624023854a0a9c00e806d08321084173849700d2366c00986e104e216c425486db013e008a019c00b003a0a9c15280471892311c5f784f50c12080c2358032808f0bbc6198c3117d611a427a8609040600ce27f8630804b0a94153801d00da106421082e7092e01a42c78d9b00e600640028571001617642d5803300560bbc6248c4709ea00945e6815917de01345db86088067002c15282a7003a01b46198c3109ea00945e0815917d60fb433140258052363422181d30c4a1a9c288400588320a94153801d00da10841738497000a01bc00cc00b003a0a9c1528c0105de2ff2002c005003201ac0234019803a106421082a5054e01b41738024800b106415282a7003a01b421082e7092e001415282a7003a01b421082e7001600640318c4680330a9c0058c49003a0a9460b8419084201b41738497004e140c00c80330eee1e94157879307d606d439740198a06106421382a70f72019402d87a50a1e1d4c00c84c10e5e12cc6214019844e10841538019033e17840df8cc70ec6080c5f74065884e106415384bf00ce310a005c2a5054e007403682e7084e108420c82f70606125c2b880730b7e002c0028d9b1842307c03a808500ca00cc02d84bf00ce306a042c42708420a9c152805f0816136460e407589ea0c0c17b82a7054a0f0c1e3866317ce05645de8029088636340e9834480e70a94153801d00da0b9c20c8421092e01be2cd800a80db03cc17b830d06063062034c2a5054e002a029c2eb05ea2cea019c52500d1009e0138032803b0b9c21082a7054a014c00e855b00c62d6a035c2d10f390076029801d054a0a9c173842105d60c040318b4a80cf1e4c25887b880a700742138419054e014c1d2806705d60f0c032805b00d21e4c25f87b909622d32033c2a71692014c03382d100d6016c3cc406b85ce0dcc0194069854a0aac28c4067854a0a9c0058b61003a0e2458782e70832108415282a70ab62d6c24b80530b1e2d8c1538b49075a03f458b405380a61eb41f7879a80a70a9c15583b300a60a94153855b16b60b9c20c84210049014e00e842708320a9c15282ab05d6019c032805b07320fa425f80531699019e20c842105ce0a9c00e82eb06022d2c24b82ab000a0eca032c5810f5a0efc3d240639b36002a029c78f09621eca00ec41908420b9c1528b39054e2cd417a8b3b092e002c0028d9b16860e9c02383c7003a1dcc3b783b901fa0e7a00ec2a5083210841738b39054e2cd417a8b3b092e002c01380051b362d0c1d38047078e06d41b9805b003a016c1f58728808f0a9c1558052807b0c045a54033854e0a940198b3916920ba45a94033854e0a9401e82a7054a30941778c3c8047008c36940138066004c0318027804e0a9c152804680c7018c019806505d20bfc1538b4880cb018c0098033054e30f41778b5280c70a940098c25054e0a9460b803305e60a9459c4047808e2cd41788b36808f0bec1758b46807b0bfc1798c16804f0c0c01340138026010a016c56b0305007e11b8352803b0b9c15382a507960ef400587a700be1762009c01300660b9c1b983ef00ca1e62009c361006609f427b8013078e0ffc34286bd066a007435e835509521e7c3a7824319460374392401d87de004e01684f706c2109c2108419003e0064009842b003a1d4c05b803d0722)))) (q (q (ReplayFast.packedGroup 6 0x3c0d98081044e229401d88bd034208a448288d119c605140778491002500be01783fb036a21ca00ec01d020f203c066c3fb11c501f61f48275050607cc08780c701020e742d98c9e803b069400e890907f620da00ec1a9003a209403e85d300e6030e0d987f080fb0d94141826f0b4606cc3f8829b02de00240618215053e0d7432a80810c2a193464f8c79018e0fd4418814102ce1fe42288143033a20b200ec1a9003a174c0d58073853630dc2e684d500e500760d4801d0356050c0d6401d851606a414185a303560a6c0b7800901860d742b480810caa196464f8251031205ac30a864d0bd612a42db85b3097203b463c80c7035a050404381c907ca33c4265807d034e055c05c8361066213c4156801d02420332061c16f095e0b8c058c13d030900260b7829b0506002405880ad0186327c0b58127026a020c0a98106835b0fec0d64183830622a20d6c3f7120506ae1fd81b3114900be3f5802f104906a60da8ccb0fd506963ed83fb0f85068e13e850f08a2329c1c6418387ee1fc20bac7c307ee1f7a066c8c3019a242a042c27d010900ee19580230952089c00740238252325c0ba803b004500be25a80890306186401740fb850612ec07d409186fa01b404841a18a1608bc00b419f836a1f820cec3e9095216cc19882ad074104ce099808283370a1c14587fe82b302ac056802082870a6c61b84d5006a17342ae84d70506050a0a0c283053605bc171814107b2000412884a9012a31ec2e08075026e14840414141853605bc0ac8d6318f6025409b814083330afc1cf419787de0fc441540738ba601ca09cc2970271064e13f8bb482ab0a2c0aa401784de005a01cc27f007106461f787ee830f0fbc1f9880c830b018c64b4057856a14a402b418187ce0b0c1cd401d86ea00720bfc44708f505ee66a8d0482c304b40b0416787be059a07bc0f7020905d609482c7192d05ae0c784530311059e1ee81c904d10576645858f08ea14741dc4159897212ec006808719e105561468287101105462ee8c8e829b0edc1d980f717a90526226815e828704d407d40ed8b4a05bc0764141801a01d203ec4a300f902a62c88d5b015104fe1e983b6827b08fc0948c74808309ac020409d8452143c04e4139828a08e427c407382ea01ca09ac4bb0972015a021c26b008504c6254831c82570fcc1f78822824f169c67340c984fe04a40df80c880cb184c35d806506a9048e285809c823b0d4424b411b80d20084162839a806714340194119837e08dc0d241118576044428181e907aa12a40188cf8822f12c41aa4113852e317a088c3e705aa327406386c5069633da086c4fd1186242c2878916820f0a6c65740198332014409e40098012006201ac0090069021e00480868073002401c40138012004a002c0090009020e004808280f7002403d4073801201ca034c00900d1018e004806280af002402b40218012008202ac0551b0d03fe258800e81fb09fc2a540fb825a0762079c553038e087a075c16f0149017614b85a70b4a33142d4816f034e32a402e4019852e05bc0d381510b460a0c00c8063020e123a00cc2830b460a5c0b7825119ce006206bc26b01ad014e17b805281cb03e426140df8926033a06ec04d1771035e1148208819f08fc09840c1847a134a01ac0870b99004614184bd0ec9002606b80110236045c01a855f031a31ec14180cf01d6020400480c105120372060c009022e1d1c060814f0e6a187407286c719661d1201ac0d70022046c08b80df006a092c1428189010206cc36a80dd81e60d7201ac4a90002046c08e80350b460aa201ac03504fe03ac0d9811700121d1c06080dd0e69035e06b80de819f045c08d86df0abe063463d8283010202643bd814f0c3a1b1c06740d78022035c08d811d0d9a00242d182830abe12a41fe80010dda03b614d826881af03b406e80d681c702c40c440d781e6038c06b87b707e61c42071c4290836046c08b80e3010206340c48283097d038e071835c81e7089c2aa40ed822e16ac01a827f01d6030406e80ec818309bc06040358852106c08d8117031200d42af40ed8dea0fcc3b040a9847a02a2072c23d0aa903260f8803b03dd0026064800881c308a404ec27103ee16ba004c0dd0dba0a1c374822d013a038437586e901ba1b7413881170012195435e83431966140c06c86d881c308fc06e86dd0dd21bac13886d919661b1c2f78008804f09c411780271965037611c85548023004406480e0802f0dec14f40118022155420d842d0ae2005c11f8532802f155411c801701be1554072826f044e046408b8161090a03b438486f50e0a0f142a180dc81db0fcc1fb87aa81cb1b341fb86e4802f15c400885550846106c08c8017085a045c11f8101020614dc1f483750736369458a40df8df20fcc3ba4011802203242aa8227047208fc08180df01c31c341f987b481bf038c07080df01ca03ae37983f30ea1039607180eb0dba1bd43b0829f0caa185422883ed01ca1d72075c1b901d61b3438481dd0e020fa41ce837507da1c12075c1b907ee03ac1f986e681d7077407283f30f4503961f4839d06ea0fcc3d540e385160a1c37a40e181be0a7c32a86bd01c21c6c3688c9b0e61038614f86550c2a038c3db86eb0eaa0fb407084510f621e5c1a487a881c70a7c32a86bd01c632cc36c40e3853e) (q (ReplayFast.packedGroup 6 0x1ae2b0832880d30004476405d825209fc64b80d51a79014e00780268083000406640278002041a009c01b001f0004009800900a6244a004c001008201740008069004e0024114812710090026000806b02ee08541388017100a06e4222882d053e003c32a84b100122072035c001042a01ac11481b510b901ae00081b50fd6005e138856906ba005c00786530caa12ac258861506ae032c0e783af00f202342fe81b30229019e00080c2804f019c013809f00d306cc000818280cf03bc025405d800205d2025c001065e20da022c001036601cc458403980020b4c0d040278002009c48880010072009e0008045005e08bc01387df0096244a013c001005e009c029c3f71069009e0228001045e009c64d86c70bde15a41fa8824804f000401387c28097326c36385ef0ad220c2022c0010083230400083f70ff100e61fb883280670004461402f8002004a00ec001099203f200dc001021d004600083f7101d00362ab85a0800b0884079821f00d6093412e81e1031500061f98187012204d40b7805300020044099800507de208427b800c800b02440b780110266014c0028111001219541f683ef012601bc069400987ce01fc30a86bd084a13ec042837902422dac670400180a6024409a80050012006c1f7881b1042068c25887f700020c54049806d04fe054c04081df01d9006e1f7881b06da12c402f86c5012601b42f6804504b231e4156807b0b75003603a87f6801304cc0488005001a024a003c01b003900161f9812b030e0024048813700a600bc0028093021209fc037800700fa019c32a84250a9203c408d400784fe05bc11b8039000e038c02e40058012024409b8005012500be0048091026e00cc02085a5053600bc084404180a6024407d80410096019c1f88808809719541f8816680830254062823702b2017401c40338012024409b8033000b001408440338bb614bc07d4009830e04dc029822f006600240b88041105e048c4014041826e00240b880530122039c09c8041027a026403f80690171010609c8137001201042ee829b012208bc07382e706da01b45ac8c05074a30dc08081030b9a13545d88b9f010e012c0968070827b066c0d0881e827304dc00480410bba05c414d809102de02d40d3813b0b9a14f406b807d87de200201acc3709aa00d2020c00900a6024409b803b02aa04e2004c093026e0244029800900660fb41f78823100220840a18375008218dc03e4135826a064209cc1a1027903ee1f887fc81cf039c1f9814e81cf186c1f983cb012204dc02980fb01ce00ec1b7811b07fe1a1434584250bde09fc3fa80670fe5046e408811b100d03ee09b80e702e204cc1f7850b101a038440040e7879604e4048813702de00441b78373090e039c07d849718a504e609c83f107e6206209cc3f102720fcc41d413987e204e41e5836f07e605aa0b8c03b012105ae048805310260ffc34585ef00ce00ec404413987e204e46404167907a0c4c3fe401d847e00740c9405387e6014a058c5a50161050604c8c9681a308fc0f140058b4a0a6c04a82e3000a056425484bb01a200046444095812a0502077c3f301dd049e1f981ac812f049c4404069857601a418b8097063d04ce1f78828825f30bc5d0838918c900f66ad803c8227113c29940f1903e0d8c41440c581e20312032c28700c904261f787f681a71fdc411804101522002052c37105760c5c2d28375080a01a416e80d302120292075c37501d501a615d8371080a0c5c16e806880cb09bc0dc8064817f04cc0cf40ab8fa60fec3df40a587ce0f94191811280cb08a40324033879200ca010c23f037e051405f832d025e008405581730149055e1fb83fb10e102460ab83f30121055e1f981b507de20320a9c243056a155c12c84d709aa020c02b81f50b3d053e1f7881482570fbc41340ad856a155c12c82d70105024e1f9819680df169414d82e304fe0264037825101d901be13f816f013201fc0a0818f02d601bc010409187de1f9a03fc17301560c8c049807e80df02b4037406d87da04aa029c3ef0f8100f61be809100da014c01e414182de09fc2e4413d87e220f209cc1b3024d04de09381358366061a099c1b303621f8a098c0990045018e0318022824f0fcc0c84121829e0d5404081308237098c033411186e20442075c2590aae01ec075406580ca003c0bc835c82270f9c08d40fd821a304a07ac0f501e2018a009c107002603f41418099097a327c06180fd0506026425e8c9f0355043e08788ee818b071406980c4821f0fe447140fd8352203c0d480cc81730dc405c40ef87fa129a075c3c10299035663981710039034612a806f84ba070c03740b1853600be171802e8027004c40e801307f623f203ac23f005e03440c9401380260ff4197407387f22292006c5d300e50016141816f0316327c14d85a505c604dc03a84d709aa00341ec80048077051405f80eb047200ea04fc23d0ab2149c2918145017e057c09c8113015604cc010403b815a02ac04f8020805f05bc058401d81a203540104013820e00740d2802f034a00ec41a8837104a12c402f81b3062a1b1436387f1010217b42f7816f04a2004c10a80fd0ff2114441680e507ea20c2009c16f062a02040078227192e1fe4020880519c60514077817f002500ee0d2828b07f6241c48484b1062a) (ReplayFast.packedGroup 6 0x2704005402d8896111c248819318721244225844d001a00940c98d7b168a2f24014800b0c4e088c05d8b8e804b00bc01284910bb900962498447089611340068025005a01446118b45179200a4005861f016a13842838b8e805b056c5f38b2700ca2faa012c493004a017c037815b089a111c248802d17de2f34001804d0c3e138406e8c4518961aac16685c7032a126c6244025889a111c2248431004a2c745a78b4d006e000c313866716920e0c049402582b6124c02e8059004a2caa02cc61f089a111c590800316b90096249805900ba13840a38bb9032a0b345af400d889a018c225802500e2056c22384490926124420b8431010e01dc0068b5516a6027600583830c4e199c049c06b05710036043808500de2fcc62a800b0c3e138406e8c5704922e4400c816d03f611ac62d8d330019021e0428c27166e2fa4005861f0c4e138411180dd1852092405d8b8a810b02146128b3700ca3052042c08500de017c61e4085968e01745a9407796ae01bc62c406b847e018c2258449092201ac0178077010a0e7c0864085805e021203bc02f00c601ac224849100ee02162ee8c6280ef1244223806300d6113403880c7005e0c9c04284b102f203bc0eb8076810b00bc2ee8c6080ef00bc193822702fe0204018810b0c2a187432a86c704ee06442b4806880d7124c6b5402d805a2d3402e8b5c80c7124c1b0844d0896111c031806b069a16b40408031062a021425980e280d7124c0648491020206d403e406389260214017809480a32db4627805f187100b6037805f1885009603883e3006e2cda006c00d186a317403b8b64801b0034615806b16890036006806f16b1001e049809f005e01440128031010e001c05f806302ce00b40b74063835e332a003c03104720274139800700f2052c031409d805e027204fc02f0086027c0494051812600bc0288043013f00840074051805e024c04f809900860144007409f8126027c0d9816e813f06d40494087810e06bc03e4093805e024c04ec04300a5024e08c801180220482012c09f000208f4029802501ea066a018c09307f60452011c031004501f6080809d028500e601c807c812301ec04882290119027606a809d014604e4054822d050e09c414f8655018a04a427d40a981e6142c07040a3813a028c06280a9034203ca054c0d5013a01fc06240a38516044204ec02f02a9026e09183f701cd01be181806e810b0d9c037407785fe01ba035c30900dd019617b806e80bf0bbc037405d85d601ba02bc48700dd014611f805c808700040a8402780a2069a003c015000d003617d806e8003000404f8001005e003401380eb022e010c03c8001004e03ac02b80b9013a04f202bc0430002009c075807900ae13dc114812c8087003403b4027801a01e4013807702e2010c09c80c50222068c03280168087017c363804300d501de08483fb00f501ae04883fb021d015e0b88079036a005c02b810e800b03c409b812b017a02aa000c02f033e00340cd8067005e0014013800102ee00f404b8173002e021202bc00d021208a40dc8133088a0452002c55705320ce407c823d01ca02a400280b2807b06cc013400d84860034017815300ae01a401e80aa80af00340a9818b005e067401ec0e9033603dc031400d805e155c063800d015a009c0ce818b05aa140c057400d801a01ac12c84d500ae0ad404185570922167a006c06f0aae00342cf81ed1b5600f40b1400d801a04640ae805b84e6066a006c55700b631c403b800d01b60dcc04d814d1b5602dc18e407798ce016c037802f0aae16842ce846f1b56015c03b849f1b26028c09f8c77029d03261b5806e814f332c07340a38252095412b80a70616050203fc235019101be03783fb023500260b581cb00fe049c051800880ff13dc042403980fe00e40424181818e0602061c1ab01e209bc06141ab84d609d4055414182822f4a051c0e5014506a625980ca834f119c35741a3820203cc1148138822f03c4055812b09ee01a2044c089008d01e601781a300f1011e2588047022d06960b8807f0526041a0d1c3fb0129067e034819d8366059a0cdc19b02de06cc069419b836206d403f414f82f213141b98c6106ce0dac0a7419781da142406540f581ea01720c9c02f0bb9019e0338106803b17740ba801c832301e408a81170221063e2588086831706cc042418787ee0482000c00105a50436000810c830b0004295418380020a520bcc00104bd05d600084ae82e700042804171800208520b7c001109905ae00087f082cf000445741598002245a0aac0011201053e00088fc8287000447f413d80021f4209cc001119d04de00088c6826b000446d4133800220b2096c00111a504ae00088e4824f00044534123800221da090c00111cd046e0008816822b00043e1411180022072087c0011009042600087f8820f00044074103800220ca080c00111c103f600088ea81f7000442a40f3800222ea078c001116d03be00088c481db000443d40e780021faa071c00110e50356000886a81a7000443040cd800221d2065c00110f1031600087d8818700043e740b980021f7204ac001120d024e00087da81230004468408d8002238a043c001113d021600087cc80ff000444a407d800222b203dc001117901e6000883480e7000448c406f800223da036c24103c5))) (q (ReplayFast.packedGroup 5 0x7a004c00300da00240da81568013000c03680208003000400a4003800600bc01880070012000c0a2800a8007000c00e80368007000c00e80150036066a010c01101a50076005815b003a0054058800300a6006e00081930035007e0238100803b002c23a8c8b198e018400a802f006200840008b15003a007c0cf40218062014c016801f804604c401e818e803300bc00385d88017002c00c8007005200c4009c02f00fe00ec01280128033002c00c8053001600840cd4019805e009414b801f01f208e40138104801700d40c98019034a00540178031007e010c0bb8039001605d40068045014a019c03c807d01fe0102022c02f0366045a021c019033500fe02980398032016a01ac019002a000402d8052805b00bc0cf4019802a00b401a80b1003200de008809a8033064c14d801b01be006201ac02d032600540298003003500b600a8001002200b40294011836a0042016c0150162029a00dc29b0069005600d80450096006c0da801500520fec07180750062024400b807a805701d40074029805e01cc01783f90129009e0af8165007e3132012c0430bb2323c01880098336006c0ce81b3001201fc04b400b8032000c14d8cad0016172a00cc003023900560c18185020d00360b38039012d002e237817a8007018c001844b0926009c6ad80848007112c22384930922009c6ad800303260142001c447089a124c1b985ad004e356c006844b089212440018019002a307c5a08bc5009e002a00cc02f0bba2ffa00ac491005e0054226844b0aea0064076817d17922f1c27285d50b8e2f0a00cc491002a003422684490966142c28480cd01b203ea00ac1a902b1000e223844d09260dcc2d68327005e009c6ad800d0896112424884310032005400180251641000e0be81970a36000a013c00d0291009602f8bcc803301bc00a805d07062c742cc8b30802b005400c8b4100ba2d3a00cc06500de307a00acc31188e017c5b0400d805a10c42498449088e113401280291b2601ac248815b001a00645ae802b002a0ae433485fb0175005601684930892111c22680250052364c035849102b6003400c8b5d0056112c013801517bd009e57c8626802b0e040158413199e0054218820f024a072c09780a116fd006620b843100de2c8c5968b1916d200dc1c182b90cc21384013801900aa2d9c0fd808b1a662db2014c491032600a4016844d089210c45928b7116ca00dc04e4029805a1134249806f17c20034024800a801b00b400680251af6124c248802900de064c5ca4029805a00340128d7b089a111c2248431160a2c2458580370006189c333806b05720e0c583400b8052) (q (ReplayFast.packedGroup 3 0x3c01781590206005c019400f800e005400080090016003c0c9829b0b9a14f400d8003005e004409a80ef01ae04ec0b0401182e200c400881a100f50046018817107f60684084400b801205d40618015032600c40178069020e04dc07e808d01e2002c00282910a16326c0dc8b830d761b041d780c70c7a18ec2f48169011e076c090811f031a062412585cd064a14f42b0855d09e6161404181130332015a004c00301a1001e01880070052004c00180108003000c000801901820024008cce303350026029800300d9000600080090006014c036819a80130024083802b0022039a004c009001e061a005c0810132) (ReplayFast.packedGroup 2 0x1000e002400180fd036a032a001c02f006200540cd800302ea00dc00d800502e206d407680e7002e03ea002c031005e01a409b80d3011a03c4002808906ea2e0c0c081008007066c00a80370036000c0674009800e000401780090016003c0d9800c801f00c40008177000e00240ba800b02e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24416 : (runProg 6 (evenMask 217) (s24416,get4 s24416 0) p24416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h46 h47 h56 h64 h72 h76 h80 h84 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u84 (R u76 (R u72 Z184 72) 76) 84)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24416 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5250 u79 79) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1368,Z6386,Z1368,Z1368⟩,⟨(R u49 Z2490 49),(R Z7698 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3375⟩,⟨⟨Z247,(R Z5516 u112 112),Z247,Z247⟩,⟨(R u93 Z1533 93),Z6578,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2617 113),Z3756⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5809 u112 112),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1832,(R Z6712 u64 64),Z1832,Z1832⟩,Z2942,(R Z4226 u79 79)⟩,⟨⟨Z1114,(R Z6100 u64 64),Z1114,Z1114⟩,⟨Z2136,(R (R Z7021 u64 64) u108 108),Z2136,Z2136⟩,Z3068,Z4556⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5285 u79 79) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1410,Z6428,Z1410,Z1410⟩,⟨(R u113 Z2513 113),Z7739,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3489⟩,⟨⟨Z314,(R Z5559 u103 103),Z314,Z314⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6614,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2714 113),Z3829⟩,⟨⟨(R Z904 u20 20),(R Z5966 u68 68),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u109 Z1905 109),(R (R Z6799 u68 68) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2979,Z4336⟩,⟨⟨Z1165,Z6162,Z1165,Z1165⟩,⟨Z2187,(R Z7273 u108 108),Z2187,Z2187⟩,(R Z3103 u108 108),Z4652⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5419,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1454 84),(R Z6506 u108 108),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u49 Z2530 49),(R Z7776 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3575⟩,⟨⟨(R u65 Z434 65),(R Z5638 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1753,(R Z6646 u108 108),Z1753,Z1753⟩,(R Z2782 u120 120),Z3876⟩,⟨⟨(R Z959 u20 20),(R Z6010 u68 68),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1963,(R Z6845 u68 68),Z1963,Z1963⟩,Z3006,(R Z4392 u103 103)⟩,⟨⟨(R u93 Z1286 93),Z6222,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2245,(R Z7524 u108 108),Z2245,Z2245⟩,Z3209,(R (R (R Z5065 u78 78) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5459 u96 96) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1495 93),Z6546,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2578 49),(R Z7811 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3632⟩,⟨⟨Z524,(R (R Z5720 u96 96) u112 112),Z524,Z524⟩,⟨(R Z1814 u103 103),Z6678,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4148 u78 78) u96 96)⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z6058,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z2030,(R (R Z6866 u68 68) u108 108),Z2030,Z2030⟩,Z3042,(R Z4494 u112 112)⟩,⟨⟨Z1342,Z6272,Z1342,Z1342⟩,⟨(R u109 Z2325 109),(R (R Z7551 u64 64) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3318,(R Z5208 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5257 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1382,(R Z6400 u64 64),Z1382,Z1382⟩,⟨(R u49 Z2496 49),(R Z7716 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3413⟩,⟨⟨Z267,(R Z5527 u112 112),Z267,Z267⟩,⟨(R u29 Z1555 29),Z6586,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2652 u20 20),Z3763⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5831 u103 103) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1836,(R Z6743 u68 68),Z1836,Z1836⟩,Z2958,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨(R Z1142 u88 88),Z6118,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2156,(R Z7127 u64 64),Z2156,Z2156⟩,Z3079,(R Z4572 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5290 u79 79) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1414,Z6436,Z1414,Z1414⟩,⟨(R u113 Z2517 113),Z7744,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3496⟩,⟨⟨(R Z323 u8 8),(R Z5572 u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6622,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2734,Z3850⟩,⟨⟨(R u84 Z920 84),(R Z5986 u68 68),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1936,(R Z6809 u68 68),Z1936,Z1936⟩,Z2987,Z4344⟩,⟨⟨(R Z1196 u88 88),Z6182,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2198,Z7312,Z2198,Z2198⟩,(R u109 (R u93 Z3151 93) 109),Z4666⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5424,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6518,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2550 113),(R Z7780 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3586⟩,⟨⟨Z466,Z5666,Z466,Z466⟩,⟨Z1761,Z6654,Z1761,Z1761⟩,(R Z2786 u120 120),Z3881⟩,⟨⟨(R u84 Z969 84),(R Z6018 u68 68),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1971,(R (R Z6849 u68 68) u108 108),Z1971,Z1971⟩,Z3020,Z4420⟩,⟨⟨Z1304,Z6238,Z1304,Z1304⟩,⟨Z2254,(R Z7530 u64 64),Z2254,Z2254⟩,Z3244,(R Z5093 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z5474,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1499 93),Z6554,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2589 49),(R (R Z7826 u64 64) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3641⟩,⟨⟨(R Z534 u12 12),(R Z5740 u96 96),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1819,(R Z6686 u64 64),Z1819,Z1819⟩,(R u56 (R u24 Z2850 24) 56),(R Z4178 u78 78)⟩,⟨⟨Z1042,(R Z6074 u108 108),Z1042,Z1042⟩,⟨(R u56 Z2038 56),(R Z6875 u68 68),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3048,Z4512⟩,⟨⟨Z1349,Z6288,Z1349,Z1349⟩,⟨(R u109 Z2361 109),Z7589,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3333,(R Z5216 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5266 u79 79) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1395,Z6412,Z1395,Z1395⟩,⟨(R u49 Z2505 49),Z7730,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3430⟩,⟨⟨(R u72 Z276 72),(R Z5533 u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1565 29),Z6594,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u84 Z2669 84),Z3773⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5854 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1847,(R (R Z6763 u64 64) u68 68),Z1847,Z1847⟩,Z2968,(R Z4246 u79 79)⟩,⟨⟨Z1146,Z6138,Z1146,Z1146⟩,⟨Z2179,(R Z7145 u108 108),Z2179,Z2179⟩,Z3085,(R Z4602 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5298 u79 79) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1437 u12 12) u20 20),Z6444,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2522,(R Z7751 u108 108),Z2522,Z2522⟩,Z3503⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5580 u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1733,(R Z6630 u108 108),Z1733,Z1733⟩,(R u56 Z2748 56),Z3860⟩,⟨⟨(R u84 Z924 84),(R Z5994 u68 68),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1945 u37 37) u46 46),(R Z6830 u68 68),(R (R Z1945 u37 37) u46 46),(R (R Z1945 u37 37) u46 46)⟩,Z2993,Z4362⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),Z6196,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2235,(R Z7376 u64 64),Z2235,Z2235⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),Z4686⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5434,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1487 93),Z6528,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2554 113),(R Z7795 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3613⟩,⟨⟨(R u76 Z488 76),(R (R Z5682 u103 103) u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1770,Z6662,Z1770,Z1770⟩,(R u56 Z2797 56),(R Z4130 u78 78)⟩,⟨⟨Z979,(R (R Z6026 u64 64) u68 68),Z979,Z979⟩,⟨Z1975,(R (R Z6855 u64 64) u68 68),Z1975,Z1975⟩,Z3028,(R Z4450 u112 112)⟩,⟨⟨Z1321,Z6254,Z1321,Z1321⟩,⟨(R Z2267 u12 12),(R Z7539 u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R Z3263 u111 111),(R (R Z5133 u78 78) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z5482 u103 103),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u29 Z1504 29),Z6562,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2603 113),Z7844,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩,⟨⟨(R u76 Z541 76),(R Z5752 u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1823,Z6694,Z1823,Z1823⟩,(R (R u56 Z2861 56) u64 64),(R Z4196 u79 79)⟩,⟨⟨(R u93 Z1076 93),Z6082,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u72 Z2069 72),(R (R Z6882 u64 64) u68 68),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3052,(R Z4530 u96 96)⟩,⟨⟨Z1355,Z6362,Z1355,Z1355⟩,⟨(R u47 (R u45 Z2385 45) 47),(R Z7604 u64 64),(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩,Z3351,(R (R Z5230 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5276 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1406,Z6420,Z1406,Z1406⟩,⟨(R u113 Z2509 113),Z7735,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3455⟩,⟨⟨(R u72 Z289 72),Z5545,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1592 93),(R Z6602 u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2681,Z3800⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5868 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1867 u68 68),(R Z6774 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2972,Z4316⟩,⟨⟨(R u24 Z1154 24),Z6150,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2183 u108 108),Z7207,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3093,(R Z4624 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5310 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z6496,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u49 Z2526 49),(R Z7762 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3547⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),Z5608,(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,⟨Z1737,(R Z6638 u108 108),Z1737,Z1737⟩,Z2769,Z3868⟩,⟨⟨Z934,(R (R Z6002 u68 68) u108 108),Z934,Z934⟩,⟨Z1956,(R (R Z6841 u68 68) u108 108),Z1956,Z1956⟩,Z2997,Z4381⟩,⟨⟨(R u29 Z1255 29),Z6210,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7514,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3202,(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5441,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1491 93),Z6536,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2558 113),(R Z7800 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3617⟩,⟨⟨(R u76 Z501 76),(R Z5699 u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1791,(R Z6670 u64 64),Z1791,Z1791⟩,(R (R Z2834 u103 103) u120 120),(R Z4138 u78 78)⟩,⟨⟨(R u84 Z1019 84),Z6038,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1987,(R (R Z6862 u64 64) u68 68),Z1987,Z1987⟩,Z3032,(R Z4470 u96 96)⟩,⟨⟨Z1327,Z6262,Z1327,Z1327⟩,⟨(R u109 Z2317 109),Z7543,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z5160 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5500 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1508 29),Z6570,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2613 113),Z3677⟩,⟨⟨(R u76 Z548 76),Z5776,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1828,Z6702,Z1828,Z1828⟩,(R u113 Z2927 113),(R (R Z4210 u79 79) u96 96)⟩,⟨⟨Z1105,Z6092,Z1105,Z1105⟩,⟨(R u109 Z2116 109),(R Z6970 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3061,(R Z4542 u96 96)⟩,⟨⟨Z1359,Z6372,Z1359,Z1359⟩,⟨(R u47 (R u45 Z2396 45) 47),Z7625,(R u47 (R u45 Z2396 45) 47),(R u47 (R u45 Z2396 45) 47)⟩,Z3357,(R (R Z5242 u79 79) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5251 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1369,Z6390,Z1369,Z1369⟩,⟨(R u49 Z2492 49),(R Z7704 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3382⟩,⟨⟨Z255,Z5522,Z255,Z255⟩,⟨(R u93 Z1535 93),Z6580,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2626,Z3758⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5823 u103 103) u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1833,(R (R Z6730 u64 64) u68 68),Z1833,Z1833⟩,Z2946,(R Z4228 u79 79)⟩,⟨⟨Z1131,Z6102,Z1131,Z1131⟩,⟨Z2150,Z7029,Z2150,Z2150⟩,Z3072,(R Z4560 u103 103)⟩⟩,⟨⟨⟨Z35,(R (R Z5286 u79 79) u103 103),Z35,Z35⟩,⟨Z1411,Z6430,Z1411,Z1411⟩,⟨(R u113 Z2514 113),(R Z7740 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3491⟩,⟨⟨Z315,(R Z5560 u103 103),Z315,Z315⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6616,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2719 113),Z3830⟩,⟨⟨(R Z906 u20 20),(R Z5974 u68 68),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z1906 109),(R Z6801 u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2983,(R Z4338 u103 103)⟩,⟨⟨Z1167,(R Z6166 u64 64),Z1167,Z1167⟩,⟨(R Z2188 u108 108),(R (R Z7277 u64 64) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5420 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u76 Z1455 76),(R Z6508 u108 108),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2531 49),(R Z7777 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3581⟩,⟨⟨(R u65 Z447 65),(R Z5644 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1755,(R Z6648 u108 108),Z1755,Z1755⟩,(R Z2783 u120 120),Z3877⟩,⟨⟨(R Z960 u20 20),(R Z6012 u68 68),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1966,(R Z6846 u68 68),Z1966,Z1966⟩,Z3009,(R Z4404 u112 112)⟩,⟨⟨(R u93 Z1287 93),Z6226,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2247,Z7527,Z2247,Z2247⟩,Z3211,(R (R (R Z5068 u78 78) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5464,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1496 93),Z6548,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2579 49),(R Z7816 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3633⟩,⟨⟨Z525,(R (R (R Z5727 u96 96) u103 103) u112 112),Z525,Z525⟩,⟨Z1815,Z6680,Z1815,Z1815⟩,(R Z2839 u103 103),(R Z4162 u78 78)⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z6062,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z2032,(R (R Z6867 u68 68) u108 108),Z2032,Z2032⟩,Z3044,(R Z4496 u112 112)⟩,⟨⟨Z1343,Z6274,Z1343,Z1343⟩,⟨(R u109 Z2326 109),Z7559,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3319,(R (R Z5211 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5258 u79 79) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1383,Z6406,Z1383,Z1383⟩,⟨(R u49 Z2497 49),(R (R Z7717 u64 64) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3417⟩,⟨⟨(R Z269 u8 8),Z5529,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1556 29),Z6588,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u84 Z2663 84),Z3764⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5844 u112 112),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1837,(R Z6745 u68 68),Z1837,Z1837⟩,Z2959,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨(R Z1143 u88 88),Z6126,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2159 u41 41) u46 46),Z7129,(R (R Z2159 u41 41) u46 46),(R (R Z2159 u41 41) u46 46)⟩,Z3080,Z4580⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5291 u79 79) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1417,Z6438,Z1417,Z1417⟩,⟨(R u113 Z2518 113),(R Z7747 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3498⟩,⟨⟨(R u72 Z329 72),Z5574,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6624,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u56 Z2736 56),Z3854⟩,⟨⟨(R u84 Z921 84),(R Z5988 u68 68),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1937,(R (R Z6811 u68 68) u108 108),Z1937,Z1937⟩,Z2988,Z4346⟩,⟨⟨(R Z1198 u88 88),Z6184,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2199,Z7323,Z2199,Z2199⟩,Z3158,(R Z4674 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5425,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1484 93),Z6520,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2551 113),(R (R Z7781 u64 64) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3589⟩,⟨⟨Z476,Z5669,Z476,Z476⟩,⟨Z1762,Z6656,Z1762,Z1762⟩,Z2787,Z3882⟩,⟨⟨(R u84 Z970 84),(R Z6020 u68 68),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1972,(R Z6850 u68 68),Z1972,Z1972⟩,Z3021,(R Z4426 u96 96)⟩,⟨⟨Z1307,Z6242,Z1307,Z1307⟩,⟨Z2259,Z7531,Z2259,Z2259⟩,(R Z3258 u111 111),(R (R Z5104 u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5476 u112 112),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1501 29),Z6556,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2590 49),(R Z7830 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3642⟩,⟨⟨(R Z535 u12 12),(R (R Z5744 u96 96) u112 112),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1820,(R Z6688 u64 64),Z1820,Z1820⟩,(R u56 (R u24 Z2853 24) 56),(R Z4182 u78 78)⟩,⟨⟨(R u29 Z1044 29),(R Z6076 u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u56 Z2042 56),(R Z6876 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3049,(R Z4518 u96 96)⟩,⟨⟨Z1352,(R Z6290 u64 64),Z1352,Z1352⟩,⟨(R u109 Z2363 109),(R Z7590 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3335,(R (R Z5217 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5267 u79 79) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1396,Z6414,Z1396,Z1396⟩,⟨(R u113 Z2506 113),(R Z7731 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3451⟩,⟨⟨(R u72 Z277 72),(R Z5535 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1567 29),Z6596,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u84 Z2670 84),Z3793⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5855 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1850,(R Z6766 u68 68),Z1850,Z1850⟩,Z2969,(R Z4248 u79 79)⟩,⟨⟨(R Z1147 u88 88),(R Z6142 u108 108),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2180,(R Z7153 u108 108),Z2180,Z2180⟩,Z3087,(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5304 u79 79) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z6446 u64 64),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u49 Z2523 49),(R Z7752 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3505⟩,⟨⟨(R u72 Z383 72),Z5585,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1734,(R Z6632 u108 108),Z1734,Z1734⟩,(R u56 Z2749 56),Z3861⟩,⟨⟨(R u84 Z925 84),(R Z5996 u68 68),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1948 u37 37) u46 46),(R (R Z6838 u64 64) u68 68),(R (R Z1948 u37 37) u46 46),(R (R Z1948 u37 37) u46 46)⟩,Z2994,Z4364⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),Z6198,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7382 u64 64) u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3195,Z4688⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5436,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1488 93),(R Z6530 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2555 113),(R Z7797 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3614⟩,⟨⟨(R u76 Z489 76),(R Z5688 u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1787,Z6664,Z1787,Z1787⟩,Z2803,(R Z4132 u78 78)⟩,⟨⟨Z980,(R (R Z6028 u64 64) u68 68),Z980,Z980⟩,⟨Z1976,(R (R Z6856 u68 68) u108 108),Z1976,Z1976⟩,Z3029,(R Z4452 u112 112)⟩,⟨⟨Z1322,Z6256,Z1322,Z1322⟩,⟨(R u109 Z2314 109),Z7540,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3291,(R (R (R Z5140 u78 78) u96 96) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z5483 u103 103) u112 112),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u29 Z1505 29),Z6564,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2604 113),Z7846,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩,⟨⟨(R u76 Z542 76),(R Z5753 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1825,Z6696,Z1825,Z1825⟩,Z2893,(R Z4202 u79 79)⟩,⟨⟨(R u93 Z1082 93),Z6086,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z6931 u64 64),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,Z3054,(R Z4532 u96 96)⟩,⟨⟨Z1356,Z6366,Z1356,Z1356⟩,⟨(R u47 (R u45 Z2386 45) 47),(R Z7605 u108 108),(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩,Z3352,(R Z5235 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5277 u79 79) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1407,(R Z6422 u108 108),Z1407,Z1407⟩,⟨(R u113 Z2510 113),Z7736,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3456⟩,⟨⟨Z292,Z5548,Z292,Z292⟩,⟨(R u93 Z1594 93),Z6606,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2682 49),Z3803⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5954 u68 68),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z6778 u64 64) u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z2973,Z4318⟩,⟨⟨(R u24 Z1155 24),Z6154,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2184 u108 108),(R Z7247 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3096,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5311 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1448 84),Z6498,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u49 Z2527 49),(R Z7767 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3566⟩,⟨⟨Z406,(R Z5620 u112 112),Z406,Z406⟩,⟨Z1749,(R Z6640 u108 108),Z1749,Z1749⟩,Z2778,Z3873⟩,⟨⟨Z936,(R (R Z6004 u68 68) u108 108),Z936,Z936⟩,⟨Z1957,(R Z6842 u68 68),Z1957,Z1957⟩,Z2998,Z4382⟩,⟨⟨(R u29 Z1266 29),Z6212,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2241 u111 111),(R Z7521 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3206,(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5445,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1492 93),Z6538,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2575,(R Z7801 u108 108),Z2575,Z2575⟩,Z3618⟩,⟨⟨Z505,(R Z5700 u112 112),Z505,Z505⟩,⟨Z1799,(R Z6672 u64 64),Z1799,Z1799⟩,(R Z2835 u120 120),(R Z4140 u78 78)⟩,⟨⟨(R u84 Z1024 84),Z6046,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u47 Z1994 47),(R (R Z6863 u68 68) u108 108),(R u47 Z1994 47),(R u47 Z1994 47)⟩,Z3035,Z4476⟩,⟨⟨Z1329,(R Z6266 u108 108),Z1329,Z1329⟩,⟨(R u109 Z2322 109),Z7544,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z5167 u78 78) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5501 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1509 29),Z6572,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2614 113),Z3715⟩,⟨⟨(R Z564 u79 79),Z5787,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1829,(R Z6706 u64 64),Z1829,Z1829⟩,(R u113 Z2928 113),(R (R Z4212 u79 79) u96 96)⟩,⟨⟨(R u24 Z1107 24),Z6094,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2121 109),(R Z6991 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3062,(R Z4546 u96 96)⟩,⟨⟨Z1360,(R Z6374 u108 108),Z1360,Z1360⟩,⟨(R u47 (R u45 Z2397 45) 47),Z7688,(R u47 (R u45 Z2397 45) 47),(R u47 (R u45 Z2397 45) 47)⟩,Z3359,(R Z5244 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5253 u79 79) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1370,Z6394,Z1370,Z1370⟩,⟨(R u49 Z2493 49),(R Z7711 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3385⟩,⟨⟨Z256,(R Z5524 u103 103),Z256,Z256⟩,⟨Z1553,Z6582,Z1553,Z1553⟩,Z2628,Z3759⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z5829 u103 103) u112 112),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1834,(R Z6734 u68 68),Z1834,Z1834⟩,Z2949,(R Z4230 u79 79)⟩,⟨⟨Z1140,Z6106,Z1140,Z1140⟩,⟨Z2151,(R Z7035 u64 64),Z2151,Z2151⟩,(R Z3074 u64 64),Z4564⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1412,Z6432,Z1412,Z1412⟩,⟨(R u113 Z2515 113),(R Z7741 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3493⟩,⟨⟨Z320,(R (R Z5561 u103 103) u112 112),Z320,Z320⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6618,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2720 113),Z3843⟩,⟨⟨(R Z907 u20 20),(R Z5978 u68 68),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1920 u103 103),(R (R Z6805 u64 64) u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2984,(R Z4340 u103 103)⟩,⟨⟨Z1193,(R Z6168 u64 64),Z1193,Z1193⟩,⟨Z2189,Z7285,Z2189,Z2189⟩,(R u109 (R u93 Z3147 93) 109),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5421,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z6512,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u49 Z2532 49),(R Z7778 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3582⟩,⟨⟨Z455,(R Z5645 u112 112),Z455,Z455⟩,⟨Z1756,(R (R Z6650 u64 64) u108 108),Z1756,Z1756⟩,(R Z2784 u120 120),Z3878⟩,⟨⟨(R u84 Z967 84),(R Z6014 u68 68),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1967,(R (R Z6847 u64 64) u68 68),Z1967,Z1967⟩,Z3015,Z4410⟩,⟨⟨(R u93 Z1292 93),(R Z6230 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2248,Z7528,Z2248,Z2248⟩,(R (R Z3233 u61 61) u64 64),(R Z5088 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5466,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1497 93),Z6550,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2587 49),(R Z7824 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3635⟩,⟨⟨Z531,(R (R Z5733 u96 96) u112 112),Z531,Z531⟩,⟨(R Z1817 u103 103),Z6682,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 (R u24 Z2844 24) 56),(R Z4166 u78 78)⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z6066,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R u56 Z2033 56),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3046,Z4503⟩,⟨⟨Z1347,Z6278,Z1347,Z1347⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7587 u64 64),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3320,(R Z5212 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5260 u79 79) u96 96) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1386,Z6408,Z1386,Z1386⟩,⟨(R u49 Z2498 49),Z7725,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3422⟩,⟨⟨(R Z270 u8 8),Z5531,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1557 29),Z6590,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u84 Z2664 84),Z3765⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R Z5845 u112 112),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1838,(R (R Z6747 u64 64) u68 68),Z1838,Z1838⟩,Z2962,(R Z4242 u79 79)⟩,⟨⟨(R Z1144 u88 88),Z6130,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2170,Z7132,Z2170,Z2170⟩,Z3082,Z4588⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5293 u79 79) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1420,Z6440,Z1420,Z1420⟩,⟨(R u113 Z2519 113),(R Z7748 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3500⟩,⟨⟨(R u72 Z332 72),(R Z5578 u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1712,(R Z6626 u64 64),Z1712,Z1712⟩,Z2742,Z3855⟩,⟨⟨(R u84 Z922 84),(R Z5990 u68 68),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1940,(R Z6813 u68 68),Z1940,Z1940⟩,Z2990,(R Z4350 u112 112)⟩,⟨⟨Z1200,Z6190,Z1200,Z1200⟩,⟨Z2209,(R Z7352 u64 64),Z2209,Z2209⟩,(R (R Z3180 u61 61) u64 64),(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5426 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1485 93),Z6522,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2552 113),Z7789,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩,⟨⟨Z478,Z5671,Z478,Z478⟩,⟨Z1763,Z6658,Z1763,Z1763⟩,(R u56 Z2795 56),(R (R Z4122 u78 78) u79 79)⟩,⟨⟨(R u84 Z971 84),(R Z6022 u68 68),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1973,(R Z6851 u68 68),Z1973,Z1973⟩,Z3023,Z4436⟩,⟨⟨Z1315,Z6244,Z1315,Z1315⟩,⟨(R Z2265 u12 12),(R Z7532 u108 108),(R Z2265 u12 12),(R Z2265 u12 12)⟩,(R Z3260 u111 111),(R (R Z5110 u78 78) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5478,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1502 29),Z6558,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2591 49),(R (R Z7831 u64 64) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3645⟩,⟨⟨(R Z536 u12 12),(R (R Z5745 u96 96) u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1821,Z6690,Z1821,Z1821⟩,(R u56 (R u24 Z2856 24) 56),(R Z4186 u78 78)⟩,⟨⟨Z1065,Z6078,Z1065,Z1065⟩,⟨(R u56 Z2044 56),(R (R Z6877 u64 64) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3050,(R Z4526 u96 96)⟩,⟨⟨Z1353,Z6350,Z1353,Z1353⟩,⟨(R u47 (R u45 Z2383 45) 47),(R Z7596 u64 64),(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩,Z3337,(R Z5225 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5269 u79 79) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1401,Z6416,Z1401,Z1401⟩,⟨(R u113 Z2507 113),Z7733,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3452⟩,⟨⟨(R u72 Z285 72),(R (R Z5537 u96 96) u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1569 29),(R Z6598 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u84 Z2674 84),Z3794⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5856 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,(R Z6770 u68 68),Z1856,Z1856⟩,Z2970,(R Z4252 u79 79)⟩,⟨⟨Z1148,Z6146,Z1148,Z1148⟩,⟨Z2181,(R (R Z7157 u64 64) u108 108),Z2181,Z2181⟩,Z3089,Z4612⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5305 u79 79) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1441 84),(R Z6448 u64 64),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u49 Z2524 49),(R (R Z7753 u64 64) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3506⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5593 u112 112),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1735,(R Z6634 u108 108),Z1735,Z1735⟩,(R u56 Z2750 56),Z3864⟩,⟨⟨Z926,(R Z5998 u68 68),Z926,Z926⟩,⟨(R Z1950 u46 46),(R Z6839 u68 68),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2995,Z4374⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),Z6202,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7390,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3196,(R Z4698 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5438 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1489 93),(R Z6532 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2556 113),(R Z7798 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3615⟩,⟨⟨(R u76 Z499 76),Z5695,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1788,Z6666,Z1788,Z1788⟩,Z2828,(R Z4134 u78 78)⟩,⟨⟨Z988,Z6030,Z988,Z988⟩,⟨Z1983,(R Z6858 u68 68),Z1983,Z1983⟩,Z3030,Z4462⟩,⟨⟨Z1323,Z6258,Z1323,Z1323⟩,⟨(R u109 Z2315 109),Z7541,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3311 u112 112) u120 120),(R Z5148 u78 78)⟩⟩,⟨⟨⟨Z194,(R Z5489 u112 112),Z194,Z194⟩,⟨(R u29 Z1506 29),(R Z6566 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2605 113),(R Z7848 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3672⟩,⟨⟨(R u76 Z546 76),(R Z5762 u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1826,(R Z6698 u64 64),Z1826,Z1826⟩,(R u49 Z2895 49),(R Z4206 u79 79)⟩,⟨⟨(R u93 Z1083 93),Z6088,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2110 109),Z6951,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3056,(R (R Z4534 u96 96) u112 112)⟩,⟨⟨Z1357,Z6368,Z1357,Z1357⟩,⟨(R u47 (R u45 Z2393 45) 47),(R Z7611 u64 64),(R u47 (R u45 Z2393 45) 47),(R u47 (R u45 Z2393 45) 47)⟩,Z3353,(R (R Z5236 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5280 u79 79) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1408,(R Z6424 u108 108),Z1408,Z1408⟩,⟨(R u113 Z2511 113),Z7737,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3458⟩,⟨⟨(R Z298 u78 78),Z5550,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u24 Z1617 24),Z6608,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R (R Z2705 u37 37) u61 61),Z3823⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5958 u68 68),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6797 u68 68),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,Z2975,Z4330⟩,⟨⟨(R u24 Z1158 24),Z6156,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2185 u108 108),(R Z7264 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3101 u108 108),(R (R Z4632 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5312 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u76 Z1449 76),Z6500,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u49 Z2528 49),(R Z7769 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3572⟩,⟨⟨(R u1 Z408 1),(R (R Z5627 u103 103) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1751,(R Z6642 u108 108),Z1751,Z1751⟩,Z2780,Z3874⟩,⟨⟨(R Z957 u20 20),(R Z6006 u68 68),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1961,(R Z6843 u68 68),Z1961,Z1961⟩,Z2999,Z4383⟩,⟨⟨(R u29 Z1267 29),Z6214,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2243,Z7522,Z2243,Z2243⟩,Z3207,Z4728⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5449 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1493 93),(R Z6542 u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2576 49),(R (R Z7802 u64 64) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3619⟩,⟨⟨(R Z510 u78 78),(R Z5701 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1800,Z6674,Z1800,Z1800⟩,(R (R Z2836 u103 103) u120 120),(R Z4142 u78 78)⟩,⟨⟨(R u84 Z1030 84),Z6050,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u47 Z1995 47),(R (R Z6864 u68 68) u108 108),(R u47 Z1995 47),(R u47 Z1995 47)⟩,Z3037,Z4486⟩,⟨⟨Z1330,(R Z6268 u108 108),Z1330,Z1330⟩,⟨(R u109 Z2323 109),(R Z7545 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z5173 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5510 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1510 29),(R Z6574 u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2615 113),Z3729⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5791 u103 103) u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1830,(R Z6708 u64 64),Z1830,Z1830⟩,(R u113 Z2933 113),(R Z4216 u79 79)⟩,⟨⟨(R u24 Z1108 24),Z6096,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2122 109),(R Z7008 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3066,(R Z4548 u96 96)⟩,⟨⟨Z1362,Z6378,Z1362,Z1362⟩,⟨(R u47 (R u45 Z2398 45) 47),(R Z7690 u108 108),(R u47 (R u45 Z2398 45) 47),(R u47 (R u45 Z2398 45) 47)⟩,Z3372,(R Z5246 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5256 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1380,(R Z6398 u64 64),Z1380,Z1380⟩,⟨(R u49 Z2494 49),(R Z7715 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3405⟩,⟨⟨Z265,Z5526,Z265,Z265⟩,⟨(R u29 Z1554 29),Z6584,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u56 Z2645 56),Z3762⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5830 u103 103) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1835,(R (R Z6741 u68 68) u108 108),Z1835,Z1835⟩,Z2952,(R Z4232 u79 79)⟩,⟨⟨Z1141,Z6114,Z1141,Z1141⟩,⟨Z2152,Z7087,Z2152,Z2152⟩,(R Z3077 u64 64),Z4568⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5289 u79 79) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1413,Z6434,Z1413,Z1413⟩,⟨(R u113 Z2516 113),Z7743,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3495⟩,⟨⟨(R Z321 u8 8),(R Z5567 u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6620,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2731,Z3847⟩,⟨⟨Z908,(R Z5980 u68 68),Z908,Z908⟩,⟨Z1924,(R Z6808 u68 68),Z1924,Z1924⟩,Z2986,Z4342⟩,⟨⟨(R Z1195 u88 88),Z6178,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2197,(R Z7291 u64 64),Z2197,Z2197⟩,(R u109 (R u93 Z3150 93) 109),Z4664⟩⟩,⟨⟨⟨Z88,Z5422,Z88,Z88⟩,⟨(R u29 Z1469 29),Z6514,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2549 113),(R Z7779 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3585⟩,⟨⟨Z459,(R (R Z5658 u96 96) u112 112),Z459,Z459⟩,⟨Z1759,(R (R Z6652 u64 64) u108 108),Z1759,Z1759⟩,Z2785,Z3879⟩,⟨⟨(R u84 Z968 84),(R Z6016 u68 68),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1969,(R Z6848 u68 68),Z1969,Z1969⟩,Z3018,Z4414⟩,⟨⟨(R u93 Z1293 93),(R Z6232 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2253,Z7529,Z2253,Z2253⟩,Z3242,(R Z5092 u78 78)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z5473 u103 103),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u93 Z1498 93),Z6552,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2588 49),(R Z7825 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩,⟨⟨(R Z533 u12 12),(R (R Z5738 u96 96) u112 112),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1818,Z6684,Z1818,Z1818⟩,(R u56 (R u24 Z2847 24) 56),(R (R Z4170 u78 78) u112 112)⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z6070,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R u56 Z2036 56),(R Z6874 u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3047,Z4504⟩,⟨⟨Z1348,Z6280,Z1348,Z1348⟩,⟨(R u109 Z2360 109),Z7588,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3328,(R (R Z5214 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1394,Z6410,Z1394,Z1394⟩,⟨(R u49 Z2499 49),(R Z7726 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3427⟩,⟨⟨(R Z273 u8 8),(R Z5532 u96 96),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u29 Z1564 29),Z6592,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2668,Z3767⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z5850,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨Z1845,(R (R Z6757 u68 68) u108 108),Z1845,Z1845⟩,Z2965,(R Z4244 u79 79)⟩,⟨⟨(R Z1145 u88 88),Z6134,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2171,(R Z7136 u64 64),Z2171,Z2171⟩,Z3083,Z4600⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5296 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1426,Z6442,Z1426,Z1426⟩,⟨(R u113 Z2521 113),(R Z7749 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3501⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5579 u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1723,(R Z6628 u64 64),Z1723,Z1723⟩,(R u56 Z2746 56),Z3857⟩,⟨⟨(R u84 Z923 84),(R Z5992 u68 68),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1943,(R (R Z6817 u64 64) u68 68),Z1943,Z1943⟩,Z2991,(R Z4352 u112 112)⟩,⟨⟨(R u24 Z1203 24),Z6194,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2229,(R Z7361 u64 64),Z2229,Z2229⟩,(R (R (R Z3181 u46 46) u61 61) u64 64),Z4684⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5433,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1486 93),Z6526,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2553 113),(R Z7790 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3593⟩,⟨⟨(R Z483 u12 12),(R Z5675 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1765,Z6660,Z1765,Z1765⟩,(R u56 Z2796 56),(R (R Z4124 u78 78) u79 79)⟩,⟨⟨(R u84 Z972 84),(R Z6024 u68 68),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1974,(R Z6853 u68 68),Z1974,Z1974⟩,Z3026,(R Z4440 u103 103)⟩,⟨⟨Z1317,Z6252,Z1317,Z1317⟩,⟨(R Z2266 u12 12),(R Z7538 u64 64),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R Z3261 u111 111),(R (R Z5122 u78 78) u112 112)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5479,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u29 Z1503 29),Z6560,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2602 113),Z7835,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3647⟩,⟨⟨(R Z537 u12 12),(R (R Z5746 u96 96) u112 112),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1822,Z6692,Z1822,Z1822⟩,(R u56 (R u24 Z2859 24) 56),(R Z4194 u79 79)⟩,⟨⟨(R u93 Z1070 93),Z6080,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u56 Z2047 56),(R (R Z6880 u64 64) u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3051,(R Z4528 u96 96)⟩,⟨⟨Z1354,Z6358,Z1354,Z1354⟩,⟨(R u47 (R u45 Z2384 45) 47),(R Z7598 u108 108),(R u47 (R u45 Z2384 45) 47),(R u47 (R u45 Z2384 45) 47)⟩,Z3339,(R (R Z5227 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5272 u79 79) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1404,Z6418,Z1404,Z1404⟩,⟨(R u113 Z2508 113),(R Z7734 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3454⟩,⟨⟨(R u72 Z286 72),(R Z5543 u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1590 93),(R Z6600 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2675 u120 120),Z3799⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5866 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z6772 u68 68) u108 108),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,Z2971,Z4314⟩,⟨⟨(R u24 Z1149 24),Z6148,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2182,Z7165,Z2182,Z2182⟩,Z3091,Z4614⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5306 u79 79) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u76 Z1442 76),Z6494,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2525 49),Z7761,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3517⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z5603 u96 96) u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1736,(R Z6636 u108 108),Z1736,Z1736⟩,Z2754,Z3866⟩,⟨⟨Z927,(R Z6000 u68 68),Z927,Z927⟩,⟨Z1951,(R Z6840 u68 68),Z1951,Z1951⟩,Z2996,(R Z4380 u96 96)⟩,⟨⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R Z6206 u108 108),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7493,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3198,(R Z4702 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5440,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1490 93),Z6534,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2557 113),(R Z7799 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3616⟩,⟨⟨(R u76 Z500 76),Z5697,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1789,Z6668,Z1789,Z1789⟩,Z2831,(R Z4136 u78 78)⟩,⟨⟨(R u84 Z1017 84),Z6034,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1984,(R Z6860 u68 68),Z1984,Z1984⟩,Z3031,Z4464⟩,⟨⟨Z1325,Z6260,Z1325,Z1325⟩,⟨(R u109 Z2316 109),Z7542,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3312 u96 96) u120 120),(R Z5150 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5494 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1507 29),(R Z6568 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2612 113),Z3675⟩,⟨⟨(R u76 Z547 76),(R (R Z5763 u103 103) u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1827,(R Z6700 u64 64),Z1827,Z1827⟩,(R u113 Z2921 113),(R Z4208 u79 79)⟩,⟨⟨Z1095,Z6090,Z1095,Z1095⟩,⟨(R u109 Z2115 109),(R Z6958 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3060,(R (R Z4536 u96 96) u112 112)⟩,⟨⟨Z1358,Z6370,Z1358,Z1358⟩,⟨(R u47 (R u45 Z2395 45) 47),(R (R Z7617 u64 64) u108 108),(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩,Z3355,(R (R Z5239 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5283 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1409,Z6426,Z1409,Z1409⟩,⟨(R u113 Z2512 113),Z7738,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3488⟩,⟨⟨Z300,(R Z5554 u112 112),Z300,Z300⟩,⟨(R (R Z1629 u16 16) u64 64),Z6610,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2708 113),Z3827⟩,⟨⟨Z883,(R Z5962 u68 68),Z883,Z883⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6798 u68 68),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,Z2976,Z4334⟩,⟨⟨Z1160,Z6158,Z1160,Z1160⟩,⟨(R Z2186 u108 108),(R Z7271 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3102 u108 108),(R Z4640 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5418,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z6502,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u49 Z2529 49),(R Z7775 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3574⟩,⟨⟨(R (R Z429 u13 13) u41 41),(R Z5633 u112 112),(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨Z1752,(R Z6644 u108 108),Z1752,Z1752⟩,(R Z2781 u120 120),Z3875⟩,⟨⟨(R Z958 u20 20),(R Z6008 u68 68),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1962,(R Z6844 u68 68),Z1962,Z1962⟩,Z3005,Z4388⟩,⟨⟨(R u93 Z1281 93),Z6218,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2244,Z7523,Z2244,Z2244⟩,Z3208,(R (R (R Z5062 u78 78) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5456 u96 96) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1494 93),(R Z6544 u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2577 49),Z7810,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3620⟩,⟨⟨Z512,(R Z5716 u96 96),Z512,Z512⟩,⟨(R Z1812 u103 103),Z6676,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z6052,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1996,(R (R Z6865 u68 68) u108 108),Z1996,Z1996⟩,Z3038,Z4492⟩,⟨⟨Z1341,Z6270,Z1341,Z1341⟩,⟨(R u109 Z2324 109),(R Z7547 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3317,(R (R Z5178 u78 78) u112 112)⟩⟩,⟨⟨⟨Z244,Z5514,Z244,Z244⟩,⟨(R u93 Z1531 93),(R Z6576 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2616 113),Z3732⟩,⟨⟨(R u76 Z594 76),(R Z5808 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1831,(R Z6710 u64 64),Z1831,Z1831⟩,(R u113 Z2939 113),(R (R Z4224 u79 79) u103 103)⟩,⟨⟨(R u24 Z1111 24),(R Z6098 u64 64),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2133,(R Z7017 u108 108),Z2133,Z2133⟩,Z3067,Z4553⟩,⟨⟨Z1365,Z6382,Z1365,Z1365⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z7696 u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3373,(R Z5249 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24416 ok24416)
