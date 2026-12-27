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
private def s23651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067101294636) (lf 57349) (lf 57349)) (node (lf 65424633159703) (lf 747687708499165220) (lf 65424633159703) (lf 65424633159703)) (lf 1827019) (lf 141304358953199)) (node (node (lf 1206988890263601156) (lf 17046683726) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362592311) (lf 140754334384208) (lf 4362592311) (lf 4362592311)) (lf 7047274567) (lf 3424567)) (node (node (lf 12349259924) (lf 918829986595995694) (lf 12349259924) (lf 12349259924)) (node (lf 57729259970569) (lf 17180590088) (lf 57729259970569) (lf 57729259970569)) (lf 1144045712696983726) (lf 3424633)) (node (node (lf 7315234829) (lf 127553751547912) (lf 7315234829) (lf 7315234829)) (node (lf 16309199059) (lf 882806687940509752) (lf 16309199059) (lf 16309199059)) (lf 136905775440055) (lf 136352529055774))) (node (node (node (lf 1409359877) (lf 116559910174766) (lf 1409359877) (lf 1409359877)) (node (lf 9076653868811560468630) (lf 140754334023716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 193520556769360) (lf 3195139)) (node (node (lf 43433863667727) (lf 963864884028997662) (lf 43433863667727) (lf 43433863667727)) (node (lf 565315) (lf 1108015258624950299) (lf 565315) (lf 565315)) (lf 16577781927) (lf 3293509)) (node (node (lf 1466531) (lf 9150539919346505515054) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 1153029266276384782) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007157) (lf 13086867491)) (node (node (lf 131403384971431) (lf 891797947766325260) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206597) (lf 9076689904751377694788) (lf 134705007206597) (lf 134705007206597)) (lf 66528440295513) (lf 900815593925050414))) (node (node (node (lf 1105927) (lf 112162400469046) (lf 1105927) (lf 1105927)) (node (lf 16711622837) (lf 101165472350264) (lf 16711622837) (lf 16711622837)) (lf 1892547) (lf 3244301)) (node (node (lf 14161207443) (lf 7822203208151649861676) (lf 14161207443) (lf 14161207443)) (node (lf 117111747289221) (lf 140747420631048) (lf 117111747289221) (lf 117111747289221)) (lf 15906726059) (lf 3277145)) (node (node (lf 10846928735012479320070) (lf 918834385984782390) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724033677) (lf 1153035863883120662) (lf 114912724033677) (lf 114912724033677)) (lf 139104933028069) (lf 12214362166)) (node (node (lf 92487031301390908245950482) (lf 891797947900542990) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426780905495) (lf 140750776631366) (lf 65426780905495) (lf 65426780905495)) (lf 141303956283577) (lf 963880284506996808))) (node (node (node (lf 13356032135) (lf 112163608428616) (lf 13356032135) (lf 13356032135)) (node (lf 2056383) (lf 936857584546742342) (lf 2056383) (lf 2056383)) (lf 7852564549) (lf 3227941)) (node (node (lf 47832447049751) (lf 7527172396562072010796) (lf 47832447049751) (lf 47832447049751)) (node (lf 1035945575395639430) (lf 1107993268392067080) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1135037413930401964) (lf 3309923)) (node (node (lf 12349391012) (lf 90170356359204) (lf 12349391012) (lf 12349391012)) (node (lf 12322920481182758551622) (lf 8781587017975575740452) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 66528440377399) (lf 786499)) (node (node (lf 101716973625493) (lf 85222083985428) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 9076897092324469669996) (lf 53332287348809) (lf 53332287348809)) (lf 2056427) (lf 138551552344160)))) (node (node (node (node (lf 155655) (lf 11543363628) (lf 155655) (lf 155655)) (node (lf 101717107859607) (lf 1130512369127571492) (lf 101717107859607) (lf 101717107859607)) (lf 1728667) (lf 9445881521099734106334)) (node (node (lf 11610988683) (lf 138552693194836) (lf 11610988683) (lf 11610988683)) (node (lf 4228309023) (lf 134150821412952) (lf 4228309023) (lf 4228309023)) (lf 7449927719) (lf 3309881)) (node (node (lf 1269899) (lf 1116988373153087534) (lf 1269899) (lf 1269899)) (node (lf 57730333745161) (lf 140753863868424) (lf 57730333745161) (lf 57730333745161)) (lf 893033) (lf 3375485)) (node (node (lf 130304812884109) (lf 135250333057032) (lf 130304812884109) (lf 130304812884109)) (node (lf 16309182611) (lf 1153035866164822072) (lf 16309182611) (lf 16309182611)) (lf 140204310323415) (lf 900814494413422636))) (node (node (node (lf 2483134469) (lf 138550143057966) (lf 2483134469) (lf 2483134469)) (node (lf 66524816023607) (lf 936839992360697894) (lf 66524816023607) (lf 66524816023607)) (lf 827427) (lf 3449251)) (node (node (lf 11745222791) (lf 98962489376798) (lf 11745222791) (lf 11745222791)) (node (lf 1630403) (lf 140753327317100) (lf 1630403) (lf 1630403)) (lf 13282196222757368004680) (lf 3260743)) (node (node (lf 10773348927598900822020) (lf 9372062977818008420398) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162629) (lf 1153022669609173012) (lf 59928820162629) (lf 59928820162629)) (lf 68727597867061) (lf 548894)) (node (node (lf 1071952929991475342) (lf 1062934733606715404) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269653364932) (lf 1044942872669519940) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 66528306077753) (lf 107214464090164))) (node (node (node (lf 4764803079) (lf 136351656640566) (lf 4764803079) (lf 4764803079)) (node (lf 499763) (lf 1107986673805738040) (lf 499763) (lf 499763)) (lf 1925283) (lf 3277077)) (node (node (lf 12147925139) (lf 9297942734051098345516) (lf 12147925139) (lf 12147925139)) (node (lf 8412670172895966150788) (lf 891802890870751240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1941613) (lf 3473755)) (node (node (lf 11745419399) (lf 112156629106752) (lf 11745419399) (lf 11745419399)) (node (lf 8707854109071898132676) (lf 7674674287159932289060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905641205941) (lf 1597504)) (node (node (lf 12282388627) (lf 1062934733740933134) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 1153055658313941062) (lf 135804653068487) (lf 135804653068487)) (lf 9445854497302812360888) (lf 1117004870861127756))) (node (node (node (lf 1188989884648439812) (lf 138551887888456) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 2056363) (lf 1071965573368102982) (lf 2056363) (lf 2056363)) (lf 16443580645) (lf 3162407)) (node (node (lf 10256777044238822162438) (lf 9150503889449974857772) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57729259987013) (lf 1044943972181000200) (lf 57729259987013) (lf 57729259987013)) (lf 7449960527) (lf 3342697)) (node (node (lf 15570763940) (lf 85221680726024) (lf 15570763940) (lf 15570763940)) (node (lf 53331750412365) (lf 140748494929956) (lf 53331750412365) (lf 53331750412365)) (lf 65428660084791) (lf 16644595832)) (node (node (lf 134702322458773) (lf 1107970730417373204) (lf 134702322458773) (lf 134702322458773)) (lf 66526426865737) (lf 141304224719085) (lf 12080021534)))) (node (node (node (node (lf 1335429) (lf 136350985551916) (lf 1335429) (lf 1335429)) (node (lf 135801968418983) (lf 1130517866685792292) (lf 135801968418983) (lf 135801968418983)) (lf 16980353237) (lf 9408965512754617893054)) (node (node (lf 13758472325) (lf 16643981408) (lf 13758472325) (lf 13758472325)) (node (lf 8523341855) (lf 17181925464) (lf 8523341855) (lf 8523341855)) (lf 16040927463) (lf 3375425)) (node (node (lf 10551816850382935736334) (lf 7896107279136445759534) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 128107132035269) (lf 1153012773467504652) (lf 128107132035269) (lf 128107132035269)) (lf 1990771) (lf 3506557)) (node (node (lf 1062952877763674252) (lf 17181925384) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610181) (lf 1153052358839484472) (lf 64327403610181) (lf 64327403610181)) (lf 9372063017957968363702) (lf 107213927071788))) (node (node (node (lf 4630814725) (lf 112162266251316) (lf 4630814725) (lf 4630814725)) (node (lf 1405189058732695604) (lf 1071947981182058534) (lf 1405189058732695604) (lf 1405189058732695604)) (lf 942187) (lf 3178761)) (node (node (lf 1712271) (lf 6442975262) (lf 1712271) (lf 1712271)) (node (lf 46734412161093) (lf 140753461534830) (lf 46734412161093) (lf 46734412161093)) (lf 16712016101) (lf 3391821)) (node (node (lf 15369347237) (lf 98962489589812) (lf 15369347237) (lf 15369347237)) (node (lf 12249124497688531386436) (lf 1153035863748902932) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 112434528969722038816768052) (lf 13087637548)) (node (node (lf 4362461229) (lf 140747891376140) (lf 4362461229) (lf 4362461229)) (node (lf 9003002017000365523092) (lf 9076861041537218084932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13872496542763149099064) (lf 1116992771199623222))) (node (node (node (lf 2617434119) (lf 13690830912) (lf 2617434119) (lf 2617434119)) (node (lf 1564861) (lf 936856485035114564) (lf 1564861) (lf 1564861)) (lf 1876069) (lf 3326231)) (node (node (lf 14295408773) (lf 9150395803058917769260) (lf 14295408773) (lf 14295408773)) (node (lf 98530627489893313900199942) (lf 140748628738056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139104127639757) (lf 3408225)) (node (node (lf 15503515783) (lf 116554675683392) (lf 15503515783) (lf 15503515783)) (node (lf 8707854107422429315212) (lf 882795692824231972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664330421) (lf 1597518)) (node (node (lf 1482805) (lf 1107970730014720014) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 9076861048134287851600) (lf 999917328870719638) (lf 999917328870719638)) (lf 1153058410180968632) (lf 139651063988302))) (node (node (node (lf 1138699) (lf 136353133035596) (lf 1138699) (lf 1138699)) (node (lf 4362575917) (lf 140754334302278) (lf 4362575917) (lf 4362575917)) (lf 15906676933) (lf 3309863)) (node (node (lf 12282159239) (lf 7822230230848925761582) (lf 12282159239) (lf 12282159239)) (node (lf 57730333745223) (lf 140750776483848) (lf 57730333745223) (lf 57730333745223)) (lf 69826438094895) (lf 3506547)) (node (node (lf 11611234443) (lf 91269867290632) (lf 11611234443) (lf 11611234443)) (node (lf 5436448841) (lf 882796792335859750) (lf 5436448841) (lf 5436448841)) (lf 113039213253971786519461942) (lf 17046986878)) (node (node (lf 9002839869819446395028) (lf 882790749182656534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12691900407449987498056) (lf 9445872513900345131228) (lf 639006)))) (node (node (node (node (lf 1204363) (lf 100067235512366) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925158) (lf 1071946881670430756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 193520556769360) (lf 17249059064)) (node (node (lf 1171471) (lf 139654889193596) (lf 1171471) (lf 1171471)) (node (lf 4362592313) (lf 1108013062084804712) (lf 4362592313) (lf 4362592313)) (lf 16577847527) (lf 3547567)) (node (node (lf 417827) (lf 954858784151945262) (lf 417827) (lf 417827)) (node (lf 127557309112518) (lf 9076861010750892507148) (lf 127557309112518) (lf 127557309112518)) (lf 16443662547) (lf 3408255)) (node (node (lf 3154436111) (lf 738675560435449868) (lf 3154436111) (lf 3154436111)) (node (lf 12544182333624451366932) (lf 8560181070686570725444) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 9372058511608756486326) (lf 107213927219244))) (node (node (node (lf 11074183301) (lf 136351522422836) (lf 11074183301) (lf 11074183301)) (node (lf 1515703) (lf 140754334040102) (lf 1515703) (lf 1515703)) (lf 1876163) (lf 3293449)) (node (node (lf 1543675923) (lf 6715398563727063498796) (lf 1543675923) (lf 1543675923)) (node (lf 97926681115943859833552900) (lf 140753998405750) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925227) (lf 3457359)) (node (node (lf 99517413499013) (lf 1116992771199598646) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871749) (lf 7674584207470803320854) (lf 130305886871749) (lf 130305886871749)) (lf 136905641320629) (lf 12080930868)) (node (node (lf 167130062766124) (lf 738675560569667598) (lf 167130062766124) (lf 167130062766124)) (node (lf 48934106488855) (lf 1044943972181147718) (lf 48934106488855) (lf 48934106488855)) (lf 141303956300009) (lf 138551552344128))) (node (node (node (lf 11208351879) (lf 786496) (lf 11208351879) (lf 11208351879)) (node (lf 2056381) (lf 1071964473856475204) (lf 2056381) (lf 2056381)) (lf 7047258149) (lf 3473695)) (node (node (lf 1237015) (lf 918828887084367916) (lf 1237015) (lf 1237015)) (node (lf 118210990497927) (lf 891820483057057800) (lf 118210990497927) (lf 118210990497927)) (lf 139104127393965) (lf 3514795)) (node (node (lf 12416508069) (lf 918844280381472840) (lf 12416508069) (lf 12416508069)) (node (lf 61028331806735) (lf 1153030367264423972) (lf 61028331806735) (lf 61028331806735)) (lf 9298276040563618382004) (lf 14362001475)) (node (node (lf 64325255864341) (lf 747682760227078164) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 140753326932056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007723) (lf 1144030866671910996))) (node (node (node (lf 7453250302387237781643) (lf 14362001486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8389107757) (lf 1071971070926241872) (lf 8389107757) (lf 8389107757)) (lf 15369543845) (lf 3195187)) (node (node (lf 1237141) (lf 7822239238048180518958) (lf 1237141) (lf 1237141)) (node (lf 57729796874309) (lf 129749620555784) (lf 57729796874309) (lf 57729796874309)) (lf 1144045712696983726) (lf 3211639)) (node (node (lf 3020251149) (lf 114359611817992) (lf 3020251149) (lf 3020251149)) (node (lf 1728595) (lf 1153035864956862502) (lf 1728595) (lf 1728595)) (lf 136905775538359) (lf 107213926793246)) (node (node (lf 31339772796951) (lf 1044920335768289302) (lf 31339772796951) (lf 31339772796951)) (lf 1810635) (lf 9335178535360133824700) (lf 16912449566))))) (node (node (node (node (node (lf 90117) (lf 11543248940) (lf 90117) (lf 90117)) (node (lf 93696104730989123407855654) (lf 828752501791981604) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1826971) (lf 141304358953151)) (node (node (lf 1207006482449645572) (lf 117661971955796) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4362592287) (lf 127553751547992) (lf 4362592287) (lf 4362592287)) (lf 7047274535) (lf 3178809)) (node (node (lf 1269787) (lf 95662746632238) (lf 1269787) (lf 1269787)) (node (lf 57730333810761) (lf 1108015258624950280) (lf 57730333810761) (lf 57730333810761)) (lf 909421) (lf 3449251)) (node (node (lf 59926403915789) (lf 129752774836232) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 1153029269094957112) (lf 14295916691) (lf 14295916691)) (lf 136905775308983) (lf 783720904101576748))) (node (node (node (lf 2483101701) (lf 117659421818926) (lf 2483101701) (lf 2483101701)) (node (lf 1515577) (lf 828753601303609382) (lf 1515577) (lf 1515577)) (lf 843877) (lf 3219847)) (node (node (lf 9961448981879698046982) (lf 95661806960670) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 581699) (lf 1108015261108060268) (lf 581699) (lf 581699)) (lf 15503777959) (lf 3342661)) (node (node (lf 1351717) (lf 9298122879135705120814) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 140747018534926) (lf 15772262603) (lf 15772262603)) (lf 66528306159701) (lf 117660831105059)) (node (node (lf 131403384938639) (lf 936833944040112140) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 1153030369411907652) (lf 121510330671253) (lf 121510330671253)) (lf 66528440295481) (lf 900815587818102830))) (node (node (node (lf 1006706695) (lf 12214452278) (lf 1006706695) (lf 1006706695)) (node (lf 16711622837) (lf 1062950677531951160) (lf 16711622837) (lf 16711622837)) (lf 1892515) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 7895990184446622285868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8412670172896167502018) (lf 82469277843464) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040943819) (lf 3342681)) (node (node (lf 10847144907794593103878) (lf 100062001217590) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323533) (lf 140747555405846) (lf 130306155323533) (lf 130306155323533)) (lf 139104933028053) (lf 524323)) (node (node (lf 12282405043) (lf 936833944174329870) (lf 12282405043) (lf 12282405043)) (node (lf 12617969311018801217558) (lf 9076861042636729712710) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 136905641238713) (lf 1117002671837872200))) (node (node (node (lf 891803995751956615) (lf 116561655005256) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1466539) (lf 108862053744710) (lf 1466539) (lf 1466539)) (lf 7852564517) (lf 3260709)) (node (node (lf 10256632915856606773254) (lf 918828887218683948) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1646665) (lf 140750642249736) (lf 1646665) (lf 1646665)) (lf 1135037413527748780) (lf 3178857)) (node (node (lf 15570616484) (lf 129752774959212) (lf 15570616484) (lf 15570616484)) (node (lf 12322785372643846045710) (lf 9002947946860493013028) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 69827109511255) (lf 1597536)) (node (node (lf 134702591025317) (lf 1044920335634071572) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769431) (lf 1153056760375722092) (lf 66526963769431) (lf 66526963769431)) (lf 2072701) (lf 139651063988320)))) (node (node (node (node (lf 155659) (lf 116559775957036) (lf 155659) (lf 155659)) (node (lf 135802102669479) (lf 936838887815544859) (lf 135802102669479) (lf 135802102669479)) (lf 1663131) (lf 9445881521099734106302)) (node (node (lf 13758472331) (lf 14362083414) (lf 13758472331) (lf 13758472331)) (node (lf 8523341879) (lf 135250333057112) (lf 8523341879) (lf 8523341879)) (lf 7986798663) (lf 3391803)) (node (node (lf 1288046537603203086) (lf 1135002771931004974) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 114912455614661) (lf 1153003977374351372) (lf 114912455614661) (lf 114912455614661)) (lf 893009) (lf 3391869)) (node (node (lf 846771849111306380) (lf 17180090376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929188018558074372242) (lf 140749837107256) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204310323383) (lf 918828892922937388))) (node (node (node (lf 4630618117) (lf 139649654702126) (lf 4630618117) (lf 4630618117)) (node (lf 66524816023605) (lf 91269867700262) (lf 66524816023605) (lf 66524816023605)) (lf 942183) (lf 3482023)) (node (node (lf 95667109314694) (lf 1116991671687872542) (lf 95667109314694) (lf 95667109314694)) (node (lf 1663171) (lf 140754334613612) (lf 1663171) (lf 1663171)) (lf 16712016103) (lf 3293511)) (node (node (lf 88255274414894044026257412) (lf 819754094670823476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535388872717) (lf 882786896731209748) (lf 44535388872717) (lf 44535388872717)) (lf 66528305913909) (lf 1597470)) (node (node (lf 1071961176664260750) (lf 1071941932861472780) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990909030104334484) (lf 1098986069003272260) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528305946681) (lf 1135014320561684532))) (node (node (node (lf 1543626759) (lf 138550679928886) (lf 1543626759) (lf 1543626759)) (node (lf 1007677) (lf 140749837656120) (lf 1007677) (lf 1007677)) (lf 1990851) (lf 3162391)) (node (node (lf 14295408787) (lf 7379508371979579588652) (lf 14295408787) (lf 14295408787)) (node (lf 1630279) (lf 936838887815544840) (lf 1630279) (lf 1630279)) (lf 8389501005) (lf 3490139)) (node (node (lf 15503581351) (lf 116553870327872) (lf 15503581351) (lf 15503581351)) (node (lf 8117504253868195217548) (lf 1153022670682914852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905641074869) (lf 13423370312)) (node (node (lf 16308953267) (lf 1071941932995690510) (lf 16308953267) (lf 16308953267)) (node (lf 135804653068439) (lf 1062963868517204048) (lf 135804653068439) (lf 135804653068439)) (lf 1153058410315284664) (lf 116561319460942))) (node (node (node (lf 1188989884648439812) (lf 13690847308) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 2056347) (lf 1098987171132375110) (lf 2056347) (lf 2056347)) (lf 15638241477) (lf 3211559)) (node (node (lf 10256777044239291965446) (lf 9298077842039919706156) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 40136939708425) (lf 1062958370958917640) (lf 40136939708425) (lf 40136939708425)) (lf 8523735119) (lf 3285391)) (node (node (lf 3154485291) (lf 85222083428360) (lf 3154485291) (lf 3154485291)) (node (lf 5436465229) (lf 9076861023945032040484) (lf 5436465229) (lf 5436465229)) (lf 69826975031351) (lf 16912769148)) (node (node (lf 6936804533563976614036) (lf 140747891441684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 66526963769417) (lf 141304224719069) (lf 12214255646)))) (node (node (node (node (lf 1597573) (lf 138550008840236) (lf 1597573) (lf 1597573)) (node (lf 135802505322663) (lf 90170356072484) (lf 135802505322663) (lf 135802505322663)) (lf 16980353229) (lf 141304359002361)) (node (node (lf 13758734477) (lf 16912449632) (lf 13758734477) (lf 13758734477)) (node (lf 12819292335) (lf 1062977065811017832) (lf 12819292335) (lf 12819292335)) (lf 16577798375) (lf 3408193)) (node (node (lf 303139) (lf 9150485876150976970798) (lf 303139) (lf 303139)) (node (lf 114362699792580) (lf 1153022669072302092) (lf 114362699792580) (lf 114362699792580)) (lf 7986913395) (lf 3539325)) (node (node (lf 8707709974640019669132) (lf 698136016963354636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 1153055657374416952) (lf 48933972254741) (lf 48933972254741)) (lf 9372063017957968232630) (lf 954857689941966892))) (node (node (node (lf 10000375941) (lf 12080234548) (lf 10000375941) (lf 10000375941)) (node (lf 12416639157) (lf 1098969578946330662) (lf 12416639157) (lf 12416639157)) (lf 106994141370981130044981282) (lf 3211529)) (node (node (lf 1712269) (lf 138546787123230) (lf 1712269) (lf 1712269)) (node (lf 97926090784102505085681668) (lf 140754334629998) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638241481) (lf 3457357)) (node (node (lf 12148056197) (lf 963869282746941492) (lf 12148056197) (lf 12148056197)) (node (lf 12249124497688531386380) (lf 140747421188116) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 112434676543674628493180980) (lf 11678277678)) (node (node (lf 385069) (lf 140754333827084) (lf 385069) (lf 385069)) (node (lf 1098999269653250196) (lf 1153055658179723332) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141303956300021) (lf 116561319460928))) (node (node (node (lf 4764917767) (lf 639040) (lf 4764917767) (lf 4764917767)) (node (lf 1548467) (lf 107762542116932) (lf 1548467) (lf 1548467)) (lf 7315726437) (lf 3359007)) (node (node (lf 14295670933) (lf 9297969755648862617644) (lf 14295670933) (lf 14295670933)) (node (lf 98531217785703672605851654) (lf 891813885987192840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104127639725) (lf 3440993)) (node (node (lf 100617059360903) (lf 1135024762163740736) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707854109071898083468) (lf 1153029267752779812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 134705544077493) (lf 14228414548)) (node (node (lf 29140480991253) (lf 140747891392526) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 1153051260938453072) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1024123) (lf 963886881576763476))) (node (node (node (lf 1006739467) (lf 138552156323916) (lf 1006739467) (lf 1006739467)) (node (lf 8389140541) (lf 114359611883600) (lf 8389140541) (lf 8389140541)) (lf 15906676901) (lf 3326247)) (node (node (lf 14429642887) (lf 819750793988456494) (lf 14429642887) (lf 14429642887)) (node (lf 48933166964745) (lf 114355115524104) (lf 48933166964745) (lf 48933166964745)) (lf 140203773485231) (lf 3195253)) (node (node (lf 11745452171) (lf 101165472088072) (lf 11745452171) (lf 11745452171)) (node (lf 6510223437) (lf 1153029267886997542) (lf 6510223437) (lf 6510223437)) (lf 113038991888536552793096246) (lf 17046683715)) (node (node (lf 9002857884217955877012) (lf 891797948437413910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1558312546783019034) (lf 9445872513900345131196) (lf 14227767326)))) (node (node (node (node (lf 7158066364012550996100) (lf 11677466670) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076653869361651925142) (lf 1098968479434702884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 193520556769360) (lf 17249042680)) (node (node (lf 25840603750411) (lf 783720896249823262) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362575929) (lf 140753058881640) (lf 4362575929) (lf 4362575929)) (lf 16040911047) (lf 3178821)) (node (node (lf 1351843) (lf 963865983540903982) (lf 1351843) (lf 1351843)) (node (lf 127557309112516) (lf 1153055654421626892) (lf 127557309112516) (lf 127557309112516)) (lf 16577880275) (lf 3473791)) (node (node (lf 7449468967) (lf 747682759690207244) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486623764) (lf 8707755023276515573828) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2039929) (lf 1135014320024813612))) (node (node (node (lf 13221666949) (lf 138550545711156) (lf 13221666949) (lf 13221666949)) (node (lf 16711622839) (lf 882806692436803640) (lf 16711622839) (lf 16711622839)) (lf 1876131) (lf 3326217)) (node (node (lf 3422740499) (lf 783720897457799212) (lf 3422740499) (lf 3422740499)) (node (lf 117111747322053) (lf 140746883694600) (lf 117111747322053) (lf 117111747322053)) (lf 7449976939) (lf 3391829)) (node (node (lf 125906229502117) (lf 1135007169977516086) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713566560397) (lf 1153022669743390742) (lf 112713566560397) (lf 112713566560397)) (lf 139104664576213) (lf 12080144436)) (node (node (lf 3691421747) (lf 747682759824424974) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 1062958370959065158) (lf 65426915254295) (lf 65426915254295)) (lf 141303956299961) (lf 918844288233209928))) (node (node (node (lf 13355835527) (lf 16643981376) (lf 13355835527) (lf 13355835527)) (node (lf 1564851) (lf 1098986071620747332) (lf 1564851) (lf 1564851)) (lf 7852630117) (lf 3490079)) (node (node (lf 30238650327059) (lf 94563235004460) (lf 30238650327059) (lf 30238650327059)) (node (lf 1035945575462789314) (lf 936856480001851400) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1135037413930598604) (lf 3539297)) (node (node (lf 15637733541) (lf 963880277192065096) (lf 15637733541) (lf 15637733541)) (node (lf 61028197556295) (lf 936838888352776228) (lf 61028197556295) (lf 61028197556295)) (lf 9150688575524852891828) (lf 14362894422)) (node (node (lf 64324987297813) (lf 882790749048438804) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348821) (lf 140753863868504) (lf 53332287348821) (lf 53332287348821)) (lf 2072827) (lf 117660831187030))) (node (node (node (lf 1155085) (lf 786510) (lf 1155085) (lf 1155085)) (node (lf 12685058221) (lf 1098992668690514000) (lf 12685058221) (lf 12685058221)) (lf 1892455) (lf 3391797)) (node (node (lf 12416376981) (lf 7896026214343152943150) (lf 12416376981) (lf 12416376981)) (node (lf 44535120437257) (lf 130849266401288) (lf 44535120437257) (lf 44535120437257)) (lf 131407344877742) (lf 3252619)) (node (node (lf 3020201997) (lf 5905801224) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 140748629147686) (lf 5839167571) (lf 5839167571)) (lf 140204444672231) (lf 100066497314846)) (node (node (lf 31339772698647) (lf 1062934734277804054) (lf 31339772698647) (lf 31339772698647)) (lf 2056413) (lf 2089087) (lf 17046683678))))) (node (node (node (node (node (lf 155653) (lf 109962706092076) (lf 155653) (lf 155653)) (node (lf 93696104730989123407855638) (lf 882795697320525860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1728715) (lf 141304358887647)) (node (node (lf 9887797121270128132100) (lf 14227865684) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8523358271) (lf 129752774836312) (lf 8523358271) (lf 8523358271)) (lf 7986864231) (lf 3211577)) (node (node (lf 253979) (lf 963865983540789294) (lf 253979) (lf 253979)) (node (lf 48933703852041) (lf 140753326931976) (lf 48933703852041) (lf 48933703852041)) (lf 909417) (lf 3187075)) (node (node (lf 130303739125901) (lf 130852286480392) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309215443) (lf 891813887195267128) (lf 16309215443) (lf 16309215443)) (lf 140204310421719) (lf 878297596391964716))) (node (node (node (lf 4630585349) (lf 11677728814) (lf 4630585349) (lf 4630585349)) (node (lf 35737953558581) (lf 882796796832153638) (lf 35737953558581) (lf 35737953558581)) (lf 942181) (lf 3227907)) (node (node (lf 9961593105863866925062) (lf 900815587817930782) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 614467) (lf 1108015258960576620) (lf 614467) (lf 614467)) (lf 1908841) (lf 3162439)) (node (node (lf 10773132750418740527108) (lf 1135002771931267118) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758980235) (lf 9076861011850404134926) (lf 13758980235) (lf 13758980235)) (lf 68727329415253) (lf 139651063988259)) (node (node (lf 855780147877691534) (lf 85221547114508) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206549) (lf 936856480538820676) (lf 134705007206549) (lf 134705007206549)) (lf 66528440164409) (lf 107214061289518))) (node (node (node (lf 1543577607) (lf 116560447045686) (lf 1543577607) (lf 1543577607)) (node (lf 2039993) (lf 1071957876786708536) (lf 2039993) (lf 2039993)) (lf 1990891) (lf 3244303)) (node (node (lf 1220629) (lf 783720899605282860) (lf 1220629) (lf 1220629)) (node (lf 8412634141899923931268) (lf 140747554865160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040943787) (lf 3359067)) (node (node (lf 10847144912192639614982) (lf 109956397858880) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306960629957) (lf 9076861016248450646038) (lf 130306960629957) (lf 130306960629957)) (lf 139104933028021) (lf 1335360)) (node (node (lf 12148170899) (lf 85221681332238) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788950) (lf 1153051260267364422) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 141303956185273) (lf 963882483530252364))) (node (node (node (lf 145136138895364) (lf 13422559304) (lf 145136138895364) (lf 145136138895364)) (node (lf 1466523) (lf 1044943975603830854) (lf 1466523) (lf 1466523)) (lf 6778560549) (lf 3309861)) (node (node (lf 10256777031044682629126) (lf 7822338316140471222316) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 44535120453701) (lf 936857579513495560) (lf 44535120453701) (lf 44535120453701)) (lf 1957999) (lf 3211625)) (node (node (lf 127555698213028) (lf 130852286586990) (lf 127555698213028) (lf 127555698213028)) (node (lf 12322920481182758551566) (lf 9076734923155465437220) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 69827109511223) (lf 16644333688)) (node (node (lf 134702591025301) (lf 1062934734143586324) (lf 134702591025301) (lf 134702591025301)) (lf 53332287332425) (lf 1711436586065756220) (lf 11543085086)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117659287601196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802102669463) (lf 936838892849070116) (lf 135802102669463) (lf 135802102669463)) (lf 9224371956932425629850) (lf 9445881521099733975230)) (node (node (lf 112711552835723) (lf 136353804124246) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228243487) (lf 17181139032) (lf 4228243487) (lf 4228243487)) (lf 7986798631) (lf 3522875)) (node (node (lf 1288063580369010710) (lf 1144009971319963694) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 128106595147973) (lf 7674584201973245181964) (lf 128106595147973) (lf 128106595147973)) (lf 860241) (lf 3416479)) (node (node (lf 1062952877763674276) (lf 17181138952) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1744981) (lf 9076861034940148318264) (lf 1744981) (lf 1744981)) (lf 140204310192311) (lf 918841537910636588))) (node (node (node (lf 2483200005) (lf 100067638165556) (lf 2483200005) (lf 2483200005)) (node (lf 1405189058262908980) (lf 1044926383417786406) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 843843) (lf 3547567)) (node (node (lf 1171597) (lf 100062001020958) (lf 1171597) (lf 1171597)) (node (lf 1728707) (lf 1099009161364930670) (lf 1728707) (lf 1728707)) (lf 15638257865) (lf 3342663)) (node (node (lf 12148121765) (lf 98962489475124) (lf 12148121765) (lf 12148121765)) (node (lf 59928820162573) (lf 891794095985967124) (lf 59928820162573) (lf 59928820162573)) (lf 68727329169461) (lf 11544059948)) (node (node (lf 1071961176664227982) (lf 1098963530625744908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364884) (lf 1107993268392230980) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 66527500640313) (lf 954870335600754742))) (node (node (node (lf 2617368583) (lf 139650191573046) (lf 2617368583) (lf 2617368583)) (node (lf 1007679) (lf 140754334187576) (lf 1007679) (lf 1007679)) (lf 1990819) (lf 3211543)) (node (node (lf 117110136283283) (lf 7527082324569524437036) (lf 117110136283283) (lf 117110136283283)) (node (lf 47834058006599) (lf 140748494503944) (lf 47834058006599) (lf 47834058006599)) (lf 8389500973) (lf 3318163)) (node (node (lf 12282290311) (lf 117653516173376) (lf 12282290311) (lf 12282290311)) (node (lf 8707800064226900869260) (lf 7305793448880598712356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104664461525) (lf 13691805772)) (node (node (lf 16308920467) (lf 1130534357884059662) (lf 16308920467) (lf 16308920467)) (node (lf 135804116066455) (lf 1098992666073038928) (lf 135804116066455) (lf 135804116066455)) (lf 1121531563521933496) (lf 117660831105102))) (node (node (node (lf 145140366778374) (lf 117661435084876) (lf 145140366778374) (lf 145140366778374)) (node (lf 9224227824150015983770) (lf 1107994370387132486) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15638241445) (lf 3227943)) (node (node (lf 12282159251) (lf 963864884029276204) (lf 12282159251) (lf 12282159251)) (node (lf 48933703852103) (lf 1098987168514752520) (lf 48933703852103) (lf 48933703852103)) (lf 7449731119) (lf 3457393)) (node (node (lf 90068884478223274941366282) (lf 85222217662472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465225) (lf 1153022670817132582) (lf 5436465225) (lf 5436465225)) (lf 113039213253971786519593046) (lf 16912449603)) (node (node (lf 9002857885867424759972) (lf 738675561106538518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12691900407449987498068) (lf 139104664527069) (lf 524318)))) (node (node (node (node (lf 1335431) (lf 139649520484396) (lf 1335431) (lf 1335431)) (node (lf 135801968320663) (lf 1044925283906158628) (lf 135801968320663) (lf 135801968320663)) (lf 17114587351) (lf 141304291885304)) (node (node (lf 112711552835717) (lf 17046683744) (lf 112711552835717) (lf 112711552835717)) (node (lf 17114325175) (lf 1071984265065775208) (lf 17114325175) (lf 17114325175)) (lf 15638257863) (lf 3506497)) (node (node (lf 319523) (lf 7822338317239982850094) (lf 319523) (lf 319523)) (node (lf 1044949476249747652) (lf 1153030365653811212) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 111830139851395719213236274) (lf 3359103)) (node (node (lf 1062952877763625100) (lf 698139315498287116) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327403610133) (lf 7674737355146901635140) (lf 64327403610133) (lf 64327403610133)) (lf 9150697582724241866934) (lf 954870334929666092))) (node (node (node (lf 11074117765) (lf 117659824472116) (lf 11074117765) (lf 11074117765)) (node (lf 12416639157) (lf 1107976778201088038) (lf 12416639157) (lf 12416639157)) (lf 1925349) (lf 3227913)) (node (node (lf 13959807116) (lf 117653516173342) (lf 13959807116) (lf 13959807116)) (node (lf 97926681079912863791333380) (lf 1108019659154571380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16712016073) (lf 3490125)) (node (node (lf 15369412773) (lf 1144013269855109172) (lf 15369412773) (lf 15369412773)) (node (lf 12249124497688531337228) (lf 9076861015148939018260) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 139104933028083) (lf 11677491246)) (node (node (lf 532527) (lf 698139315632504846) (lf 532527) (lf 532527)) (node (lf 1761367) (lf 936857580050448454) (lf 1761367) (lf 1761367)) (lf 136905775554793) (lf 117660831105088))) (node (node (node (lf 4765048839) (lf 14227767360) (lf 4765048839) (lf 4765048839)) (node (lf 1548459) (lf 1044942876092203076) (lf 1548459) (lf 1548459)) (lf 7852597349) (lf 3408159)) (node (node (lf 117110136283269) (lf 819749694476828716) (lf 117110136283269) (lf 117110136283269)) (node (lf 98531217821732469624815622) (lf 101160975794184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 139104127590605) (lf 3473761)) (node (node (lf 127005875364007) (lf 138546787385408) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028331806791) (lf 7674737337554715590692) (lf 61028331806791) (lf 61028331806791)) (lf 9298276040563618513108) (lf 14227767363)) (node (node (lf 31339638464533) (lf 140754333843470) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 1153055658985029712) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1040507) (lf 116561319559252))) (node (node (node (lf 5033287691) (lf 139651667968076) (lf 5033287691) (lf 5033287691)) (node (lf 4094074925) (lf 1044949473161969744) (lf 4094074925) (lf 4094074925)) (lf 16443547845) (lf 3162411)) (node (node (lf 14429905047) (lf 7379517380278345973806) (lf 14429905047) (lf 14429905047)) (node (lf 57729259986953) (lf 140751447654408) (lf 57729259986953) (lf 57729259986953)) (lf 140203773452463) (lf 3277173)) (node (node (lf 15772016811) (lf 107762541953032) (lf 15772016811) (lf 15772016811)) (node (lf 14027432137) (lf 891803991590617126) (lf 14027432137) (lf 14027432137)) (lf 140204444672243) (lf 17047249022)) (node (node (lf 9002857885867424645268) (lf 936833944711200790) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1827037) (lf 9445872513900345000124) (lf 786462)))) (node (node (node (node (lf 1089541) (lf 112161863598126) (lf 1089541) (lf 1089541)) (node (lf 9076626847213796245654) (lf 1107975678689460260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 23623114840) (lf 3162371)) (node (node (lf 43432789794827) (lf 94562295316510) (lf 43432789794827) (lf 43432789794827)) (node (lf 1441187619047702584) (lf 1071986464089030764) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911015) (lf 3195205)) (node (node (lf 1368227) (lf 1116988373153202222) (lf 1368227) (lf 1368227)) (node (lf 5302231115) (lf 7674584203072756809742) (lf 5302231115) (lf 5302231115)) (lf 16309182643) (lf 3506559)) (node (node (lf 7449468943) (lf 828747552983023628) (lf 7449468943) (lf 7449468943)) (node (lf 134704470319301) (lf 8781541999571487998020) (lf 134704470319301) (lf 134704470319301)) (lf 66528440393817) (lf 107214061174830))) (node (node (node (lf 13221798021) (lf 139650057355316) (lf 13221798021) (lf 13221798021)) (node (lf 16711622839) (lf 891813891691561016) (lf 16711622839) (lf 16711622839)) (lf 1925351) (lf 3178765)) (node (node (lf 5570224147) (lf 7379481350381815316524) (lf 5570224147) (lf 5570224147)) (node (lf 112713432342661) (lf 140747017928712) (lf 112713432342661) (lf 112713432342661)) (lf 7315742795) (lf 3359063)) (node (node (lf 8412526040113556504708) (lf 1144014369366474806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301381) (lf 1153029266813255702) (lf 121510062301381) (lf 121510062301381)) (lf 139104664576181) (lf 13087703092)) (node (node (lf 3691405331) (lf 828747553117241358) (lf 3691405331) (lf 3691405331)) (node (lf 65426781003847) (lf 1098987168514900038) (lf 65426781003847) (lf 65426781003847)) (lf 136905775456441) (lf 109964249645128))) (node (node (node (lf 11208417415) (lf 16912449600) (lf 11208417415) (lf 11208417415)) (node (lf 1564843) (lf 1107993270875504708) (lf 1564843) (lf 1564843)) (lf 7315693637) (lf 3178789)) (node (node (lf 47830836371475) (lf 963864884029161516) (lf 47830836371475) (lf 47830836371475)) (node (lf 1035937878814244998) (lf 107758045659144) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1135037413930598572) (lf 3162467)) (node (node (lf 15637880999) (lf 112156629123148) (lf 15637880999) (lf 15637880999)) (node (lf 43435743043599) (lf 8560226089090658467876) (lf 43435743043599) (lf 43435743043599)) (lf 9298276040562678857908) (lf 786467)) (node (node (lf 93091568025198314593337380) (lf 891797948303196180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106603593) (lf 9076861061328427384936) (lf 48934106603593) (lf 48934106603593)) (lf 2089211) (lf 1135024766928781398))) (node (node (node (lf 42334217674763) (lf 16643981390) (lf 42334217674763) (lf 42334217674763)) (node (lf 16980091061) (lf 1107999867945271376) (lf 16980091061) (lf 16980091061)) (lf 7449944167) (lf 3359031)) (node (node (lf 1515671) (lf 9150404811357684154414) (lf 1515671) (lf 1515671)) (node (lf 57730333745221) (lf 134148203937800) (lf 57730333745221) (lf 57730333745221)) (lf 139654017663150) (lf 3277175)) (node (node (lf 7315234853) (lf 10402594824) (lf 7315234853) (lf 7315234853)) (node (lf 7718215763) (lf 9076861025044543668262) (lf 7718215763) (lf 7718215763)) (lf 140204444672215) (lf 13086867486)) (node (node (lf 65424767508519) (lf 1071941933532561430) (lf 65424767508519) (lf 65424767508519)) (lf 1810587) (lf 1720444884832141374) (lf 95669054717996))))) (node (node (node (node (node (lf 90119) (lf 112161729380396) (lf 90119) (lf 90119)) (node (lf 93696104730988573316399126) (lf 891802896575283236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 2056403) (lf 140204310388959)) (node (node (lf 1207006484530044932) (lf 136353669906516) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 4228309039) (lf 130852286480472) (lf 4228309039) (lf 4228309039)) (lf 7449927751) (lf 3277113)) (node (node (lf 1269907) (lf 95663954591790) (lf 1269907) (lf 1269907)) (node (lf 57729796874249) (lf 140753461166088) (lf 57729796874249) (lf 57729796874249)) (lf 909393) (lf 3219847)) (node (node (lf 130303739076749) (lf 134150821412872) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1153030368606601272) (lf 14430134419) (lf 14430134419)) (lf 140204310421687) (lf 810742501865848876))) (node (node (node (lf 1409392645) (lf 136351119769646) (lf 1409392645) (lf 1409392645)) (node (lf 66524279136309) (lf 891803996086911014) (lf 66524279136309) (lf 66524279136309)) (lf 827459) (lf 3350935)) (node (node (lf 11745222795) (lf 95662746484766) (lf 11745222795) (lf 11745222795)) (node (lf 1614019) (lf 1130538762238869612) (lf 1614019) (lf 1614019)) (lf 8121032777) (lf 3227975)) (node (node (lf 10773348923200854310916) (lf 9298276001523035996206) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 7674584206371291693076) (lf 1679437) (lf 1679437)) (lf 68727597867093) (lf 1335326)) (node (node (lf 1071961176664260774) (lf 1044920335097200652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 1153035866970128452) (lf 134704470204565) (lf 134704470204565)) (lf 66528306077785) (lf 918841538447507508))) (node (node (node (lf 2617319431) (lf 12214599734) (lf 2617319431) (lf 2617319431)) (node (lf 516157) (lf 1098979474550980664) (lf 516157) (lf 516157)) (lf 1925315) (lf 3195157)) (node (node (lf 10182981059645083369476) (lf 9150368781461153497132) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8412670170696942895236) (lf 882795691481792520) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9224444023324234301610) (lf 3391835)) (node (node (lf 12282355879) (lf 112155421147200) (lf 12282355879) (lf 12282355879)) (node (lf 130305886822541) (lf 7674593222366639472676) (lf 130305886822541) (lf 130305886822541)) (lf 136905641205973) (lf 548928)) (node (node (lf 16308936883) (lf 1044920335231418382) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164807) (lf 1153052359779008582) (lf 135804116164807) (lf 135804116164807)) (lf 1153058410315284712) (lf 112163273048140))) (node (node (node (lf 1188989884648439812) (lf 136352864600136) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1400987) (lf 1062958374113345606) (lf 1400987) (lf 1400987)) (lf 15906709733) (lf 3326245)) (node (node (lf 10256777044239291965458) (lf 918828888426643500) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 48933166964805) (lf 108857557303304) (lf 48933166964805) (lf 48933166964805)) (lf 8523735147) (lf 3309929)) (node (node (lf 15570763942) (lf 85221546491912) (lf 15570763942) (lf 15570763942)) (node (lf 1712209) (lf 1153035864822644772) (lf 1712209) (lf 1712209)) (lf 66528440148023) (lf 16643981379)) (node (node (lf 134702859460757) (lf 1071941933398343700) (lf 134702859460757) (lf 134702859460757)) (lf 66526963769429) (lf 1711436586065690684) (lf 11677319198)))) (node (node (node (node (lf 1106053) (lf 11543511084) (lf 1106053) (lf 1106053)) (node (lf 100617327796375) (lf 936838890701586468) (lf 100617327796375) (lf 100617327796375)) (lf 14832804045) (lf 9445881521099197104318)) (node (node (lf 11610988677) (lf 139652339056726) (lf 11610988677) (lf 11610988677)) (node (lf 8523341871) (lf 17180876888) (lf 8523341871) (lf 8523341871)) (lf 6912794663) (lf 3350935)) (node (node (lf 1288063580369010702) (lf 900815588220796974) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 128107132035271) (lf 1153011673955860492) (lf 128107132035271) (lf 128107132035271)) (lf 1657385143260479568) (lf 3473789)) (node (node (lf 1062944631225090188) (lf 17180876808) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135158341) (lf 1153051259327840312) (lf 64327135158341) (lf 64327135158341)) (lf 9372063017957968363734) (lf 94568939372588))) (node (node (node (lf 4630683653) (lf 12080119860) (lf 4630683653) (lf 4630683653)) (node (lf 1405189058732695606) (lf 1062940781927301158) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 843811) (lf 3383707)) (node (node (lf 14026924173) (lf 109955995140126) (lf 14026924173) (lf 14026924173)) (node (lf 1613893) (lf 1108016360619688046) (lf 1613893) (lf 1613893)) (lf 136904835899593) (lf 3293515)) (node (node (lf 11611185285) (lf 918833286473154612) (lf 11611185285) (lf 11611185285)) (node (lf 59928551661581) (lf 1153030366190682132) (lf 59928551661581) (lf 59928551661581)) (lf 112434676557187077582389300) (lf 11543273516)) (node (node (lf 8781505959233624260750) (lf 1107970729880502284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 140750642413636) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13872496543863466164312) (lf 107214598307894))) (node (node (node (lf 4764852231) (lf 13422362688) (lf 4764852231) (lf 4764852231)) (node (lf 94905178124558540946620442) (lf 891820488761327684) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 8929278100447367282850) (lf 3277079)) (node (node (lf 12147925125) (lf 7822230229749414133804) (lf 12147925125) (lf 12147925125)) (node (lf 56630151028807) (lf 891803990382395400) (lf 56630151028807) (lf 56630151028807)) (lf 7315497005) (lf 3375457)) (node (node (lf 15503646887) (lf 6443089984) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132620) (lf 7674728330355460833316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664461493) (lf 639043)) (node (node (lf 8929043885775664726162) (lf 1098963530759962638) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951430) (lf 140751447720016) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410315186360) (lf 13087014990))) (node (node (node (lf 145140366778372) (lf 13690994764) (lf 145140366778372) (lf 145140366778372)) (node (lf 4362575925) (lf 140750777180230) (lf 4362575925) (lf 4362575925)) (lf 16443613413) (lf 3260711)) (node (node (lf 14429642899) (lf 1135001672419639340) (lf 14429642899) (lf 14429642899)) (node (lf 44535120453641) (lf 1107994367903711240) (lf 44535120453641) (lf 44535120453641)) (lf 61030076637231) (lf 3482023)) (node (node (lf 11745468587) (lf 90170355646472) (lf 11745468587) (lf 11745468587)) (node (lf 6510223439) (lf 7305793449980110340134) (lf 6510223439) (lf 6510223439)) (lf 113039213253971786519593014) (lf 16913031292)) (node (node (lf 9002857885867424759956) (lf 747682760361295894) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 12691900403601495457864) (lf 139104664527037) (lf 13690830878)))) (node (node (node (node (lf 1597575) (lf 98967723868206) (lf 1597575) (lf 1597575)) (node (lf 7010591510958326464662) (lf 1062939682415673380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 17047478486) (lf 17249059068)) (node (node (lf 918828891447050372) (lf 138555109113976) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 17114325167) (lf 1099005862830047336) (lf 17114325167) (lf 17114325167)) (lf 15638257831) (lf 3522881)) (node (node (lf 352291) (lf 9150503890549486485550) (lf 352291) (lf 352291)) (node (lf 127556839325892) (lf 140746884317196) (lf 127556839325892) (lf 127556839325892)) (lf 16577896691) (lf 3383707)) (node (node (lf 1433647) (lf 698140415009931276) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 891820484265033796) (lf 64327135043605) (lf 64327135043605)) (lf 9372063017957162926262) (lf 963864889196724268))) (node (node (node (lf 13221601413) (lf 12080382004) (lf 13221601413) (lf 13221601413)) (node (lf 136901614297269) (lf 140748629696550) (lf 136901614297269) (lf 136901614297269)) (lf 1990885) (lf 3260681)) (node (node (lf 1204243) (lf 6641611587432091074604) (lf 1204243) (lf 1204243)) (node (lf 97926681115941660810297348) (lf 140753864188020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1117020816129425608) (lf 3359055)) (node (node (lf 15369281669) (lf 963870381587300406) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082885) (lf 1153055654958497812) (lf 114912724082885) (lf 114912724082885)) (lf 136905641320661) (lf 13087653934)) (node (node (lf 532525) (lf 698140415144149006) (lf 532525) (lf 532525)) (node (lf 65426915254343) (lf 1153035867104346182) (lf 65426915254343) (lf 65426915254343)) (lf 136905775554745) (lf 13087014976))) (node (node (node (lf 10134610055) (lf 14362001472) (lf 10134610055) (lf 10134610055)) (node (lf 1548443) (lf 1062957274601717828) (lf 1548443) (lf 1548443)) (lf 7047258181) (lf 3440927)) (node (node (lf 954862087049461892) (lf 900814488306450476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 127008023060679) (lf 140749836845064) (lf 127008023060679) (lf 127008023060679)) (lf 139104127590573) (lf 3490145)) (node (node (lf 8486322024707295297670) (lf 1135043453861691456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523106831) (lf 891802892078989348) (lf 44535523106831) (lf 44535523106831)) (lf 9298276040563618513076) (lf 14362632278)) (node (node (lf 64325255864357) (lf 738675560972320788) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 1108015258624950360) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1007731) (lf 1117009268907638868))) (node (node (node (lf 9597722763) (lf 14227767374) (lf 9597722763) (lf 9597722763)) (node (lf 8389107765) (lf 1062963871671484496) (lf 8389107765) (lf 8389107765)) (lf 16443547813) (lf 3244337)) (node (node (lf 963870385950048390) (lf 819750794927980590) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 48933703852101) (lf 127550328864776) (lf 48933703852101) (lf 48933703852101)) (lf 139654017663206) (lf 3162487)) (node (node (lf 1417261) (lf 108862053597192) (lf 1417261) (lf 1417261)) (node (lf 14027423944) (lf 1153030367398641702) (lf 14027423944) (lf 14027423944)) (lf 136905775538391) (lf 94568939094046)) (node (node (lf 1499191) (lf 85222218203158) (lf 1499191) (lf 1499191)) (lf 1810643) (lf 9445872513899808129212) (lf 16643981342)))) (node (node (node (node (lf 872488965) (lf 11677581358) (lf 872488965) (lf 872488965)) (node (lf 9076653869361651826838) (lf 140748495478820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 23623114832) (lf 3187075)) (node (node (lf 43432789794823) (lf 900814488306286622) (lf 43432789794823) (lf 43432789794823)) (node (lf 1597507) (lf 1099008061853302892) (lf 1597507) (lf 1597507)) (lf 16577781959) (lf 3227973)) (node (node (lf 1400995) (lf 7896161322331974303790) (lf 1400995) (lf 1400995)) (node (lf 5302214667) (lf 1153022669206519822) (lf 5302214667) (lf 5302214667)) (lf 9224480056519836713138) (lf 3539327)) (node (node (lf 61026049777679) (lf 882790748511567884) (lf 61026049777679) (lf 61026049777679)) (node (lf 117112149942421) (lf 9002902928456405270596) (lf 117112149942421) (lf 117112149942421)) (lf 66528440393785) (lf 900815587817930787))) (node (node (node (lf 882795696851353733) (lf 12214337590) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1515701) (lf 936849887965347896) (lf 1515701) (lf 1515701)) (lf 1990887) (lf 3195149)) (node (node (lf 10134659219) (lf 7527055302971760164908) (lf 10134659219) (lf 10134659219)) (node (lf 125908377247941) (lf 81369766199304) (lf 125908377247941) (lf 125908377247941)) (lf 16040960235) (lf 3424599)) (node (node (lf 1368103) (lf 9150485880549023481910) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 1153030366324899862) (lf 130306155323589) (lf 130306155323589)) (lf 134706483601589) (lf 12215148598)) (node (node (lf 7717969971) (lf 882790748645785614) (lf 7717969971) (lf 7717969971)) (node (lf 47834326425623) (lf 1107994367903858758) (lf 47834326425623) (lf 47834326425623)) (lf 141303956283625) (lf 954873085252239432))) (node (node (node (lf 13355901063) (lf 17046683712) (lf 13355901063) (lf 13355901063)) (node (lf 1564827) (lf 140750642962500) (lf 1564827) (lf 1564827)) (lf 7315693605) (lf 3195173)) (node (node (lf 47832446984211) (lf 1116987273641459756) (lf 47832446984211) (lf 47832446984211)) (node (lf 8486466154191170060422) (lf 1044942872669356040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1067481769849749676) (lf 3195235)) (node (node (lf 15637880997) (lf 1135019264605683788) (lf 15637880997) (lf 15637880997)) (node (lf 61028197523471) (lf 8707800041680603316260) (lf 61028197523471) (lf 61028197523471)) (lf 2023543) (lf 1335392)) (node (node (lf 134702322573461) (lf 936833944576983060) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882133) (lf 9076870070726705397868) (lf 66526426882133) (lf 66526426882133)) (lf 2056435) (lf 1144031966183538774))) (node (node (node (lf 42334217674757) (lf 16912449614) (lf 42334217674757) (lf 42334217674757)) (node (lf 16980091053) (lf 140751448268880) (lf 16980091053) (lf 16980091053)) (lf 7986815079) (lf 3408183)) (node (node (lf 1515669) (lf 900815587818078254) (lf 1515669) (lf 1515669)) (node (lf 48933166948361) (lf 135247849783304) (lf 48933166948361) (lf 48933166948361)) (lf 139654017630382) (lf 3342711)) (node (node (lf 4094009357) (lf 8255111176) (lf 4094009357) (lf 4094009357)) (node (lf 14430150867) (lf 7305793459875714990136) (lf 14430150867) (lf 14430150867)) (lf 140204444672183) (lf 117660831105054)) (node (node (lf 65424767508503) (lf 140747891458070) (lf 65424767508503) (lf 65424767508503)) (lf 1827027) (lf 1720444884832075838) (lf 98967589650476))))))
set_option maxRecDepth 524288 in
private def p23651 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c416a8143076a065c25d859498872d54433cb5b00922d946578cf48a031aac677814285332d545af8299168e123c08a8b5b00920a8c036863b0c721a3c36686ad0ce233d416a814502862d941da81f7032e066c28044bb888a144427d843309762d82280cb6119b6140214cc15d16aa01245ad8b4900da18ec34786ad19ea2d9431887050c9618e436686890d86125c08e8867163a0a6459c821502ae068c505c50316c10a6658e8cf516ca04741518a0b07720b541f8848716c2068c34c81f7045e03ac14c862f021d219e5aa804916b62d24036863b0d1e1ab467a8b650d8618cc383869d092e0474151809910ce2ce410a815707ae02d46218b4f004a33a615b839319d1310e10a8497023a0a9c2358037058e0b141c6840f01160fbc00d83b5017e03041d685b5188533d6151848b076e0b52433c09916aa01245ad806d0c621c14325863b0d1e1b0c35686330e0e1a7415183b9199e0fbc5b2838d19ea2d3c189802519ba2d8c2da886699eb2d2424b846b016a0a9c5aa8b5b0772047401b82c70592022c00d80b701d207dc1eb815699e700ec0804cf18b722d9a677c6cd0ce133b622984a88a0312642cc84450a0133ae0108ce981f22c9a673c19b028533962f48ce389ba11142aa4cdd854211841c882b687af052c0a4814706260c6423584b515960b8c1868b5516b60f5c5b08b55090e01241518cdd19c332bc16a4cdf8e0a18c40364cdd96aa01241da83b9076e2ce45b285950a2e2d8c03686478c661c1c32380f701f202dc59383950042076406343d795962d6c02482a7023a01b431d868f0d5a0f5c1da83b716ca336c21f43d785460b542458b6507ae306466dc60116cd0f5e2c884f3089d0f561ea83ff07ad33660308c3899af0dfc1e944758a2e11d42274cd587260ada5fec2a717f9334e1008cc299a3008c00f8b0c999f122c1e082d4999b330402486e7199701ac10fc6cd0c71087610e825b043d33262aa81c7086d330e08a8cc28df719b4322c6fb0c89331e08a8143198b32840354cc3890601440a245b78a2e16dc2ca42db85520b6a327c6eb0c9d1be602d82dc83eb04cc06a81f183ea094c0f8455d886615b436f87070df11566188846b096d0fee1fd83f5052a1832271c57f18b910de2ae84370ab11386271843509c1330624084a8997f11e409e4cbd873e103265dc293042d1c0e34786e8824f044c0148183024d165e03b801a8b27145c2ad443f8b2610fc2cb46998942055a346c24f0d321a32340c7030d0132e624c86010b2132de2c8858f042a0f4265ac3810a3d1bce38386f29967047c0b8801a99630b4c657cc9700d9326e0248c9a995b07f40a24cab802a113a654c48f05a70a8c16945338546015416a412b88c604ac2998ca78cc61bd637586f4994b095c133818a9947047424e844e994313fc3184c9f80d2197e32f8c9d8e0e18ca33bc6fb0ced1b8e27f86e299370a8c1698c9980d2325e35287050c611c0601d82c68c5318a43804c9585420ad2649c7050d4932461fe840b0695323e0898126991b069427d4c8b892212da642c5df19093226150845705f20ad2643c6410cc1321628c840c9907115c17e84a8990308b433487050d0531fe2a885f498fb103c15d834a98f7177420a858d0c1931e6082828d0142043a63bc54d0a76113a63ac6d70db21a52639c3e5083131c62ed84110a8617e21e2c3c50d7f1afc32b45f7882617da637c5db0bea17dc28b846f089d31b63198623801a188c3104c6b8bba15d430683ff0a3d31a620f85ff18cf1c543674c65852e1842631c46b0585318603783ef0d8218da62fc459024d317614a860a98b715cc21284a898b3072c1364c578a96173262ac1c30431314e623868498a30aa407a82e08c23177430846878dd61a1a627c2a7023600f400d4c4d861a199a625c7070c8d27364e689cb0819312623c803d05891a8636686a0988f1c1c32f4c45876a0fba621c5170b2931061878667892a30fa313c6270ccd01e608480788d831bac3604c3f85520b7261ec4a3034d30e61548c38986b04bc00d4653986a194a5fdc3630cb318ac32c462f8c5e194a35ccbfb0d7130ee61387089873128c16e4c37823a055a35bc6b7186b1c5c3674c338196034400d4c3182de06aa617c40f075530b615482e09843308420f4c2b89460b82614c11d0946055a34fc69f0c831bec3204c278e2e1ada324c6eb0c9130962ed85f698471c1c34e46bd8e2e1af2315c62b0d7118be31786cf083d308638586d08d7f18a435f4c1f8d421b34332460b8bba182a60ec69d0e0e1b922f2c52904ee179260dc16f034d306621f844509ed305e2648c108ddb18ac3764c158e2a1c22609c11f024209b2608c16f0321303e2ed827f09b217e2606c5d30bc919d65ff829c8c3f09ec0b7812d18160d0c0c6416d8c3e19d40b64c0b825a09ec0c5467b8e1a19ea155c2ab055a1032604c37b0789301e160801a980b017c16e4c03838630060b7827b04d92ffe385869297fb11d416346978cba13fe382866889fb13f421e84fe8c5b18b434b46dd8c3e1b742194bfb8dde1c6a5fcc2970c292fde05f801a97eb0dfc1d6470b8e1a1c2a5f7c5d517dd2fce3488bf18e2e194a5f7c10509d60a442ff810f17db1c7432dc6d90cb51c5638b871497d709ec0c64be986de107a5f3c105050604325f2c3230691) (q (ReplayFast.packedGroup 6 0x125415484b505b9079e1c681e683130f1c5b28189169205745a38115008e1234036c06d0c721b343388143032e12542b8c19b09de2d820c4c3c716ca000431c86cd0ce206245a38511822a011c1ebc48d195906265ad80010c661c1c34e83c716ca169424a8467142228341eb81f7185230fc1868b4f0542009466e82b716c60e340378b66830b12fc26f406f8f6233942f48189030a33245fc826c800301b4000806e87af125423386330c721c1c366869d0d1208b40e884b707ae0c341508b4e87af125423384b7061a2d3c0128cdd056e2d8c1c68b670bd210da1e3cb5b092a0aa42888b47008e01b431986390e0e1b3434e86710d120f1c5a4859319390f1e50583d7008e045424a8467045a05140e8842d078e2d3c2b4c30d096d14463018b5b0a220004022806f167218cc1e682150e0e1a7465c451196b61254233806d0c6618ec383868f0d3a1b0c1eb851119720ed41f7838d096e0c345a7802519ba2d8c2428b668a232d6c03686310e0a192c31c86cd0d1218ec34786c30c661c1c34e822303ee085459c822d03a217ac5a782a1078d0f5e24a84670b562d9c5b18485096e0e341868b4f0542009415b40fb96ba2d54151804907ae2d1c24780fb188616f42da8b4916c6337c59c806d0c7618e434786cd0d5a19c416a8cf7076a07dc3238b5a89df12fc27d40fb96aa123c02482a30ae22d242778021164e2d6c67083b901f513be247811500920a8c0348c9b0c6618ec31c87070d1e1b3436f86ad0ce20b5467b8143032e14445b28569086612e42778b610e03124427d4511891e04540a18197054614422b8cb55091e012466f8b3919d6123c08a8049054601a464d86330c7618e4383868f0d9a1b7c356867119ee050c0fe81970e010f5e5ae83d716aa01245ad806d0c761a3c3568cf50ae10f5e5ae860316ba125c08e8b550092077c2338b5b02af01b431d868f0d5a24fc0ab83d7096d24fe67a8b65092e0a8c10a8b3907720b542438b61097e051c27d47b199ca17a40b78c0b086d1c065b28511892633e42228511086613bc67d44858a2e17a42aa42998b2a085459c41df96ba2d7c14c8b5b03be2d1c0238485169201b415a86330e0e1a743808667061a2d3c1508025056e0e4c2c98b2716ca080407dc0fb1671164e15085928e03011c08a86330c721c1c366869d0ce20514216848d16ca199c1868b4f0b27009415b8cdd07260f1c5b181e5164d12160238b5b092a0aa403686330c721c1c366869d0ce212142c981fb03fa2ce45b283cd1a09164e08a8145091a15c66788b64890b12145ad804700da18cc383869d0c721b3433887010d1215c459c859303fa2d941e68cb88b27011c08a81450f6208b449f848d03a20c345b283c7169d15c65ad804700da18cc383869d0c721b3433887010c621c1432586890c761a3c36181fb045a07442c9448596b6011c03686330e0e1a7431c86cd0ce21c043448115092a07dc2428145045a2ce4216848d03a22d946838571078e3402380c0470b3616945b38b650e02282e0fb81fb19720f3459c4701822a05140a08489032e2d8430084fc83bf077c301c15d16910e9607f8b26856b17145b341df96be0ad41d281de83cf0e441ca8b4f0e022c9a0efc1df16722d6c24a8c3f061a2d3c012806f0c661c1c34e82a119d1077e08e82b518522d6c24a82a914222834022806d0c6618ec383868f0d3a1b0c5b38a0b03fe2d942dc8cb9076a0fbc61f830d09662d3c1508025078e33741c98b63164e145c0f381df0c32113c301817504d932e624a82a905be16541868517169e340c5b14a0b808a01b431c86cd0c621c1432586890c761a3c36186330e0e1a7411681d10b2612d466c43a596be2d6c2cd85a50b562d9c5b28b630a2e32e450542b596b6125415481f7074a121459c82b5193b2d3c586c30d05b90ad601282b500de283e64e869c8ae30aa407a82de856b0a8401282b7056a0e4c037838d065e2c9c31c8b0d017e1b340198689045a074406b448583ee2d6c022806d0c6618ec31c86310e0e1a3c36687050d3a1b0c37f86890c9608bc11681d10b26341c5b283bb07e203ac1418b67141e16fc5b185130ae615c42428c689a0f125415485831a0b16d416f8b63061a2d3c681c02519b9164e0228b5b044617ac5a782a1004a0adc15a83c7071a0e4c1978b65164e2c341dd80330b2603a22f5c0d9092a0aa418682df076a04041f780e900760e342c9c0b701ad0f1e01282b719ba0e345b184690b250e960fb8b5b023a1254154859b0b4a16ac5b28b63042a11a428b8b39089e011403686310e0a192c5b28b630a2e11a45b384951422283461683b5078e0f2407480b9164e0e9420684c314150e961d285eb0aa934061868b4e99ff0454246820102890a6614c8b5c99f713ec5b04cf7822a123c0a24cdf822a07ec25dc14519be19a214ccb5516be2d6c14c8cfb169212ec0ae8b4689772d6c5aa80490546123c6218cf719f62d2410684930b36012425d806c99fb06640a14cfb8b36012415185a50b5601b45b38b6516c618ec31c84930a2e1a3c36686ad0ce233e45a38cfb042a2ce41dc82d5090e2d84300814709f933ee151859519720ed45b0848705a933e61518115091e051416a81f7076a165267bcb3907723382657c197015512ee2478115054618cc31d86390e0e1a3c36686df0d5a) (ReplayFast.packedGroup 6 0x17a42378ce296c7123c02a8b6186ae0b4a310c04f0c412d7e02a8cf682af0bcc0ab46f985521be25aec11b197d2d6e2ef8cb4824f117c0934b5580aa32a22fbc5db0bed2d3e1538c628187041c061451f8bbe147a304c5dd0c1118362ee860c8c1f1774307413d823604f2164c2a70591131e2f084c68beb176c2fa45f38bb617ca2f8c5db0be10b7e15482de839f04840e745f98bb617e2162c2a705890b0e15382c2879b127c1e64b49852a31ea5a3c06118512ce61538c48964f104c6074b0d86820b12565c26304ba0862374c37f079d065617e86e8831f063c12a81948d4b0bf43524a11805e1a92506c49b187d22ae25f84da83cf11c40f346738526300a2b6c68f0ce510fe300843e890b12642424425884a15b237fc41518c91ba60178c83183a1a9235dc6d10e1a1aea352c2a108ae335234ec2a3161916de250820b0b6d0e2e642840d01820e2a34cc3a319790ade15082b6828b04540a2458f84fa09b2280c1150c42067c28044858c02163a10ac05d023a085434c406f88de1212036c8ab15962d6c352806d094a01bc0b144518076006a072c68f0c760002037c06d061200041da80e516aa018403683091422283431d868f0d861ba437f8c290d3a2d9423f85a1095233b41f7845108aa2d7c1c6806e8d3b0ed40728b5509461a7237fc6ff0dd201b40fb820b16ca11fc2d08c5a81cb01b418482a30902012407282d4963b11542d38cc08d4b1a94154806d094a2c740b1406f96c62d9c2e0806e963b018461546a580da2b2c5ad84a516aa058c024806d0612039467a86a4961b0ee416a48ab80da12940b44867822a339a381c4830d351a965b284a10d3b01b4284850516be2d9c5b08651897e180427b4573897e17a426d42998e0618ea072c06d05ea0a64352406d81ca01b41718b5d092a0aa4433865100a21a745ae88ab0b7a2d9424681150402170c5b185130b362d6c1dd85730dfa1bac3378144915722ac5654a0b99420192455cb5d01ca01b45ad82ff115524fe24a82dd85520b72433cc0516710f36154805f079a0b7a328cb5d01ca1254154806d05c619445a346df881e0eb216ec2e305b91a7634e81608b07011c246859f0b051a765ae80e5092a0aa403682e30ca3018416e464383b2167c31cc1fd19020f5a2c9c7050c85077e00c80aa81cb2d545ad806d05e62b2a036cb5d00da0104072806100be2d1c59c8acb10ce164c2cd85bd0b862d6c5b28b63040212341dd85130ae61bf437f86eb0d1e18dc32881de8b27219c02d8b1d1596017c59c8061168e01045ad86df00020804319863916ca1c1c366869d0ce21a6c2118593115703ec5a7486780c2016c58e8acb00be01045a38b4916721bde0fd86de81f7125407d46df822a06640008ca1028103965ae80e500d91a6e08a8cfc8b2b145c2c740e58b2a03f40728b470b2a010459c8acb16aa123c1518b5b07720b5435287050c6203fc59383a5804201aa072c5950082017402c8b5516722b2c58e8b5b07720e9401080b901ca019a301c3b90c05192e23381848c43121c1af82d281cb18c4382864b0c761a3c35686330e0e188415182d501ca0b44217809d001916565a48b5500821a6c02e805701e603c45a38b5b09822d946788b4915962c745ad84c116ca124c2ca851716c616ac07c8b63091e2d2459381f1004207644558cc70d4f028464d46038546180a34dcb5516722b2c5a482a300821a6c0008b470c76052434786ad199e2d945ad83b905aa121c5b08cdb09f91a6e2478cde8c07123c301868983f633da036c06d1595160e1eb85130ae61a2433943b38b0608721d7c3af07ee0eca260c055098119a62c183d48c2b124c2db42c7854e0b1a301c42705a917be05286450d4d17ae017839301720adc074869b0ae31c1432545698852108c0fd814483cf0a9c01b81e6898333d421383d7822a0f5a25dc4410886006a22dc2a30402333c67b842799de1aaa1e3c04900d50ad634e8707078d084e1548467006e0c340f3c347058903ee235856880db2d7407d8429084601b41098b6503ce2d1c15a804703fa12ea170c66905331c14318800083cf01b414c8b5516b6000431d868f0d86125c2cd8451096a079c2f5429990ce084e678806c842315d42274157809233d2036c42908460a640ab806d08a20a640ab8b5b092a08440ae8b49000218ec34786ff16ca16945088a0d096e0c345a7846116c6084c0fb8c2916ce0094154806f071a0b846304213884a108c2b785fb16ce17a430a421188460a640ab8429042201b65a3804700d9084600086330e0e1a7408e84510532055c5ad84950552284450684b7061a2d3c012846116c6145c22784bf0982109c1088c29197216441e482970c1e17a430d42118422084c136442788a2109c2f785570aaa09ec1c684e1064e0aca0abc45b16aa0a642288157168e01240008429084618e436686710286065c2b841578c0604745ad8b550092055a14ccb5f08ba2d3c1538299092a2c3214ccb550532116e2498c42853301245af845b16c62d6c000863b0d1e1ab467a8b650a2e109c211863b0c721a3c36686ad0ce20b5467c83b507720a645a342e1876a0b82344c68f0dfd191e38286f68bd72d8c2df8b66878f18cc03341df80ce001407441898032025a07dcb5d03be062407d42b5856a2d220f3c2a905be079c62241898312))) (q (ReplayFast.packedGroup 6 0xfc40b4803903d202cc58c80d700e61c1a1f8c1d31762029424e82091786018416e8b03004a2c9402180690c66308c5eb86a501fe2cd21c5cb03008601a431b86c107e216b407f8b8c8683074c052849d04122f0c03084a5063630fa0e9c209178601840e9850d06162f42104cbd709022c0c17a8b25008634343198631043e308c64986e705aa08245d8802508ae320c1ef82b684132c0c17a8481164a010c68686311926014c5a2805d05a60d5c5e882d5076a18cc62382a307162e340ac820916d6044c01186c91a1605dc58c80370682343c05b80f687172c0c592804305ea343410f86e70db22f84240863119260b4c1ab8bd100a62d1416a83b50c660a8c25282230b5a05a4254842917c60e2c1d0839d074e2cd401080b300ba2c0c59280a5093a010c5538aa3163201cc31180b7082e103426184fb028e03da1c5c0a5154e2a8c684833d066e0e2c20bc605082d343e3118071012d34360008b029a1711646314d0988f200f41644d07803e010c0344d05807a0b1a680c06b0c66311c6314cfd864e3252550c30b154132fe3738287843e0002052c0a5050d2f7e2328c2a86b711ac1888aa0814b2c0c0528bc306b615b61798bd686b72f7c0528bc3090e2c0c024835b176211ac65f8b7d033615b40a18bd10ce20c4410f8aa100d2007c58c4cbf86b62ec45ef80a51786121c581804902b62dac67e8023197e2f4267ec46b06222a8458c8b0316d6008c0348633188e05ec631812508c605745f08b8d03aa2cd4552c03b16a92a8601b86e086b72f7c0528bc3090e2c0c0248aa1154a009464d806906b60d5431986311846311c27f8c9310ce0b545be815b16d611946318cfb856e32541bd83330d660fca67cc15b16d533de6268bb099e32c0c1828bd6996f11ac64448678912219a052cbdf014a32a465b40a597be2c0c59280a5171a33c427f8ce902ba2df2678c0a5171a338c581804319df18c40324ceb99c611ac01d815f058a2dac193817b0109338e581802302be2daa052cb0317be029458c8ce3003a008c0128b6b176211b45eb8ceb0c62000417183050dc22f42675cb0309fe324c6748ceb16fa2f0c676c0611899338e0528b1916062f7c0218ce50c6618c462384ff192633a45be849719d62f0c671815b17c62dac6738ccd17c133ae614862099d312243664ccd83ae3332673c4690b7e12da671cbdf061e32de2838bd0814b2c0c5ef819d0086007c0398ce50c62164c052835906be338c65b8bd099cb01945814ce39606010c5ef835f1786199c030806516fa18c424484ff0d99338610f806499b7017c3334cd5864e333e2328c94995312546544cb58912007c65a4ccd88c604a2586c46516193326243801f197f0d5464d4cbd81a607ba65cc323098d314e629822c996f0c3c5e14c29960630a41758037176132d60cf8cc6995b0bfc5eb4ca9861e1be264ecc4117a20cac6028bd699130c341624c85803e31fa614cb0305c60bbc1758c2898ff010c64c862098f70c9c1bb4c63805205ec647402f805e07540944c618d0e08c262fc05103f6051262dc1c30526086a624c3f507a5311613d8c109887034c5fa40c381de030a313c03108ca30ac0ea86a30c4e04a21a9c17b06a530ae1c982b683a714140e94c2997a22ec423586e0983b0ee417682d4850f0a1c5ee435388ca323c60f82b6850f14145ef41d3941a2f7a0b5c6330c62311c27f8129191e050c0a2827503a605ac143824f0cfe08121a6c34d07f20d4a37dc6010df515b6247805503360d542b64c05805e301234ec1a3093a30da071c0b901c5014e029869c981f14d422745ef883a1894368404f809e18840ce85ee8d3f1174039802b0302021434f8c94980b0e4c15947058b7e2d922ddc04d0e0910fe2dd843e9807145c2d9848497fb12fc23a4bf9819a030a2d4c4550b5212a23d8c02b0f612d9e23082b6801b003405246ad83321ab247bc91b01c223da2cac4930b6a1652322c42319290036322800c92b70ee44ad4b55874e2ff258ec32500f128265038a0908192c361958c948e0701343814a118906050a3d8c32b19111c5e24781990adb15b45aa470d88e20b12383c0b70c451c165b1848f033215b237dcc1909091ab605286fb028515b6356856d02850b7e25182de8137026c31146fd88de1ec21c5c2ab07151bc62508cb68ddf011c66346eb85ea3332095c1130255140624385008c73011c31c460380aa180a370c2a716191b661788b1c8daf010c381458383fa160a321c0470c851b36023869a8ad301442b44475854e11d222dc05508b51b2e1518cce8d13015434446c98226317a363c5db18fd043e082810e824b044c0924129822604a2159c2a105650ae615082b882230414088410d820a0432085c1050215050608a814085ab0a8c16a4143822a050a2fec5d50bf917962e985e485a30a8c16845e78ba6179a2ffc5d50bfd1b1617e8a1080df16cc03746798db219e235ac6d90dad1a3e36c86b48c771a3c31d43218d9a0c82355c6cd0d551ace37786b28c4b1c34312424f8e1a093a358c70d0d611a2e38b868a8cfb1c5c33e46af8dd61bf20e0c707038118fe383863e8c3b1c1430e45158de21452219c6e108650fce36483f28d171b141f946798d960fca312c6c707e50c863578320849f1a2c12741c18cf20702006c6250019187630e800c96cb) (q (ReplayFast.packedGroup 6 0x15b62938c0c8acb305460645198ad617f2262c28b0aca17f222ac68f0e2110d601d870c882f11bc2ab844509b50fc60a381a4873b011c179848f00d6325c16a434188ca318a0c4cccd03ae314a05fc04300c902de143802e814b00cc06b4083814a020c05b83f3178606241a08b8d07e202fc5b38491160601ac31884ff098a13ec21a8245096d0d061f8839d017e029405b8b6703121244581806b0c66311c666834117c10fc60528083016e0fcc5e1856d16050e760528083016e0fcc5e18b030ada06245b5815f171a2c0c0528083016e0fcc5e1815b16fa123c05f8b6708aa1bbc318819709fe324c20b40bf814a020c05b83f317860624581801d00460094010801f19c62dac5d88b3516322e3408d815b054e01dc6148b7d17ae180c5a2805717ed02de05b82e31a1902de0c480b7061a2f0c0418b030c6213fc1ce80230042007c6718b6b166a2c645c6815b00ee2df43448b4500ae02fc627439d831202dc1868bc30c6213fc2628c9306222f445eb82e316ce020c1ce8b8d02ba2df42478b5f183a0fc2262cb67010602940cb81a316fa0e862478142873b062405b8631192613fc1868bc305c62d9c0528491010613ec27e8445098613141ce8b6b02b614645be439d831202dc1118633188e12d42598083014a2a9c5518123199a05845f08b55052a15c41d0839d081a18145f145718ab615540e1858e8a33123c20bc68916be0fc616a83f1168902de5d88b03004a0b8c5b38083016e2dac2328d01082d02de5d880b717862c0c012818905c62d9c041815b02be11545be8b8d0c62123c27f8c9318be050c0a282d5168a065c1f8c1f7076a077a05bcb03004a06241718b67014a124404182a900b60c3c22a8c2d17ae2f443198631076a308c62384ff0ae214645b580b7168a165c58c8c9d07e1165e0c4815b16fa046c581802516ce020c01a8077003602fc59a80ab1856065c2118142816f06240af8b8d02b62df408d8b03004a0a845b380830ad207ec2f58c9501d22cd419580b70072165c58c4519960600945eb82e319ba2f840c484b50966020c0528465161a04a461582b71632074459a838d00ee156c019844d0a32306400d8415017e0f4a5b3c0a5031212440418b03008201140238049168a2df45e181a318a22d1a5aac0590d392c960fb86f7832e077e02b81df01ed06265ee8189010511560358b028853008c64f8d0a882f02b458c4287850e19921f9c05b14190e8e65f84a8871700841d28a0f0d490c7e1cb8b66831314340588bd08137011c08a80250c460c7c1b2862b07e5020e04d80ff171a020c5818b25008606245be838b0dee2d121c5c0f901350a6603981410413028c06d86228107020c2148bb08107020c5eb40e38c6213fc36b408381062c641048bdd06b62f4467880e284132c0c18480e39a1a06245be8b03164a18c427f80e30dae2f72071c6370d8218c464980831632026c01d818916fa2c94052849108d60d6c5e88cf116c62f0c18682c7071a0b6c1da83ef0b36322a041c09b007606245be8b251606020c5ee848301c62d545f0845517ae0c242d38d07053212a2071c18916fa2c0c0418bdd09062c941718d070c6213fc02181450412038c5c6420983122df404d81fb01f22d12071c0ff0135020e5928b03003e06245be804317ae038c5e1848f05e6020c1888bd119320822041c09b17ae2c0c0718bc305e611ac5928073003e00ec16283271a0e18cc31f808281c711ac04d80a5092200ec18682c7073e038c200866705b6017c1e940e3813611ac01d830d058e0e8c64480a509222c945818073003e01ec0218aa715460d3c34c82db082a13f40cb80650c6618c431f84ff19d6105c5c6409b83122df45818b2500862cd4010838b171a0194319809b18462d140718423091e120c5e18bdd00be2f5c67b8b6180420bfc61540e3964a2c0c021818916fa2cd40108b60813718c42b884ff0c66045462f81fb017210b40a0809b01c52d86032863109fe1a6a092c1d50249105e0c48b7d16062c9402181430282123c0fd8bc3168a0c3c66d438b966a0e2c20b8bdc8e0f11e4682441783122df45818021164a010c505870287172c0c0108b25008601940c48b7d1606057c5b580a50922008459280430c6618c461184ff0d36074c211848f17c22f0c23485c317ae0e2c17184b687172c0c01080a518562ec41868c8a83a7118c0ed80650cbe04a20c4c1d317ba2c94052849d082e2d140c48bb102ba2e3467c8b0308d6010c011838b03aa33940eb8b350c622f841d3803b19262f5c16382e3061a0c445e18bd107720d5c168418983a62f7459280a5093a05745c6815b16d60e2c5818025164a010c0e98bdd0852019c3198c4702b62dac2328c631632074c5ee818908ca33e20c4c1d116060094592804303a62f7421480670c66311c61182b7192a0e341938bd718562cd4019815b16d6323c0bb818901ad10a66568b02882f074c5ee8b25014a12740ae8b8d02b62dac1c581d507e303e459a438b9606008c02180650c66311c6668be10c62324c0948125084611940bd8bb116320d6c5e882090683339c5f142099606010c171830d16c22f0a0e9c0a5093a08245e1806105ba2c0c592804303a62ec40128069043e1b9c1a08bd708ae18cc61182b7185a0ed43528b3507160f9c641842f19ba2f841c682a1094a) (ReplayFast.packedGroup 6 0x192472c8e514c20c1453148e585de0bcc539452988be007412b826703220cb4294803b11ca0b8c188830d1a02012453048e5865a117c6318665043e06042938a73000202fc17988cd93860fcc5304527864e2d3c24882570ab2339c2e1854b18e2149c52581d513d514a6197845f09220ca42948ce714bd14a6171830f1a02012452742b58f1206043bb801d04ae099c0c8840b020e0ff420481091a360ad4627803908da04cc0af83510a52201c1978a3b144a011c032863109fe0f5c52e85170b6a0eac2ad452987fa102c1a882570bf2201c1978a3b14b6276c0ec85278996234a15ac181003a095c133819107fa10245008161008e0ad42fc8a1b0a4e0c9c1978d21140a12d401d83ad169d149e248840b07fa348c29383510ab2171450f452791d6287c2e288e90ab214a4293803f119a035447242b588d2170c69082b51a47142c03642b58922156425b8a0505c6117415a8c949a431244197832d140a15640364d1b8f12056c68d8d1f821234760d180aa9a3706043bb801d137202d40398d1b0c6618fc042832f140a0c4463d4d1b803a02fa34fc32f0d3d1e263c48503130934264ba803d12dd1e26133825f1a1206ac3bb801d0f12346c22f85090a06142c54a89ab14f232a453480491a020bcc5434d1b8a062862684c7770f12140c50c89ab003a049c332821f130a102c20183fd0812042405f878b815627323c4c25704ce0644205810707fa042462783510a0629644d5832f0ef306044034777820e04243bb87890236006c3bc878b030234723c5c26704be2a743c581a7145e066c39b478b82b61414549477984ae099c0c887890212041c1fe840b189e0d443bb825f0f161de44d48a9d14ae0cac53b8d090f0a344605881aa9a130674682c0b113911de612b826703220ff42058109020e1e2462783510236006c091877704be34240d387788f131ddc12b82670322041c12f81090f1233e43c58d1b0356069c08e801b054e34446824d1d8a0626aa682c9a91a0a285a68dccf9020e04243c28d1b0ef22a7450b819b145e0474682801a8ef31e1408480ab020e042468b811d00360a9c3bc4d1b8f0a04244d5819d0156264a67ccd1b19f226a23c4c77704ae099c0c8840b020e097c1fe810906a20a9c00d811d034e332c68b87851a361e244d44d1b82f6060450b4d179a2e06740cc8a309a2f102c20183fd081226ec0cd89cc9997042405547899336264c4cc819902fa1e123bbc78904ae099c0c88ccb020e04243bb817d0302266408d8d170035346628589a29a2f060415489a10212041c0be8999189e267c4cd8d1700aa123c4b3802505d6343a68bc4470882344e133825f1919343e08480ab032e331a3bbc25704ce064466587891a1e0ff420583510eee1e2c688c0b106511e36141829c8f17041c084878b0f1a006a194cd11065a0ca44cf4d1193460cbc528477784ce041c12f8109034a1e143bc801b0f1e1ddc688878a8ef31e443c687791a2302844df832f1325343e12b82670322041c08482a70e5b1cb400d479784ce097c27d80b103491e2612b82670322332c083840304be04244d48a2f1a22006c08d843b0886112450b817b1a26295c68a8a670f1e345c3c482cd1a1e1e5c3358c471a16318c5498463096e2a7c27b857d0b7e183268bc11b04ae099c0c8840b07fa345c3c5834f0622058a68bc11b02c60c441b58a769a2b30fc18681629a27095c1338191145e046c50b89a902f6102c1fe82af06820d4432e878b09fe0cac53b8d0f14ce31040b14d0f8212123c02a8d0e9a23095c1338191199626a451782a914ce015424782a714ae00ac084898305d601a431884ff1a1f1a6c657c143195e2722665c1070212047424e801b054e0aa42238ccb1352295c533802b1a0a285c0ac815b1486260c54983010092120422b8069043e1b9c25485a309ee2aa43008aa29a0b0a9c52b846500560aa4533898305d6343a665c3fd08160a9c1a88d0902fa1e346888d0507fa102c153835102fa1e34688899f00620aa44d0845f093a095c26589b10f3617e467382e3191e259c3328049199534460be845f05520a9c24e825707fa00a41978a4f0a1229542658a5f0f3617e467382e312ea343e0248d009a130a9c68481810f1a0cbc502815b1a1b142452a4d099332056c682c509134d1e1608381090f0a1e0c00d4cf982fa2662363c41104fa1b1a67bc1470472059a678c0d3047e0402675c37f075533960f4847699c705cc0d54cad8a7a153c2274c9d898a319c20e4c97821e322e329841c8cf3053410e45d38ba619e2377c25504a20524377447788ee04f2641c14902c1314e14b81ad8afa105430641a9835a09740d44c5186f61a2a614c147043919e633c85e697bb16345ee4bf78abe18325f1c1471596069a5f0c2970c1d2f7607a821a97af0a442ff4bd183ca155a5e1c57f0c190cce18e83329763054c65d4b8d850a17f25bec2770a5a30325b5c12d038a07aa044c08f01112d9e0b7829703552d1614886b88113022400d4b35815203da58cc12d02c12c0e23882c68cf319e43884aa7863a0cc2386c0d307591a0609f82028caf1a0432b46ef8152069235cc4eb0bfd1a3e09681ec8c0b0dfc1e84365863a0d92301c059003517ae38886b50831165e0498190893f127c16d44f189e217fa2c7c5ff0d720d922b8c2630319)))) (q (q (ReplayFast.packedGroup 6 0xb2c0848107189e129422b8c95064e0c5c1bb477780de1ddc4d2447b88e211ea3bbc42500de1ddc50948e19872058a466c06f0a1a29ca3c4c19719951dde2148505008e010c5438a2b1a3e2712372c0b112f11a7628289848c8f01cc1af804e884b01bc4be4287893219420cac50d12f101be0038267020e095c084819500de259c4ba8471189e062c4b78d0b0a0a311c4c286e5097e0a1c2d38987131a17a426e42878212041c627896f08b2330428689770d3a25e2037c00700de0a1c4cf8cbf0a0a143452c8a5114be12fc3bb86311926191c3c48a4f093630b432884f7076a29742fd847f084a12ea3c4c48102ae1b643e18a5d14b60ed460145c1800e11cc08d84bf020e0ff413284090212149c18b801b093600e422786510756147c2e084368eef341c05889be850f001c133810704ae0424627818b050e32fc0848107189e266422c8505198214344d589a113461a761858a0c850f0a1c0848107189e11c4282850d143201b423dc33f030901be0038267020e095c084859b0b5a169c2d0847b189e062c3bb806f135a291c50d84290a0a011c0218aad1466273c105869c8eef26bc50e84290a0a011c0218aaf146a347c4e8406f8212041c62782a70f1201bc4d88a1f0852141402387768f1304240838c4f0f1226c41438a1e8f1317a423882a7020e042426e84e10892301a23dc3fd081228ec52d8a5f0f1229720cac007055e06542cd85ad0b4e168423d83fd081225cc4c3898d13121e26237806f0a2e17a45e883aa8943128424e84991469128655784a1146111ee0038195000200942d085a708ae18cc61182b70a0a0f7c466847b0902120c0128457056e0e3430a82a90f112336282802508ae18cc61182b7071a23843188c930f86233430a48e1955e2ac40378aac919b126c25f82a90a0a18c427f86331846115c3c486d7008e050c0cb8ccb09f2274c30089d08f87012416a447d948a29243288a4a832b115c083847d0952065437286e71846311c10f800112ce25ac0158341056e33744b7838d130e00e42d9c1e901ad11f623d847d08fe16cc31988cd00021f0a2d9cc230b65233600089848b67120c240847f08fa11ec22b84a50b661e244c287c3931219444c64789804a340c64a82b7064e0e342b9c573155a2ad43288ab68ae711bc3bb8aaf0ae62ae23bbc46f0a2e01bc5588a370d4b12fc651461594da29bc0378a6a8b670aa429387c312ee29b45378d030b6629aa293c2a705520c5a22ec47108b912ee23f85a1095110de2f4826704ae2d9421b81398272062a22ec33f05890cbe083810909750ca62a183ac800f001c4c180070eee0cbc52b89a9003a149c50b803908ba2a4c18086150652141454e43299996068c1948a2e8c2b001c3bb832f14ae00744d48527142e00e422e8a93060227944e4804307162a1222eca5708ba0b8c175866714cd117652b8527142e11743198631184613fc352878914ce1854431c109091e1b34657478993ca295c1fe8409150a0eac6028393065629dc18788628d4b011c30ac15b145d149e1a08665043e1854549852714ce012417580688c2b0d04332821f0602341c03485051392011c54e8ccb034628ba293c3410cca1a8410f893f1a0e2c344e48ca914ed0cbe00e803d007633e450b898313ca0cbc22ec45d1509117e022806488bb000405f82f3060a0c244e48a6714ee32a4549432f935218cc3188c471926323c68581250846118c5498a43153e170c542832f01f6299a197c04905e6055c16a8aa304720ed430a400784ae099c0c887770f12001c4b3818108a61174352832f1a1225d401d845f064e0ff42048b4f0a4e0eb2352c0070f121ddc12b82670322259c229845d141a25dc4be8181003a1a9468481270cc219043bc80b112d11de603980848d4b102c1fe82af05ce0d44470445d800e259c229840b07fa1a94157832f06a21172352c9750622117e284898088bb001c12b826703221de44b344538a1625e2003c7890eee0074003845d1342126c22f89a708a61a944668665187e087c17180008d4b00740838109189e00e44cf89950602269435289eb81ca1a8a22fc00708ba26846208d1888bb001c3bb845d05e6269222ec01d009201a43198c23188e11744cc845f119911760838109189e00e44cf899508ba2d844d248cd99f2323c4cc45298092042405581a3133607ce2478d0e800f1e243bb801d000e07cc2948049119a14244e38ccb032e068c516848f0286343c33582eb188e2954093803d14292336024801d0a12233452a803d142a049c475cce10cc92336175869e8a5314a42848a648a53126c61f82e3061614a40588509138d14a634f8d0c865b32846834329808e120c68742b585c60c1c1f98a64850f0a1c68541f3800e142c2848a74800f1e243bb801d056a117c6318665043e07cc467845f18c6199410f86610c82060400e832905c601940038043010a0cb4466432988be318c332821f0cc219040c08d011a0e001c042832d0652270c530830d07e507ce15a845f18c6199410f87890eee00740848c4103e634046838049008e270468e8a2683e714a422f8c630cca087c00e81f3119f012403241f384ae0604133819114d6048c12b83fd04ca102453182ff149e00ec0f989dd075a076c1ca88ce8a53117c6318665043e19843208181003a14a4474c085000e) (q (ReplayFast.packedGroup 6 0xa1c1a985a3134e271c54a8a55086a30e45164435808632d41d8c2ff15050d4e4f183fd08120c2c1d589a705c60c2c52a8a8307260d4c50a801f000e0004319863718461b0418f8c05152e0c9c1d8817709c217a454d43b18212041c154811b00362a0c1718a950762332c4e3819d025e23021d8c00704ce097c0d384a3185a0ed454d83ef0b3610da1a9c01f06a50ca6037803f050e099c12f8a651a2201bc01f8981050e2a544d3810915060bcc32380ab138d0b0e4cd8a31144e191c4dd403f850e02c4133825f035604240838257007e062c08d812f02b6006c68b8736841b069c665412b803e00944cf403f850e099c12f8d11007e332c1438007058604ac1ba8c41041a0be4222420d836a06cc46d889d09da02844e5403f800e0b0c23381070212137c2238449003600fc00384e107fa095c10685f50212041c23384df088e112400d801d087a0b0c095828704ce097c13284090652056c01c8133034e0ec421a84b70b7202c410c8d17088a206c0db88bf117222dc4608225056228ea222c8bd036e23fa21ac2e3061e332c0008633184611144cf843513591116222843514b2293c64289be888b29ac5568c85139d10d618f8d0313c10ca6003820d0212041c23384df088e112400d801d058604ac19482e3086a28145098a1b0002283c681432984ae083400382c30212041c23384df088e112400d84e107fa17d421e828704ce097c25b81610b7202c40d58328886b0c3c21a80010c66311c6668a5b068226b2106c0b1041910d64ce8a3d1476280c024830388ca3402106c303061e0a1c12f8403000e13842f4860f0212041c23384df088e112400d843d088a0b0c1fe8409096a10d42c885950de20f441068161007204cc675855a886b099c143825f03560c0c18780070212041c23384df088e112400d843d0586100c1328409079e10d401fc15f01fe00fa21ac3290432058407b803902010ca612f826502b630dc194803e8607001c27085e90212041c23384df088e112400d801d087a0b0c143826704be099425b85b50b860c0c0ad803f016206ac61b832981f2086a181c007058604ac14380b106522abc51889cb091a0c0a194ca370912274c181c0430d9a19c410f8c4105f201a2161c46707fa102419f8311086a0b0c26f84e1087a0ca42ac412b850e26144b3826704be04ac4b881a70912332c4b48073009a1ab41af8c4112ed04ae143800708ce259c09584e109ba12e408481070892111c00d830312ea14940848107000e119c26e8449088e006c222815b007e26342df86fd01aa155a292c3270056332c0ad896912de01cc0bd846518c6321c042430392ea2614133825f060614944b481ab033a1a5a292c327195225dc243815d02b625cc4c3846100560a8412b826512de07b4089817b03ae318c469865d0cca1b74350852505711a5e4c3825704ca056c0ae896f12e607b40bd81d7116d0c0e4ba898708c22614133825704be0ff4132840912e2069c0cd8ccb12d20134181803902be25ac1d881ef0eee25ca181c97112de318c34b8866825725d44c2826704be04ac0ad81a702be056c4b8819b131a17a44b9811b12ea0ff42048987060600e4099896b07621dde1cb81d911e10c0e083810900361e140db879c825726143bb846712de0c0c19384df097211940bd81130bc600ac150825704ca0d0432e815d12e626342f488cd130e07b436e81d7090e04ac4bb82b1061e232a466c97312de095c13285e9130e07b428981d7131216e446885ab12f91dde4b7817b130a099c12f8971034e066c3fe430386060d0223fc5c50b8617d2181c46502f600ac33086650c821a843bc8c9512d232a41818976850f001c25f82870eee11fa3cbc023003e26623bbc467030a137424882570806097c1fe84f706ea12dc30985f50b6a183223fc007050e11ec03789a71302295400f847f142a0d042328665043e1ddc6808d07008e271c68f8a2c8eef0b8c1758a0d14c911fe4c0847f08e606143bb87970086347c4e3479788e60614193847b14aa01a43198c23192a118454b879713c630145414797807233923bbca2d06ea011c506806914ca18c4058848f098313fc36689c6850f001c037826704ae062c14384c1134e11fc00f87770932194454d477795060424083811b15321be453282a918691be60248c9902ad1306003825704ce062c0ad84bf09221e5a143c06f000e095c133818b08fe2604620828702b625c2143c97712fa057c4b984c113120a1c4c6447f8212041c62782e3141a0be44bb897506070b9c4be42f985f20bac17f8a6285f3293c1798a5280df001c133810704ae0424037847f05f20c0c627818b08f50c0e1718a0d06061a76184830114a50c0e4bb82e912e90be603782f912f20c0c4be42f98212041c03782f9189e11fc171830705ea268c668806d14c2342c1f986651386087c05f42f985f20c041838a5085f325e417c897488ff01bc34e830908fd17062828a588b47099c12f8109015630f437c43a38c660192037c3a300de11fe2828a86884b141453443a3800e01bc2128777119a28740848107189e294c22b84a514c6126c50686510b822a2c520847f0b460e8a50ec4bf08e6046c201825f14c60aa424d844f185a13dc2c2860c919b01bc3bb8109020e313c529842500de23343bb89a5003e012403486331846) (ReplayFast.packedGroup 6 0xfc01c8287000e099c08382570212259c1958975189e062c32584448373001c037803f00720a1c205810707fa04240dc82bd12de313c1a584450922046c23382dd097e136c132840906de26342f486510a3e1f1c22742dd92ee04240838c4f12ea0b941898958857b095c1338123031606e44b3817b000e01bc01f8039050e119c2058107057a25ac1f984bf0922192c26e8c91086a00ec16e8c7d01ae10de11f816087e725dc0838109130a0d54471878f0f22114464842bd888a095c13381230316259c0bd800700de00fc01c828708ce102c0838109097e124432584dd192210d415382dd18fa0af44be801b0f260e544c685e9130d0b7612b83fd096e11fc0b041b9807e00e4472803f00de00e414381b913420124083810905ba2664627812b133e01a43198c23192a141c21189ab19360d5c294899285bb0124003846704ce095c0918023031601a431986311846324c667899f0a0e26ac25f864b09ba10d44cd8b63091e343c4c941b980de00fc01c8287000e102c133825707fa007c0dc812305be062c16e834b149e192c6648a5885bb0b740dc825704ce048c0c58807054e095c13381230316041c084872d04ae099c091818b057a20120dcc03f00de00e414380070816099c12b840307fa10240dc818b1412012400f8467199201a450c8631097e192c64984dd192210d41f941b985ba007c01f800700de00e4143840b020e0ff40848c4f069610dc0ad815f144e28f402380690c6618c431a863f09fe19dc3bc8867037110de00f804919320124205803f07fa04240838c4f06960b7400f806f00720a1c003843700d2332431986350c7e19dc3bc81b982b6046c08381090b4612fc248864b09f604bc096819700361e9c0dc87bb045612d43e44437803e10da2d1c40b04ce100c12f83fd081204240d3878a886f01240ad815f14462d8c2478d0f13790fce02485a285bb00043188c9309fe18cc0bd8177003e00fc003806f00720a1c23382dd07e6332421b8a19097e192c26e8c91086a168e5008b63091e343c4dc4435854e1244083825707fa09942048109023a328c00d82bd086a12da21bccc9184605dc00f840b020e100c1fe84090212313c1a5864b14b232542118c9b06ae2734687815b14610fce0bd81770816041c1fe8109140e313c1a5864b065f29a4433815b144d0b7601f806f00720a1c0248047144e056c50342878816041c1fe8109134e260453a8a6505de0a1c16e817b065d0b764d3898114ea299414382ef0816041c1fe810905ba0cbe50a8c4f06960c5443042dd850e0124177801f021233240348d01152a18cc211863f0ef2271c68780ab034628b2143c04905de007c0838109065629546278a151a02108c1b58c9a807300fc037803914ea0a1c2838a94850f00fc0378039130229d44d38109020e0aa4143811d00360074003840b07fa0b741a58a5505be285425f84730d2d0b7e17d83f285bb001c25f8109020e0aa4143811d003600fc133825708e2313c0c584df057a0b7201cc109020e0aa4143811d003600fc003826704ae09942048467007212fc651815b0316137c26e8c91057a03ec16f8577065314d428f4039850e057449f803881ab035452982fb14e5035617f830514a100e601f803914fe141c55840398b46102c01f83fd189a0d2c084810705520a1c08e801b003a001c2048039133e26940008633184633744d685bf0bd210dc20b80d5075500e62d18c4d050e00fc01c8a51000218cc623834102b601b201cc03f0b46102c1fe8c4d0696042408382a9050e047400d801d000e00e451d80010c66311c0ad826704ae062c50284e1199a17a452d40398072141c54340398656007428380010c66308c5868c05143200e44f34287807e0a1c00384670552102c08383fd02120cbc25f83290236313c00d834b0d2f04bc26f4329800e0a1c19784bf007e119c205826704ae0ff40c583290696137a197c32f0b4700fc292c979088b141c4c2432f807e0a1c00384670552102c133810704ae0ff4084832f1336011c2d18525069604ac034863109fe219c22289aa8a4b168c197899b008e0a1c0838109189e0c3429287971356170e0348ca110cd168e197899b007e268c083810905c60bec4cf8c4f0a4a1e5c1a989aa865f0a1c49f832e8a4b00fc16e44b98076277a1a9c0471416219a197c03f050e001c23382a90816099c083825707fa0424197834b06a6111625f84df0316046c61a44358a6a147c2dc85f486a7007c154810702120d4c08d801b007210d402380690c6618c461184ff10ce29e452c89e706563014543443586a6042408382a90236006c01c8a29144a276419580010c66308c6028a2a86a7007c1a98a29144a28041f9c341183e2c321a9c01f008e01a43198631188e13fc4338a1906822962197cc4d050d0ca618682dd87e602d2143c03f00de041c08489a7130229d4516828714aa313c0b14287808e007c19582fb00d218cc3188c2309fe325421186cd02861e244e3403f80de0a1c01f89a7152a260400f832906a610d4516804710ce19ac3388c47043e01a417185a3138e0b74197803b007229541a08a14886b0aa40838109023a128c00d803b0072295450a83410cca087c16e80b1138d0b7616e8d0686a70ca4037803f13020a1c083810906a610d462788e0886b01bc01f89810652))) (q (ReplayFast.packedGroup 6 0x15c4e48cc50d9908864c182ff150904560cc81fb017e32840a040fb800e00fc0598a76807f0b7c4e48983008600fc50b8023022a01a407d86330c62290c6238c93199a2a7c1108a6706ae326c31082d109162a741da8aa318062aa2110c03f1306045411089a901f60d2401b82a70c6a058207dc5a301f6299a31ac10702120474030801a81f70d242868a931552171407d45a3807e285c01182df1392010c034863119260d5c38b8c9b0c420b44517848b153a0ed45518aa9041610fa1a4c03f142e295c232803106ce0ff4205834905be272411089a90212260c17d804300d20c5431981771846025c01989e516c22a1218ac4650062327c647403f844226a40838109023600d418a8a2f0b4618d4627801b14ae0aa45338055091e00fc4c180251a1d00fe11089a9021200d408386350236006c1548a67062a28bc133825f1392069401f46358c6a1a5c4fd46358c6a0c5406c82df0cee272234bc63514ce168c18a8a2f00ae16ec4e446778132018a31ac0410b460c54517805b00be260c4e489fb0c6a295c01281990a1a01a4549863109fe05040fd815f148518d602f805b0b460c5431a850d152518d64fd89c9145e099c12f8265061a057c0d28a43042e06640fd88f48b4704544c1431593060c54083810905de0bec5338a5700c2313a18ac3150082016403089c91306299c1ab815b152612046584315844226a401a811b06ce041c0848c4f00360aa453382df13920d5c3de815b062911ae1e087cc85bf088405689a8844301ec31a89c90b4611ac16f89830c6a27241b3807b0cee2a4c0038047027e016c02b815f044119de4c1801f008e01a43198c2305be18d44e4836708160ff403d834f020e042425287b114ae313c59c805b06310b7e4c18a1705be2a4c1838677145e011c21446778c6a272403d8059000d0b7e31a89c900f60b7c235ca2f00b200e216fca1705be295c23585a3930601ec2d1446b9306011c235801f0c6a27241b3840b07fa01ec1a780690c6213fc64986770ab20b1233bc30d14ce2a142478b5f183a0b540a181f713f60ed437b42df9306007c16f463581320d9c03d80b48b470d9c20583fd069e0bbc18382fb14ce2a4c52b846b191215660078006885b18c40cc80a2822b0c1454240a3822a164c27f81430282028c21680db0c3914a602d8cca856b0bbc15a452594f2219c514450994d211fe4fe8a31073a2a1a229cc79086b2fcc14e442786aa0d641ab8a6886ab102c20183fd0812270c4e683551381088651789fb14ce290c53b848f05de337a100c43512d208040588453130508061108039086a25a402d897700b225c4247805712da0104133825f08ce11fc4c281a7033608044c684930b7212dc171897d10ce109c029447f844200e421a847f12d112e63288c6e88ff12fc24880a909f5088621a896913021434372420192da25c44bb840304be0994204898904420f641e0820111f510d601c843512ee018412f809904ce069402f8403081211fc24a84b9130602d41878503130a263427e82db0c020f4a25cc43512ee11fc24a803900c2097c04c8267034a12e418784ef0a4912e623f8467086a25dc24a803900be12dc24a840308120b6c4c685b907a5126e24d84ee88ff065401c843512ee01844b889810e0619ac611816702c6099c007825701fe08fc4be896b0d8a25d41858b5d16720cfc0c84195832a260221ac97d013202d401c847f12e201744b683b90806102416583d112ce099c12b8435032e06744c284510322260c0c088a1014223b2228c49d09dd10d601c847f12e2052401c805d12da0ee4201840905960f4421a898506be246a21ac49d086a26042778509130510d624e840308120b2c01c805d07a225b41dc891b12da0ee4201840905960f444b38451086a244223fc099007204fc12f8267034a0664247896700e6010434d86ad0ce20d5c1af86ab12f226142288cf5131213f4300898c88a30b2c4b3826704ae100c20482f105ce0b344c08975092213f42ac84ef0322260c0c088c3088b15f41e74435862225d4277869f13050e761dc839c87e7008407f8994865714144d543038816100c1fe8409134205ec50442dd938e06645164287940206644dc420d897e1c020f9ca010e0628520dcc6130be901be133825f041900fe1ab81990f4900e6133825f021200fc0f98039034e02ac05a4039807e06e44bc803914c2012419589a300de0a1c0838109023a0b74036817b02ba28fc21a83f300360a9c52882eb06050fce02483f300760bac5284435947e277c475812487e705ec0348d010c6611946238a51024a12e216ec03f00de00e40ad828683e70b7400384bf00de00fc01c8287092213ec0dc897914c20124195826704be0fcc0d281f314510fce003806f007e00e4143826704ae0fcc0ad818a87e712fc233864b09ba10d464842dd807e00e40dc88e512f10af6527804906aa0d5c52c89bf097e124427d81a303e628920dcc1b9057a0cac1b582dc8657041c0848797189e04aa16ec2bd00720b744d082ef007e326c24389ab0a5202d216ec06f007e00e414381b906560b74193800704ce041c12b81090a0e0dcc52c864b0316046c3e78c3485bb0af400f803f03720c9c0378039050e001c133810704ae0424627818b0c96141c1b88a1914d2012464d84231a010af60dc832700de) (q (ReplayFast.packedGroup 6 0xd5c1af8053060627f2029c48100820b541da813f000e11cc00a801704ae0ff43658053094205641058a8714a62a2c25f833f02ad082e09f84a10902001c5288a7914fa12fc23a8a7b0b5228fc105843f14fd056609f84a10902001c00b8457192a0adc193838d0852056423e44298942001c2d4857287e7120417a8997000218c4649805313490e7624082f500720104003826704be06941ce801f1326266c36b85010ce226ac35584bf05aa00fc4d283b7135d0e7612f8267034a00e417a8041000e102c20183fd081201a431884ff073a26ec43389cd07e6274424c838b13a50fce37c89c4873b0bd401c804100d218c464984ff04be099c0d2862105ea001c38182c3097e13ec25086f914550d7622b8c9480c700e402089a7138e007c18580690c6213fc03189f900ba28b424786cc80c7271c4d38039014603641ae8062871712fc30084f886bb001c1858647152a0c0e24e84bf02c7052427d41578972136a0a8c0a300720104003826704be1e5c19680690c66311c0ab8151029206920abca6506061b2450341518072058c0a880410f2e001c051832d00d218c4649835d02ae0b7c214832a86bb00e40b1815100ba01043cb800701460cb40348631192618cc6238015142a269c4e389f90682340432386cb14aa118c54a8a9906932ff454b432d994a0c2c532830706022984527847b08490c2e17a82f315050b7e4dc8621143108861af8c9a814700e403080a302c503ee185845c8147097c01c805b04ce01840d2805f0082001c0b382210936028c07d89cb0a0a271a07dc0fb0c6213fc16e86d719d22a5216eca2d0a0a28c2051c00705c6037409582df01460c0451289f10dae19c410f845e81470b7c09589a713f228b416e80a285bf271c18089be844300e40f2c05b0169028e03980a282d7270c4fa89a3145203ec00f80730859055e277800681f701a468383f281bf30842f340dd867e2ce206bc471054e284c184811d0816041c20183fd0812042401d86350036282402e848113da0ee402986a90d82035c58182c9067e0c6206bc38d074e0fbc2d38a1a814b23dc453409b84ae0ff427084df08de17d2041c1070212111c224801a807f126427d400793062a140038a67009203ec52b803f142e00c406e82e30806102404189fb07a201ac06e800701f60c5c5338a57007e285c232803105c6095c1fe86330c62308c6498d03056e055c0298a9f071a2a8c24384690a2e16d42ca8a9d0aaa18046124083800e299c02480fb14ae00fc50b84650062037417180f913ca30ac50783a4800f03ec52b803f142e00c406e82e3000e01ac04189e5007e285c06e80fb14ae119401882e3020e18cc6118c47056e04a41c681d101ae02942ac4007810627941548041008e28bc31a8033000d020e01f8a1701ba2a1407d8a5708ca00c417189eb185500fe01f800f006a001a01fc0fb14ae0374171803f14ee020c549830f13062a1453380250092056c0358a2f0c620b7c27f88628107260c07d8a5708ae046c06e82e3020e0424012808314ce0aa400d8a8500820e2c4f2806b0c66308c15b8d03071a16cc54f40838092120407d8a57004a115c06e82e302d601ec04d8d07193618c410f835f09fe324c3738a9d0f8612a41da859b0d9a28bc003805d155227ec37d86cb0105026e03d80dd01f601242408a57004a0a84171803f12c6040c4e48069193600e4319863100ae016427f8c9313f628bc3e1850519860efc06f809a82d700fc53b89a902d602bc4e4416b81f6295c06e82e3007e258c0818049004a01a464d86330c620d746118c9319f61f0a07dc03f14ee03ec05989a881f700fc53b80dd13062a1407d8a170212041c627801f0616299c024831115261204171806b0c62324c02989fb00ae01744e4832d145d03ee4c1801f01f6279401d803f14ee03744c1801f06222a4c22c830b14ce2a140b58a9f0b4e1baa0b5c0fb13ca00fc53b80dd13060c445498459150a0c2c5338107074e035c0f28a430b5a1baa07dc03f14ee03744c18311152611641858a670092120454282e312c6040c1d286eb0c62169c2d685a119262a7c5218aa30f86014c1da816b0b6e28ba06ec0fb01ba08844e4805b0691088606e80fb044227ec02f83488443088452b80fb001e00fc53b839d1306008c00f8a17135211e4370439d873a28bc1108a5701f60104007803f14ee260c21789a90b4701cc0cc80a2885f0d6c370847902c5028e0518cee873b037407d80610693299c4c182f31509037607d803f14ee099c12b898306920164030805d1392299c4fd80b3032226a400f8d0700e618cc3188c9302920374452889f036222ba06ec2a3008205340a480dd0c4610bc353879e81bb036c06e88f501420b421a4c03f14ee3414517898301f60d244fd805f14ce123c196c03f14ee02cc4d4832d0d990d26517898301f6010401f8a77016626a40cc801f1a0e01cc0518630844303ec1a48983004a018453382210082003c1338257021201a43198c23188e0e742118481192a2a4c193815b142e0634647809719f10e7607d834900c2299c1108983004a01040348631192601744fd805315090d2611080fb130600941a48a2f1306299c16f8a84869328bc4c18025044203ec020803f14ee016c02f89c913f6066403486310166028c03989a885bf0104247839d13f6) (ReplayFast.packedGroup 6 0x7404d815d01ae00043198c23188e038c51d8bdf1405038e0078039006e00cc01a825704ca07ac20483fd0756007400380e3140a0c7c6028a1b064e287c2df85e9082d038e003802f024a33340bb8a5b0e0a297a06bca531426290405bc465016d00be232802e813700fc0078039006a00cc4eb803713b611944ef801d0042001c00086331846311c6678c8f064e05dc325800f007200cc28389e680c700fc0078039006a00cc01b801d144a27645008465000218cc6118c2b1455014e24a800f007200d4233830f096e09140b0403f801e24fc010c007007e008417181e70d3a008401f800705c6079c1d88a54804300fc010805314aa00940718a2d01ae299404d848f008e01a403184c10c61026e01080e3145a011c01f805314aa0094003809b00d228543198473030e04f4611816703c2078c4f1831f152d035e01080e3145a011c01f805314aa0094003810901ae003c02d809b138e01a450a86330c62061c61184ff012e1a6c089c3270c89035e1548021007e041c08480d7142a046c01a801a81af00fc0718021145a011c0298a55004a01a43198c2308ca026c01980d713c5038e010803f00a6295407182a90c6a00cc01a89e3142a11940008a830c66308c5b040e380a6295401280070212299402480e3142a061c01a8097064e0d0c0348a750c66308c64a80ad0846271c081c3571935038e024805314aa026c01989e308ca012401280690c66308c06bcc2b1505026e0298a5500c31194012810900d20c543198177184633f404b4053800e041c08482a7006e0d1c0f3809702ee061c50a802300a628b408e863500362994020805900ba01a44e389f90c6618c46238c93191e18843658463152a2a64250834880a7008c02380690c6618c462384ff191e108c3668143138e065c05785290631008601f80070212035c154850d00a600740128023004218d415b8103012e018417040538a1a035c01f80070136014c07182b500a6001c15b82a90c6a347c01b8033006a26fc4ed8a05008601a431981d3188e061452d40e3807e035c04d82a9022618d401b85c080c311c45504053800e003c020806100b6014c07d8069144a038c4df409b8a1a035c01f800704ce097c084809b0336003c020805b034a014c1a1849b012e05dc0c38069062a0a1c0f9405380a628a20cdc09b0a1a035c01f800703360ad61648a29008e0ad2164c26704be126c05781a4856b120c15a405380a6270a15ac00704ce097c24d8d0f0349066e04d81138a1a00fc0cd8d170226010c03481f38c6213fc50882dc813700fc06b82a90c6a00d401984a300c2115c2868007197e07cc4eb89df0a0a0d0c4f384bf1a3e26d44f0804309760c544f481770ca2026a0f9c0d7055218d401f80350a1a001c00086331846311c185831f0d8a07cc0038a1315120616364846f02ee06120f9c2a90c6a00d4133825f033606ac5a3823902d1066e04c81138a0a102c20183fd081227340578a78820728144ed8473030e04f40f0816681af00fc003819b02060074012802300420544286800702120adc1818097030e28144eb847105920e9c50980d7143607cc37186d882071434089807b000e042415a804900d218cc6118c470616025c1838177030e1b24081830286170c9c1ae82b6860f0124034863109fe18cc6238c23000e12fc03d83fd0812042404b8177030e1b2408181f3140a047424e82a708e20b2426d80d718ee0eb215ac007021229841a180af012e27040bb81870086281c034865f0d910a8602180ad1381044e00384bf011e024401a8033006e01ec08986330001044e0038c470226276c50284590252137c0ed846f14b5044e61180070206277418f8a6b08de137a081c4570542040c024848100d2326c3188c9305aa0c1c2eb85d912c2044c36e419b807e0ad4212807b000e040c08480490902326c03486330c62308c6238c9305aa14144b2830b060e29640cd83470d9205dc04b430788ae14341838c948617259403d8103006e00d452c8a1908ae333c2868307863a33ea181c2b70212055c04b80af05c3061c03642b786860d1c52842b5800e007401280230a0a066a0a8c40b08060ff4204810914120544527419b821229640a88a1882af04244df89b902a30d1c051c187012d018e023800f003a343a029c0e300d100fe01c805300b200fc16e803900a6016401f80070146018c0a88157003e0caa0abc039008201a431884ff1422066c01c805900ae14220a8c0390082269c5168a95003e170a031c32d0616018c532403f80a602c400384bf0072014c02b8059014605440ab82b514ca28b44fc845b007e2a6215ac0a300a6054417080a300a605440ab8007097e00e402b8059007e0ad451389f319a629b215ac03900a6015c02c850d145227d422d8a7c82af00e402c8041032e055c5328a2705c228420abc0390082055c4d38a2d003e123c66341578072010428689a31452007c6628a1082a30ad453a82f514c1014e051815100a6055c532420b82b20e2c63741598806097c13284090a3e17a430641579382268400380631a0e18c427f8703144e00e4181842480c70c1c53082e306020374527405382a2028c01c804100c60bd4240839d00ba0fcc00f8069193618cc318821f1846324c373815700a614144e5405380ba26dc272850d00a5055e01c805d000e))))) (q (q (q (ReplayFast.packedGroup 6 0x28c44e6829913f9000600380210026000c037802f0002119c527803f0072005c00a804100d218cc3188c2309fe013c02c8a2710ce29a425f849109ee113c27d8063032e136c0898142809f100c00083fd0816102400380210026000c0178a4f007e26840378039008201a43198c470682282431884ff016e0cba01fc00702120d0c05780971382061c0218061140d000e000804f14c2000c0278001000e008401f808302b6281c24b811d0026119c25f809b149e0a9c1a3844f01ae136a04dc2a100c1020e000804f007e004c00380210212289c02380830246061c0a8815f012e009451e832700d218cc3188c2309fe0acc64a83d7071a118430a4083809e00045138047007e001c0108a07004601a431884ff10ce29a425f8491015a344a027c03f015a0aa40098635009e011c02189ba809f097c15480130c6a099c0d28109020e026c00d811b010600fc01080070426125427d804e813700fc010800704260aa4009863504ce097c084804100be016c0d280531a2e013c0c3815f012e0c9c051802500d218cc3188c2309fe0acc64a809b071a108c3828143146d028e4f88a2514b228ec2448cde8137009464a842308c2050c5194053892a13ba027c04f0a0e294429280251989013e0848a1914b2008c18a806902ee18cc04b8c2319a900fe01c81e50026000401c804f007e010400a8017000e008423389a1003e01a431884ff016a0164513886714d212fc24880a2809f010400b8a61134618d402f805b003e28a44fa816b1386045451f403f8072013c0f2803900020084003803f0005013e6488039008200040108007061a268400f80690c6213fc0018491016e016402b8a2713e629bc3288cff14d9000e2838a688003004c01080070092014c00f806f0006268c4d280010c62324c67a89af0926141c4d586511361000e00380210026014c0378023004a000c233809b00da28141538347015a055c2dd8357009e280450c811d092e12fc051c4f709b6018c227409b800e00840098053004a04240c3815b012e0d1c15b8a250b7602b44df406f80460094084802f025628141a180a280a701240098021000e0424037810300a600bc1a180af012e05dc0c380690c62324c16f8315137e188452c4053820601bc02482cb00260084029815b015a01a43188c9305be026c1aa84270c4229e204dc04900d218cc61180070212326c0ac848702ee025c1938347199e2962029c0ad01360b2c64d8355084e014c514410380de001c0108467097e124408184db09ba0c9c1a1834702ee061c0cd8007068e0d0c24884bf09f6065c0d181490309068e0038347009201a418a8631144a13fc1d0419b809201b450280690c6618c461184ff192a108c64d835709f626e40cb81a307422802081c0210922001c25f806f0092004c233826704be042406b816300d218cc61184fb015a0694651819b012e056c193834303c2333c64a89b900da108c08141e1854e012403486311926001c23384bf0922058c1658a51057a326c16887bd09160ed425a8a5d090a297a0cdc00700de05dc0c380b3054e0b2c0108185137201b41ab83130f79061602480690c66311c1658007191e0c542118a51057a326a0b1c0171955035e24884bf0896113406b4063897e095c1fe806280df00e4003802100de02dc02b8059092212fc02480690c62324c27f84fb09ee065c1d089ef0d9628d43008a36816f124425f826704be02dc646412580e6082205bc491097e058c01c406f809201a43188c9309fe00e401080b700de01740928423090e26ac680815b05bd049602480690c62324c64d82d5024a27f41dc8a86824b0d7c4db83b9138902de02480690c62324c27f803900b2015c04d82d5016e219c4f783b9145502de01c805900ae11fa04dc487091e28c2037c2cb0586345c1d0403f802a005c23384bf0922113c25b84f70806097c13284090aea1834673851e805f0c4422e4013801e00e401a8033006e0074010803f00de004c04d812502ba02dc024818503360784035802f0c62324c16f41e194b231fc4df419b801e00e4019801d13ce31fc4da4185948a31fc4de402f993e00ba05bca4f13ba281c05b8a3c82b318cc3188c4719260b4c2118487191e2862092c00f01c702b401c409b801e00e401b82f8802700840378497001e00e4009800708ce12fc04d8ca280df049401f800f0072004400980070042119c071800f007200dc5128a2705d60074518806f090e08844dd4125807e003c01c80370042001c09f804705f204940378d1702b218c427f88670286123c5344159803a01aa092c00f00720044009846701c712fc248844f0137026c25f80110026035e12b83fd09ee018e25c815880a7011c09f80690c6213fc64988670a4a2d8c534403f801e00e40108007007e04fc0298047092a00d40198037003a00440078013000e119c06a806301ae275c03483150c6618c40bb8c2309fe333c43383270c96279a06bc03701aa011c01a801d000e0e943198631184613fc43380d716c232545098a87064e0c540bb864a81af00d4003842308ca050c50c81970022004c233825707fa12fc22784f90416026e26d809509b9018e06a8047000e276c50283a506a6074c3188a5914b613fc25f844f0a2e297424686cd1a1e26fa01fc021001e3104010800f007200d401f8063006e) (q (ReplayFast.packedGroup 6 0x117e048801a88bb07145fc40c3838a030a22dc85707c6216a22cc11d02c1115e14a85870711114613882731025112e070843e8893194c086443f9916043202cc05700b2085a21bc90503c223ca217c12d086d014e02982730ce910b61418429883e194c08742038502080a213c435021d10961418c96829f08f4255814e868314dc1a0435d88220d7220bcc150bcd03c6078815304390aae233846f0b91053e0a78166847708ec0a38acb0105017602e8c3684130aac104840c8817135c2a085f2826708fc0998160880706ec102c28904090fee08287f487e710441d4435781da0d5a1f8c54b19790f5e13985e681af0a4c0a38291016e035c10c425f84be257c26788ee84bf132c12f404184fe01021e3c27f0a6a17d21e2c4d309ae07fa1d8c57d19ad0e9e357856e8743163466b41cf8a3a0e1c0e74389839608620eec1bb03b9079614281e481d70e2428f4013896a004a073c0eb0012039a10dc27703b5000e2088002812b04bc04a818e8393072410d439d84560a721c9c41309aa15042f842e1852a0b821c5c4130bee17d426884d5181d0d762a185f08343051c04181a904c606821acc35901050ace08580d9185202dc30082b286b3098c05b4357839202da1aac55f0d010d460a981a4841f083c0d24349839209b21a3c4fd17210d162a3853704010d0e140829c83c30a240f0428b85161ae2102c0e1040a195c08643418a8e113a01ac2ad054e0ea2019c035006607aa100c4f304010ce6148810c866b09f42a884110bf10cbe148810e865b1f8c27587ce865711b423481f08643139404c81a8863f0dfc15d8c2e83cb07942ff41a18c02068218dc11f023a069a0d0c1a104310c66275887a862b0dfc20782bb075106e613e854503710c4614a8bc2861f157c1ec430b8afe086a035cc6d00d502962b3837b01490c1e0788bb081af157c06c80d685930e142bb853904c9085e0e1821682a30a440a880e10591084e14b8212833b070c0f686730bbe0672181cca70a610be61398c0c85c31634308419d838619cc14985e103390b7e2a582dd81a607c216cc12d031d0b5627a8c64842713d4279821285a7184c2bf83fb0be9068e2a881a283cb079438f42d185620cd206bc0d705932fb408642c387ee10141a842bd850a0af20f6c27b027615240f642bd8e121c4c057c0af03c90ade08381c518010ad625785490b990ace13181a685430364080429984c609540f64287896a1742132c1c70a3d097e26688e6844315f437f421384f6300460981c7089d07fe2c581fe842330b418c420b81c20442104c51b089d080627a844e83ff161c22741f3850219d20f2c62d0539078e2798cb883c3038408641db8996179a0e9c0d3075d070609a816883470aec1d7419d889e06740aa8218833b15e42c0844e833705bc0c64195805a074a0c3c5d518d100de0168036822b011c08a418585e60f1a010c463004105b614a8bdc82d70da4199415f84f61a3a0aec04d0d3505662eb8514823304640e04117822e05b20abc2a506410546145851880d309f4034414d80aa0e82095c2ff1a05049601e8b5c82272d146338be882070dcc20f40d7852217f206ac27d01a615440f740b7828e32ea057cbf10e2a04340ff85fc814b0f1408640a384ba09440c6409b883a319c2fe409787b63022041c29307e101de2a5870c80df31d420f40698a8a17ca031c26304a604b40c64061834e06ac03b860280b709ec120812d0ae21a3a029c2730ad9013e2be85ca808313642fb403f8af6084201cc339068a103201bc39503b6031a010c1db0251003e0078c3e80270aec18d400789ee15f424f40038a8617d2000c00704ce097c000820112fa004c4b4800312f200e40108977092a084c4ba82f7006e25c40d28199008200fc487404186b213bc4c2403f8002004c4b4803712e2066412f8267034a00844bb82a90072001c08382650212010401f811b02be006c02f82d912da085c052403f800200844bb80390402001c109825f0026099c01b81a512d225c40cc803f01fe058201fc97512fa0ff4204803e808325a44b8819904be099c0d28201042625d44be83fd081200cc01fc96b07560e4c48c4037800225f4001897900720804003802112ee084c4ba82f7055218d40ad803312de25ac313815d12e5008601c8001000625e4009896912fa080400381070806102408482cb06ae0bb42dd8971023a056c4b7803f12ea0a9c01b801b00ba25b41e883b9116a05340a4802111ed00fe4be897905da0b2c2018409055e0c4c0ae89730c4e25ac07c896d07a2256a01cc00100060652010c197033a06644c2845112e1004e00080ad0401000e00080b30401000600380130002000c01082f9005e2392001c0030072016c05a82a9002618d40038021000200bc01f8a2505fe28aa01fc02100020aa40098635000600e402f805b000e097c13381a500a600bc0378467092a0b8c25b803f0082100c204804f0b7a0f4c16d404f809e0bfc1a98a58809f27dc08a8a40807f26ec1a989ca80070004171800703ce02cc06a40018026001c010846704ce041c12f8109000601bc00082a9092a18d41878ca9034a12dc24d8d170f42006c020805f0166097c13381a51a2e1e7c3d1826500d218cc31884ff0b2600fc433899b137627bc51b81250b8a085c47a403f8816100c1fe84091356) (ReplayFast.packedGroup 6 0xe425884930b362b3408d870716720e3400e81d915820b6c007c5770792003c227401d83f608b4341801d09fe15a200fcbdb17aa0c14584400b807216e400382e3079a00440fd84b10b36075c231800b058e0e34116801d8d0a1a0c37984ff093100465a08b43060a2b12007c3230d31002e00e81888013001c2dc8a9115020c144c84007854e0b8c25884930b720d6c0048ca90042002c13082590bbe09a42f089d5000e113c0088ab30236047419f8193144228e40d78aab0306067c3c1400b8042002465482e3079a00e42dc800b13fe274c6768a37131a007c08a400b85c60024005800905c6124c007402180120d6c2dc802119da2c42010c35b0b7200e41718009079a2c2c4d885b5163626cc2cd81fb0016007401e8189161d002e00584b10b6a124c16382c5067a0cdc34c848680170f2424f40098b3616e42da84b1007200241ad80210052011c017801f141600842dc835b005e166c2da84b1007200240148047004e002c0fb857f16be05140a08489032e13f45e34027803e00a4023834f05c61c1c0f388eb1999002e01085b906b600bc00f859b0b6a12c401c80090052009c19f8337064e011c1a78493071a0b0400580650c6618dc31f8c470de61a1c66681e7006e074409e817704ae1de4042807100760bcc0a6868916862c8c0cb8057015500ee0238a7106761a643038c190b3213f41e58197167e07ec0a04037806e050c211842b0a61002e1c685b90b6a0d3c01c803b003e011c02482f300162f12024c01f17b2002e03281d9001618ca01dcb3305e62cba01bc2310362021a017cb1705e62c52013c34f05c60b1459c801d03ce3334332821f004d00a65bd82f316ed009e00e804700c900862dc85b5069e166c258803900120d6c2de849315e22b442478abb131a2644580836705c6166c0b0845901ba1c1c59c8b05071a0c9c19e83370302008456280f915821b7c5fa802703b20ffc1c08209005207dc2cc81cd005e077c55e402f82ba1de4320866c8017009c0c0863f1896031c0058084805332045af402180aa0ee434481fb0cd619bc31f864f0d0e1b0407380e9045e0fb40028779085900261ad82e302b6079c1a7800900760b1401783270042008c66686610cca190410f88cf00462c540bd88e880432aec582812702f600a433081890c8207dc3bc8abd16aa140c583400983aa01240048ac11576009c01081890cc600dc630400980460024666404996022f045998049032900de14086630dea192432e8463027e157c004898b131e2b0455d829b072a00dc0bd8531001602e40de8431158a081c10a867f032e045c12740098cca087c3318649030a2cbc01b800903290d3e5ed8b0905e62f2219dcb7706a62f1a186c30d06762f041778bce86770bcc1828bb6861b2c0457a82ed15e1079e5668b6905e62d62021c043176e2e8c17b8bc083ab07540eb8b3682c70bfc0128b7b022a2d0a095cba305fe2f0207dcb2305fe2c82072c0e515c62c0417b8af481cb039418282ff174d03965d782fb179d019e0118188808b011458082eb175d011617382f315c5010e0218baf05ca2f3a021c2cb05da126a01cc039025616f42dc8b8b09620b8c56b830505e62e245c38aa119520f346768b13163e2cec5b6801f0086168a01cc5bd0b722b5c2dc85bd02562e2c0f38b3b00722e1c2da8b930962166c25a83a507de039436140398b7216f409581e7167633cc65b8327008a12c401c8b89154203ec6548b13171e2c7c00f807300ce18cc31f8181010900e62dc84930b6a16f4258812b03ce0c346798cb706ce12741638a4b149a00e419d834f0d3100e609584b1061a16e42da85bd03ce33cc1638493196e12741cf840f149629340b18039069f0f2416d41638962124c1a7849f0cce0c8c2bb8162893b33cc163840f090f2fd416d43a5871a0e54163803b1651079e09585bd0b72079c5c3830d0799079e2dc85bd0092079c1d28b6c83cf04ac2de85b50b722e4c25a815b1696118c0118d0116260d6c0f38b890a162e3a1d2c5bd0b720e9431884ff192612741da848f0b7a16e40ae8b5f029a2c9458f43a580920e9407c8b2887df0ee41f7412b8b7216f45c18b8b0b6a2e4c56b812b0d4618ec012848700ce01240228b87167612d41e6449d891e14ca243c5bd0b722e0c2438b8a89372e9c1738bb6893314c42158c5e8253329c0944495970a2dfc17f8ad2890f0bfc56b4485958e0b9c564440585d62d421fcc40507f20ea2241c40f07511206139841d01361b4436d870b0c5a0be42cf829c88ff070c11a8cbc88170a5c305435789a232e218dc26f07390a3e1f1841c82230a440884287848a0a1a0d1c0d303450616011818484cf09fc205420b8512082a0f1c23906ad07360ba81e2805b0a3c2784021805a0082075c1cd01d5095e13380010992095c0c840618636018223ec2730ba511ee07a866888f311d43e083db0f7d0b7e12182de88eb0f841f287d281870324061447191e624340a889048893112420f42e985ea2b741748af6875b10141fc83ac88bb09f42fc438782360e1a0c3c285030d0e0e1c1845c85eb0bd45d482eb17710e1e08f818c86030bd456e82e985d22b9a17ac2f506022e5a061c387018511be3a583eb0ed1085e07a821688d3071407b446784fa32b42fc445982361162232c62f021500461628011089d))) (q (ReplayFast.packedGroup 6 0x31c21c844105c612dc05f85b919ce039400b859b001207dc01a8bab007a019c5a8403d854e2eac21c8441096e166c0ad821d005e076407c8b2a806b07dc15382a9003e031c21c844105c612dc05f85b919ce039400b859b001200941758bbf177a06245ab815b043a2dd432180f9165900be5d6863916e1001621c82a70552007c063844105c612dc00280dd002f002400f82a9054e2e141758b80800b007c00282a7002e110415480c705c600c405f8ce7010e021200bc01f0872110415382a9018e0b8c017400588720a9c154801f018e110417184b7000a0a9c154801f018e11041718009002e02ac5de4017855200245df801f054e2e5c21c8441018e0b8c25b80310a42005c02487b70faa0ac43e38b27036e1e6200bc5210872111c15487e1007a00d43ea852d0f52005c26e8799099a2eea00bc22308820aa400b815f0c3e070c61b87af03fa2dd201ec44708720aa426d80651775002615382a9003e031c1718447088210e417982ff096e166c0728495001200146738ba1173e039c01e80b9009200d426d8065173500f6223844105520a9c01e832d09ee2e72073c51305fe0bcc15482a707c20f942c18b6f02b62d340118463199a075c18140e5854e0aa400f80c705c610e422084b701bb171400440c785ea0bcc18482ff173102fe15382a9001101d620a840c80a30b9c1788ade8093150c03a40318062014200fc2e308820aa4153801f00920c040558af6810f0b343e74049803e012415382a905c6110417382fd01562ba2032c7c709961f8200fc049088e10e4154801f076a019417383e1017200d403a87c709b61f842658aea80cb0aa4573801f00ca0b3404380350f95021e171837700a101d615382ad07e5019615382a900122bf40248397157e0b8c21c8441054e0aa41808af7096e007c2dc8aff05522b9c1e080f91585007e02482a705520b8c2208439003e0c045738afd15ee118425b808700ea1f4c1c780650f9a0b3c2fd87db0e46166c0288367054e0aa41808af712f625fc14f8009000a31cc3098aff0d9e1b443da87dd0a261574345870b04e612f42f340658fbe111c22087cd09ee019203ac08708721104171801f054e0aa41808af7096e166c028836715fa2b9c4bd897f0092111c15680bf064e031c57f83cf07aa105406c84f715f60cb403a87cb09d61f6203ac513091611841c7829f00ea1c942ae84e90fa101d614f84eb09ce31cc390877d08661b3c5f8868b022201d40ab40c7803e0a9c154830115ee0b8c21c8441005d02fe1718376810f10e422082e3003e0a9c154830115ee12dc22382ad006a0ea41fa841109b62be405f8086803f0124223843905520a9c15682e7003e02e401a83a90822136c0438aea803f10e422082e30552012417382fd15d212dc57682a7055a007c1d483f5017f00141e7401f8872110417182a900920b9c17e8ae9096e0e44122847b15a61eb43d9859b05520b9c17e8ae9054e08940028aef0a2607f400f8acf02b6121205cc4750fb60f743ea40ab99ce0022043c7c509961f72024c43908820b8c1538add05522b641788adf096e00c4004800519ce2b841db808507ca01243da87b307aa03e41d74049854e10e422082e315ba0aa456c82f115be12dc0048031000a339c57083b7010a0f940db8377006a021c23a8049082a185a043c035164e1e52042c2a9055a1edc3ed81b7079e1e6420a8617164e0dda01ec415007901c617e8ae880cb13ac57d405185520a9c0288add15ce0b94579405185520a9c02882a9054e2e941758bb480af0a242244055804e1cc2018c03105520a9c02a8ad905da2b6a02ac2f705ce2b92028c2fb05de2e5a018c2ff0061013611a821680930b8c15482a707d611e400487d7007a185a022c70b004d00f615482ad088900d6207803480770aa415384b5062d00e615382a9062500de1508be680630aa4153830505e62e52017c005096d007e23180310252007a014c55108fd009e13c84cd0bcd00861b984cb01bd007e1c884610a610076131820e80230a14240400f84f2133406f400b8bba084a003c229068500162dc8007000a0026022812b15e100162dc85b500720b8c0038005008a03940048ca900163364568400b804a0bfc07d8bdb16f602fc0ad863316d2311c666400997662dcc5718ba302b632a45a98b21004602fc32f8ccc800b16e401c8007001600245d382e3001e2c840268199008a2b8c5d183cd167a07ec08a8141000a19bc32780e9076a127a007cca9008a2e8a005c5b90072001c004800b05c60bfc173800f079a2bc2007c5b90072001c004800b05ce0bfc171800f08c20e440728ac515e232a40fd8051157a06640a0866b0cde308c327849f076a03a40028c7b0571003e2dc85b50072001c004800b05fe2c22005c13f05c62ebc5e7804516022f041e68ca902c603ea004c36701c9001e2dc80070012003c0058b7a801f003c186830519da2b42007cb79001733b41864009800e16e418680070b72002453f8a8d060a2632004c5b90b6a001c004801f00160b8c1e68011007212c4249859b00422da408d870716720e3400e81d9001e2cca010c5b90b6a001c004801f00160b8c1e68011007212c4249859b00420c14036811b0e0e2ce41c6801d03b22cc4007c2db054e003a010c0090b7216d4003801f00160b8c1e68011054e) (q (ReplayFast.packedGroup 6 0x51c0d380fd04c6088c06b41bd837a1fa20e9c29317c5066e142827300220a742d285ab0aca2e32033c2971835005600a8066820f0054083411d802a047208fc015023d060e00a8182828b00540a240e9802a03a2019c0150065021600a80848073005401c4005802a0012095c015025504a600a8128824f00540934117802a045a08ac0150229044600a811082170054085403f802a00fa07cc01501f1022600a808881cb005407240dd802a037200dc015003501ce098819a801b012c039800c837b1fe45be87f2820f041c0448256836306ac5f3415382de020a033c29302de06940a985db04fe019c04481070691019e13f85db052605bc12b8c5900cd06be20a857d0c260a5c306419d882a06720d5c65517e21c2c36781a187ae142c20f40a585120292028c2f300a1007612d801c833b03d41d0402984fa00a2088c2370221048612183f0823f1054632814d0289047620a81450c19000e309800280c7018c20e403b84fe13642cb4015802a1d140da8732802b1d1400a811f023a0484393803b08b208fc2ed827f04461ce41c3826f099203f40008771032b0a5c13640fd81fa1e3207fc0ff0755064e11e819282bb1c4435a81ae823708cc0ae40fd8d222fc438a80fc8077065401d405384e607cc606403b80761cfc14087650452014c0ce876b0eca00ec39f82730236001c349870b05f2179429082dd0e710666290827303320be20cec23f00761cfc3b2876b04e61ce42f281998e2618b4003404984e608ac02485e4807708e422c4015802a06543b24015833a116421d844d0b36005411f8556802b116411c801500761162052c0e1014900ee393873f0eae08fc01d8738802b166c0ce801508b103f6197832117ad0056221843b023a0054226811b047208fc07e80ff0ab610441bf83ab1a2a110c226860503320f520cec745032a11641118239047e03fc3b281ab0342067439c81ab0e7e1c9c01d875f0eae0a7434a86b5035e1d4c2088bf4835f0f9c20e41ab85060a043bd41a1833a1dac14e86930e16179439c40538ea6014c3b5419f821e026405a419d84de09c43c34199882a16420cac24508b1064e07a83b2831310541d84185844a100a0c1c10b18b906061b58364825f04bc0b041638aa2310a0aec14718a903ee0d580fb0349056e0288ad8814b0f7c0524157886a043200bc01716720b7a0a6c17506ad05162c4858501b9050e1ed837b08361aec1cd406782de30c40d28c1100ce062a0a0c2b1066104662fa83f507fa1834609803e81d309fc1e38267184a134c06e40bb817607e408c864d01d104f61a6812500d900160028466825700141a04129800a0f12093c0050715045e0028200822b00141a2400b800a002a088c0050339042e00281fe80c30014030403f800a00fa07dc0050d4903e60028c328113001404440e7800a32ca072c00518ed0376002844e8037001400d40bf882a15f430440b98c5a0166112834280670014149816f038619cc15b810904ae00cc00d805906a10216002808b08bd019e00284730d4900e600284570401007e43d8bef11290016395801f0ec61d240db8731084a00e4002809916ce019c39b4023850610fa00fc72b00461d8c00f875b07c61da2011c76300721d2415482ad082a0f4406c8be717e21b3c0118763003e11ba01cc039010900b60168bed18f102ae11a8c5a80731d8c3a4877500720d9c20f86cf17e21c5405587490ec61dd401c8367083e1b3c38a8b8d17e202e45f380bf07761d6a05fc7490eea0a143b1803906ce107c3678bf10e2a2e3405c810f17ce061c00f861905522f041af846a8173007c3ba87810ac61dfa04bc55f012d02ae14282a9171a157c1ea80d917ce1ae43be408787ce3272033c72b01421d42012c41717ad001604383670ec6001401287490e96107c368870b06ea019a012c08706ce1d8c00284e50e961d441ba85270e9a12945f486d50dda143c26484cf0e6209fc0438447088202cc012408780720216002874a80cf1dbc3a6806584e6076a01ec23d0079018e63a829c80b70da420f405586d60cca024cbff0f19011e2a2827d03dd00f60e18295061500ee0dd82270ace081201ac06302bd00c6120812d03e100be04c810a804b304427d402385520a9c20f83670625007e002803b0e95005e2a581d280130a540d0400580120a9c154801f018e0b8c2208439096e166c0728017017e339c2dc80230bf600940ad8005005e075c5de82eb175500be004801f05520a9c2028b56800b0a9c154801f018e10e422082e3096e166c0728017017e339c2dc80230bf600940ad8613006200143dc87ab036e0a643cd80b318150016002800900620d9c2f582a70552007c063843908820b8c25b80bf19ce1d2413985e709921cf402d8054804b002400f82a9054e00bc5df8bbd16ea144c28881fd091a0092017c2eb175a2eac5b8848b0a2614440fe8025874e19ba011c2a70552007c063843908820b8c25b80bf0046012430b4023854e0aa400f80c70872110417184b7017e16e467380e5002e00142cd80090c2e178c01a802f004a0bac5df8bbd0a26008c5ab815b16ea011c5058510805f002415382a9003e031c0188367172e2eb45d5851300462d440ad802f16e207640fe85830f5a0ef463986bb0731008e0118ccd08c6075c33186f50a5d00d615382a9003e) (ReplayFast.packedGroup 6 0x45c0c14177839a07f40ff854d09ea060a0a6c6130726000c2a1835d04a6094463584d1007e037430584910b8d051618a829a824f049c26884d50542051429e81e6824f104c22e81cd054e153c27a811e81f3153413840cb852e184c1c980cb024e094c07c8117029a037207cc6130a6a31aa065c43d09ea08c2042c0cb01f2021458e410b89a21354085414186e205020aac25b0193098c0e380fa81130a5c15b8088805700ac43740c3847e0224064821c80572164015813b018608da00cc54504d2022400c80308187033c3fa884702a2222c019883704de089418c81e48067030c0444019803200ca09dc1b5104903a60c08c3b0435018630980e8800b09fc0b7818d18220a5c2ee82b70276018427a84f300160ff400241378c26072a067c14703c6054c11c80ce825f08f42bf80f10476051c0f18161049e074c05381370035033e05480a7025e006a044c16f011102f61b882d0813f08541d140338192033c00d402b90b200cc1fd87f511261d7411b887b0506132c0328177063a0dac23e87090e1e2fc4359810d021e015455380bd013a027c015403380662162074c29701d20fd45f0860d09e608ca071c3110afe138c11e83f5045e12442e7408984d20222033c16f052e09fc00a80ad0152038c608818b03b208b408b815500cd061611c83588253045c5f040338fea225443d820f104a0a5c019823700e6222c0948847040a0464074883707ea2fdc0c2412982de09fc14b8015015a02a4071818b1822076408b812918b9072e188857f09c608f41ff83f509ea13cc0e580dd0a820aac2f840338fea083c412829706d60c7414185db0c26224411b827f02de00cc423820504520a6441b81cf04de01640ab869101b22fc4613810f013209565b384e503b60aca019c61311220a0c0198015106e0264137822b084d08de0db880e843f0fdc269822d0bda08cc28f42058fea222c4488847045203842b382050492055a0efc31d09d6077a0f7c56b0309076e165836082b70ba4063815a83ab06dc44d4137826e045a08cc27b0bba184c2a2806904ce134c08c40338bba19cc08380330152005430d419b84c609540f740358e1609cc17c85e700c61484264822300690446088826b0065004613982850022066c0ea86930e2a1c2c0ed8b8c84330dbc43541a9843e016a017cc6506aa06a200ec1471852086406c802f0039085e05380818152006a015c02b042e0202006c07f001904760db8800806708dc0194073852e10545f084f3023a18342c284f504fe01ca158c1b70ffd0a6613f829702de0adc14c83fd0002095c264808f17d617e4030813b0a7a045a14cc29702de0ac46228beb011e04ec14c42d98226202216bcc2717e2041418e836105960f3c1ea837901b21a2c126810c85a71f9c5a2881e859f24740898928858f0da41b242338c2608ca127c293049d087613d8b6a81a3034410e427784de09da0e5c5790395046e149811a8233184c08c41578506055a019c27b00650b161b7885285830dbc1b98946853b044c48140818c7a0202037c06f05390afe40c8059102d02260448c0a85730b242a480dc8567105430083d880eb177403a426d882a0b82072c0e505ae12b418b41cf8812073a0c5c19108e6062a0e7c407039e09b202ecb470b72125c02e83d484ef09dc42e41638822058a158c41509a6135c005814518c90ab6069831e80bf0dfc1e7805f19ad0aa644b83e711110a9e2098004854b21dc1f3887c85470c741b483628543045c08f429f8c362d2214dc3d3079e03cc50640e781ce023400d4073845a01ca0cac5dd02de065214cc00b00c1064e23d8cd9032502be14286cf015e1b6a146c3f71891039e073801a850315145934271857e120a073c0e7163902ae07a80aa84d308fc0968c8280b309bc02c426584de107c63a839c84c305bc0c54259844a014e296805280ef0dfc2078076849f051c11c838884830fa429585b08467099c01f4231807e102a074c61304ce03a41e381170af6102a117c61301d108b626b84d301b906062768180843f1b6c05cc26f0171087616083ae83b3177c62c400d83b20032035c1d900d5085e0ec861c842b0764311421384ee0082004c14700120264159420f89da028463c8659030105760ae856c830f140c0c3420986de13ac0c3420786de003a100c28d06de028421441d58d221b3c384829d03aa107206bc1c30466035a0ffc41101ca17c20e5c1cb065107f620885f50be2094c26a84d10216060c5ad811683cf0e1413241db8b3a30320ecc7610e9e0dbc0ec81db17d2139427584ed0d9e1b4436d87730e6a309c385862d052e07f404c81e70eda07fc3b383e707c61d543ac8411033a058c3a087470e7609bc00341ff83b208843ac83db0eaa104430981b90e8e102c271873b0e52157c0c2874083cf009c0ff41db86de2fa435b82a3054a0d820ecc72903b60a440ed876105460a940ec85ff0e3618ac3a7836f06c1076e3a387730e520a0c3b082a3054a1d3c1b781e70842076c39a86cf01320a5c6138361036e13940ffcc310e5d07f615182a506c507ee1b7841883cf0a340f341f981f2006c16083aa83e7024c26c82d883e31afc1e141e78142076a0b6c1c3046a05b20efc36b0b1d076e15182a517f6043a0ecc4eb0e9d075e139878c83ab16ac17c41a784fa151416940fd8526)))) (q (q (ReplayFast.packedGroup 6 0x364043803d083d0036003803719e2036404e88d50512015c21f8367010e23741f088d700260032043c077058100d642d883f006a215a026c83f03c2215a01bc00701a608fc0268081013a021c0db8097006d027611f81c3028e078c18381330036029c0b98082810f021c04d810101b20274013870917e204341448937051e24e204ec953051e255a04dc6d1007a1c2c013895301c224ea043c8df11aa00d446e4081847e034c2a886c7066a03540fa82dd0336186412d81c7038a04d408b80fb03060202026c23f000e034c0b1804d020203640438be7036e025e0d58812810f001c0b1803d0c360dfc069841f083a021c42e8279012e1b7c16040978a42154c29f8c0d0e122fc40868339051224f420a8128810f237c1f5810311ae0c7c46c403d8d9e2fc45f3810d051220fa01ac3e30321003646a88d903ce2372003c007001a1f92003c035000e00f40068086800f001c0068194800f003401a8007007a021e16c8814800f0034405841d0db618b436786bd0cfa309c5f880351022021c40a880317ce036411f8007101a064404b8800800f109404c8283020a05b420a81271002201c003822906e6092c124802f09ca202418e85ef06c20de416583d0810f003440882910136050c043855f01562032006c179036e0034035c85f00d3044c429404d85260132006c1b710aa00d401e8159007a107436786bd10b6003442b80a5034220fa006c1d10e86107436886b10d6a1b6c0828197076a05b4093883f10a20a2409f84cf192e10fc02580db047e0034429809d02d601fc0358ad512fe02ec0bf80c4801b133c0a080bd063a003201ec2970c26090c2a281b9019601a41fa860f0c96174201ac0350fca00f40d18035102a200c22880d70046200201ec1a3006a202c4018451035605745f3881101b2090c01e880103c220341648221022e12c40e041a3806a204a063c0c70ff100d601a81b710b9068611a80968117090c164857d044213d4279811705720cac2e64035811600d20bcc1b70fd9022e0458179036e22ca0bcc08b018d046e44c811310fd022e08d81b70116217a08dc1a10486046c42e888907b60f940bc80b710d1068615282070551057e0e4815f1119046e0db824302360f6c1f281a1016e081c4a641a1840e251208dc207129502de164857d04420ad408b404d828e013204bc1c30236025c05b419590160f9c40841918512112a0abc0e102ad056e2ee8297056e09ec049815b04ae06520adc27b02de024c03c81390322062c0ad801a812f036404b408b822606dc429407982e6029c192808b00f1059e1ba8c7c82b702a406440c7840e1fc2038c4cb00a90146174815b018e014403840698c2601a20a5c14b0956059a06ec4ad0966037209cc16f04f604e20b4c4b502d1021e4008811010e202a0ccc85b07d6213a0bcc1b71019056642d83e710a904fe291837d0ac206fc0ac4045808a04660da8030808b0114066c031015f08044294045806206d43f640318006205a012c5070a160092001c003019a206a011c0af057a0682001c023000601143f3881b02f204fc08c803111f104660118003008a1f9c40d813f0232090c0d58be703c2036448f80d302010466011857d000601143f3881b02f2046209fc179027e20620bcc03d01b206c209fc283027e208c1ed844a827f15f40fb8119848606ac5f380d907aa2d1c58c4045800607640e688ba8007008c00188290fce011412180cd0a8a184c0dc811900d2099c1fa825b09a6087c01f85c909221822022c2811202040c3678bf103f215141218613034e013c21b4003804604fc414827d0006058c014804503b211c209fc023008a07ac40d813f019b0334415413f850615141218613034e013c0fe813f036e230209fc3db087e03840e9404583aa228a01ac41d008a1b42011c82700461f9c01a83e307d60f9c40d828304e606ac086802101b204fc0698179046a04020bcc81d10460dfc06982ad0dbe066447a413f922a07fc48c4035883a1b4409f881b050600d209fc41d0da21c2c01387fc818b05e43464023827e1f9c01180c5124e0f8c49140c590460f8c1f083db122624840d18029122e079c47e4023827e1f9c414881b03e6008c0ec882301c2207440c8373038608d401480c5104107f60db88c283cf0dcc0f3413f8fce20a40b1813f040607f41674203827e1074367871505a620aa0fcc29d121904fe0b1813f03fa209a09fc82702da07e420e86db0c5a1b44367867d17e21054082881b17ce076406c8819103e001c114881d0496092418e823f1632189409f8b4706f20c3c10141ff86de07f4484892107ca06dc2168913118e02641ba8093016907f61f3882083f3206c0f9c1f303b107ae48581b71191074e0e988f283cf038402b41e586de207a0ecc1b70ff9074e0db88b8839b081c481403181a6152c01841cb8366200a0a1c3e3028507261ed83e3110d0336104881e81830e0c06680c10dbd05c61b9821882bf0f8c1f38882828b05c458e41438ac6026a062c12d04f607ac0af80c50a42050a08ac415044215f408a8144831b103c0fc411f852a15fc11e80ed81da0722083c5db002a19cc054810680572164015811f04fe024c26c8c110275060e0538ce2823f08dc42c40f986fe03e420a811f0542161429d814483030dd405a417782ee07f426884d50a76) (q (ReplayFast.packedGroup 6 0x54c0148149010a0402009c013036a20a400c882a8027001c009836f10fe00644404013885a107c04c86db0c5a01640a9884b00322132008c0070022004c0e8801b02e206d420f80150db6184c31680e3057d006e00980410c2606d400ac28303ca09944134013850609bc0b7806100ce00ec01b817100dd00460098011036a207a009c00702de00ec0b8842d083e026436d80150c5a0164421820910990036001800d036a1f9a008c209036a20aa006c00704de074400687f9003a1fec3f88be900421b4436d87ef0e1618b403c85e5037a0be402c87f70a421fac0688080801b05bc01d87ef003a1fec03387f103521faa001c0030026003408186d10e16019441d811902061b443858065000e008c08d400d8026000c0038011107620c408c8019107a0a0c0d5810f01320034049827302de0a5c5b381a510660dbc5f480df0da21b6c264870b0c5a063c17c81d70106052404a81310a4220b400d8117045203ac2ba8838803309cc012818701bd004600980030232001c00c8023000e05bc01f80108033001c00c80238bba022200cc007022209ec00c887f1102210c139802280330dbc104889910ea09cc06f8093182d004e08c8003050600f408186cf17e2043406c8c270e2a0dcc2168099000e09fc0b78015002620b40f08835003220e4262883d052e2d9c03981cf10661394159831d03b50066003871500c2025a009c00706e610b404c80150506001400c86190d8e004c08186cf0e2a001c019806c80330064003403d800e00f44188119000e0014083887510820544019886c807b09fc04984d918220462001c7e9007a06d4001403d800e00f43fc8273008a00843f7404582de00fe0498c0a807b001c00287fb003b08243f840058bba0a5c00e82b7000a085c26484d702aa000460040398bba10541bf818901de03cc017c047031900760478138801f0744022400d811a0512004ccd900a1001e004800d0fda001c007885106e6041404c8853063a040c21484650d9e09341448c270d1620fc15182c7077e13941368856801f214404c885f0522077c4294007801a002440187ed003a217c04c8007058a003c0d9885d1036104c0178239028e33dc05680b102c2048c092846d027a0d2c01c810b08023192017c83f051210a200ec09917de214a006c01d001900a64258b7d1089007600480990506043c32d871d17e21a4400382b104de016418d8029003a06dc400812f10210076014803d007e2f5c27280fc802321cc43a801110e100260048077014d002604d8077003a001c417880304ea0024035804b10a2133c1b980210206217436786d108222fc433e86b1009a216c0cc83e310ae0dfc20a819d10a620fc0008aa7051206ec1138075055e00bc26180e507f1012e162800f10ba053407c845a8013001c03b882f1006026c00e8009013a214413a802110ba040c3678bf1009a216c36886b108220dcc267874310a60154553807b00fe01f41578063014a20fc01a828900ae089c06d837f021e012c04f80ff15a902960418147047233dc0ba845701b901360d781370099002603b88030136007404e82c50842003c367885d17e2053407c803502ee0a5c004409d80ee0b1403b80a4813701dc3f640478212011a040c57f010102461bf811480ef00340db80070ffe026c5f4880880db223c5a2887880c70ddc05a401d803a018c3f68027815e206a00ec063003a009c42a83db000e20bc0ac885110ae084c081885d0d9e06bc04e402780c621540318007003a1fb420e86d110062144267870b004e20bc358867b0d9e1c54082807710a60c7402a809110b614ac0558857017601b441f40bb84ea089c0bd81dc81570a5c20e86cf17e204141da8c51006a2a3c004c2390011024630981af151e314442b401d80c6007440187ed02b2214c103811310ba032c42f406d81ea061200ec0630fda02ac4018855083a1b4438580270da618a43678bf1000e20bc14b80cb058a216c295801d109e0dd45e78bcd16ca2f2c0c0809102fa11dc036401d8a56129c12085af0446089c2af801d107d02ae03b88530e3a1ad40fd4087844a055a031c00d00c6021c04d8171083d018e0068063010e06dc0ca880b10122fa40da81130da21ff440a870b01962df440940a9836a079204dc6cf0db62fc43168be700b2036404d406380c6021a053c1cb1035018e141826f087e018c06c82250135029621086cf013b1c5403b409b8052061408e409790661ae441e4087800e0ac2040c23d01e20a4c076801a80ef217c4298b450fd9011e207840d064a063201fc1b7102900f640081b7107d00de112822b109100a60da81d8804f009c42e4017836a200a009c3b502be10fc070884902862132003c1d1000e0112006c1b70fc9001e003800d05be04d4069854b075a090c0cd8029002633c404e808701ee030400b84b5050e315c30b84e1007e15d408b84c68053090c069802902c6011c678808708d1003600680070fca0204063400d800e00dc121854b19e2027406c814b010e00345f38bf10d9e004c07b80c1002e107c25a83670421004e2a580d302c601dc04580170c2e0a1a006c007006e021c678809d05be04d412180d30a960034009803d01ee030404d82c1083d021e12180d30a96066c05481490dde069412d8120807b0cd4023825b038a2cd4064401399e2) (ReplayFast.packedGroup 5 0x15f42ee80450076007c01280a101d20104017805100c62df2000c243006e000404580148003000405b8015006d000620a80010036088427982b90592045c2be84b10b990006019857d000217340f48aa500120592000c00102da01742178016800310542be80bf18a60004002820d06ee013c14d8aa501660b0a000c1ad017e00cc003857d0b9e172c2488aa50572010c25f8cdb007e0a345f28000805f0dfc02f8cd701de00ba01fc12d04b6097405181ed007d01a6166803280ab01c422a8064807f00fc455403d808200f4112805480cf019401840638e122fc40344019803206d4031401780d6005c033406b836606dc00f405b805213ac01a4001800213841bb8bd306da0dc402d4069803e31e401240018002097a033c0011189018e000892480c30004449405b8002257202bc001108d0156000894080a300044a8404d80021fd2025c0011159011e00088a8808b000445840418002252201ec001125d00ee000892c8073000440740378002216201ac001112900ce000886480630004437402b80022212014c00110f5009e0008942804b00044a740218002209200fc001120d007600089308037162416a401980022552009c00110b2000401588930023000441b8011000209cc44587f5010e211a008c013002204bc00a40138002006400d80131269006e000888b112a1fd40f788468033000400a87f5003e02640db8153101d0056000813a8027000449988a902a224aa008c0011122000400388930016000402487f4801f0004448400d8002222a005c001106d001e000802a800b15f42e7400382ce0aec191812b07f1000600187ed00020034002885d04ee009c109885100f2214c5f486cf0da22fc438585e516fa303442d88550a4200e4068885703c2020441f4005801a00040e880030fda001c013827f02de018414b8067007600d40e78853058a20fc4288073063a016c14486cf0852015c613809901b20952000c0030fda001c417800d002221441b981030da21ac4002885d0042132c12384290132003c13d816f16ce0004429800b00aa01ec0c54005802221444178007000a00c41078852802320bc003815b01990036001885f00d21fb2001c003001a004400a8013036a20a4109881c80270054008801301520a0c13781d1000e10b40da841f013220a436d80490356037c3168827021a132415f824501b2025408f857f0cf2039a00ac011000e00540b8842d083e026436d862d00b2054c4258213108100560038283012600541b3836f10fe06ac0cf401580260a5c003816f050609bc216841f01321b3c36886db034a2fc4385862d021a1e3402c80d90446))) (q (q (ReplayFast.packedGroup 3 0xb40104001806e001c0308029009a006401c8001001a004401182430042028409682df02d2005c015401383a2004a00cc1b7006d005e00b837b01c201a40f8820a802f0f74019400980020a7a002c06700c10006002812f006e00040048005002e0244015825900ad0006000800a802f000400480050442139420a857d002e1ba41658019001600c403287090e2602e400d401980760094020836b063a086c61d8360802f00dc00480050442139400084150afa005c01e80650e12006c11280470032007200dc027009600661b582d6802f0024000800b0056014c02b4009800e0182002c007003200840da8001082a) (ReplayFast.packedGroup 2 0xe40678239068d00060088021005200dc003806104e6015c02680010506003c1148452802300dc0038061009a000400780190072030c024800a801b00a40038061003200e401b807b012601540184001806e015c00c8039001a000438f862d00b2030c0054001805200041458034801b00a40268001006a)) (q (ReplayFast.packedGroup 1 0x401b804d0052001c030800b001a004c0048035168a1c643858b7d000a0044015822b001e064c0a780028023001c000800b0026002402d86170032) (ReplayFast.packedGroup 0 0x190072000413d8037001a04b413080148003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23651 : (runProg 6 (evenMask 217) (s23651,get4 s23651 0) p23651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h46 h47 h56 h64 h72 h76 h80 h84 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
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
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5090 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1380,Z6350,Z1380,Z1380⟩,(R u109 Z2319 109),Z3242⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z5171 u14 14) u78 78) u103 103),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1554 29),(R Z6628 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2578 49),Z3575⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z5533 u96 96),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1834,(R (R (R Z6868 u64 64) u68 68) u108 108),Z1834,Z1834⟩,(R Z2839 u103 103),Z3860⟩,⟨⟨(R u24 Z1111 24),(R Z6006 u68 68),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2115 109),(R Z7690 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3034,(R Z4244 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5108 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1412,(R Z6400 u64 64),Z1412,Z1412⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3319⟩,⟨⟨Z320,(R Z5216 u79 79),Z320,Z320⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6681,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2616 113),Z3639⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5569,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1894,(R Z7136 u64 64),Z1894,Z1894⟩,Z2946,(R Z3942 u103 103)⟩,⟨⟨Z1187,Z6066,Z1187,Z1187⟩,⟨Z2179,Z7739,Z2179,Z2179⟩,Z3060,Z4382⟩⟩,⟨⟨⟨Z88,(R (R Z5129 u14 14) u78 78),Z88,Z88⟩,⟨(R u84 Z1454 84),(R Z6506 u108 108),(R u84 Z1454 84),(R u84 Z1454 84)⟩,(R u113 Z2513 113),Z3375⟩,⟨⟨(R u65 Z447 65),Z5424,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1756,(R (R Z6763 u64 64) u68 68),Z1756,Z1756⟩,(R u113 Z2714 113),Z3729⟩,⟨⟨(R Z957 u20 20),(R Z5675 u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1963,(R Z7376 u64 64),Z1963,Z1963⟩,Z2983,(R (R Z4143 u14 14) u78 78)⟩,⟨⟨Z1278,Z6134,Z1278,Z1278⟩,⟨Z2209,(R (R Z7781 u64 64) u108 108),Z2209,Z2209⟩,Z3091,Z4568⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5148 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1492 93),Z6570,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2530 49),Z3491⟩,⟨⟨Z531,Z5464,Z531,Z531⟩,⟨(R Z1817 u103 103),(R Z6846 u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2784 u120 120),Z3773⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z5899,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R Z1998 u47 47),Z7542,(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3003,(R (R (R Z4171 u14 14) u78 78) u112 112)⟩,⟨⟨Z1347,(R Z6206 u108 108),Z1347,Z1347⟩,⟨Z2247,Z7846,Z2247,Z2247⟩,(R u109 (R u93 Z3151 93) 109),(R Z4704 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1394,Z6368,Z1394,Z1394⟩,(R u109 Z2324 109),Z3258⟩,⟨⟨(R u72 Z276 72),(R (R Z5176 u14 14) u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1565 29),(R Z6642 u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2588 49),Z3586⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5539 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1838,(R (R Z6882 u64 64) u68 68),Z1838,Z1838⟩,(R u56 (R u24 Z2853 24) 56),Z3873⟩,⟨⟨Z1141,(R Z6022 u68 68),Z1141,Z1141⟩,⟨(R u109 Z2128 109),(R Z7711 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3042,Z4330⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5113 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1420,Z6418,Z1420,Z1420⟩,(R u49 Z2494 49),Z3333⟩,⟨⟨(R u72 Z332 72),(R (R Z5242 u79 79) u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6686 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2652 u20 20),Z3647⟩,⟨⟨(R Z907 u20 20),Z5585,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1936,(R Z7247 u64 64),Z1936,Z1936⟩,Z2959,(R (R (R Z4123 u14 14) u78 78) u79 79)⟩,⟨⟨(R Z1197 u88 88),Z6082,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2183 u108 108),(R Z7748 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3067,(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5135 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1469 29),Z6526,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2517 113),Z3417⟩,⟨⟨(R u76 Z488 76),Z5429,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1763,(R Z6797 u68 68),Z1763,Z1763⟩,Z2734,Z3738⟩,⟨⟨(R u84 Z968 84),(R (R Z5720 u96 96) u112 112),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1971,Z7514,Z1971,Z1971⟩,Z2987,(R (R (R Z4148 u14 14) u78 78) u96 96)⟩,⟨⟨(R u93 Z1292 93),Z6150,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2232,(R Z7795 u64 64),Z2232,Z2232⟩,Z3100,Z4612⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5155 u14 14) u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1497 93),Z6586,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2550 113),Z3498⟩,⟨⟨(R Z536 u12 12),Z5478,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1821,(R Z6850 u68 68),Z1821,Z1821⟩,(R u56 Z2790 56),Z3800⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z5958 u68 68),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z2032,(R (R Z7551 u64 64) u108 108),Z2032,Z2032⟩,Z3015,(R (R Z4180 u14 14) u78 78)⟩,⟨⟨Z1353,Z6226,Z1353,Z1353⟩,Z2256,Z3195,(R (R (R Z5060 u14 14) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5099 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1401,Z6372,Z1401,Z1401⟩,(R u109 Z2361 109),Z3263⟩,⟨⟨(R u72 Z286 72),(R (R (R Z5184 u14 14) u78 78) u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1569 29),(R (R Z6652 u64 64) u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2602 113),Z3614⟩,⟨⟨(R Z750 u47 47),Z5545,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1856,(R Z6970 u64 64),Z1856,Z1856⟩,Z2893,Z3878⟩,⟨⟨(R Z1145 u88 88),(R (R Z6028 u64 64) u68 68),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2150,(R Z7729 u64 64),Z2150,Z2150⟩,Z3047,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5118 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1439 u12 12) u20 20),Z6434,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,(R u49 Z2499 49),Z3351⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1723,(R Z6698 u64 64),Z1723,Z1723⟩,(R u84 Z2669 84),Z3672⟩,⟨⟨(R u84 Z922 84),(R (R Z5627 u103 103) u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1945 u46 46),(R Z7271 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2970,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R u24 Z1203 24),(R Z6098 u64 64),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2187,Z7761,Z2187,Z2187⟩,(R Z3078 u64 64),Z4503⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5139 u14 14) u78 78) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1484 93),Z6538,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2522,Z3430⟩,⟨⟨(R u76 Z500 76),Z5440,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1787,(R (R Z6817 u64 64) u68 68),Z1787,Z1787⟩,Z2768,Z3759⟩,⟨⟨(R u84 Z972 84),(R (R Z5733 u96 96) u112 112),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1975,(R Z7524 u108 108),Z1975,Z1975⟩,Z2991,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨Z1307,Z6162,Z1307,Z1307⟩,⟨(R Z2237 u108 108),Z7810,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3104 u108 108),(R Z4648 u103 103)⟩⟩,⟨⟨⟨Z194,(R (R Z5162 u14 14) u78 78),Z194,Z194⟩,⟨(R u29 Z1502 29),(R Z6600 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2554 113),Z3505⟩,⟨⟨(R u76 Z546 76),Z5514,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1826,(R (R Z6855 u64 64) u68 68),Z1826,Z1826⟩,Z2807,Z3840⟩,⟨⟨(R u93 Z1076 93),(R Z5978 u68 68),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u56 Z2042 56),(R Z7590 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3022,(R (R Z4186 u14 14) u78 78)⟩,⟨⟨Z1357,Z6254,Z1357,Z1357⟩,(R Z2267 u12 12),Z3205,(R (R (R (R Z5065 u14 14) u78 78) u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5103 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1408,Z6386,Z1408,Z1408⟩,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z300,(R (R Z5192 u14 14) u78 78),Z300,Z300⟩,⟨(R u24 Z1611 24),Z6666,(R u24 Z1611 24),(R u24 Z1611 24)⟩,(R u113 Z2612 113),Z3620⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5559 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1869 u68 68) u108 108),Z7029,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u113 Z2927 113),Z3882⟩,⟨⟨(R u24 Z1154 24),Z6046,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2158 u46 46),Z7735,(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3051,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5124 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z6448 u64 64),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,(R u113 Z2509 113),Z3357⟩,⟨⟨(R u1 Z408 1),Z5419,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1737,(R Z6710 u64 64),Z1737,Z1737⟩,Z2681,Z3684⟩,⟨⟨Z926,(R Z5660 u96 96),Z926,Z926⟩,⟨Z1956,Z7312,Z1956,Z1956⟩,Z2976,(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z6114,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2198,(R Z7776 u108 108),Z2198,Z2198⟩,Z3083,(R Z4548 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5143 u14 14) u78 78) u96 96) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1488 93),Z6554,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2526 49),Z3464⟩,⟨⟨Z512,(R Z5455 u96 96),Z512,Z512⟩,⟨Z1800,(R Z6839 u68 68),Z1800,Z1800⟩,Z2780,Z3763⟩,⟨⟨(R u84 Z1017 84),(R Z5753 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1987,(R Z7538 u64 64),Z1987,Z1987⟩,Z2995,(R (R Z4167 u14 14) u78 78)⟩,⟨⟨Z1323,Z6182,Z1323,Z1323⟩,⟨Z2241,(R (R Z7826 u64 64) u108 108),Z2241,Z2241⟩,(R u45 (R u29 Z3125 29) 45),Z4672⟩⟩,⟨⟨⟨Z244,(R (R (R Z5166 u14 14) u78 78) u103 103),Z244,Z244⟩,⟨(R u29 Z1509 29),Z6614,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2558 113),Z3555⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5525,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1830,(R (R Z6864 u68 68) u108 108),Z1830,Z1830⟩,(R Z2835 u120 120),Z3852⟩,⟨⟨(R u24 Z1098 24),(R Z5998 u68 68),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2083,(R Z7611 u64 64),Z2083,Z2083⟩,Z3029,(R Z4196 u79 79)⟩,⟨⟨Z1363,Z6270,Z1363,Z1363⟩,(R u109 Z2315 109),Z3209,(R (R (R Z5071 u14 14) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5091 u14 14) u78 78) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1382,Z6358,Z1382,Z1382⟩,(R u109 Z2321 109),Z3244⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z5172 u14 14) u78 78),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1556 29),(R Z6630 u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2579 49),Z3581⟩,⟨⟨Z618,(R (R Z5534 u96 96) u103 103),Z618,Z618⟩,⟨Z1835,(R Z6876 u68 68),Z1835,Z1835⟩,(R u56 (R u24 Z2844 24) 56),Z3861⟩,⟨⟨Z1114,(R Z6010 u68 68),Z1114,Z1114⟩,⟨(R u109 Z2116 109),(R Z7696 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3035,Z4314⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5109 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1413,Z6406,Z1413,Z1413⟩,(R u49 Z2490 49),Z3320⟩,⟨⟨(R Z321 u8 8),(R (R Z5224 u79 79) u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6682,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2617 113),Z3641⟩,⟨⟨Z883,Z5575,Z883,Z883⟩,⟨(R u109 Z1905 109),(R (R Z7157 u64 64) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2949,Z3950⟩,⟨⟨Z1193,Z6070,Z1193,Z1193⟩,⟨Z2180,(R Z7740 u64 64),Z2180,Z2180⟩,Z3061,Z4383⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u76 Z1455 76),Z6514,(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u113 Z2514 113),Z3382⟩,⟨⟨Z455,Z5425,Z455,Z455⟩,⟨Z1759,(R (R Z6772 u68 68) u108 108),Z1759,Z1759⟩,(R u113 Z2719 113),Z3732⟩,⟨⟨(R Z959 u20 20),(R (R Z5682 u103 103) u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1966,(R (R Z7382 u64 64) u108 108),Z1966,Z1966⟩,Z2984,(R (R (R Z4145 u14 14) u78 78) u96 96)⟩,⟨⟨(R u93 Z1281 93),Z6138,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2211 u47 47),Z7789,(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3093,Z4580⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z5150 u14 14) u78 78),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u93 Z1493 93),(R Z6574 u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2531 49),Z3493⟩,⟨⟨(R Z533 u12 12),(R Z5473 u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1818,(R (R Z6847 u64 64) u68 68),Z1818,Z1818⟩,(R Z2786 u120 120),Z3793⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z5935,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R Z1999 u47 47),Z7543,(R Z1999 u47 47),(R Z1999 u47 47)⟩,Z3005,(R (R (R Z4172 u14 14) u78 78) u112 112)⟩,⟨⟨Z1348,Z6210,Z1348,Z1348⟩,⟨Z2248,(R Z7848 u64 64),Z2248,Z2248⟩,Z3158,(R Z4708 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5095 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1395,Z6369,Z1395,Z1395⟩,(R u109 Z2326 109),Z3259⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5178 u14 14) u78 78) u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1566 29),(R Z6646 u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2589 49),Z3591⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5540 u96 96),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1845,(R Z6931 u64 64),Z1845,Z1845⟩,(R u56 (R u24 Z2856 24) 56),Z3874⟩,⟨⟨(R Z1142 u88 88),(R (R Z6025 u64 64) u68 68),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2133,(R (R Z7717 u64 64) u108 108),Z2133,Z2133⟩,Z3043,Z4334⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5114 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1426,(R Z6422 u108 108),Z1426,Z1426⟩,(R u49 Z2496 49),Z3335⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5244 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6688 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u84 Z2663 84),Z3649⟩,⟨⟨Z908,(R Z5593 u112 112),Z908,Z908⟩,⟨Z1937,(R Z7250 u108 108),Z1937,Z1937⟩,Z2962,(R (R (R Z4124 u14 14) u78 78) u79 79)⟩,⟨⟨(R Z1198 u88 88),Z6086,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2184 u108 108),(R Z7751 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3068,Z4464⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5136 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1472 29),(R Z6530 u64 64),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2518 113),Z3422⟩,⟨⟨(R u76 Z489 76),Z5433,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1765,(R Z6798 u68 68),Z1765,Z1765⟩,(R u56 Z2748 56),Z3739⟩,⟨⟨(R u84 Z969 84),(R (R Z5725 u96 96) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1972,(R Z7521 u64 64),Z1972,Z1972⟩,Z2988,(R (R Z4152 u14 14) u78 78)⟩,⟨⟨(R u93 Z1293 93),Z6154,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2234,(R Z7798 u108 108),Z2234,Z2234⟩,(R Z3101 u108 108),(R Z4624 u103 103)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z5157 u14 14) u78 78) u103 103),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1498 93),Z6590,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2551 113),Z3500⟩,⟨⟨(R Z537 u12 12),Z5479,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1822,(R Z6851 u68 68),Z1822,Z1822⟩,(R u56 Z2795 56),Z3823⟩,⟨⟨(R u29 Z1044 29),(R Z5962 u68 68),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u56 Z2033 56),Z7559,(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3018,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨Z1354,(R Z6230 u64 64),Z1354,Z1354⟩,Z2259,Z3196,(R (R (R Z5061 u14 14) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5100 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1404,(R Z6374 u108 108),Z1404,Z1404⟩,(R u109 Z2363 109),Z3291⟩,⟨⟨(R u72 Z289 72),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1590 93),Z6654,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2603 113),Z3615⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5548,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6991 u64 64),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R u49 Z2895 49),Z3879⟩,⟨⟨Z1146,Z6030,Z1146,Z1146⟩,⟨Z2151,(R Z7731 u64 64),Z2151,Z2151⟩,Z3048,Z4342⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1441 84),Z6438,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u49 Z2505 49),Z3352⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z5266 u79 79) u96 96),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1734,(R Z6700 u64 64),Z1734,Z1734⟩,(R u84 Z2670 84),Z3675⟩,⟨⟨(R u84 Z923 84),(R Z5638 u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1948 u46 46),(R (R Z7277 u64 64) u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2971,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),(R Z6100 u64 64),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z2188 u108 108),(R Z7767 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3079,(R Z4528 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z5140 u14 14) u78 78) u96 96) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1485 93),(R Z6542 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2523 49),Z3460⟩,⟨⟨(R u76 Z501 76),Z5441,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1788,(R Z6830 u68 68),Z1788,Z1788⟩,Z2769,Z3760⟩,⟨⟨Z979,(R Z5741 u96 96),Z979,Z979⟩,⟨Z1976,(R Z7530 u64 64),Z1976,Z1976⟩,Z2992,(R (R Z4162 u14 14) u78 78)⟩,⟨⟨Z1315,(R Z6166 u64 64),Z1315,Z1315⟩,⟨(R Z2238 u108 108),(R Z7811 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u45 (R u29 Z3115 29) 45),Z4652⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5163 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1504 29),(R Z6602 u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2555 113),Z3506⟩,⟨⟨(R u76 Z547 76),(R Z5521 u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1827,(R (R Z6856 u68 68) u108 108),Z1827,Z1827⟩,Z2828,Z3843⟩,⟨⟨(R u93 Z1082 93),(R Z5986 u68 68),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u56 Z2044 56),(R Z7596 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3023,(R (R Z4187 u14 14) u78 78)⟩,⟨⟨Z1358,Z6258,Z1358,Z1358⟩,(R (R (R u45 Z2312 45) u46 46) u47 47),Z3206,(R (R (R Z5066 u14 14) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5104 u14 14) u78 78) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1409,Z6390,Z1409,Z1409⟩,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z314,(R Z5208 u79 79),Z314,Z314⟩,⟨(R u24 Z1617 24),(R Z6670 u64 64),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u113 Z2613 113),Z3632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z7035 u64 64),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R u113 Z2933 113),Z3884⟩,⟨⟨(R u24 Z1155 24),Z6050,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2159 u46 46),Z7736,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3052,Z4364⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5125 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1448 84),Z6494,(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u113 Z2510 113),Z3359⟩,⟨⟨(R u1 Z420 1),(R Z5420 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1749,(R (R Z6730 u64 64) u68 68),Z1749,Z1749⟩,(R u49 Z2682 49),Z3708⟩,⟨⟨Z927,(R Z5661 u96 96),Z927,Z927⟩,⟨Z1957,(R Z7352 u64 64),Z1957,Z1957⟩,Z2978,(R (R Z4139 u14 14) u78 78)⟩,⟨⟨(R u29 Z1255 29),Z6118,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,(R Z7777 u108 108),Z2199,Z2199⟩,Z3085,Z4556⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5145 u14 14) u78 78) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1489 93),Z6558,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2527 49),Z3465⟩,⟨⟨Z524,(R (R Z5456 u96 96) u103 103),Z524,Z524⟩,⟨(R Z1812 u103 103),(R Z6840 u68 68),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2781 u120 120),Z3764⟩,⟨⟨(R u84 Z1019 84),(R Z5762 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1989,(R Z7539 u108 108),Z1989,Z1989⟩,Z2996,(R (R Z4168 u14 14) u78 78)⟩,⟨⟨Z1327,Z6194,Z1327,Z1327⟩,⟨Z2243,(R (R Z7831 u64 64) u108 108),Z2243,Z2243⟩,(R u109 (R u93 Z3141 93) 109),(R Z4676 u112 112)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5167 u14 14) u78 78) u103 103) u112 112),Z247,Z247⟩,⟨(R u93 Z1531 93),Z6618,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2575,Z3564⟩,⟨⟨(R u76 Z594 76),Z5526,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1831,(R (R Z6865 u68 68) u108 108),Z1831,Z1831⟩,(R (R Z2836 u103 103) u120 120),Z3854⟩,⟨⟨(R u24 Z1107 24),(R (R Z6001 u68 68) u108 108),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z2084 45),(R (R Z7617 u64 64) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3030,(R Z4206 u79 79)⟩,⟨⟨Z1368,Z6274,Z1368,Z1368⟩,(R u109 Z2316 109),Z3211,(R (R (R Z5072 u14 14) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5092 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1383,Z6362,Z1383,Z1383⟩,(R u109 Z2322 109),Z3245⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5173 u14 14) u78 78) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1557 29),(R Z6634 u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2586 49),Z3582⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5536 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1836,(R (R Z6877 u64 64) u68 68),Z1836,Z1836⟩,(R u56 (R u24 Z2847 24) 56),Z3866⟩,⟨⟨Z1131,(R Z6014 u68 68),Z1131,Z1131⟩,⟨(R u109 Z2121 109),(R Z7698 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3037,Z4316⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5110 u14 14) u78 78) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1414,Z6410,Z1414,Z1414⟩,(R u49 Z2492 49),Z3321⟩,⟨⟨(R Z323 u8 8),(R Z5225 u79 79),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6683,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2628,Z3642⟩,⟨⟨(R Z904 u20 20),(R Z5579 u112 112),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u109 Z1906 109),Z7165,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2952,Z3970⟩,⟨⟨(R Z1195 u88 88),(R Z6074 u108 108),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2181,(R Z7741 u108 108),Z2181,Z2181⟩,Z3062,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5131 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z6518,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,(R u113 Z2515 113),Z3385⟩,⟨⟨Z459,(R Z5426 u112 112),Z459,Z459⟩,⟨Z1761,(R (R Z6778 u64 64) u68 68),Z1761,Z1761⟩,(R u113 Z2720 113),Z3733⟩,⟨⟨(R Z960 u20 20),(R (R Z5709 u96 96) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1967,Z7390,Z1967,Z1967⟩,Z2985,(R (R (R Z4146 u14 14) u78 78) u96 96)⟩,⟨⟨(R u93 Z1286 93),(R Z6142 u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2212 u47 47),(R Z7790 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3096,Z4600⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z5152 u14 14) u78 78) u112 112),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1494 93),Z6578,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2532 49),Z3495⟩,⟨⟨(R Z534 u12 12),Z5474,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1819,(R Z6848 u68 68),Z1819,Z1819⟩,Z2787,Z3794⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z5939,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R Z2001 u47 47),Z7544,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3006,(R (R Z4178 u14 14) u78 78)⟩,⟨⟨Z1349,Z6214,Z1349,Z1349⟩,Z2253,(R (R Z3181 u46 46) u64 64),(R (R (R Z5058 u14 14) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5096 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1396,Z6370,Z1396,Z1396⟩,(R u109 Z2328 109),Z3260⟩,⟨⟨Z283,(R (R Z5180 u14 14) u78 78),Z283,Z283⟩,⟨(R u29 Z1567 29),(R (R Z6650 u64 64) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2590 49),Z3596⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5541 u96 96),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1847,Z6951,Z1847,Z1847⟩,(R u56 (R u24 Z2859 24) 56),Z3875⟩,⟨⟨(R Z1143 u88 88),(R (R Z6026 u64 64) u68 68),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2136,Z7725,Z2136,Z2136⟩,Z3044,Z4336⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5115 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1437 u12 12) u20 20),Z6426,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,(R u49 Z2497 49),Z3339⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5253 u79 79) u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6690,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u84 Z2664 84),Z3651⟩,⟨⟨(R u84 Z920 84),(R (R Z5603 u96 96) u112 112),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1940,(R Z7258 u108 108),Z1940,Z1940⟩,Z2965,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R Z1199 u88 88),Z6090,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2185 u108 108),(R Z7752 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3072,Z4488⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5137 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1476 29),(R Z6532 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2519 113),Z3424⟩,⟨⟨Z495,Z5434,Z495,Z495⟩,⟨Z1770,(R (R Z6805 u64 64) u68 68),Z1770,Z1770⟩,(R u56 Z2749 56),Z3756⟩,⟨⟨(R u84 Z970 84),(R (R Z5726 u96 96) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1973,Z7522,Z1973,Z1973⟩,Z2989,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R u93 Z1299 93),Z6156,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2235,(R Z7800 u108 108),Z2235,Z2235⟩,(R Z3102 u108 108),(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z5159 u14 14) u78 78),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1499 93),Z6594,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2552 113),Z3501⟩,⟨⟨(R u76 Z541 76),(R Z5482 u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1823,(R Z6853 u68 68),Z1823,Z1823⟩,(R u56 Z2797 56),Z3829⟩,⟨⟨Z1065,(R Z5966 u68 68),Z1065,Z1065⟩,⟨(R u56 Z2036 56),(R Z7587 u64 64),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3020,(R (R Z4183 u14 14) u78 78)⟩,⟨⟨Z1355,Z6238,Z1355,Z1355⟩,(R Z2265 u12 12),Z3201,(R (R (R (R Z5062 u14 14) u78 78) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5101 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1406,Z6378,Z1406,Z1406⟩,(R u109 Z2420 109),(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z292,(R (R (R Z5186 u14 14) u78 78) u112 112),Z292,Z292⟩,⟨(R u93 Z1592 93),Z6658,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2604 113),Z3618⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5552,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1867 u68 68),(R Z7008 u64 64),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2916,Z3880⟩,⟨⟨(R Z1147 u88 88),Z6034,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2152,Z7733,Z2152,Z2152⟩,Z3049,Z4344⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5121 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z1442 76),Z6442,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2507 113),Z3353⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R Z5286 u79 79) u103 103),(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,⟨Z1735,Z6702,Z1735,Z1735⟩,(R u84 Z2674 84),Z3677⟩,⟨⟨(R u84 Z924 84),(R Z5646 u112 112),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1950 u46 46),Z7285,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2973,(R (R Z4135 u14 14) u78 78)⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),Z6102,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2189,(R Z7769 u108 108),Z2189,Z2189⟩,Z3080,(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5141 u14 14) u78 78) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1486 93),Z6546,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2524 49),Z3462⟩,⟨⟨Z505,(R Z5443 u96 96),Z505,Z505⟩,⟨Z1789,(R (R Z6832 u68 68) u108 108),Z1789,Z1789⟩,Z2777,Z3761⟩,⟨⟨Z980,(R (R Z5745 u96 96) u112 112),Z980,Z980⟩,⟨Z1983,Z7531,Z1983,Z1983⟩,Z2993,(R (R Z4163 u14 14) u78 78)⟩,⟨⟨Z1321,(R Z6168 u64 64),Z1321,Z1321⟩,⟨(R Z2239 u108 108),(R Z7816 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5164 u14 14) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1505 29),Z6606,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2556 113),Z3517⟩,⟨⟨(R u76 Z548 76),Z5522,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1828,(R (R Z6862 u64 64) u68 68),Z1828,Z1828⟩,Z2831,Z3847⟩,⟨⟨(R u93 Z1083 93),(R Z5990 u68 68),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u72 Z2069 72),(R Z7598 u108 108),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3026,(R (R Z4188 u14 14) u78 78)⟩,⟨⟨Z1359,Z6262,Z1359,Z1359⟩,(R u109 Z2313 109),Z3207,(R (R (R (R Z5068 u14 14) u78 78) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5106 u14 14) u78 78),Z35,Z35⟩,⟨Z1410,Z6394,Z1410,Z1410⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3317⟩,⟨⟨Z315,(R (R Z5211 u79 79) u96 96),Z315,Z315⟩,⟨(R (R Z1629 u16 16) u64 64),Z6674,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2614 113),Z3633⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5563 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1873 45),Z7087,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2939 113),Z3885⟩,⟨⟨(R u24 Z1158 24),Z6058,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2170,Z7737,Z2170,Z2170⟩,Z3055,(R Z4380 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5126 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u76 Z1449 76),Z6498,(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u113 Z2511 113),Z3372⟩,⟨⟨(R u1 Z421 1),Z5421,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1751,(R (R Z6747 u64 64) u68 68),Z1751,Z1751⟩,(R u49 Z2687 49),Z3716⟩,⟨⟨Z934,(R Z5662 u96 96),Z934,Z934⟩,⟨Z1961,(R Z7361 u64 64),Z1961,Z1961⟩,Z2979,(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R u29 Z1266 29),Z6126,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2203,(R Z7779 u108 108),Z2203,Z2203⟩,Z3087,(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5146 u14 14) u78 78) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1490 93),Z6562,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2528 49),Z3488⟩,⟨⟨Z525,(R Z5458 u96 96),Z525,Z525⟩,⟨(R Z1814 u103 103),(R (R Z6841 u68 68) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2782 u120 120),Z3765⟩,⟨⟨(R u84 Z1024 84),(R (R Z5791 u103 103) u112 112),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1990,Z7540,Z1990,Z1990⟩,Z2998,(R (R (R Z4169 u14 14) u78 78) u112 112)⟩,⟨⟨Z1329,Z6198,Z1329,Z1329⟩,⟨Z2244,Z7835,Z2244,Z2244⟩,(R u109 (R u93 Z3147 93) 109),Z4688⟩⟩,⟨⟨⟨Z257,(R (R (R Z5169 u14 14) u78 78) u103 103),Z257,Z257⟩,⟨(R u93 Z1533 93),Z6622,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2576 49),Z3572⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5529,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1832,(R (R Z6866 u68 68) u108 108),Z1832,Z1832⟩,(R (R Z2837 u103 103) u120 120),Z3855⟩,⟨⟨(R u24 Z1108 24),(R (R Z6002 u68 68) u108 108),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z2089 45),Z7625,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3031,(R (R Z4224 u79 79) u103 103)⟩,⟨⟨Z1369,Z6278,Z1369,Z1369⟩,(R u109 Z2317 109),(R (R Z3234 u47 47) u64 64),(R (R Z5088 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5093 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1386,Z6366,Z1386,Z1386⟩,(R u109 Z2323 109),Z3254⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z5175 u14 14) u78 78),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u29 Z1564 29),(R Z6638 u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2587 49),Z3585⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5537 u96 96) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1837,(R (R Z6880 u64 64) u68 68),Z1837,Z1837⟩,(R u56 (R u24 Z2850 24) 56),Z3868⟩,⟨⟨Z1140,(R Z6018 u68 68),Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R Z7704 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3038,Z4318⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5112 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1417,Z6414,Z1417,Z1417⟩,(R u49 Z2493 49),Z3328⟩,⟨⟨(R u72 Z329 72),(R (R Z5227 u79 79) u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6684,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u56 Z2645 56),Z3645⟩,⟨⟨(R Z906 u20 20),Z5584,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1924,Z7207,Z1924,Z1924⟩,Z2958,(R (R (R Z4122 u14 14) u78 78) u79 79)⟩,⟨⟨(R Z1196 u88 88),Z6078,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2182,(R Z7747 u64 64),Z2182,Z2182⟩,Z3066,Z4436⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1468 29),Z6522,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2516 113),Z3413⟩,⟨⟨(R Z483 u12 12),Z5428,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1762,(R Z6796 u68 68),Z1762,Z1762⟩,Z2731,Z3735⟩,⟨⟨(R u84 Z967 84),(R (R Z5717 u96 96) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1969,Z7493,Z1969,Z1969⟩,Z2986,(R (R (R Z4147 u14 14) u78 78) u96 96)⟩,⟨⟨(R u93 Z1287 93),Z6146,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2229,(R Z7793 u64 64),Z2229,Z2229⟩,(R Z3099 u108 108),(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z5154 u14 14) u78 78),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1496 93),Z6582,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2549 113),Z3496⟩,⟨⟨(R Z535 u12 12),(R Z5476 u112 112),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1820,(R (R Z6849 u68 68) u108 108),Z1820,Z1820⟩,(R u56 Z2789 56),Z3799⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R Z5954 u68 68),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z2030,(R Z7545 u64 64),Z2030,Z2030⟩,Z3009,(R (R Z4179 u14 14) u78 78)⟩,⟨⟨Z1352,Z6218,Z1352,Z1352⟩,Z2254,(R (R Z3182 u46 46) u64 64),(R (R (R Z5059 u14 14) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5097 u14 14) u78 78) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1400,Z6371,Z1400,Z1400⟩,(R u109 Z2360 109),Z3261⟩,⟨⟨(R u72 Z285 72),(R (R Z5182 u14 14) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1568 29),(R (R Z6651 u64 64) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2591 49),Z3613⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5543 u103 103),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1850,(R Z6958 u64 64),Z1850,Z1850⟩,(R (R u56 Z2861 56) u64 64),Z3877⟩,⟨⟨(R Z1144 u88 88),(R (R Z6027 u64 64) u68 68),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2144,(R Z7726 u64 64),Z2144,Z2144⟩,Z3046,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5116 u14 14) u78 78) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1438 u12 12) u20 20),Z6430,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,(R u49 Z2498 49),Z3341⟩,⟨⟨(R u72 Z383 72),(R (R Z5258 u79 79) u96 96),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1712,Z6694,Z1712,Z1712⟩,Z2668,Z3668⟩,⟨⟨(R u84 Z921 84),(R Z5620 u112 112),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1943,(R Z7264 u64 64),Z1943,Z1943⟩,Z2968,(R (R Z4131 u14 14) u78 78)⟩,⟨⟨Z1200,Z6094,Z1200,Z1200⟩,⟨(R Z2186 u108 108),(R (R Z7753 u64 64) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3073 u64 64),(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5138 u14 14) u78 78) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1483 29),Z6534,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2521 113),Z3427⟩,⟨⟨(R u76 Z499 76),Z5436,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1771,(R Z6809 u68 68),Z1771,Z1771⟩,(R u56 Z2750 56),Z3758⟩,⟨⟨(R u84 Z971 84),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1974,Z7523,Z1974,Z1974⟩,Z2990,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩,⟨⟨Z1304,Z6158,Z1304,Z1304⟩,⟨(R Z2236 u108 108),(R (R Z7802 u64 64) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3103 u108 108),(R (R Z4632 u103 103) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z5160 u14 14) u78 78) u112 112),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u29 Z1501 29),(R Z6598 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2553 113),Z3503⟩,⟨⟨(R u76 Z542 76),(R Z5501 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1825,(R Z6854 u68 68),Z1825,Z1825⟩,Z2803,Z3830⟩,⟨⟨(R u93 Z1070 93),(R Z5974 u68 68),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u56 Z2038 56),Z7588,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3021,(R (R Z4184 u14 14) u78 78)⟩,⟨⟨Z1356,Z6242,Z1356,Z1356⟩,(R Z2266 u12 12),Z3202,(R (R (R Z5064 u14 14) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5102 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1407,Z6382,Z1407,Z1407⟩,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R Z298 u78 78),(R (R Z5190 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1594 93),Z6662,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2605 113),Z3619⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5556,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z7021 u64 64) u108 108),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u113 Z2921 113),Z3881⟩,⟨⟨Z1148,Z6038,Z1148,Z1148⟩,⟨Z2156,(R Z7734 u108 108),Z2156,Z2156⟩,Z3050,Z4346⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5122 u14 14) u78 78) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1443,(R Z6446 u64 64),Z1443,Z1443⟩,(R u113 Z2508 113),Z3355⟩,⟨⟨Z406,Z5418,Z406,Z406⟩,⟨Z1736,(R Z6706 u64 64),Z1736,Z1736⟩,(R Z2675 u120 120),Z3680⟩,⟨⟨(R u84 Z925 84),(R Z5657 u96 96),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1951,(R Z7291 u64 64),Z1951,Z1951⟩,Z2975,(R (R Z4136 u14 14) u78 78)⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),Z6106,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2197,(R Z7775 u64 64),Z2197,Z2197⟩,Z3082,(R (R Z4536 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5142 u14 14) u78 78) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1487 93),Z6550,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2525 49),Z3463⟩,⟨⟨(R Z510 u78 78),(R Z5454 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1799,(R (R Z6838 u64 64) u68 68),Z1799,Z1799⟩,Z2778,Z3762⟩,⟨⟨Z988,(R Z5750 u96 96),Z988,Z988⟩,⟨Z1984,(R Z7532 u108 108),Z1984,Z1984⟩,Z2994,(R (R Z4166 u14 14) u78 78)⟩,⟨⟨Z1322,Z6178,Z1322,Z1322⟩,⟨(R Z2240 u108 108),(R Z7825 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u45 (R u29 Z3124 29) 45),Z4664⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1507 29),Z6610,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2557 113),Z3547⟩,⟨⟨(R Z564 u79 79),(R Z5524 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1829,(R (R Z6863 u68 68) u108 108),Z1829,Z1829⟩,(R (R Z2834 u103 103) u120 120),Z3850⟩,⟨⟨Z1095,(R Z5994 u68 68),Z1095,Z1095⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z7604 u64 64),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,Z3028,(R Z4194 u79 79)⟩,⟨⟨Z1360,(R Z6266 u108 108),Z1360,Z1360⟩,(R u109 Z2314 109),Z3208,(R (R (R Z5070 u14 14) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1411,(R Z6398 u64 64),Z1411,Z1411⟩,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3318⟩,⟨⟨Z318,(R Z5212 u79 79),Z318,Z318⟩,⟨Z1659,Z6678,Z1659,Z1659⟩,(R u113 Z2615 113),Z3635⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5566,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1886 45),(R Z7127 u64 64),(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z2942,Z3886⟩,⟨⟨Z1167,Z6062,Z1167,Z1167⟩,⟨Z2171,Z7738,Z2171,Z2171⟩,Z3056,Z4381⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z5127 u14 14) u78 78) u96 96),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z6502,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,(R u113 Z2512 113),Z3373⟩,⟨⟨(R u65 Z434 65),Z5422,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1755,(R (R Z6757 u68 68) u108 108),Z1755,Z1755⟩,(R u113 Z2708 113),Z3719⟩,⟨⟨Z936,Z5669,Z936,Z936⟩,⟨Z1962,(R Z7369 u64 64),Z1962,Z1962⟩,Z2982,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R u29 Z1267 29),Z6130,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2204,(R Z7780 u108 108),Z2204,Z2204⟩,Z3089,Z4564⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5147 u14 14) u78 78) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1491 93),(R Z6566 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2529 49),Z3489⟩,⟨⟨Z528,(R Z5461 u96 96),Z528,Z528⟩,⟨Z1815,(R Z6842 u68 68),Z1815,Z1815⟩,(R Z2783 u120 120),Z3767⟩,⟨⟨(R u84 Z1030 84),(R Z5809 u112 112),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1996,Z7541,Z1996,Z1996⟩,Z2999,(R (R (R Z4170 u14 14) u78 78) u112 112)⟩,⟨⟨Z1343,Z6202,Z1343,Z1343⟩,⟨Z2245,Z7844,Z2245,Z2245⟩,(R u109 (R u93 Z3150 93) 109),Z4692⟩⟩,⟨⟨⟨Z266,(R (R (R Z5170 u14 14) u78 78) u103 103),Z266,Z266⟩,⟨(R u93 Z1535 93),(R Z6626 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2577 49),Z3574⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5532 u96 96),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1833,(R (R Z6867 u68 68) u108 108),Z1833,Z1833⟩,(R (R Z2838 u103 103) u120 120),Z3857⟩,⟨⟨(R u24 Z1109 24),(R (R Z6003 u68 68) u108 108),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u109 Z2110 109),Z7688,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3032,(R Z4232 u79 79)⟩,⟨⟨Z1370,(R Z6290 u64 64),Z1370,Z1370⟩,(R u109 Z2318 109),(R (R Z3235 u47 47) u64 64),(R (R Z5089 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23651 ok23651)
