import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s34447 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162487) (lf 1108015258624950352) (lf 57349)) (node (lf 127005875314855) (lf 8264952085320225423400) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490495621) (lf 1130493676490096662) (lf 13490495621) (lf 13490495621)) (node (lf 16443547813) (lf 8560262104693537964044) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004101) (lf 918841537642201128) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577765) (lf 8264961095818015064110) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 1107976778201088038) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449747505) (lf 1153040261795479572) (lf 7449747505) (lf 7449747505))) (node (node (lf 1204243) (lf 1144021520621748288) (lf 1204243) (lf 1204243)) (node (lf 16308920467) (lf 8265105220901695832128) (lf 16308920467) (lf 16308920467)) (node (lf 122610110881991) (lf 138005219033168) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902398014) (lf 1153029267752779812) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164998020038606860) (lf 109961632350236) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1400987) (lf 1130512367516958732) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 8560027915313891016712) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 972874282441506864) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 756694358065217564) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 9371846801737359360040) (lf 2751782921) (lf 2751782921)) (node (lf 8486466154191170060422) (lf 1071941933532561430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 8560027918612425900046) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121270128132100) (lf 1008913530458210348) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 25841409253391) (lf 139649654702126) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040845511) (lf 1130534360165761072) (lf 16040845511) (lf 16040845511)) (node (lf 204517015322676) (lf 7969786155846221561878) (lf 204517015322676) (lf 204517015322676))) (node (node (lf 99516339626117) (lf 14362001475) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098981675319459988) (lf 139652339056726) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777753) (lf 1130533264412213352) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 1153040262869221412) (lf 3195139) (lf 3195139))) (node (node (lf 12953313437) (lf 94568603549726) (lf 12953313437) (lf 12953313437)) (node (lf 12684992669) (lf 1130493675953225742) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315920) (lf 7305793433487435923464) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506497) (lf 1153051258790969392) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 13087506460) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289447) (lf 7527082324569524437036) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933166948361) (lf 137999715794980) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 1153030365788028942) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 1144021519413788718) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959783715651726) (lf 9371846808334429126708) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1990867) (lf 1130533261996294212) (lf 1990867) (lf 1990867)) (node (lf 17114783927) (lf 140747555340310) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615985488007) (lf 7895963154052764991516) (lf 100615985488007) (lf 100615985488007)) (node (lf 1107986125593821334) (lf 1130500272620437512) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778315) (lf 1130538762373087342) (lf 778315) (lf 778315)) (node (lf 3195149) (lf 1153018272770555942) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 7896071241543333707806) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 1130533258372415502) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 9076861008551869251592) (lf 1925349) (lf 1925349)) (node (lf 3457357) (lf 8560262135479863541828) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4765048839) (lf 963877533244899358) (lf 4765048839) (lf 4765048839)) (node (lf 15772000427) (lf 112161729380396) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 1130500274633703462) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307430383788) (lf 7305649324896429572116) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11745222795) (lf 963870386754863158) (lf 11745222795) (lf 11745222795)) (node (lf 11879702701) (lf 7896125297933001785398) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269854691524) (lf 1130534361642156102) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577798361) (lf 1153012775078117412) (lf 16577798361) (lf 16577798361))) (node (node (lf 172041) (lf 7527055294175667142684) (lf 172041) (lf 172041)) (node (lf 516139) (lf 1107970729612066824) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 8781316786604770230280) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 8707836071577133973542) (lf 3490079) (lf 3490079))) (node (node (lf 8412526040113757855906) (lf 6715389554328785485864) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 1130512368053829652) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 7305703363693911605260) (lf 7047258181) (lf 7047258181)) (node (lf 3490145) (lf 8707836089169320017990) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3342711) (lf 1153049062452035672) (lf 1106053)) (node (lf 8486322024707362447522) (lf 7379517376979811090472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412634141899923931268) (lf 882790749182656534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 1153051256375050252) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 11274838056) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 8265006131814288850990) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 1130511270421233712) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047094321) (lf 7231862349700968775702) (lf 7047094321) (lf 7047094321))) (node (node (lf 14161191059) (lf 963880284506996808) (lf 14161191059) (lf 14161191059)) (node (lf 7852171301) (lf 9371954901322555981888) (lf 7852171301) (lf 7852171301)) (node (lf 135804116164807) (lf 1130531064315183192) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304358887615) (lf 8707755005684329529380) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12684861581) (lf 123155772080156) (lf 12684861581) (lf 12684861581)) (node (lf 1548349) (lf 1130522263121756172) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 7305658325498614562824) (lf 17114603743) (lf 17114603743)) (node (lf 3211569) (lf 1098975073886928944) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 819744752848519196) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 9371909852132142661672) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 1130538756467507222) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1153011674090078222) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049483) (lf 819750800632234030) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 7896026217641687826484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130856783528134) (lf 1130538758212337712) (lf 130856783528134) (lf 130856783528134)) (node (lf 2007269) (lf 1153018271696814102) (lf 2007269) (lf 2007269))) (node (node (lf 810733704834072708) (lf 15033983072) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7986405399) (lf 698134917183275016) (lf 7986405399) (lf 7986405399)) (node (lf 6510288969) (lf 1130537662458789992) (lf 6510288969) (lf 6510288969)) (node (lf 3318163) (lf 9076843009546522525732) (lf 3318163) (lf 3318163))) (node (node (lf 1581213) (lf 7084360459103108497438) (lf 1581213) (lf 1581213)) (node (lf 4362592303) (lf 1130500273023090702) (lf 4362592303) (lf 4362592303)) (node (lf 15101305049) (lf 1153029265873731592) (lf 15101305049) (lf 15101305049)) (node (lf 3195205) (lf 7969885260326791331908) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 774708756708950046) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 8264961094718503436332) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 1044925283906158628) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 140747018469390) (lf 16040943819) (lf 16040943819))) (node (node (lf 1215997190170861578) (lf 900818892459933748) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 26941189365801) (lf 9371864822732938641460) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564352197) (lf 1130538759554515012) (lf 14564352197) (lf 14564352197)) (node (lf 140204310421719) (lf 1153040261929697302) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 819742003734659206) (lf 6641602571436743295004) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421737) (lf 1130512367248523272) (lf 3691421737) (lf 3691421737)) (node (lf 1810643) (lf 140754334679156) (lf 1810643) (lf 1810643)) (node (lf 3211535) (lf 8560172046994641551398) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414894044227608610) (lf 7896107270340352737310) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819226783) (lf 140754333843470) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 6051198665889813790732) (lf 1925351) (lf 1925351)) (node (lf 3424599) (lf 1153040265016705092) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355786375) (lf 1144021518340046878) (lf 13355786375) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 9371954890327439704108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262138234951729288) (lf 1130512369261789222) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773485231) (lf 1153011674492731412) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745353871) (lf 1008913531129298998) (lf 11745353871) (lf 11745353871)) (node (lf 106114751766697) (lf 117659958689846) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098999269451923604) (lf 140750777180230) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17248887001) (lf 7969786163542802956324) (lf 17248887001) (lf 17248887001))) (node (node (lf 1269787) (lf 98966515908636) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 698136016963354636) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 6493929528659879837704) (lf 6510321693) (lf 6510321693)) (node (lf 3227941) (lf 7305793455477668479024) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 8264916056523206393896) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1130522263658627092) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 882782498147827724) (lf 7315693605) (lf 7315693605)) (node (lf 3178857) (lf 1153051260267364422) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1153052360986968152) (lf 1138823)) (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (node (lf 12027736542807803314182) (lf 85222218137622) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 6493929531958414721038) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 810742501865848876) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 109962840309806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 138000521101360) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577896691) (lf 8560027923010472411158) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 1144024269602144328) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 117661166649416) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 1130534362850115672) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445881521099733975230) (lf 1062939679261327396) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613777399830) (lf 7379454321087469649950) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 1130533258238197772) (lf 4094074925) (lf 4094074925)) (node (lf 2089183) (lf 1153012773199069192) (lf 2089183) (lf 2089183)) (node (lf 3359035) (lf 8707836077074692112432) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 900805692213190684) (lf 4630618117) (lf 4630618117)) (node (lf 3288670217) (lf 6715398563727063498796) (lf 3288670217) (lf 3288670217)) (node (lf 44535120453641) (lf 1130494776941264932) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 1153018271159943182) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11611119757) (lf 900815593925050414) (lf 11611119757) (lf 11611119757)) (node (lf 131403519221903) (lf 7527136372163099492404) (lf 131403519221903) (lf 131403519221903)) (node (lf 130856783495310) (lf 1130512371275055172) (lf 130856783495310) (lf 130856783495310)) (node (lf 2023543) (lf 8560172038198548529174) (lf 2023543) (lf 2023543))) (node (node (lf 5838725143) (lf 6346391615862070296604) (lf 5838725143) (lf 5838725143)) (node (lf 100617327796375) (lf 1130484879457419272) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777879) (lf 1071986464089030764) (lf 1777879) (lf 1777879)) (node (lf 3482023) (lf 7231916401692590342182) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 9371756724247253647390) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 1130512367651176462) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 1153030365385375752) (lf 843877) (lf 843877)) (node (lf 3342661) (lf 9076689904751377694788) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543577607) (lf 819744752982736926) (lf 1543577607) (lf 1543577607)) (node (lf 8560081976655523119240) (lf 7527136367765052981292) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 1130533259848810532) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315497005) (lf 9076861011850404134926) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171595) (lf 1008913530995081268) (lf 1171595) (lf 1171595)) (node (lf 4362477615) (lf 139650057355316) (lf 4362477615) (lf 4362477615)) (node (lf 14832836757) (lf 138001997496390) (lf 14832836757) (lf 14832836757)) (node (lf 140204310192311) (lf 6494001601647080685604) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386419851398) (lf 7527046286976412385308) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 450601) (lf 1130522262853320712) (lf 450601) (lf 450601)) (node (lf 1827027) (lf 7969633025762309292040) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 7969885243834116915238) (lf 3391773) (lf 3391773))) (node (node (lf 99517413531813) (lf 9371864810638310735902) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 1130493676355878932) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 7231862344203410636812) (lf 1990891) (lf 1990891)) (node (lf 3359067) (lf 1153051260133146692) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 878297596123529256) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 7896017207143898185774) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 1130522264866586662) (lf 15772262603) (lf 15772262603)) (node (lf 16040911023) (lf 8560172037099036901396) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171593) (lf 900825483422752832) (lf 1171593) (lf 1171593)) (node (lf 864788446912544936) (lf 139650191573046) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 48934106488855) (lf 127553751547984) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999036632) (lf 9002803831672416895012) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1302683) (lf 100066027552796) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 1130493675819008012) (lf 2056381) (lf 2056381)) (node (lf 1810637) (lf 7969669054559328321544) (lf 1810637) (lf 1810637)) (node (lf 3162407) (lf 8707746005082144538672) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952419553314) (lf 6715398561528040243240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953940561512800755778) (lf 1130533258775068692) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906709733) (lf 1153029266142167052) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 1071975465952673872) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 9076870070726705397868) (lf 1204363)) (node (lf 57727112241189) (lf 7527172394363048755240) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 1044920335768289302) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 7231862345302922264590) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932939) (lf 900827139401121836) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189316623) (lf 8265105211006091182126) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097415308) (lf 1130531061630828592) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007157) (lf 7305658333195195957270) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 13690830915) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098981675319574692) (lf 123158993305676) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002144061571222) (lf 1130538760896692312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249067201) (lf 140748494864420) (lf 17249067201) (lf 17249067201))) (node (node (lf 14966579351) (lf 7379472335485979164702) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 140754333827084) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 7969786148149640167432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3350935) (lf 8781695110963702595632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 963856087936163868) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 8264925065921484406828) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933703852101) (lf 1130511269615927332) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241449) (lf 8560172033800502018062) (lf 15638241449) (lf 15638241449))) (node (node (lf 112711552835717) (lf 1008901984982138926) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384938639) (lf 9371810779537410097204) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 1130522266879852612) (lf 6510223437) (lf 6510223437)) (node (lf 16577880279) (lf 7969885235038023893014) (lf 16577880279) (lf 16577880279))) (node (node (lf 47832447049751) (lf 86871887822876) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 1130493675550572552) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843417) (lf 1108015261108060268) (lf 1843417) (lf 1843417)) (node (lf 3178761) (lf 8560081975002093977638) (lf 3178761) (lf 3178761))) (node (node (lf 1351843) (lf 8264961087021922041886) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 1130522263255973902) (lf 8523341855) (lf 8523341855)) (node (lf 843843) (lf 8560262102494514708488) (lf 843843) (lf 843843)) (node (lf 3260743) (lf 1062957271447371844) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617368583) (lf 900806791725080606) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 7527172396562072010796) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 1130538757407031332) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233580) (lf 7969669061156398088212) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1302671) (lf 864791188510081078) (lf 1302671) (lf 1302671)) (node (lf 4362477609) (lf 105565330604086) (lf 4362477609) (lf 4362477609)) (node (lf 16443482309) (lf 1130531063107223622) (lf 16443482309) (lf 16443482309)) (node (lf 16577896681) (lf 7969741127546529169444) (lf 16577896681) (lf 16577896681))) (node (node (lf 5972877333) (lf 9371720694350722990108) (lf 5972877333) (lf 5972877333)) (node (lf 1405158271735988264) (lf 1130533257969762312) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1728715) (lf 666607517010395144) (lf 1728715) (lf 1728715)) (node (lf 3359007) (lf 1062940778772955174) (lf 3359007) (lf 3359007))) (node (node (lf 125906229469349) (lf 123155906297886) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559293) (lf 1130500273425743892) (lf 17248559293) (lf 17248559293)) (node (lf 8929278100447367282850) (lf 8560027917512914272268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 1098987168514834502) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152082650513412) (lf 900812289282998307) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 90673421238059478307602444) (lf 7084369475098456277038) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772246155) (lf 1130533259983028262) (lf 15772246155) (lf 15772246155)) (node (lf 7449976913) (lf 140747421122580) (lf 7449976913) (lf 7449976913))) (node (node (lf 11879424137) (lf 1008911880586788928) (lf 11879424137) (lf 11879424137)) (node (lf 12148170899) (lf 9371846814931498893376) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 130852286480464) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056435) (lf 7969876235535350530084) (lf 2056435) (lf 2056435))) (node (node (lf 33537050976269) (lf 7896071240443822080028) (lf 33537050976269) (lf 33537050976269)) (node (lf 2056383) (lf 1130500272888872972) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 6125057697579801018376) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 8560181059691454447664) (lf 3309863) (lf 3309863))) (node (node (lf 100617059377319) (lf 95668786282536) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940561512599404548) (lf 1130537656821645332) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443613413) (lf 972854491232206860) (lf 16443613413) (lf 16443613413)) (node (lf 3195253) (lf 1062977062656868432) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 90119) (lf 3211639) (lf 140753326932048) (lf 90119)) (node (lf 100617059360903) (lf 98967321215016) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369609413) (lf 747682760361295894) (lf 15369609413) (lf 15369609413)) (node (lf 15369543845) (lf 8707836057283482812428) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261111941) (lf 963877533915988008) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915460010125) (lf 100067235512366) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 1130538757541249062) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315726417) (lf 9076861015148939018260) (lf 7315726417) (lf 7315726417))) (node (node (lf 1543675923) (lf 918844286085726280) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 117660629778496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415303) (lf 17181139024) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544365527102) (lf 891802891542118436) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10537312397) (lf 112160655638556) (lf 10537312397) (lf 10537312397)) (node (lf 2056363) (lf 85221547048972) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 1153011673687425032) (lf 8523603999) (lf 8523603999)) (node (lf 3359023) (lf 1044931877553176624) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 774708756574732316) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 7896125290236420390952) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 1130534358420930582) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8781388847497343172622) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246859) (lf 11544059948) (lf 10537246859) (lf 10537246859)) (node (lf 34637770711055) (lf 7084369478396991160372) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966907023) (lf 1098975076504469552) (lf 14966907023) (lf 14966907023)) (node (lf 2007283) (lf 8707655918795945803798) (lf 2007283) (lf 2007283))) (node (node (lf 10537312389) (lf 14362894422) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 139653010145376) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 1071984265065775208) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 8707908128071660404772) (lf 3219847) (lf 3219847))) (node (node (lf 15100797085) (lf 7527055295275178770462) (lf 15100797085) (lf 15100797085)) (node (lf 864795044384964764) (lf 747682759824424974) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1585320401323098192) (lf 882780299124572168) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522881) (lf 1153052358302613552) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 1144000075715338268) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402121) (lf 98967589650476) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 972867689868099620) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 972855590743834638) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 819754099167117364) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8781505959783715618958) (lf 7896125296833490157620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728659) (lf 1071964473856475204) (lf 1728659) (lf 1728659)) (node (lf 16577781975) (lf 8560262110191096102934) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532423) (lf 92369446043676) (lf 118208171532423) (lf 118208171532423)) (node (lf 1107989974220062870) (lf 882790748243132424) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778267) (lf 140754334629998) (lf 778267) (lf 778267)) (node (lf 3244301) (lf 7305793449980110340134) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 105563719991326) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 1071941932995690510) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1153051256106614792) (lf 1990885) (lf 1990885)) (node (lf 3178833) (lf 8707836088069808390212) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 117659287601196) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258756) (lf 882796796832153638) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 738671708118220820) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 963877534855512118) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783081) (lf 112162400469046) (lf 106114751783081) (lf 106114751783081)) (node (lf 990910679371776148) (lf 1130537660177088582) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17248985321) (lf 7231916400593078714404) (lf 17248985321) (lf 17248985321))) (node (node (lf 5972860937) (lf 7895990175650529263644) (lf 5972860937) (lf 5972860937)) (node (lf 1007679) (lf 1130538755527983112) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 1153002877594271752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522847) (lf 1153040263003439142) (lf 3522847) (lf 3522847))) (node (node (lf 8412490009117514285188) (lf 7379472340983537303592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 614467) (lf 85222083919892) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 792710505600253964) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 8781623065464292442182) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 8781713147352444665944) (lf 1204357)) (node (lf 8486285992611741450374) (lf 7527091329569755938856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 1130511268676403222) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 6051198666989325418510) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 1144021519011135528) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 105564793733166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 891809493645049904) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657385143260282928) (lf 7305649325995941199894) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12013723795) (lf 13423108168) (lf 12013723795) (lf 12013723795)) (node (lf 7852171285) (lf 139650862661696) (lf 7852171285) (lf 7852171285)) (node (lf 118211661586583) (lf 1062968269717995608) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358756543) (lf 1153030367264423972) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 121506572181645) (lf 139648446742556) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575925) (lf 1044920335097200652) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 747672310303211528) (lf 1827031) (lf 1827031)) (node (lf 3178809) (lf 1107982273275887664) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630585349) (lf 819740898585133084) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 123156577386536) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 140747891458070) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 7231916388498450808846) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537246853) (lf 878301994572759086) (lf 10537246853) (lf 10537246853)) (node (lf 97318524477583) (lf 8264961099116549947444) (lf 97318524477583) (lf 97318524477583)) (node (lf 122059348295822) (lf 140749300785200) (lf 122059348295822) (lf 122059348295822)) (node (lf 16443547829) (lf 7305793441184017317910) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 17046986878) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 698136016694919176) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549291054346977352) (lf 1108013062084804712) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3326211) (lf 1153049058962374692) (lf 3326211) (lf 3326211))) (node (node (lf 1843357) (lf 7527082316872943042590) (lf 1843357) (lf 1843357)) (node (lf 4362592287) (lf 882790748645785614) (lf 4362592287) (lf 4362592287)) (node (lf 17248821469) (lf 891787498379329544) (lf 17248821469) (lf 17248821469)) (node (lf 3227973) (lf 8560181070686570725444) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 783715955963707422) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289417) (lf 100067101294636) (lf 128104984289417) (lf 128104984289417)) (node (lf 57730333745161) (lf 1044925281758674980) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 8560262105793049591822) (lf 16040943787) (lf 16040943787))) (node (node (lf 1215997190170861574) (lf 963877534721294388) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 35737416622125) (lf 117659824472116) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443400389) (lf 140750642962500) (lf 16443400389) (lf 16443400389)) (node (lf 140204310421687) (lf 1153049058022850582) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963857191810515078) (lf 6715389547731715719196) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 450613) (lf 85221278613512) (lf 450613) (lf 450613)) (node (lf 1810635) (lf 140754334695542) (lf 1810635) (lf 1810635)) (node (lf 3244303) (lf 8707745999584586399782) (lf 3244303) (lf 3244303))) (node (node (lf 88255274378863047984037892) (lf 109961766567966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 698140415546802196) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 6051207673089068548108) (lf 1990887) (lf 1990887)) (node (lf 3490135) (lf 8781695121958818873412) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10134610055) (lf 774711505823563816) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258696) (lf 91269867634726) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943791) (lf 7969786154746709934100) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722761) (lf 12215148598) (lf 9597722761) (lf 9597722761)) (node (lf 11879686313) (lf 9371909859828724056118) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854576788) (lf 140754334302278) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 140753999134952) (lf 8560081973902582349860) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 237595) (lf 9371756723147742019612) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 698139315498287116) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 7231799291609604079624) (lf 6241755165) (lf 6241755165)) (node (lf 3260709) (lf 882802289357127728) (lf 3260709) (lf 3260709))) (node (node (lf 30239724216359) (lf 94569274638376) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 1044920335634071572) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 7969876222341210996748) (lf 7852564549) (lf 7852564549)) (node (lf 3211625) (lf 1153055658313941062) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1153055659521900632) (lf 1204359)) (node (lf 26940786663461) (lf 7896071247040891846696) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821732469624815622) (lf 137998776270870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 8781325797102559870990) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 819749701120606252) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 9371846805035894243374) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990904631520952460) (lf 972874286937866288) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 8781388851895389683734) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946329107) (lf 963882483530252364) (lf 1946329107) (lf 1946329107)) (node (lf 134702859460757) (lf 123158724870216) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 1098997066737025112) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099197104318) (lf 1071946878650286116) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960982613777399822) (lf 7527028273677414498334) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 1071941932861472780) (lf 4094074909) (lf 4094074909)) (node (lf 1826975) (lf 7231916385199915925512) (lf 1826975) (lf 1826975)) (node (lf 3391803) (lf 9076770958549554233392) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 900809546141335580) (lf 2483200005) (lf 2483200005)) (node (lf 7046832169) (lf 7379481350381815316524) (lf 7046832169) (lf 7046832169)) (node (lf 57730333745223) (lf 792723704772952100) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257865) (lf 7305793436785970806798) (lf 15638257865) (lf 15638257865))) (node (node (lf 13758603405) (lf 900827139535339566) (lf 13758603405) (lf 13758603405)) (node (lf 131403384971431) (lf 7896071253637961613364) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770662473870) (lf 107762542051396) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826975031351) (lf 8707745990788493377558) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838921751) (lf 7084261378811794538524) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 698140414741495816) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509769) (lf 1130534364192292972) (lf 123709622509769) (lf 123709622509769)) (node (lf 3514795) (lf 7305703377987562766374) (lf 3514795) (lf 3514795))) (node (node (lf 319523) (lf 7084369466302363254814) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 85221681266702) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 972852292208951304) (lf 942181) (lf 942181)) (node (lf 3162439) (lf 1153030369411907652) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 878301993499017246) (lf 2617319431) (lf 2617319431)) (node (lf 1044928033423917192) (lf 7896071249239915102252) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 110514274869385) (lf 1071946881670430756) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 1153051256509267982) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222791) (lf 12080930868) (lf 11745222791) (lf 11745222791)) (node (lf 35737416605737) (lf 7527136373262611120182) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443449541) (lf 972886381565771846) (lf 16443449541) (lf 16443449541)) (node (lf 135805189939383) (lf 7231871364596804927524) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7896026205551422750854) (lf 7895981168451274506268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532533) (lf 1044920334828765192) (lf 532533) (lf 532533)) (node (lf 1827019) (lf 5534689829625983565832) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 1153030367398641702) (lf 3473693) (lf 3473693))) (node (node (lf 95119098552453) (lf 8265105202209998159902) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 747682760227078164) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 7305649320498383061004) (lf 1925315) (lf 1925315)) (node (lf 3391835) (lf 972886377069412422) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355901063) (lf 810740302842593320) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 8264952088618760306734) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 1044926383417786406) (lf 13758980235) (lf 13758980235)) (node (lf 17114718383) (lf 1153030366190682132) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879440521) (lf 918839888039215168) (lf 11879440521) (lf 11879440521)) (node (lf 1466419) (lf 7527172407557188288576) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 138004279394384) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753864818904) (lf 1153018272636338212) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1269907) (lf 9371765730346996776988) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 747682759690207244) (lf 1564851) (lf 1564851)) (node (lf 1810589) (lf 8559964864919107715080) (lf 1810589) (lf 1810589)) (node (lf 3211559) (lf 1153029268558086192) (lf 3211559) (lf 3211559))) (node (node (lf 88859811084653856798556166) (lf 7379481348182792060968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953832472922519257092) (lf 1071941933398343700) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443580645) (lf 7969885229540465754124) (lf 16443580645) (lf 16443580645)) (node (lf 3375473) (lf 1098997064119550032) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 9076897092324469669996) (lf 1335435)) (node (lf 3288670247) (lf 7896107275837910876200) (lf 3288670247) (lf 3288670247)) (node (lf 127008023060679) (lf 1130531059885998102) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 7305649321597894688782) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217674757) (lf 918828892922937388) (lf 42334217674757) (lf 42334217674757)) (node (lf 61026184060967) (lf 117659421818926) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040681671) (lf 1062946279485440048) (lf 16040681671) (lf 16040681671)) (node (lf 204517015437412) (lf 8781397859094644441110) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 99516339626131) (lf 13691805772) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675319574676) (lf 139651667968076) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076770979996205891734) (lf 140751985139800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248821441) (lf 8560262117887677497380) (lf 17248821441) (lf 17248821441))) (node (node (lf 122606218043535) (lf 7527046288075924013086) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559197) (lf 698140415144149006) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517712) (lf 8560081958509419560968) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375425) (lf 8781713125362212110384) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 1008895937198424092) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 95669054717996) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 891802896575283236) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638012073) (lf 8707745986390446866446) (lf 15638012073) (lf 15638012073))) (node (node (lf 112711552966797) (lf 11678277678) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 7527172400960118521908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223433) (lf 1044942876092203076) (lf 6510223433) (lf 6510223433)) (node (lf 16577880247) (lf 1153030366324899862) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615985488019) (lf 9371657643955939688476) (lf 100615985488019) (lf 100615985488019)) (node (lf 855784546461073558) (lf 747682759421771784) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777865) (lf 1130538762238869612) (lf 1777865) (lf 1777865)) (node (lf 3211529) (lf 8707655927592038826022) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 100066161770526) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 1044920335231418382) (lf 12953575607) (lf 12953575607)) (node (lf 843811) (lf 8707836055084459556872) (lf 843811) (lf 843811)) (node (lf 3293511) (lf 1098986069003206724) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 918821190502998046) (lf 4764852231) (lf 4764852231)) (node (lf 3154485291) (lf 109962706092076) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 140748495478820) (lf 128107668906181) (lf 128107668906181)) (node (lf 1067481769849749676) (lf 1153003977911222292) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1433743) (lf 878307492667850806) (lf 1433743) (lf 1433743)) (node (lf 11215908654132681343016) (lf 7896107283534492270646) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832672917) (lf 1062958374113345606) (lf 14832672917) (lf 14832672917)) (node (lf 16577896665) (lf 8560036937906308562980) (lf 16577896665) (lf 16577896665))) (node (node (lf 188425) (lf 6641611578635998052380) (lf 188425) (lf 188425)) (node (lf 516157) (lf 1071941932593037320) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 7969660047360073564168) (lf 2056403) (lf 2056403)) (node (lf 3408159) (lf 1071947978161913894) (lf 3408159) (lf 3408159))) (node (node (lf 125905424130181) (lf 139648580960286) (lf 125905424130181) (lf 125905424130181)) (node (lf 17248559281) (lf 882790749048438804) (lf 17248559281) (lf 17248559281)) (node (lf 1876069) (lf 9076536751577721241612) (lf 1876069) (lf 1876069)) (node (lf 3375457) (lf 1107994367903793222) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11342520455) (lf 900812295390167080) (lf 11342520455) (lf 11342520455)) (node (lf 95119232770189) (lf 7379517380278345973806) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1071947981182058534) (lf 1679437) (lf 1679437)) (node (lf 7449976881) (lf 8560262109091584475156) (lf 7449976881) (lf 7449976881))) (node (node (lf 1450125) (lf 12886237248) (lf 1450125) (lf 1450125)) (node (lf 16308936883) (lf 7896125303430559924288) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 138004682096720) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 8560172045895129923620) (lf 2056427) (lf 2056427))) (node (node (lf 10478020865789331144716) (lf 105563585773596) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1466539) (lf 882790748511567884) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 6493992579054663139336) (lf 8523620447) (lf 8523620447)) (node (lf 3326247) (lf 8707755012281399296048) (lf 3326247) (lf 3326247))) (node (node (lf 96218610196615) (lf 6715425583125804515368) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758963909) (lf 1130538756333289492) (lf 13758963909) (lf 13758963909)) (node (lf 15906676933) (lf 1044912086343876620) (lf 15906676933) (lf 15906676933)) (node (lf 3277173) (lf 1071984262045827152) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 548871) (lf 3252619) (lf 140753863868496) (lf 548871)) (node (lf 127005875364007) (lf 9371756729744811786280) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758931077) (lf 1130494776001740822) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 1153040261258608652) (lf 1892455) (lf 1892455))) (node (node (lf 13490266249) (lf 1008898686447255592) (lf 13490266249) (lf 13490266249)) (node (lf 130304812884133) (lf 7379562416274619760686) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 140754334040102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315726385) (lf 6125057705276382412822) (lf 7315726385) (lf 7315726385))) (node (node (lf 10134659219) (lf 918844288233209928) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 9371909865326282195008) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 17181925456) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457101795695841518534718) (lf 7969885242734605287460) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684861589) (lf 9371864809538799108124) (lf 12684861589) (lf 12684861589)) (node (lf 2056347) (lf 137998105182220) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 6494001586253917896712) (lf 15101321431) (lf 15101321431)) (node (lf 3408175) (lf 1062946276331094064) (lf 3408175) (lf 3408175)))) (node (node (node (lf 872488965) (lf 878297595318222876) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 112161460944936) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 1130537656955863062) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 9002749776382260445198) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988683) (lf 11543273516) (lf 11610988683) (lf 11610988683)) (node (lf 61026049777679) (lf 7379517383576880857140) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 1130537658700693552) (lf 16040648847) (lf 16040648847)) (node (lf 16443662517) (lf 8781442895090918227990) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147990677) (lf 15033720928) (lf 12147990677) (lf 12147990677)) (node (lf 3691307031) (lf 96767426125872) (lf 3691307031) (lf 3691307031)) (node (lf 6510288983) (lf 1130534363923857512) (lf 6510288983) (lf 6510288983)) (node (lf 3227907) (lf 8781695104366632828964) (lf 3227907) (lf 3227907))) (node (node (lf 1581215) (lf 7895990176750040891422) (lf 1581215) (lf 1581215)) (node (lf 1564735) (lf 1130494775464869902) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 7969876220142187741192) (lf 15101321433) (lf 15101321433)) (node (lf 3547567) (lf 1153055656837546032) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 756694358199435294) (lf 13221601413) (lf 13221601413)) (node (lf 97318121808009) (lf 7379517379178834346028) (lf 97318121808009) (lf 97318121808009)) (node (lf 57730333810761) (lf 1130522264732368932) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726091) (lf 1044913185855504398) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215988393071165446) (lf 864790095440904244) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8781505959233624260750) (lf 8265060178308352278580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 1130534361507938372) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 8707836062781040951318) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782210711) (lf 9371702679952213475356) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 1130511267736879112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 1130538762775740532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293453) (lf 882796791798988838) (lf 3293453) (lf 3293453))) (node (node (lf 24741763391493) (lf 9371810767442782191646) (lf 24741763391493) (lf 24741763391493)) (node (lf 12819292319) (lf 1130534357884059662) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 1153055654153191432) (lf 1876163) (lf 1876163)) (node (lf 3211601) (lf 9002983993249698086980) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 10603749406) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 9371909854331165917228) (lf 15772016811) (lf 15772016811)) (node (lf 972888033719779464) (lf 1130511269750145062) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8523735087) (lf 7969732111551181389844) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671480967) (lf 1008906383028650038) (lf 10671480967) (lf 10671480967)) (node (lf 11879702697) (lf 9371864823832450269238) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854691476) (lf 1107994370387132486) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17248985305) (lf 7305703376888051138596) (lf 17248985305) (lf 17248985305))) (node (node (lf 729109) (lf 95667980976156) (lf 729109) (lf 729109)) (node (lf 417835) (lf 140747891343368) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 6051207670890045292552) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 9076861025044543668262) (lf 3178789) (lf 3178789))) (node (node (lf 8412526037914533249156) (lf 7527046293573482151976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 137998642053140) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 7969786150348663422988) (lf 7852630117) (lf 7852630117)) (node (lf 3539297) (lf 1153040265150922822) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 9076861052532334362712) (lf 1335429)) (node (lf 8486322021408760414342) (lf 7896026211044618059816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504451858498) (lf 891797948437413910) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927751) (lf 6051207674188580175886) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 9371810776238875213870) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 1130512369932877872) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385142991847472) (lf 738672807629848598) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14161207443) (lf 13422362691) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 112163608428616) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 1130533263338471512) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099734106334) (lf 972867685371740196) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8117414155484147122316) (lf 6641584558137745408030) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 1130531059214909452) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 7969741112153366380552) (lf 17114587351) (lf 17114587351)) (node (lf 3211577) (lf 140749300170800) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1409392645) (lf 864780749122306076) (lf 1409392645) (lf 1409392645)) (node (lf 2751766537) (lf 9371954888128416448552) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852103) (lf 140754333909014) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 792711605111881742) (lf 1908841) (lf 1908841))) (node (node (lf 11610988677) (lf 864786796906020910) (lf 11610988677) (lf 11610988677)) (node (lf 131403519221927) (lf 100067638165556) (lf 131403519221927) (lf 131403519221927)) (node (lf 130855441318030) (lf 140754334122032) (lf 130855441318030) (lf 130855441318030)) (node (lf 2007221) (lf 882787995705966614) (lf 2007221) (lf 2007221))) (node (node (lf 2080563219) (lf 17046683715) (lf 2080563219) (lf 2080563219)) (node (lf 65424633258007) (lf 1130481580922486792) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101272279) (lf 1130538761970434152) (lf 15101272279) (lf 15101272279)) (node (lf 3350935) (lf 9076861023945032040484) (lf 3350935) (lf 3350935))) (node (node (lf 1843393) (lf 7896017198347805163550) (lf 1843393) (lf 1843393)) (node (lf 8523358271) (lf 1130511268139532302) (lf 8523358271) (lf 8523358271)) (node (lf 17248821465) (lf 7969885227341442498568) (lf 17248821465) (lf 17248821465)) (node (lf 3260741) (lf 8707755023276515573828) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 810737553727979550) (lf 1105927) (lf 1105927)) (node (lf 792726454291169416) (lf 9371765739143089799212) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135754527527676485877828) (lf 1130531060825522212) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1941613) (lf 8707836058382994440206) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 1008905283517022260) (lf 10671480971) (lf 10671480971)) (node (lf 3288719405) (lf 9371909858729212428340) (lf 3288719405) (lf 3288719405)) (node (lf 14161584277) (lf 140754334285892) (lf 14161584277) (lf 14161584277)) (node (lf 140204310323415) (lf 9076861016248450646038) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386419851410) (lf 7084324429206577840156) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362526761) (lf 137997836746760) (lf 4362526761) (lf 4362526761)) (node (lf 2056413) (lf 1152998479547695112) (lf 2056413) (lf 2056413)) (node (lf 3326223) (lf 1153029267886997542) (lf 3326223) (lf 3326223))) (node (node (lf 88255274414891845003001860) (lf 9371846796239801221150) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 1130485979774369812) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 6125057699778824273932) (lf 1892547) (lf 1892547)) (node (lf 3211609) (lf 9003074065242245660740) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11208351879) (lf 878296496611885096) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 7084360467899201519662) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296242312) (lf 137999850012710) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 17114718439) (lf 1153018271562596372) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171597) (lf 12214362166) (lf 1171597) (lf 1171597)) (node (lf 12953460909) (lf 123157516910646) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 118757658394704) (lf 1761367) (lf 1761367)) (node (lf 140753999134936) (lf 8707655926492527198244) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 253979) (lf 7084369465202851627036) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 698140415009931276) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 7305586267904576503816) (lf 1843421) (lf 1843421)) (node (lf 3309861) (lf 7969876242132420296752) (lf 3309861) (lf 3309861))) (node (node (lf 30239321546759) (lf 9371720700947792756776) (lf 30239321546759) (lf 30239321546759)) (node (lf 1728707) (lf 1130531059751780372) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 8560172032700990390284) (lf 7852564517) (lf 7852564517)) (node (lf 3309929) (lf 1044953867785797712) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 8781713156148537688168) (lf 1335431)) (node (lf 2751782949) (lf 8265006128515753967656) (lf 2751782949) (lf 2751782949)) (node (lf 12027736550504384708614) (lf 972862741730230294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 6125057700878335901710) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 864785697394393132) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 112161863598126) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 1130522265537675312) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880243) (lf 1153011674626949142) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465171) (lf 1008918477656555596) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 139651399532616) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 1130537661385048152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9408965512754617893054) (lf 1098968476817162276) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671546511) (lf 92369580261406) (lf 10671546511) (lf 10671546511)) (node (lf 4094009373) (lf 1130534357749841932) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 7305703361494888349704) (lf 17114587295) (lf 17114587295)) (node (lf 3473723) (lf 1153040263674527792) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 900805692213452828) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 7527055302971760164908) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166964745) (lf 1130500274499485732) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257833) (lf 882783597659455502) (lf 15638257833) (lf 15638257833))) (node (node (lf 13758734477) (lf 918829992434565166) (lf 13758734477) (lf 13758734477)) (node (lf 105015105872015) (lf 8265006135112823734324) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395977) (lf 138001863278660) (lf 53331750395977) (lf 53331750395977)) (node (lf 13798700558169410289718) (lf 1153029266813255702) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30238650327059) (lf 7526983236581629083676) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015642742935) (lf 1130485978969063432) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 1099008061853302892) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 792724799251415078) (lf 3547567) (lf 3547567))) (node (node (lf 352291) (lf 7379517371482252951582) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 137998239399950) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 1044909887320621064) (lf 827427) (lf 827427)) (node (lf 3211591) (lf 972885277557784644) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 864777994370547742) (lf 4764803079) (lf 4764803079)) (node (lf 1044931881915957384) (lf 8265006130714777223212) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107668906183) (lf 1130534359360454692) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307497500845) (lf 6493929535256949604372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171591) (lf 12080144436) (lf 1171591) (lf 1171591)) (node (lf 3288703017) (lf 7896071254737473241142) (lf 3288703017) (lf 3288703017)) (node (lf 14564237461) (lf 1130522267014070342) (lf 14564237461) (lf 14564237461)) (node (lf 9372058511608756486326) (lf 7305658340891777351716) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1543675913) (lf 8264916049926136627228) (lf 1543675913) (lf 1543675913)) (node (lf 434217) (lf 1130531058946473992) (lf 434217) (lf 434217)) (node (lf 2056415) (lf 6493920521460625080328) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 972868784883367974) (lf 3490077) (lf 3490077))) (node (node (lf 125905692598437) (lf 117658348077086) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744817) (lf 1130494775867523092) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925283) (lf 738667310071709708) (lf 1925283) (lf 1925283)) (node (lf 3490139) (lf 1044943972181082182) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13356032135) (lf 819747502097350696) (lf 13356032135) (lf 13356032135)) (node (lf 90673421184014633310388236) (lf 98967723868206) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1925323) (lf 1130531060959739942) (lf 1925323) (lf 1925323)) (node (lf 1144045712696983726) (lf 972858889278717972) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1450127) (lf 963875879145439267) (lf 1450127) (lf 1450127)) (node (lf 3691421747) (lf 7896107289032050409536) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907527) (lf 129752774836304) (lf 65427317907527) (lf 65427317907527)) (node (lf 1040507) (lf 7305793448880598712356) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 7379562406379015110684) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 1130494775330652172) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 8707538817509052563464) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 891809488611885104) (lf 3227943) (lf 3227943))) (node (node (lf 88859811120682653817520134) (lf 7527055300772736909352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 1130534358286712852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 8707754992490189996044) (lf 15638241477) (lf 15638241477)) (node (lf 3457393) (lf 1108004263508508752) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335443) (lf 734173611149213724) (lf 1153056760375722092) (lf 1335443)) (node (lf 26940786663433) (lf 8265042157312772997160) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503909063) (lf 1062934734277804054) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 738668409583337486) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 918841537910636588) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994319) (lf 9371909855430677545006) (lf 34637904994319) (lf 34637904994319)) (node (lf 13624729743) (lf 1130533260654116912) (lf 13624729743) (lf 13624729743)) (node (lf 204517015437364) (lf 1153012774138593302) (lf 204517015437364) (lf 204517015437364))) (node (node (lf 10537312403) (lf 1008923970718318659) (lf 10537312403) (lf 10537312403)) (node (lf 1098977826827436180) (lf 123159664394326) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061472918) (lf 140754334449752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304291655872) (lf 8707836070477622345764) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 8191210140077751713934) (lf 7895981169550786134046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 1130485979371716622) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 8707655911099364409352) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408193) (lf 9003074054247129382960) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 10940022812) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 7084360466799689891884) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 1130512369127571492) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 891790796914212878) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7527046286980775231620) (lf 11677491246) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 7896107282434980642868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513262256791060552) (lf 1130531062973005892) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114783975) (lf 972859988790345750) (lf 17114783975) (lf 17114783975))) (node (node (lf 118208171532435) (lf 6346436651858344083484) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107989974220161190) (lf 1130494775062216712) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778333) (lf 140754334613612) (lf 778333) (lf 778333)) (node (lf 3293449) (lf 9002803832771928522790) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 9371765731446508404766) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 1130531059349127182) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 8781623031379431981064) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342663) (lf 1107993268392165444) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 918841536971112478) (lf 2617434119) (lf 2617434119)) (node (lf 11745468587) (lf 9371846803936382615596) (lf 11745468587) (lf 11745468587)) (node (lf 119310502109321) (lf 140754334023716) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307833036972) (lf 6125057704176870785044) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 96217938911371) (lf 900819991971561526) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524526761) (lf 109963377180726) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443482261) (lf 1130533262130511942) (lf 16443482261) (lf 16443482261)) (node (lf 17249001705) (lf 8707610890496253411364) (lf 17249001705) (lf 17249001705))) (node (node (lf 5972877321) (lf 6715398554930970476572) (lf 5972877321) (lf 5972877321)) (node (lf 499755) (lf 1130534357481406472) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 8559955857719852957704) (lf 1728667) (lf 1728667)) (node (lf 3440927) (lf 140748629082150) (lf 3440927) (lf 3440927))) (node (node (lf 99517413499013) (lf 6420241649148895789096) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151792) (lf 1130511268542185492) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315726437) (lf 1153011673955860492) (lf 7315726437) (lf 7315726437)) (node (lf 3408225) (lf 140750776565830) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13490004103) (lf 900827139132686376) (lf 13490004103) (lf 13490004103)) (node (lf 130303739125925) (lf 7527091332868290822190) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 1130534359494672422) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944145) (lf 8707836061681529323540) (lf 7449944145) (lf 7449944145))) (node (node (lf 1450121) (lf 12885450816) (lf 1450121) (lf 1450121)) (node (lf 12282388627) (lf 112163071557696) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 134150821412944) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089087) (lf 8707745998485074772004) (lf 2089087) (lf 2089087))) (node (node (lf 10478164980977407000588) (lf 9371810766343270563868) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466523) (lf 1130511268005314572) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 738665111048454152) (lf 6510338079) (lf 6510338079)) (node (lf 3375405) (lf 9076689893756261417008) (lf 3375405) (lf 3375405))) (node (node (lf 127005338443943) (lf 7379508369780556333096) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 140754333892628) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 1062926485121794060) (lf 15906676901) (lf 15906676901)) (node (lf 3309941) (lf 1108013059601662032) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277175) (lf 8707908156658962727000) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 7084369471799921393704) (lf 127005875298439) (lf 127005875298439)) (node (lf 15369543813) (lf 792718756635082774) (lf 15369543813) (lf 15369543813)) (node (lf 7986815079) (lf 9076861010750892507148) (lf 7986815079) (lf 7986815079))) (node (node (lf 900812293645844612) (lf 11275624488) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130303739076749) (lf 7896071250339426730030) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 882802294390292528) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315529777) (lf 6493992586751244533782) (lf 7315529777) (lf 7315529777))) (node (node (lf 12013707411) (lf 963880277192015907) (lf 12013707411) (lf 12013707411)) (node (lf 3557072917) (lf 123158187999296) (lf 3557072917) (lf 3557072917)) (node (lf 135804250415255) (lf 1044953871208480856) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953199) (lf 8560181053094384680996) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14832345237) (lf 117658213859356) (lf 14832345237) (lf 14832345237)) (node (lf 9224227824150015983770) (lf 972862741059141644) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 7231871349203642138632) (lf 1843423) (lf 1843423)) (node (lf 3457327) (lf 1071953475720052784) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 810733699330375708) (lf 1409359877) (lf 1409359877)) (node (lf 3288670245) (lf 117659019165736) (lf 3288670245) (lf 3288670245)) (node (lf 48933166964805) (lf 1107970730551590934) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 9076536752677232869390) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472331) (lf 878300895061114926) (lf 13758472331) (lf 13758472331)) (node (lf 91277957943850287122169894) (lf 7527091336166825705524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040845455) (lf 1107982275759226928) (lf 16040845455) (lf 16040845455)) (node (lf 16443662517) (lf 9076590800270807924758) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147925125) (lf 15033172035) (lf 12147925125) (lf 12147925125)) (node (lf 7986405415) (lf 129752774959212) (lf 7986405415) (lf 7986405415)) (node (lf 5973401673) (lf 1099005862830047336) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 9003056033251550101540) (lf 3293443) (lf 3293443))) (node (node (lf 1843359) (lf 95668115193886) (lf 1843359) (lf 1843359)) (node (lf 4362592311) (lf 792718756098211854) (lf 4362592311) (lf 4362592311)) (node (lf 17248821471) (lf 8560172030501967134728) (lf 17248821471) (lf 17248821471)) (node (lf 3178821) (lf 891820483728162884) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 878294296917508126) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289445) (lf 7896026213243641315372) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933703852041) (lf 1044925280483049499) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726059) (lf 1062927584633421838) (lf 15906726059) (lf 15906726059))) (node (node (lf 1215997189164187654) (lf 878307492533633076) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1450033) (lf 112162266251316) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1130537660042870852) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 8781623039076013375510) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145159) (lf 6420241642551826022428) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362526773) (lf 891797947497889800) (lf 4362526773) (lf 4362526773)) (node (lf 1827037) (lf 140753864188020) (lf 1827037) (lf 1827037)) (node (lf 3162383) (lf 7969876236634862157862) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 7527172388865490616350) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 1130538755930636302) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 6051171644292049518604) (lf 1876131) (lf 1876131)) (node (lf 3244369) (lf 9076770969544670511172) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 11208302727) (lf 11208302727)) (node (lf 15771984011) (lf 123156845821996) (lf 15771984011) (lf 15771984011)) (node (lf 1044945627757707400) (lf 891803996086911014) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718443) (lf 8560027921910960783380) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745222791) (lf 1008906378532118582) (lf 11745222791) (lf 11745222791)) (node (lf 12953460911) (lf 8265105215404137693238) (lf 12953460911) (lf 12953460911)) (node (lf 1098997070428668052) (lf 1130538759688732742) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16443580633) (lf 792723699739787300) (lf 16443580633) (lf 16443580633))) (node (node (lf 729097) (lf 9371729701549977747484) (lf 729097) (lf 729097)) (node (lf 94905178124558540946620442) (lf 140754333794312) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 6124994647185017716744) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 1153051258119880742) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 7895981175048344272936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 972862741596012564) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1153018271025725452) (lf 7315693637) (lf 7315693637)) (node (lf 3342691) (lf 9076861042636729712710) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1153051261475323992) (lf 1597573)) (node (lf 8486322024707295297670) (lf 8264961092519480180776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664485213765386246) (lf 1130512368188047382) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927719) (lf 6124994650483552600078) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 878297596391964716) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 7527172397661583638574) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 96767425773616) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 7969732112650693017622) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 9371864833728054919240) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 1071975468972752984) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099734106302) (lf 1044925280483409956) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302559) (lf 7084306415907579953182) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 1062934733606715404) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 8560036922513145774088) (lf 14967038111) (lf 14967038111)) (node (lf 3277113) (lf 8560262124484747264048) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483134469) (lf 864776894858919964) (lf 2483134469) (lf 2483134469)) (node (lf 7046766629) (lf 139649252048936) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874311) (lf 747687708499165220) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047028777) (lf 7969786151448175050766) (lf 7047028777) (lf 7047028777))) (node (node (lf 13758472325) (lf 878307492130979886) (lf 13758472325) (lf 13758472325)) (node (lf 131404458762415) (lf 9371765743541136310324) (lf 131404458762415) (lf 131404458762415)) (node (lf 130856783528078) (lf 891820488761327684) (lf 130856783528078) (lf 130856783528078)) (node (lf 16443547829) (lf 7969876227838769135638) (lf 16443547829) (lf 16443547829))) (node (node (lf 3691241495) (lf 17047249022) (lf 3691241495) (lf 3691241495)) (node (lf 65424633159703) (lf 698139315229851656) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 140754334580840) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 1153051257985663012) (lf 3449251) (lf 3449251))) (node (node (lf 123158188507292) (lf 98966650126366) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309039) (lf 891797947900542990) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 8560181037701221892104) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293509) (lf 9002902928456405270596) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 878300893987373086) (lf 1006706695) (lf 1006706695)) (node (lf 1044931881915957412) (lf 7379562415175108132908) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 119310502125765) (lf 1062939682415673380) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693613) (lf 1153040261392826382) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745222795) (lf 1008905279020490804) (lf 11745222795) (lf 11745222795)) (node (lf 3288719401) (lf 123157382692916) (lf 3288719401) (lf 3288719401)) (node (lf 16443400341) (lf 108862053679174) (lf 16443400341) (lf 16443400341)) (node (lf 140204310323383) (lf 1153051257046138902) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870385950048390) (lf 7379472334386467536924) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532535) (lf 972862740790706184) (lf 532535) (lf 532535)) (node (lf 1810587) (lf 7231763262812585050120) (lf 1810587) (lf 1810587)) (node (lf 3375389) (lf 891803991053746214) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414894044026257412) (lf 112160789856286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9371810785588483047582) (lf 738675560972320788) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892515) (lf 6493992581253686394892) (lf 1892515) (lf 1892515)) (node (lf 3277145) (lf 9076861041537218084932) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13355835527) (lf 783718705078321192) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416805) (lf 7527082325669036064814) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679563) (lf 972868789379727398) (lf 1679563) (lf 1679563)) (node (lf 140203773452463) (lf 882786896194338836) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879440525) (lf 1144014371850010678) (lf 11879440525) (lf 11879440525)) (node (lf 12953460905) (lf 9371954895824997842998) (lf 12953460905) (lf 12953460905)) (node (lf 65426915254343) (lf 138003205521488) (lf 65426915254343) (lf 65426915254343)) (node (lf 135256306680024) (lf 8781442902787499622436) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1286299) (lf 7527091322972686172188) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 738675560435449868) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 675614716265152520) (lf 15101305037) (lf 15101305037)) (node (lf 3326245) (lf 8560172052492199690288) (lf 3326245) (lf 3326245))) (node (node (lf 88858040197222780681601030) (lf 6641611585233067819048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 1062934734143586324) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 8707745985290935238668) (lf 6778560549) (lf 6778560549)) (node (lf 3342697) (lf 1062968266563715152) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 9076861061328427384936) (lf 1597575)) (node (lf 22542605918217) (lf 105564391079976) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430052551) (lf 1130522263792844822) (lf 14430052551) (lf 14430052551)) (node (lf 16040927463) (lf 6493992582353198022670) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 900814494413422636) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 9371864819434403758126) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 1044931880975925296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 6494001593950499291158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3557007381) (lf 13691543628) (lf 3557007381) (lf 3557007381)) (node (lf 846776247694688404) (lf 117661435084876) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8191327264458147414166) (lf 1108004265991782488) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249067233) (lf 1107975676206120996) (lf 17249067233) (lf 17249067233))) (node (node (lf 12819095703) (lf 6715389548831227346974) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 1130537656284774412) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 792708306576998408) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 8707908134668730171440) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 918820090991370268) (lf 4630814725) (lf 4630814725)) (node (lf 7046766601) (lf 7895990184446622285868) (lf 7046766601) (lf 7046766601)) (node (lf 57729259986953) (lf 882795697320525860) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 7969876223440722624526) (lf 15638241481) (lf 15638241481))) (node (node (lf 95118293049477) (lf 918841538044854318) (lf 95118293049477) (lf 95118293049477)) (node (lf 131404458746023) (lf 105565196386356) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448841) (lf 972885282054144068) (lf 5436448841) (lf 5436448841)) (node (lf 17114783987) (lf 891795194960723990) (lf 17114783987) (lf 17114783987))) (node (node (lf 47832446984211) (lf 8264852999531353325596) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505322663) (lf 738675560167014408) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272265) (lf 1130537662727225452) (lf 15101272265) (lf 15101272265)) (node (lf 3383707) (lf 7969786164642314584102) (lf 3383707) (lf 3383707))) (node (node (lf 417827) (lf 7527091324072197799966) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 972862741193359374) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 140746615816200) (lf 942183) (lf 942183)) (node (lf 3227975) (lf 1044942872669454404) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543626759) (lf 878307491057238046) (lf 1543626759) (lf 1543626759)) (node (lf 1044931881915941000) (lf 105564659515436) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 119310502125705) (lf 1130537657895387172) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307833233612) (lf 675621313334919188) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11745353871) (lf 864791194952532022) (lf 11745353871) (lf 11745353871)) (node (lf 4362477613) (lf 8265006136212335362102) (lf 4362477613) (lf 4362477613)) (node (lf 16443449493) (lf 1044943975603830854) (lf 16443449493) (lf 16443449493)) (node (lf 17249001717) (lf 747687703466000420) (lf 17249001717) (lf 17249001717))) (node (node (lf 188437) (lf 94568469331996) (lf 188437) (lf 188437)) (node (lf 532521) (lf 1062934733338279944) (lf 532521) (lf 532521)) (node (lf 1826971) (lf 7305577260705321746440) (lf 1826971) (lf 1826971)) (node (lf 3522845) (lf 1044926379995037734) (lf 3522845) (lf 3522845))) (node (node (lf 99517145063557) (lf 9371909846634584522782) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248559295) (lf 792718756500865044) (lf 17248559295) (lf 17248559295)) (node (lf 1990819) (lf 7969732107153134878732) (lf 1990819) (lf 1990819)) (node (lf 3539291) (lf 1062958370958999622) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 864783498371137576) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 9371756733043346669614) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 1062940781927301158) (lf 1663115) (lf 1663115)) (node (lf 7449976937) (lf 1044916484390387732) (lf 7449976937) (lf 7449976937))) (node (node (lf 1155209) (lf 963875879145463872) (lf 1155209) (lf 1155209)) (node (lf 12282405043) (lf 109964048269376) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 138004547862608) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089211) (lf 882795692287361060) (lf 2089211) (lf 2089211))) (node (node (lf 1286173) (lf 7527136358968959959068) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 792718755963994124) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 1153003977105915912) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 7969885249331675054128) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120685952352403462) (lf 8264925063722461151272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940559313576148996) (lf 1098963531162615828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 1153030365653811212) (lf 15638241445) (lf 15638241445)) (node (lf 3482023) (lf 140751984590928) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597587) (lf 711654507528044572) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 109962437656616) (lf 57727649128487) (lf 57727649128487)) (node (lf 14430036103) (lf 1130533258909286422) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 7969732108252646506510) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797112474035109892) (lf 1008900885470511148) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 61026184060943) (lf 123156980039726) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040681615) (lf 1071953478740197424) (lf 16040681615) (lf 16040681615)) (node (lf 1675403390463279156) (lf 7305703369191469744150) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 12147925139) (lf 14362632278) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 9371954913417183887446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1062977065811017832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 9076770951952484466724) (lf 3162371) (lf 3162371))) (node (node (lf 1302685) (lf 8264916051025648255006) (lf 1302685) (lf 1302685)) (node (lf 12685058205) (lf 738675560569667598) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 1153018270757289992) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473729) (lf 9076861030542101807152) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 10469531676) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824393) (lf 7379508371979579588652) (lf 97318121824393) (lf 97318121824393)) (node (lf 57730333745221) (lf 90170356006948) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 7969885230639977381902) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 13087653934) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 109963242962996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761491) (lf 1062957274601717828) (lf 1761491) (lf 1761491)) (node (lf 17114783959) (lf 1044917583902015510) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782145171) (lf 7527028272577902870556) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161174) (lf 792718755695558664) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761939) (lf 1108016360619688046) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 9076590809066900946982) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 7527136360068471586846) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 1062934733740933134) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 1153040260990173192) (lf 1892581) (lf 1892581)) (node (lf 3457353) (lf 140750642348100) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764917767) (lf 963857187447791646) (lf 4764917767) (lf 4764917767)) (node (lf 11611234443) (lf 8265060173910305767468) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 792724804284579878) (lf 128106595131529) (lf 128106595131529)) (node (lf 1067481769849749676) (lf 6493992585651732906004) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671480971) (lf 900827140072210486) (lf 10671480971) (lf 10671480971)) (node (lf 106114751783085) (lf 9371846809433940754486) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443285653) (lf 1071965573368102982) (lf 16443285653) (lf 16443285653)) (node (lf 17249001689) (lf 8781397866791225835556) (lf 17249001689) (lf 17249001689))) (node (node (lf 729111) (lf 7084333436405832597532) (lf 729111) (lf 729111)) (node (lf 516147) (lf 1130537656016338952) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 8707529810309797806088) (lf 2056395) (lf 2056395)) (node (lf 3473695) (lf 8560262118987189125158) (lf 3473695) (lf 3473695))) (node (node (lf 125906229502117) (lf 6641602578033813061672) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 891797948303196180) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1153012773467504652) (lf 7852597349) (lf 7852597349)) (node (lf 3473761) (lf 8560262136579375169606) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11342520453) (lf 918826693899681832) (lf 11342520453) (lf 11342520453)) (node (lf 97318390243469) (lf 7896026214343152943150) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1130537658029604902) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944113) (lf 8781623037976501747732) (lf 7449944113) (lf 7449944113))) (node (node (lf 96766553849992) (lf 1144019869408149568) (lf 96766553849992) (lf 96766553849992)) (node (lf 16308953267) (lf 9371864829330008408128) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 138005084799056) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529086) (lf 9076680879959936892964) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478164998020038606868) (lf 7527172387765978988572) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056371) (lf 891797947766325260) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 7969732104954111623176) (lf 8523604055) (lf 8523604055)) (node (lf 3391789) (lf 1153030368069730352) (lf 3391789) (lf 3391789))) (node (node (lf 100616656707719) (lf 7527082322370501181480) (lf 100616656707719) (lf 100616656707719)) (node (lf 15369576645) (lf 738675561106538518) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 140746884251660) (lf 16443547845) (lf 16443547845)) (node (lf 3342709) (lf 1071986461069115472) (lf 3342709) (lf 3342709)))))))
set_option maxRecDepth 524288 in
private def p34447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x469477b51b9a2ba452c87351b788de12ba873c1b321cd45de193832522ee3c5a889c61b07d2444a268c4d10ac5444e22a9112a36b17342e78020a3670f84197912522d2452e8a587baa3630fa42f8804508a246be2478408891b12342448562a35b162c2b1518b8ee620343d481612315457e8af877aa3570f7c1fb509d87d2186422a909ca3533c4c8d3c60d0e1146962f58f14a347015438451a18d6e17628cfc05522b90cce1998337070d46762d890d0a3370584731819521fd46468c88f0ea333114431e51978f3220228cac1bb04191ca639487aea327202c40051918a3a463e3748f18a31b1ed4871518ba2ca398a8c4c0c7011603ec6ea51879e2a1b8c78c51858366014c873c61321cd460e321865aa30313b4191814ea2fb0f7c8be517f8a1e158a8bec02b07ed45ee3099179a2b63c5a8bbc5131d1945b68b6851ca2eb1d443ad517384ca0e1a86ad0d50f5145c60159136a2df06cc309832f03e945b630d83e908aa10848b5c505229945a60d9861503e9459e30890d0a2cb13541fb8ef6a2c700ac0138e6309aa3bda8b0c29903e5457e3cc87bd21c545761f0861109de104a8adc6dd1e31420e1569082a2b33b9c156820aa2af1a3c35a515589aa398a8a9c133082545461fb905b0f69453e039914ca25b2034896514d82b63a328a5c7d90ef145262a98490a28f43dc3d351458ba219d28a1c5dd0c61450689d8630a27f18c489ec7092277431c3f45139853607ca89bc3df0bd60fda89ac73f0f321ef4384451d82ce3c320c2c1850cb9103e1f0840e8a37146c2a8851ca26712fc28c51318d2217fc2ec512f8c0e1a3c2ef86b509da13dc2798f031e1a0fa403a86290842108c227912908ae3bdc3f58d7d07be2034015912d8f520fda895c32f064144a6211844f0c62178477b5127805200946ea51258c2213dc2094199833243fa891c7d90e794486032808686871894034842086830d041b98342a17706c485d432183660c8288fc03d223b01a4043511b81b2053288cc1b3053207cc06191178eea4456402874aa22714142105111801600240a4510f8012052a190c60b00ba07d218ec32106d60c72886c16d0dea15ec1dc8701205a0642831c58b082e145282cc07520b105461e59062829b0544009814ca13f1b0484f466188de12aa32ec1050251170633085c10cb91e063fb8780a217182431851098f66438a883c25b0551441630181e6a20713342b1420f878a0f24107510187860cea87fc105029543f62df85c10ce943ee7f88fed0cee3fba87cc5fb209543de40587b30e11072e0d8802f04e6072a87ac12506353e1e7c28f870cee3e0a879c1bb215f189c107481b877a42ba3cbc81b06ce1e943cb50f189821a5a877c7b521db20343fc50eb837a097c01050e98e0e19d2868c05521a1439e19381f4a1cb00542ec50e38c2a1c261f08410855f0abc3848674a1c30f840308412a1bf1dac3fdc7f10ff5437617b8386a1b706ec31185d8a1b31e8c39c50d78b0e12aa3b3c0790ece4356406873aa1a71e8c3f447c3a18e1f0a868c3e1082201e43d9880b0e71433e224842f1691433612e82baa1970c1c5fc46938bb21be4349856287eb0f7c1fa50c987c21032863c80b0f6543162a785610925430e1938a08a18306c40e550bf87be178421d83f4a17b1d0c3b450bb860e178c01981cca173178421f8630a16342c42ce50b78ae20fec24950b582da0ec40978190a167167c858c3d30fc21f8c3d050af84ba0b7c16050ad89f642ae397875c8e47001c3918720a153167c38190a7a0561f6a852c3cb0e29428e2fb823d0c7942862f181caa13f0f1c387509d8a061082841c1bb0c3a09041054005800a0004841509b85fe0e1a84cc5710929425e35686eea12b0bdc19e509390161fa2848c105029d1c5637b87148f1f1fc43c7508f87ce06e40258020a11b12fc2b147fd8ae2158a394c7290ff92f0e5e28bc30ac5422e3b787eaa113180c0258408a10f1f643d7476f901a1d9a083c107070d1cb6396876ea10b05d404a50838bc218c4840d04d07ed1f3e3f887cea0ff15bc83ec46f092541a600c81528eb341a43ac507b8cc60b0239bc7590e6e41e63ed859ea0ef1bdc10786230c4e1c5283ac627041941ce0dd820ea0e3042c0a4506f820a0522836c25d05ba0b02835c0e9058141a640987daa0cf048c08e8020a0cb15c427150638dee16443398712a0c306ec314820ea0bf1c5c38c8b06a0bb1eac3a1c8050e85416e40687a8a0b318a410647cb8ea21f723bfc80f0efd1f263f187ca8e5f1cbc3e4505785c60f7282ac7af0fb21db2829c3992089414631d846c8f9b1ea440687cc8e1f1bdc387504f800a00042f083f50c6241363d4880d0fd5412e321865890231fcc34547f584ba0af2267c4cf0ac51fce40888130fe51cc639887f4a0930d141bd82c4a08f06f40df8386a08b0974147504388e6158a820c79d0ea3203c3a8503f83a20e74144503d87d60fb42b1503b85ee40e612e839d070d40de3b287a390161dc239ac7350f451e1e3fb87868f07204c3c15035820a0082819c4bf09c940c63cd902f90261d62816c8190ec31f8c3b0502b90262042814c36b0679409e1cf8318a04b0e74145502387a61d5640888130f351cce3998754a04305ac2b4838f02fd168e0b6857d075606422d0c5a30a7a168280fc4750951) (ReplayFast.packedGroup 6 0x46ea8c0c1b307c21dc43d981f52302104a8ffc4ed029d47f63048233225147ee6be8067041a10cc30483e1082645742768f1723f30ce40a751f7843e3b9c8fac0fd1af9104630483e1046610428f4c46f092946a60788d7ca33700fc22e9120a317190c80f47af806a1ebc85c51518446439c869d0d30c6141d60dd833920e944b66be8065006a08342f083e122a206ec8d491a70416188c7894d7d841a35f411b912ca2f7162c28c4189831202f28b5c12d0189455623784a8a25b35f4106851d08863bdc2258f0d09aa45546be43f787be17841fb5129a172456c893d1e91ded440e1f0917a8a3b147478681671af91fbe26d91028a3b35f4893916b0a391ebe3f583df0bc244b228ecd7d0a3a0134028804f1d1a466c70e451d841a44a478b8607224e14743d786291dae439c3bd8f190f321fbc31885df0dca3c523d7d12700e644a478b83e91afa10840b0844f1cc63bdc01587aea25344a47738d7d2316014c028804f1dae3a3470e82ab215d462e89386251afa08340b0815b1cc63a34039869b020a113c0a78ef706460ce41ef85e100563b5c0d9860b231607d28f9c1b303e946ee0d9860b237547c62ef91f0882310448855127a24e3c0a8f8cf150bc2134c77b51279afa01548948ee723e21e6439f80fb224e01e2857c07103760ce485751a9855a46a28f8c7bd041a47be3048708a3db060c09451e989be3c528f3c0e10041461e2b685aea2f713c420951299afa059c8945139836644e2894d1291e1a35f48b5912907d23c346be815b1d1a01cc8bd853b084145ee10686210cfe3c4a8b6c60b229944a66be81611e1a35f478191291cc545963728f18a25301541068437046a13548d28ef72252442a8adc5df221544f6304913c88231fa440587b30821453e3228562a25300ac10682350fda1cf63ec873d00f11ebe1068607089e3bdc1ef842322ca1ebc3ec87ed225142061ef802b2101429633990a4a2271dec2de87990fcd3c3e03991129007128c2b1469b87d201cc2898420841b3c3c8c38ed722f63c3c8f385f31e2a176c8c38ed7229e186c106842307d245b4034842122ee13b48ad8f170d1e1ad4401880d0ff21a6a8f3d14f1e1e186c106842323ce084431e51e7a30e3b5c8ad8f170c26453c787861b041a108c1f4916d00d210848bb84ed03663c643718f150d1e1ad440387f10eee07d40f880591c3a1294789829b1dce092c31e518f8ae213928b6d1871dae453c1068f0f1afa45b40398e8d064a456c78b918f1e1a13cc220919702ae3bdc78a84df1cc545b66be8f0f22da453a8efc0490812136c8f551978442014c8cb51879e1e453c106842323ce3c348c3824323a601d48eb50a98af642a28c3cd7d1e1e453c03a916ca29f453c6be918723d23c328c3d187229e35f40338ed700ca3a341928f030c2a01341f08f0f0dc21b9c78b8f1509ee1a3c35a91df100d47a68c3806502be3a32275c4d509d5453e1068f03086a453c78651879e0608348f38f0d086a35f407e8ee7041a3c342138ef71e1e108c21a8d7d23d23b5c03086150436456c78b84ef064e439c3bd879910121ad43479186a2b7456c78751eb88de158a8f4c03f0963090c04344ad895a154c25851e7a31e3c3a8f2c5eb0d3d478e0c7814aa3c300fc04351df8fe21ee420a51dd818e476e4058746a3b3022c06151d78076021a8eac77b0d3e1e643ff51cf832a052a8b1c29903e61dd4402874b018e022c8b1514fa29e08328aac1611cc51e46409879106cd453e2158ef702c2455224cc57109311476746815b1af90836106851d00d2453c6be51bf8c72176228ec20d0a3a3c3a8b1c0f71ba9458607d8290a29b06cc10e9160a213161c2d7451d8a3a019474691cf00ce0194230807b1dae3a3419291be8a3b3c0c6be851d009a45340388ed722c60f840b08e632212202c3d39164a30717c48c15165a34a45928e4c5b10e1146461929168841b46446be8f0f041a11648e491d7222647547865059837641628ebd1c908b21c8474651c98c360fa422c84210486092c76b8ee722ee47242898f170c2606cc07b80f11baa3874045829900b207dc8e8d117018d47261218ed7042213b4746805d02be3c3437086e71e2e3c548cbc61321ce1a3c35a91970ef545e636383408e43021c01d84eb82ae398a106d1911afa3c3c78191c922f218ec31984611e1a083476b80f70e423752273c4e70a9213aa390c0fd01e23b9c3908e1c841b06ec106820b06720a5478b80f71baa03c470e805b238f022c8e351799e06474478691d71dae47548e88f0d042245e48dcc0612371475e786824323ab021c01d91d382ca398a8e8c3e10dc21b9c78b8f150d1e4744043821104863b5c8afc06122be439a8e8c023007e00ec77b8e630bd60c2c1fb87290d3d472674691c908c2473e0af8f0ca39b03f477351cb87320a228e4cf031d1a017c0af81571e1a398c370803b1e2e021c108824323663b5a8e3d1c322b91c8610d8720a38b1c248e1c0c7238344543db51198ab2154c28a47218c2a01840d983e10532022c0f991190ee61dec0c7880d0f321c843de841309da43fc0a58e63020200b400351bf9dae03f40788ee71c3a086c14c8a0913e644041e1837b057546360788e1c8f531ea44068061231946f61b682ba8b6b16d42d891bb864a07d28d7c3e7008a46ba8d2c4d509ae)) (q (ReplayFast.packedGroup 6 0x3c1a830c0a300413c5e1068e5f1c16397478ac7210c2a0a6477b4f1381160a94786c0c7222e07ca61fcc3f1e0a10bc78d4f038e42185414c821b1def1ef490081f29dcf3b9c775821b1db53b9e11182331da13b5e1568e8d8c46082a731ce631e0a109477c4e63887210b477a480d8a8e203270ecee50d123c1a6eac5870cc135f6191814c9883399c2178e60987f11142168f06902718a4210480f8c361082406c54b0955202e1f391de900f182c8a8445b88b64782402c1bb20ed1fde219915a8fe3013c8b647e7864e465a3f1c053229916d602e85b48fc30f9c89847d980c246ca3ebc3e122491f5603091908f4b06c4850417f82d605fa0c9c16d032507260d881c8839f06c40e741c78362071a0e6c1b1039906060b5818082f705ac0bd417d82d605f21f8c3df07e10fce1ef83f287f30f7c1fc419182da06420fbc1b303ed07be0d981ee88270f8420941f3836607ca0f8c1b303e11bfe37a86fe8e0b1bd438247018dea1c0220ac3e108291c0e37a87028ec71e943b147578f4a1d5a3cac7e30f291e663f187e08e571e64395474d8f321d3239fc7990e7d1c9e3ec87268f771f643dd47458fb21d123e0c7f70f811efe3fb87be8f27203c3c94725901e1c923e8c8130fa11f4e3f888068f8f20143e34741901a1d0238fc80b0e3d16f63f385bc8a8b1f5c2a247d18fa215123cac7d50a891e4e3e9854486cf1e541b347258f260d9a003c725000d1c7e38f80068e4f1c9c003472b8e56001a404c5d10cb11ebe02d91a68ef701848b44771886a467a107c1bb041d1d2e0dc91048e8f1be487841cb8bd2072a390c06121c51c4e11790ba8e231874851410f82e6043a34bc6f90d2d09a60de82688e1b1bdc386469b8dee1c42280c6f70e25082e0dd820a841306ec104418d82de06320f3c1b903cd07960dc81e483c306e40f041e38372078a210c3e908410c0e0df8302833b05c40ce440987ce102227fc07120e913462c890a4881b189434d434380ea4182149c3e72111083602d80611c29042e1bd8375067902566be80951e06042c02d918c83db18241f091410819061e25f8514830b0c4c0c240959afa0a4c03283e903da025422b8f0d02ca398c08281bb00760084044820d08a63bdc2f084230c52105c23b8dd521fe066478b818f032a181c70e84af09a218c43f4880b0e8e03141068d7d052607b404a84571e1a05947318065082e375478b86070846114c77b862903320fa408281bb0076008423b90ff032a12bc2688004812b35f4149862903760fa40328c3f18821084282850b0a1e3c340b28e630076041401080f101ee11dc2b18095030e0dec1b6865d09ba0c620fad1db0f4d07b676b820d23ee08346be834308a63bdc22b8f0d08463b5c30582930f5e42e473187e9020a202c3b8820d0c1606cc6be829300ca105c0f6814b03ea065402c8e1c86873b5c1f48d7d05260194106862d09fe0d0c2108f170c423c4c2808e1d0e42002c8e740cd819a008227fc2930a263c5c2828f0d0a1e13b41068ed70c1635f4032862d044645dc27f80591c3a1c8401f803b1dee398c21f87ae8e43021c079824e89ff083411184ff0c1630fc6be8c4122a2439c21f877b1dee1e64893880922ae3c52280c20d0446016415290e70eea20143a5867f23123b9a27fcc3f1afa083462085df0bc23c548938ef689a306ec6be829300ca0834108823322b10fde30581b321a607d20f6cd7d08a63bdc22b8f0d0846105c106860b064635f41498065029e0534082818f1cc60fdc3d787a703d6202c3a380d91c3a07b406542939afa424c0338e8d02be3c3414981571cc603f4773820d01e2387402b810b0c520fa421084ff0a0230fc620867f1e26126c26842939d1a057c7868d7d0846115c390805f1e050a36146836d0525449e01f83e90bfe102426c84cb23d5424e7468d7d1dae03f477391a91c3a083410f8d7d00ba182c0d99162a07703f41274f198116031a1fbc03507ed200630390d322551c861068d7d02163c4478b860708ae44b4746806922a23b5c4008ee7047e1c82400cd7d1e223c5c194820d0c0e44b411986310fd2202c400912f22ca3c52788c45707d2140c1a147b38c86195a208c6092302424c885410ba3ea104478691d31afa042c1068ee7043e1ecc74680651e0618242088f0d086604148c0880b0fd244a23d9c20d1e0610447868433021605643d98e630bbe178489347f98bf646ba3d9c1b30c120f8488587e910161dc43d9915303e913ae1e1903a882335f48e6810b03d208347818d7d0c5a0b1c127841108523bdc8cd84eb1d191046106810b044644b47818609227d042e1068f031afa310476b80670822108c21984291e1a3bdc1f3803f09a6021c11f8ee709aa398c0ab8e8d1e321b7c33f86851e263c4432185fb0992436c34b85310662042c0a744119dae1fe46be8e631e061044786815f1d1a04148fd87bb0fb21fb48e691fd041910466be91cd1cc6469410684111e05375608291f88ff33b5c6be80671e0608340ab81651d1a3c3489687f9215e41d419c8507052a08440a6910b031e06543f48e1d101603dc3a391d91ba944b68f8820c8ff3059478681571d1a3c0c6be87f91dce08fc8cd912d1ded1fe678b820d04663c640b28f0d041a3c0c3728f150bbe0c2c8ad868f0fd620343fc869ea4031e643bd51bb8446) (ReplayFast.packedGroup 6 0x3c2c30a87d50ef21eec20a8ef3026240a2003d077209205e404a8297188e015c89781b32262473407b80fd2126434c789808b05320f8406391150f6e1dd420a81f7026e001c01684d518814736898809502f2311c02b80f701fa424c86991a781164222898c60b0c2a3c1a897ced5085e3b6a850c29709aa055c62050939bb210bc6e95077812a05e483b508985323c3283bc06908421814882880f1d26015c07e824f010e00fc01c90a12262424c0458299018e44543ba8ee703e53a4e748867d1d25412604a90772092422470f916d085a386a83bd12f007e019c4098087048630fa824c09502f241dc07e9048a2b747440f75049a34e456c8248057239a10b476c86150faa40a43bc87bb026210528e6c15f1e0941de897803f00d2203c04380fd20ed472601a91369e07016c7428f031d0d46ce74886891d0d46be74280591d163a44743821f1e2946a61928ef6a34f3ba42168ee4a34b06ec010519f8b620fd28cdce8b084a3a228cbd115000d464601883130c12451a8c6c23f00ce3b5a8c4cdcb1d223a2c744860900b600c48a38312a25f398c034880f225e3be421d8f1aa30310242ff84e4a2ef17ec8f4516d80d2203a8add0a5085a3ba410d8ed8a28316540ce50499d1e10b47454c3d987630f42b14c479d2210bc74542cf878641220cbc7270ef105e604a8065032e002c011803f007200ec0bc915b0296063c8a08c4701fa459470581651c3e1ba4714420d841a385477b87210c2a1ef490082cf03ed459602d915122ca13fc30e820b052a032c3a4911520b61edc38485b10c223bfc6ed916988fe0fd28b2c05b1b9a3b4c8a6808b018a458e3a4911520b61edc8e483f4988f45040cb800b00ca052c0c7814f22b605e44078039007e008c04a8e1b1ba63bd4045847f01fa311c30e820b052a0fcc3d391db0191311e19190a51c36374c7728c471da9456e0328179101e065c01f80951cc61ba404a8f0b22b3109478050a59daa086c77250758dce13a2623c08b00b20a646234edf9c36109470c4179a2823b7c04a8197001600fc01c90a5004601940bc8e211c36371c70c83130f4e431c3908e15158b1a2433e8e171dae388a0bcd14100ca065c005814f0646052c0c78edf012a00fc01c90a50076008c256880d0b2603f40d38661158a13fc311820b052a454c83a805b02f2032c30491150f6e1c228a9ca1d09722862562cac51e26016c8a88dcd1da63b6c045831303ea03128a8c05b0e421edc88a80c50196022c14c8dce9e273c1c76a821f1dc92b165628a191dee453276fc095032e002c01f803922824294032842110264414302814b029e063c1e2859301fa12bc161846f1dbe38846e38e191c2a385c23f821f14313b7e7899151229a3b7c768829f151d45468a9821f05323bec8a88dd8a2a73bbc7718dcf054a454623f8a8e9e273c4c50c90292299429603290a522620a5c04584211026181485080590296053c0c7832301fa0314849911505321dd40fb514d9b9a11fc769514180fe065a14bc2971e0e10ec77a51319bb210ec6e8512f888a10e477d512da0b646aa789ce171da23bbc6e780591e25445e02c82990c1607ca882c621084143c6710842f1c35434e772842f1dd54296710843b1c31428676d843b1da5424e775843b1dc5422670f84451c4140a602c829903e6445c0654f178d121a047924ef78e42452c3bd4c4ba0520f72623c0c3222e07ba562ce1b1ba6022c76a8ee50532016485080c7020a44540a78775064607ba189c47f217d0a5e21784251df5065e032808700ca2b1414b824b048603dc0cb91052149065e40790bb101a311c08290ff033205c40cb819f095619741f5855f08ee00842e3904710160c4c2704c47901e08448508f1702ca20c61068e1f1dd23c5476c472b805a11fc1f944f580b63c5214ecef70e410a5e032908901fa093c0dd909321e2019404a8211158a422407e80f7095a093c31190bb101a387414b8339215e053433985930daa198436d85c321a50a5e896817987c204ac7758e21188e312c7948dd91cce016c308808b005a1c243db87bd222a031c0628297053a063c0a581010e5606dc48384f503221d6c392838902f20634418512d8c121a247798e170dca016c77891298e1244ec8ad51278bf61022892c02d0e4543c6032908901fa093c0dd9093012a43c43448f1b02ca399a878cee902ca397a844c065102640ea562c06521122b1412190f1220b041487f814f032e067c32e86e1212943c60328ac50486422407b90a4a1c718e437086e70d2e1762852c80f217612b430b880d0c721b8437390a521a7102427450bb8aa2156425550a5901a12b42378661092a16442c98643029a052c33a82fd21470f0c19e50a19dca386c76a8e611ba606cc14c8059005a022c0638749222a1dd40f781f3064616e40a781010e452b1603280fd049e06ec4098ac5212704140cc84ab07d611dc0104ac5a112019404a80fd212610bc2128e671df6134c793831d06162b142d68f2a958b3bac127881307ce31342568095096e12ec3438ac51e563c8c33084030dbe190c2c990db029a0bfc878509380ca025407e824f10263872844c065012a03f483b880f095a2034731861707ce17d4204846f0cc215542c9814d029603dc17e801d092a190c2ec86bb0d4643c283bc24f102630fa83acee50466))) (q (q (ReplayFast.packedGroup 6 0x1f1402d85bb00ce001c2118e871e363bac04280f71bb2022c76c8f250c46082c8ca8295018e44543db840f22ba13c479483391d213b6602d87af053e470a743c7c5000e39a402d80950b76019c21186090e121edc88a8e870c46021407b820b052a031c04586891b9d3a1e20584ac9d0b1a2433e8eee9cd31f1420585bb00ce08fc76b84ac9c530bdc18b4e1d8c4e082a3e3c4df06311f1607e80951c3a16ec733905900ce18a410583c3000e114c1f480fd0376108c04a808101ee1f1c6268c491df63bac6ec803108fe41dc7918f1709360acc3358673210a008417e83871e560f6438e859720fe12f432b87c50bb6416c1fa47c78b76001c21180950d121f1a6e5c15f1b9538567448dd100ae3c623e3c3c3052a3b8c61a8c331b9e022c189803108fe1e9c3d591db0e861f1c06480c7013e12f40c7805702ee165c33e8e87035e3bcc777833107b21376159838684cb09942ec44cf8aa2156425740cb89ba133a064c0cb000603226e6c5570ac212aa6bec6090bc244fa56dc5c90cad1ed62c9819c84d3023c13445bb8b76025400380fd1c2e2b6c70f84610f692b6e2dd8e15012a001c07e8adb1c36385c21186891c4238a436e8e27043646e256dce1708b21ed63448e208b7703f40038423012a2b6c02d8d7d1da216ec76c846108ba3b6c30487090f6a1edc3a091151b9916ee04a80fd1afa3b4456d805b000e108c2dd8e8509e2103c3da87b70e824454734845f1b9b03dc6e64ed582523b4e35684e09b9b3b4c6e6914d011600c405082cd018d39a604a8d7d01fa424c76845bb8846019407b85bb08be424a2ddcdcd00b63b4c8a680311cd20fcc2dd91469afb2b6c02d800708461c843de92010c2a3b5414c81f70f6e4454065812f15b6016c00384230e421ef490086151daa0a643db9115018e022c6be8f02a14303dc6e74ed595b603f400384231daa3a1c850845f1dc603dc39087b50366016c1f091511b9e022c018812d0e454286003842315b61c843de92010f6e445430a805b081603f48508299019607dc6be812f235d21e607b8878a14303f4003842315b63bac2058ed5235e108c39087bd2402016c8dd4ed58e421ed40d9805b07c2019407b91511b9e063c04590ff0296397c08091249afb35f40654adb81fa001c04a8adb1da23b5422c90938d123b6a83bc5e7011600c4138905d814241741fa4adb812a001c07e90771c3a117c77a8ee508462b6c14c8059212541de02c842308ae116422980f720ee375c78d8ee90116182c10f9088a0ef41dc344829900b23bec6ec9093811600c423f80c70e92416c3a083f5014216c416a9088a0ef3bac7718dcf0c163bac189905b0fd63b9c85c5049831e3c9e2cb81ae9afb063c6be81f69e2711f485f4f078ae23bc623784909d2b0f1c1c34e8b80ba46ea734c3df011611fc73487a707e539a68ed871f018a04048f148018bc22002733c085000d39962b684e29cc3060c8424c478fd22bd686387209323190c3f042c98bc20fda106c57120f905e623790b6800f02540bc820d00ce001c7068137010e00ec6234137848608fc74a8e20800f02540bc8007041a019c40982c90486021c011803f007218741058295120e00ec09b86e9132107d606381f507e526460ab8e68920f3a2c7448dcb00b6022c23f8831a2c6031a164c20d00ce204c0038179012a20c402b8af5010e008c01f803900760b244c880fd10f208cc0ab8e6690f33bac77191911b9d0b2602b8f071dea374c73083df062611fc04581030f4e1eac8ed871f0e86241c43c80a10262030c07e82c91dc92bd604a8179000e0834418805700ce204c108823f1c3a2bd477880570d12399479586110fae13dc19486e50f723c9c3e991569de3057c3448f1a95eb057c57a4edf823e043a732c6891e521b7c7954af59dd63ba430480f70e12373c3da90c720b61fa41898ee309a63bc44e4c5df0c610c4e01883129063019c4098831010e00fc01c9188906308fc8d9420d906203f470b8e6522da386c70a81791c1a001c76f8991041a0c8c09982d91392069457a4edf842246a2418ce6502f220c4742815f1e263b62418cedf00b60f840bc80071cca03f4418916d0366185439087b50f7a480482480f722a204bc09684ad03ee185c14c80c11b9e1c8c0188ee30bea18f2824c7210f6e445402d8e870532031c0458f0381ee372a76fce6522da03f40bc8e8b000e20c485289909063084476f8f032352057c4188f138dd23b8276fd16d1d163b54772829900ae084419281ef0eea4454063808b15b703dc6e949c9936a27240978ada936b04cc09889b49ccb02547328e2101fa3a563448e169d2747cc8a584129ccb001c0bc8e93207603f473291ae9d27001c0bc809500d2441481d80fd1d26399677389919cca397450d81311321399650d8133141139762c983c50339388e14c81f2826f055c0af8e64800f05e40038e0d012a412409b916d1dbe1354623c1571c1504de8788e2100d2441433e8e22800f41240bc8095000e019c40981370486021c8eb803f23361ba48ac81571cc104de0038067102641240bc80952142311a003c095209241dc00381790dd23a547898425026e3b4c26a81571cb904de8249077000e1ba407e81371de540a68cb80c6826f03f410d81369e271ba47854c41807e10562fa8408826f1ba40bc8e9500ae) (ReplayFast.packedGroup 6 0x1e439d905b20ba16d4023912e8b6b386403e8dc11ca2013c1518fcf005601e439d905b20ba16d426e8f2d23560c542f5901a8b6b386403e8dc11ca2013c1518fcf005601e439c87a30e76416c82e85bb1eca197476685b523550a8e852905c8543178c014860b009e1cec39c876f0f461e940e687f1057247cc17a839105420a8c3c8877d04ed3c0e2dd8eff9eca01f41108dc09d0f009c22091aa9b8f1e6c1e945bb80fa37047818f9f04623bfc79680291b8e405c728804f1d0e1cec3b78e8d2036059c0b085bb201913762f784dc9dff01f46e08dc7202e34ec69c823d1df63bfc023901c90f3180c0258878a2c7011c300831503c9371e7818dc6a14b135485251598bc6399a8abc5e1227f01e478bd12d0e753c0e7819019055a188c1088f1704153c0e80c8f03202e420c78bc0711df73bec7664f039ca201f46e08f03227e01f46e0804f1e2e3cb401480789e2f4064156862300fa370411c820b00e23c5a781d019055a188c03e8dc11ca2013c39c90c71e063cb411c91569e0701f46e080290e761dbc746901b0e263a0c26b8f02a2af082c03a8fe7086e47ba8a8c025009e01e2852d0a520194536282844f1025451e01280789c33386480b807d1b8244fe2249000a27311ec1fa513180fa01e46e04dc98082060c32e83051b9246aa251c49d09461fba80cd0191c32405c33e90008fef137c80687f7203544be79691258bde46aa483c23d120d200e24e8802a1a7183c89c4e8d8612434a743c07d1b8201e47468fe7200210f42238fcf201a13547878e86a20711ec878c5ef07e93c9630780251e49434e2f681cc9c333864852c07d02ce3702849c5ef22d11836306802521a1386670c900ca1170bdc19f505d9d0601f40b08dc0a03b05847414f2b864a2822794c60f00a63c96152807921b207ca791c60d21a13c7e82d83f29e2f056c7664f0382ce403277fc071120d3bee03e815b1b813bd622884089db318a41054e8d80fa3704744c43120013a1e76681571d0539a602c91a69ccf00bc13690c09c4b118401e82492241388602e832523e516ee26b8e8280fb16ec03e8e198dd240726e3cdc71f3d385601b8429039a422c8854dd185ee0f0c19f407d80fa16ee2dd901689eb00f4043440f873a411203ec4f500fa01a42078f2d007a116404344f581fa3e7c2078f2d0492374203ec40f1e5a40347f38e21202e10cc07b807d042208ec7b28e1501fa13d47cf407d9c32103c796803d1c0e01f40f2839d1c4901f68068fe71c42405c219860900fa103c796803d0c0618047e7901b006244dc3d390c7018e44847664e259c3203f4822900d1fce388480b843300fa103c796803d1f3e389c7b28e251c29389e03380869c4b087c14c89f29c433f9c8068e21085a4002710ce15081e3cb412485f700fa3f9c07e80f71f3e381c0458ed92032387e30b863c9c371ab43a34e19881e3cb401e80fd1f3e400434490170492376e2fb81e280fb3f9c6ed808500fa108c2078f2d007a03f47cf8d3b1a72118c4838f65043613d470ac0f11ca1376e07e8f9f08be37466e39016881f40046e88ddb081e405c620857108de383607b84949c1712fc8d64ddb81fa3e7c22f8689202d37662b891e89ba33f3c01b85ef201a03f47cf80f101ee39448008e07087209b423f808b20b9372e01b85ef23560c1c6e4c7b10e5a0732562c26d1589371e3449000958b17bc86090552355241e30e85f710f3465410581e509d6078a418c60303c91f1630181e28f6f09fc0f147ad8b1646da3d5c341064a28322ddd001081f1a2420744dd806e46aa207c0fd1f3d0ae6305822503e507d630a806105360a720ccc62901b6082a0c2c2b90c4641ca09bc2b91d19032e1e2833e818f017c8814007818e032c706800702be387a003c0c7000e118471080950b7604dc0cc40cb818e07d470d8ba1173e16ec03380070846025473384ff01ee389c6e38611081e387c27787ab0c3a117c10591951c320c8c1e18331006202043d68e2502ca382c065818509b91eb634791370d6a1f4c3d647ab818e16ec73381f5012a001c207806708c600fc2568e1f09fe2e845cf86230416465415b82b306620e1c0b286ef030a382a207c461033238820fac0c70b76001c04a84591c42399c0ccc0671589031e2dd87c50486019c07b861d04160a54003845f08b2118421180950f56016c0cc81f5018e375c045847f006220c2063c06704861874105829501ee07d46e5805b011600c40638907222a13c43db840e83eb016c43c8e152382103a0ccc7ab00b602542dd87c50486019c07b861d04160a54003845f08c2108c27f8dd9210606646eb8f1f011618448e2419980b606640fa90ff031e03248b2911500621edc8ae8dda83eb07d40b28dc883eb016c0fa419980b637448e38efe8197019c0dd803b020a066487f80fd02e2067c160865d06da0e0c131831900420fac06547ab8b761f14003845f08b23bd403380f71ba6025423f808b084612b48418ee520ee3c2432185f101ee11646e9845f1dea108c04a803108fe0fcc3d58743014209ac32c4dd9800e1f1422c84ac90f33be42788e888f8b02547348007084616ec03387c51d0e117443c8eeb1df6016c78b86231bb13bbe1dd83dc9d2316743c987dc9bb3021407b820b1bb20a540fac08b006211fc0fa487980b61a2443c4e879cd2)) (q (ReplayFast.packedGroup 6 0x2da6214842b192e092459f425186de0e04147856102e60ddc2a781752426487487b82bb245609440dc908f244e008424b83e9245a2dcc5b48b7b16fe016478a842908562e2c1248b28a45b09c491a888e84a30ddc1b78381051e484c87b82bb243a15840b9854f02ea48b41388251111e00841f38497246b2274241923398c60a645d5522d96e62da45b7829904de223a128d21d04e20dbc1c0828f243a43dc909922b10d6171c2b085570a9e1254255889d04a24892915d2130ac2153c9168495245548c62ab922f87d212aa913c17302ea489a916c211245943de90e836f07020a3c90985610a9e125487b8211245648b65b98213043e2dbc6ed8b8aa45705cc0ba8271113a4894240908f18d6084c04a50f7894a05cc0ba922b04e22274912848107ce423c6358ccf0042025430a80610b8e072c2048765084643da915c687170548a686c8078a44f078c0dc85c5004122760b98175113622740105225a44a120423e8b7aa44b2e0c2418cb2a43f487c115821f185d487e624821318e548761b78381051e484c0b98175171e31dc90e80210372171c627826d042621ac90f8cbf04a2336c30a8b8f0372313c136886b005e171c9118409084643440428b56a44715842a7849484a315842a78251092a1022128c45308a2094290fc36f07020a3c0dc8c4f171e09b42b0854f07de125c90d889aa43b0dbc1c0828f24262e3c2b0854f07ce125c65f921f243a313a90fcc7707d2336c30a83e7197e00c42e281e30422487c68f824916ae10ac868521f8d1233d2909c56102e6153c0ba81bb00420f9c1f485c5092e484c5c78cbf19b600c490f8c4f03c6084411d823d16ae347c22192218c12434290fc3e7197e4876136889d243711fc67a521587ce32fc2f7826d00620fa466d886d04862d5c215921491330fa466d83e7197e10a411587a5113221b43b6808522462d5c90cc05500f1484e2a7856107ce125c908854f0ac20f9c24b826f113a484c5bd847d1705485e0b38b86a4270f9c909521580aa3a22908c5c507ce4844138889d2427120c2408cb2a4232dbc0f1823d0d0a2e2a907cb930cfe2dda447c17302ea223c4468020a41b09bc5b748798c5201d443c520b813a0602904c3ed07d2145a903c5fb0bf21382902c58f0d8e051428c46498df619242b15203837a06ec15d51fd8ad23e7a8fdc1270d5a139a8fcc13d028600828fbc57b0dea05ac2b48792a39b12fc29784e2862b0c548e651f584c60b028f8c7cb0b3d47be3ac85a0a3c715642a98518a3c3064c13cc7590b3909d613c835d04e9477e25f858b082e14bc831851723b31ac4095910ca3a715ec2be89c4a3a33edc6da842b1fa9473630081e6a38f19cc15f42c38d7e163434d42bf85860dd415f51c58d7e13428e1c1f92383042c15e51bb8bee079a8d9c3bd057946be3138208a35b416425651a78cca466e1dc85830e05466623b9084a32f0e544c051458bfa078a2e5c5cb228941ee05f907aa3231b0434d518984b60b3413b516d88ee034484251658406440289bc3ad0e011f263e484faa25f02b4897513584ba0b8406d867307960b02898c6650e0544be0528020a14b0bdc18d505d8aa6125281ac1ff067540763118208a03740ac38150198512405e2fe81e4a01b074418c5001897e145a7f3c06d004117462e185d09f9f036c40d481190221c0a7e6c3b90e0240b40c94f9f822e05fa7b2c37b05153cb625f84e08a830dd414544858a8212123cac79510313c0e1de82c09dff1acc3804efb8c3a08223e4c7c910313b361448e9984c2195a741c4e509c2381e02491268ba3174432b4dc182561ac419f4d8983f20aea6b3c5f703c134ee69d8d8900c2017c6b34d899a76362402e8d6c9a77014402980551d311fde2f78e668efb17dc01e81e28b77089c73345b588b245b2253c5f52331127e2f985f51f99062e01b8e8d20aa44da04fc06b206901f604f901900fa370469d8d39094e127c0c5802b004e3f3c3f78e828317062c80c809f094a3f9c03e8dc1200210c43be85b500f1062e80c809f094a3f9c03e8dc1200210c424f84a70efa1fdc2dd85b51a7634e439d873920b61dbc86387210e123d942d881bb00da090411e8f9f1e5a399c0148e8d21820734703901b04d60c1c0468e830082137c7e783f508f602f40c5903d0ac604240104e938c2a07ca744c7671ccd39462d881f28efb406404f807d0efa37023fbc09f203201f46e087f70efb01543be47f7813e40643be90170c1201f46e084371ca200ac7e780271d061c2480b87bb0fda16d426a87f69ca301f46e09017086e182489a8e50830b01b40c24e518b6a44c270cc10902510d9e2f180290e761ce43b787a30f4a073415c839104b60d9a1d7c0290ece45621b3c60b00a60ae48f982f5075e0aa43c383668b77027c80c807d1b8216ec2528e891fcd16ee80c809f0b761df62528fe68b7701f46e085bb1d06009c80c809f026e3d9430a85b521a116ee80c85bb013e04dc7b2877d020a185403e8dc100a616d404f8195239e41bc27683231d251df680c809f026e3d9476685b5235116ee04f806b1df516d604f901904223bfc09bc06d026d027e781809e8547182c85c409f8b6a386403e8dc11ca2013c1518fcf005601e439d874120ba05dc0c18e070116027c23f90008b6b386403e8dc11ca2013c1518fcf0056) (q (ReplayFast.packedGroup 6 0x6ec62f80610c2a06e4619817302e21e8c86380c70826301c2768153064608543bd51b582e605d48da522d8b92197a908c167167d27ee91e89fb167e059c64949fba47a27ec2a7855d2421290603c8f1f0e7527ee91e922c863f003400785f106fa1574128c64321c618f20e7c32713f5000e1288003039e321c916804b00922ddc64d8c3304e62f5c1b78381051e15842a7837d092a323c24084d319460c7c1868a40a47b1ba4655522d80922f5c01f923d167d073e0018b77193609440e78273245a30ca91ec163192548ee30084e8839f000c12881cf245b00f40238b3f12a305845eb41cf8a9e15841f7849700062ddc64d84830bce0944011836f07020a3c0e78b3f1866120c2f3822d03961db484383f5104b10f464741cf986605bc4a8802300762f5c08b81cf104a1db2915c0bf1b9948362ab84aa8007000c128922b16ae00f41b78381051e48b465f8b8f241a00ec5f78cf50a9e158424b847f0bd148e611a9220a457000c128922d197e008c5c79239189e011c915523984521fdc3b690872472424c67a5239887a33d2916c03f00922d5c915c16117dd487601f92118076138a04cc08b0141000e1b78381051e094400180990d0e2d2a04cc0990ac2153c01f8497242200fc01d8bdb04e248942f452118a9e158401f8497007609c424185e90d0e2f8a2f4c16f12a200ec01e836f06fa0c5c908409980462ca401f803d00762dec9068b6f01322e2c91586e70183153c2ae84e2813308ac3d2876d210e3c4c5c14003800602645bf807716d2030204cc00304a208c404c843117050266011805500f21cec82d876f243a2dbc2f48098a43b008c0b98175211e2dec2f3922507e9026690690c116dd000e03b80c10132000c2408d67999e2da625280fe800702642b0854f092a000c03b80c104a20dbc1c0828f01fe2da4138807719fa29643a084a508cd33f622484a519ad1d062008a58813315842a78495000609c403b825106de0e04147840b0e8202642188a590802119a3a0c48101331a14678400384e20304128802306de0e04147856102de153c1be8741038206c42f482291cce1d94916849500060f8402a8e89085610c46598cfd00920c7c5f1830d1292290404c81130e3d000e91680770046000c07f84a52439000e11485e91cce1db489187690e8609c47449151000602842408d66a46f05845f3521da43a48d63748ce8a43b153c2ae8cd308824874657522d845217a473387690e8609c4011922d0142000c744807701fe12943739235199e111c6695235886210d4676522da44a012424084d317c6488e0b18cec9acf2ecc5b4c4a5199d1d06138825106de0e04147856102e6153c0ba87411ace488c847804703ae125c915922d09062da2916c16f12a2290408b8bdb0c761b9c52c844117cd48ae2a7855d09d1488e03b824ca43b0124272521b87ea484e86a80789acf3c54128836f07020a3c2b081730a9e05d484780471ace125c138836f06fa08c490d474184e20304128836f07020a3c2b081730a9e0df40ba823124261d0484780471ace125c90dc31b13ca1b8c2418cca8e8304dc3a05213847a3c5634380948e832e7c045823104e2008c78a873b0e8202842419212a0ef120c83b40c187020ddc060921981b60b0290ac16117bd484e61b8049234b05845e740c184a20dbc1c0828f234a19ec06051e18afa478278ac0230ac2155c2a7855d1e2a01e402a805102ce30f45ff8f0f18853c560b0816702b62f3c6218bff00923c3c61b842b187528d65b5815516d9030690685610a9e2e4c6298a3501822d6c01f84971986120c4f2822b04263c52060ca351726008c2b0854f0452072c3b4874301822fcc02484971986120c4f240c1972615842a780c0946b17a45c9821103961db48439213007e01245ad816117e5030624a8cf9090215840b985570a9e15740b88a35133602840608bc302c605546878c21095214148e752139726008c661848307f14696128836f07020a3c2b0817302de153c0ba908f007a011c24b867b19862e4c5ad8bf3090609c44a891a503ae484608b8a40a34b279410e82351e2b31ec691861d04152da60b08bda9133140c19f4825a10e0fe2128c36f07020a3c0b9817504a222640dc908f244e2da40108f15104a09c433d8b92904b153c2b08497070205bc1bb8b8f1a62469415e8c77053622dc04e8824a34b08f433f8d1e9e2b0dbc1c0828f113205d40b9854f0ac2423c24b889d242a0dbc1c0828f0a9e15840ba81731132423c24b889d037200845b481c104a20ddc90882bd234a484a44cc25106de0e04147817306ee05d478a9223241a227444c82bd037600841f3922507ce48565c7921b197d2266906889d02e605d44479213234a34c4627829b005e31dc0dd80210b9a22641058d1f042248528d2c88f113a15840b9855702ea120467c84a905360fa48d28c6aa427223c0b98175171e2e4c14d8b73037600841f39224a41b484c9068b8ea42709b41388c4ea1ef43dc14f829918f543de2b085570a9e15745d1829b17853c561b78381051e15842a78c9b1e2a2dda128c36f07020a3c2b0854f04a2326c5bb8b691e2b12546198273113a12046474b6996ee326c1b78381051e15840b9854f02ea06e484792270042125c643821107d2120c2f3803119162da448283f5010a1ec459f873f2431) (ReplayFast.packedGroup 6 0x2fac08b8aba97c70154218802517c53f3602a8431004a05cc0ba847f1976423c6248be38452253e8ce8e8883a70ebc0e9894f16a62f8c0ba817307d206ec010804917d6055460c914d02c6341a5f1c083075e253c5a981d3197605d40b983e9037600840118b8b19e22b14624804724912b1621e92512471253e0e9800307020dbc2f8894f0c86266411e82890cb126662f886430c5215842a784a72481066676c81990581253e4a78999158a1ba452e8b4f169610e45a14ac5929e26645b28ccb087a340a52eca5d196e10f46764a5d8882111c65949999332074c07f863b03312666041872b0aae158425781d3133208f40cc49998106074c409894f07020dbc14489991e1e485c52e8ac502ce32da52ec167188526662ab8561095e266452e815b16d92976136923c933302fc0b8837706fa266406d8343067e1b443588a5d1737160c7e6494f82ea05cc1f481d303760084041856107020dbc2ab837d211e11440248289095e1cac5cd8b69062e2f8c4a7826d2349253e0b7894f147e045c0b38be697c705845b54b698c522da406d90729737020c0e9872b0aae1584257817502e60fa40dd802100922e6c5f192231e1e05546084b9b82ea05cc1f481bb0042012422380db068648dc5b4c37706fa4274787833e8e571cac5a541d396d2074c5a580830e571a045ad41d3810608c4041924b000617c42b0854f03a62dcc029872b1736124c92380790e721e8c86987b317252e6e39581d316e6014c041817302ea423c5b49243172628d603c90d921a51cae0e98b83249610f42238b7b170e13547878a3483a7492c30d83e90e56074c5cd8c6b088e31bc26a8f0f17a605546014b9b8e560fa4925861b03a62da49268cf9088e343c26a8f0f17354936029836f070205d40b9908f0512009404183770cc60a6c86982bd0ee61dbc340817502e6423c0b7809504da071c4a3888f022e01245f141d38846020c00185610a9e124c926924f24aa014c86987730ede074c92b843d2472025292bc6811965074e0b981750372008421185f10c7a074c2e0525598d610f4631524f99f210f4661524d800617c41c0817306de05d4321865b0c7a0a240e981b900411cae041924b000617c42b0854f249a124c3d9802507d205cc0ba924f03720084023925500a601e439d873920b61e8c8698cf919861cac5f95255a49e05d40b983e903720084023925397a605540b18c031e1e31ba927c025249e31ac6318c2f0fee494682a9092a49f009402980790e761ce43b787a321a6314c3fb8cc2a49b020c925838102e60dbc0ba908f08a20a245b4924d00a6493a926d24d249f31ac3408c7aa49b009403c87390f4605d40b9908f21a6314c136824d13c5492e1d7808319e21a045b48d22a49305845f54ac5804a08a45625247804a00ac5bd40a1a17a0282921c029004a2dba91cc2290fed0c560238314a46b08c48684d678dba2d92592cb250856110466b923519a52c966578cbb086a32dc3748cca875f2c941d78d67169610bc5b48b469acf0ebc5928449086e359a8abd157088611246595157969610ec5a14b25875e020c592867f16b52c962248b2497372fcc0aa8c20875f020c1d789fb8d122e0a1d7c08313f608d40b98175004a0ebc8478b9b0d12333c659805522ad2e6e5b480830d122c9633f8cf8875f020c4fd8b2524720ebc9238b9b2485491e04192458d1202521d7c2350c5a15842ab854f0aba30f41d7867f00a6013c66f8c67175e095c09b5243846a0ebc33f804f1a1e12945db523d82b62ffa186c30d02aa30225cdc235075e19fc0278051061a30842528b9aa473009491c51598ac2155c2544d3f845645624fdc9fb01052c965928082990334fc311861f190134fe69f862718f5484602a8412964b059c4fdc68916951cb632190da8107020c90889fb192e020c5bb838106de1cb492181b903760a246198c5f049e00bc2f1822f0c162c9443d863110d61fac3f4809d20b648f41fa8c8b08a6321a921c9fb192e020c39692430a4205cc0ba802107ce0fa423183e7190e27ec64b80830e5a2ddc2b0854f191e124c23f8904a48700fc01e803b190e30cc5eb822f1b952c960b781b910420864619472d888a323a1b3c6070c61020e4fd8c9706ce020c11b8b3f007a08bc619408393f6325c1b380830e5a2cfc2248c8e8e5b00fc643843b191d0c360b981710a0a052a041c9fb192e0d9c8da802316ee15840b7854f061a00fc01e803b190e30cc5eb8c8f09260c4c23f87b10e5a073408b893f010625fa186c9fb192e0d9c8da802319262ddc59f8b25061a01e28dac5e10bc6321c0258c32861b1cec3b7905b004646ac643804b061a30ca651d1ab190d2c960b9817100aa014c0288c8b18be301c8a6850502a60ce46438c8f194e11fc303904e86cf0d9c649430d839a13542698bd7061a328a1b3c00313f6325c0ba8173248600842e385d506de0e040dc8289248a323c8da8367084610bc645853108410d9e6478c970cfa06e461981bb18be08645bb802f164a05a49238b3f00a601e407f80bf06cd491e64b81b9186606ec62f821908ba093c43d52458ac2153c249865aa487000c2b0854f07ce17142e992418926195a4fdc0030ac205cc2a7817513f6490401083e70926174c2f88656a483000c0dc836f07020a242ea85f10cb148fe19388c2a47b))))) (q (q (q (ReplayFast.packedGroup 6 0x28ce03a8ed893e701a425549998862183245bc15b1839223e040888f01aa2caa128c5f1002a005c1be855d0c2e0942447cb3f0102223c5a3807500e60ddc05f838105762cec14c88b716662cec1bb837d0676086c19289f0916f223c5a38211167e020403a8b3b00e62ca4045804d05322ccc192915a911f02fc5c948838c860ddc1be85f121b61aec19f487d8be218f2436c6bf0a29211e01b85ef164a1fda2f4c5c50b8e00820e9c60b1cd1066602c9088810727cc16a8a328103074c001888f033202040418cf104862662041c1d3111e06ec7e680811966020c0b981750c5a17a4436803d00420fa4667842904660fa40b98171108e21f4231852f0296220c0988c1090db0204041888f033217a40e981bb1f9a000c32185610a9e124c1c0836f0aba0a2445b8095045621b401d865b0bf213a22f4c1d3111e06ec7e680030332190c2b0854f09260e040b9836f02ea08ec144807f0042171432d408183a6223c0dd8fcd010605cc0ba80810bd20844121823b15761a2465d8c4919ae11fc018826d0bde43042128b25a0aa0fd22f4c0830d12000c44785610a9e074c0dd8fcd092606644cc8137010602041c0817306de05d465d847f1b9a0fa4010803d00760a246248beb04da17a24ccc1370ac2155c4cc4081911e066400185610aae2c9409b8081171626664cc84aa8103020c4478199164a04dc0e981bb0ac205cc2ab8175010200f45b7408183763f345bd843b0ac205cc2ab817501022dbe917802081032dbc115803b16d62dbc1b7837d062e0c1c04089fc964b074c447808304862f7a0ccc1d3111e06642b08557095206ec0b9817515770fa403f80208333223c1c083770332456252cc3e9095122de5c1826d0129223e55d836f07022c94144888f0106000c5d788b721ee22744f28a591a7e1db484390f9062648ca52ccbbb053231ca4f2cc2f05322e7a45bc38106de2c941448003116e27762e389e4916f223c0418baf06ee0e0415d8a5906de2c9414481d3000615840b9854f02ea3f342498c3b116e008478f921f13ba09b461b843b1891277603f89dc9e3f15842ab8f1e9f9b05cc0ba83e7007e008261dc88f01060ddc1c082bb14b20dbc592828903a6000c2b081730aae153c0ba8493116e008461d921f1e3f460c2574c3b810201fc4f94baf870229641b78b250512223c0e98083000615840b985570a9e05d45bf83e9095e2ebc010803f0926460c5efc68917152ebe00185570ac20e0459284af0c860dbc14485c70cb12e4e2b0840b24192c960e9856102e6155c0ba81b9007a00841f484ab157703c40e948b787d2074c0418b7f195e11fc07883e918ce0e041bb82bb175e0a6445b488f83a605cc0ba8a59199e0fa444781b9007a0082447cc6b1706074c041838106de0ddc144809504da084c07882bb17660a644ee807f111d296620581d30ac2155c4a7c0f1095521b60b9817510d621b4010474181e20aea1d7c40b22b1074e3a08b4b03a6333c02a8bdf01062e0c1d78a590ac2155c25484ab15762f8c6358137172608444a780949577074c3a08ccf1696020c1d78a5900060e040b9836f02ea10ac44e8cb3211e0a223a0c00301060ebc0e98a590ac20e040b9836f0aae05d43a0847b15762f7c25484ab23060a248478b25172630ec23f8caf17c6318a61dcb7f16e62f8e30a923497bf05cc0ba9243211e491a55dc74108f6020c1d781d314b2000c2b0838102e60dbc2ab8175165211fc5a1908f05123c7a3a0c00301060ebc0e98a590be215840b9854f02ea1d0455d8b37211e124c3d99158972708f409b4ac581b603fa55dc1d30ac2155c254836f07020704144808300060ebc0e9889d14b127fe126863c913b17c482547418006020c1d781d314b217c41c0817306de05d43a08431087a32bc8478289113a412c66f489d8ac2155c33184a88e83020c1d781d314b21d045bf823100aa05cc0ba889d16de423c9238b7b127f01e439d905b233a0fd244ec0030be2020c1c0836f03820a24340904b17251d0604183af03a62964001856107020dbc2a78025127e07041148ac505121d042498caf23061834661474197c624fc1b7838103820a244ff8741113927fe1f3836f07020704144808300060ebc0e98a590be205cc0ba8405004227962ea8658927f020c1d781d314b2000c2b0838106de155c2a7855d127e0a2461e82310be21834839493f97c6009404183af03a629642b081730a9e05d48478493157632bc49f8211047a319c0298a40927f05d40b981b902de08c44f2893f1102008402381dd17be045c4ff4abb804a020c02a8c3b0f7a1cfc55d4c3b80aa05d40b9908f004a020c1d781d314b208c403c873b20b63f3411e8c3a9f9b074c07f85610aae1c8438485b109520fd409b8c6298771c84384919f18c52f8e5f1873b010609b4135802500060ebc0e98a590be208c461d860d1f9a41ce8258c529f9b09ac2b081730aae153c0ba908f09263c7e8c184a8987709b40b981751876423c78f8cae97c7020c136826b075e074c52c8be300aa014c6338c3b047a489c023921497c7020c0128aba94b305cc0ba8b8b16a633c466b8025086201547e68a5904da31248478cbb1e3e1cec55dc23100f129665c58b5319e2335c7e684310ac205cc0b7854f02ea2f8c62481b9211e124c233897f14b22414010804703ba) (ReplayFast.packedGroup 6 0x82451a87a5008a030464391b501da2e9c027913e8f4b082451a87a513220fa459280c116de000c39d905b0d122db23d2c99107d22c9451a8209018205bc0ba80bd04d62dac3d2876d22462dbe03c8053009e03b45d14b6b800605d40b780bd050e1a246194a358412000c3448450932308245b58a35004600ac01486891322000a28ec0bd050e147251ac689146a333a5b5c0c1000605bc0ba8c8b00aa114403c873b20b61dbc5b58b6d017a01148da8ca296db11ec2478c8f217e321a5b5c0c1000609ac14387a5186511460b7817508a128d6060922093f709ac05e49918c1a05bc0ba80bd050e0252306c48f19651146011802b0052321c619848f050e02f2190c02321a10ae612a81e0841303040408209064201b44c8845105722dcc633860d18f50ae60608081064201b44c8820908a227ec15c8025241d0ae63058081009a030403c87390f460ae451a829b21a2322a51ac08100d6056c61049fb8102013464b8b8b18e6348c0128a3493230204190806d041226444fd8c9719ae2e2c6398b27804a2f8a4fdc20906422644040806b009a03044fd877922461eec03c9247004a009c5bf8b6d16d6135430480c7170d27ee060820906422644593860921a200944fd8b76964f03041048321164e000c040806b00da319c606912b19ca187c4418ce8964f034c040499196de33c421b8cce9107190c874449f9322349a228c451086e10c4678445199ae11246674321841237320f9c60f21a607cc1528ba6841301dc040816980de03fa060c003018208440b481e108a2223c104823102b6301a104c451042205a40f0888f010201c4110823118bd07860218b2682d311440b48b3f044e2cda0b4c22d046230ca060c003093e03041908211041207845bd8169045a314a104c61d1dae0ab400b8071110608220b4c1690012420c0b38d0e8643155c3318211064215842574b7b84220304228832116f62ccc0389083171f15842ab84ae96f70844060861d064215842ab8b7b20b2082415684b296f71144095837706fa359c19f40c188a208440608bbf008e05a2060c451042203045df8b57809605a2060c1e10181127e0018451093e2dec5c78b52893f11440f0821102d2011c24f8b2f02ca2d3a24fc23702ce341a0f0c45104220dbc1be8b570bfa05a4140804703c20c6c3738baf0642127a5d7cbaf16a6088c59d449f8ac22d5c10881690012155c24f4b5788a208442b08557177e0c845f78b8f16ae2d4a5f7c21108a22efc19085610aae2dec5abcb5708aa12aa5dfcbbf166e085459d4beb8da20d125efc72923c92efe1168221185d2dee11b8b7a975f08dc1108c72971f08bc11b8b3696f72d4c1168c4896af187443e4b278bfa0a1c0f149f3887210fc67845e982e605d42f448b782e605d42e985d50041114607e84510b711d9e0318dcc8b7303dc04044518ac2155c150c06313e505a614091448207108c78b40c3a06e4302001ccf50186000c07b8b8e8187000c5c78767008a0f9c0618bbf0206313c593816916ae00a402788b70b722c9463b845100f21cec39c82a10ede1e8c68f8e8d21ce34d436c8d38964b05cc0ba81bb00ea00823b3c767116f030c6e647678206313c65f85ef006e153c2b0849101862efc0018b8f0ece2d5c21e804f0b7244fa3b3c38106de05bc0ba803901f20a2c05e45b98422030c0818c4f0ac2155c1148217193631dc03a849f9dae12ba09ac5ef006e1d9c860410380062e3c2b0817302de153c0ba81b90086040c63b8135093e423c0108cbf09220fa405e8cdb04fe326c2dc80eb16ae00ac5f145b980062e3c0ba80430ac205cc24f81b92462008224fc003171e127c91580ed177d127e0398069116e2d5a09ac13508a32d5c21e844717be32fc6858c1d09aa114209ac1350846000c5c7804300d2336c21784251a3e32fc1248ddb016a310209ac003171e010c0dc817302ea423c01083e9197e109466d41038ac2155c081806d026911460aa8bee8207000c5c78043037215840b9855702ea00841f484ab0187000c0768b8e8007040c5ab80c3177e025c001806b116d0c86155806d1dae2c92001c0f50005040e0618bbf012e2dea061c561012e030c5ab8557017e12ac03480fd0005030e05f8561012e155c0618103010204d603a84aa820702fc2b08557095e030c0128097020604d41088239048245446278d1f0e76416c3b790931d1a1c4c65f8d3509be2fba09aced700e222da061cc77044231dc027808b012e2e7c698810322a2436406141038ac2153c24a84230862112421e844719b6347c65f8d0b0bea3bd400485312209030e045804f18ee2e7c6988135183a06cc01285610a9e025c24a837706fa454439d873920b61dbc86380c30e420a6466d8c9b0c420c948f983210b72347c391810317de0cec2288c4f048e129c505847f197d11462b0854f012e12548498e8d197e127c0248ef4826b31dc012804f026a2f7c8a8873b0e72416c863872119b611443d191f306462eba228c5b10c16184c68f8d39081a11448b48cbe97bf10c4224844719b6347c7878d0a975f1ce4863817302e21c8466d807302912e7e152860f1e1904d61108c76818706cc8ed87a303e607bc06185b9026a1c7a5c1c58303252dee03180f300052dbe2188cfc9653011c9134b258ac2155c51984a89577323c67c90d318d5)) (q (ReplayFast.packedGroup 6 0x1094676425184a20c8619080690b710ebe05a865684a3008c128832108aa0c7e1d78b5284a3008c59f888f00060c7c5a98251166e0a1c44e872a84a3008c44780ed0046000c190831f16a62cfc44785610aae2cac128889d095d09467878b3300ae000c3fc8b43006e17bc1f480c104d602b48608b250eca2cec3d18e2321a6184c5ad8b6104a2427218fc023111e000c3fc91570046223c19080030aba2d4c07685610aae183418f84ae8c1b2cac59f83e90ac20e040b9855706ee05d45928b3b05760a64458802104a212ba2aec023075f2d2c3448b3e86430c84011893f111d0c863b385b8861b018c255429d80c20a7215cc0ed111d082607b824c82d300dc2f790c0826b05cc0ba886f10e20082011c003026a008c0b48077057201b407f842304110ae6211808104131fe418641698006082409a8023084617c403b81690c2e0ae444e863d0e7a02020b4d1590047008c10480030ac20e042ab837707d22c940b4808100de0aec0f9c321095d05a607681350846000c3fc83e900462c94104861b0702155c1bb82bb171e190c190867514ba1ba484e869a826b04d449f8168826b05a407683e900462c9409a8053009e2e8a09ac37707d2008c5928381057607cc0ba81730aba00840b48209000646c406081351756318c14c860d116104d60dc8209000646c41f48023164a07cc060802b00f21cec39c905b0f460ebc09a847b21e20fd44f28e50826b030401183e9164a082400181b906ee0e0415d861b03e617c403b816f02ea02f413589ff026a2794306c63b10dd0ebe0b78175185e0ebc30681348abb05a4104800323620fa40118b2503e603041c0816f06ee05d4026807300de0aec190855d050e02f423d87af005629023d7c15b18110c8600a861b07d217c43218675064217622aec55d0d0232cc55d802b245115760b7817518a6330c014813500f209ac39d80bd20b6440a1d7cc2f18c600a490990f082d30ebc0408169199e01cc0ad8c1082d3020403b8169010201341d781f3041203040018b7f004a01e439c87a30aba185c6e6806d00d6319c6068ce90f5e45bc672455d8d02337a1d7c3af081624fa228c01721c90ebe040840b0412000c1d782b9802a005c2f886430c2e176415c83218aae0ddc1be855d0d6e1a6c3718696857315842ab83210ce907ce10480c1000607cc64582b908a2264464f895101021fc44124991800611440f98c8b057203047914451804a11445bb495183e624fe2b08557110703b42554825a2ce329a3f8c61719561ebe2b0855711060c8607384aa857310c464741f3864207cc6498447191d07ce1908423057201bc5d383e900462c9462f8053041203040018251193e07cc1528775222a1ebc78c8b768f5f46c44128c868e7b0a1c1264321857201bc5d383e900462c9462f8053041203040018321192611541288c9f1e4a07cc5bb877908a21cf2190c2b900e61eba15cc3e900462c9410480c1000605cc0ba8081004211448d88c87104a0ae464983210f5f0574603460d88f627ea190cc87037230cc2f780811b9637245eb42b998be0ddc1be909d1e1e11546538345180e0cbc46e40238012020402089510012020402080c105721834190921502c20024040804100463c8c5f947a581da0202306c003041202e600480b90101127e06d82ba853b185414e431f8c2e0c7a190c00901020114186c30d085610f4667430d995e10c465942b98012020410480030ac2155c30d83210572115418f830c8573014c0218041008a008c00480030182297415c849f179e01e409a873b0e7209ac82d87a321e2434c23d918317e5127e0228a5d00a6010c01180c1000601e439d873920b61e8c869849f1d0e0fd46218d0f08f604d41359182893f010c00185ef18a602e62f886430cae02e432c432180060824190849f0a3b15742a780090102011402084e2893f186c00485610aae115418f8b69095d0c86104800901020104929430d81da12ba15ccbdb02c60c3465b420980ee000c10482b908461fe48ab82b90412000c21187f9197610f467842b9818214743d28c73093e335c15c861506410ae628e87a518e6014c1048c9700ee000c30682b91891127e28e87a518e6014c1048c97093e32ec01580c1000605bc0ba87af001201bc3068bbb00f2312439d8739050e416c3d180bd1c4611ec8cf47af87d21474104817302ea1ebc62487e38372010c01047af84121e9428e8c73192e0304029849f197600ac03c873b20b644923d2c51d0412325c3d283e9164a010492447a5893e32ec01580c1000605bc0ba8cd700aa1e946248287008602f423d893e8f4b127c65d85ef00aa00ac060913e8c1b127c65d85ef005603040b7817500f204d439d826b20b644e405e449f8182000c0b9816f02ea0f9c022848f0ff202f41358287189200a43068c7303762c940108cd7009a01b403880791776306439d87390ede431c86087af0fae17b46918d2b1902127a306c02900ee014c03c873b0e721dbc3d190c121a616c42f68d230fc6349c5dd84d3094a11aa28ec20900ee0304001816f02ea1e943f88023005600a4306851c8fe31e944c88209146a2dac3f883e9164a01146594b6b8f4a2daa3f8cc6b00a6323c06084a5176648a43f84a35818226442f087a51e2e01e451a84a516d733e433f8c8e946b013c5d947a58d12) (q (ReplayFast.packedGroup 6 0x96681590350dea0ec40b6902f20562e0c19680bf0f22096416050f7828204ec01050f580e20aea879c571210d0cb61d9858316d20cb40c84c538df2314a878c2c10576188c8ca508d8ae24232872c7e30a2612b2263c4c70ac51d563aa90d9871a0f4a856c1b9037e0c626b3c3c51acd335e2c183b9205e40ac66b50a9878e464284ec3170c020c6a849c3c50679424623a84aea11f01cc0a74dcb878a372a61dc2f7187509de65b827686570edc3c1832aa11301ac0a450878a6240ca841c58f03394206360833ea0f71bd45915073876e1994154506d8b2646da399c733103141761178f389af335e41178d8ea0ab156c2a684e28a8716042a145418a820f72825c6230ce9337e358812b19bd40d6331919a98ef131435c86a518ed0b1633982c499b70ee42c18cdb233540b62148daaa03b0bdc19d500da0562d6a7f3c0cd0f693e7e7b2823316a93d965a0823719313c9635683189e4731841108b409e3f105c2c584a8904b0dec14446bd8c4e01b410545018b221af44128500827316041dc8b5b0272336a78bc30f070d3c360ad8dbe9dff0bdc360833c9deb1b8c1294ed99a463a4e032814e9d13466c743c8190ec234e272ec1df0e191c3e80e91af0e1d38760338e1c9ca3019c8ca4e23a05a2f6a70ac257049e019c8794dc9806e37226e5c141206937062bf8bda9b130f2481c4d7d8d8e2c726b3c6c7028a0cfa657c39d03a20bdc6574c438ae6310a69cc583216934d629884bf167534c62ba91e89a5742ec28b4d0f85ee1b3c27586f91a1d349e1ab834f141d06162ca83cd0309348e17c8105062d33d667a8aec9a3f1b4438a4d0f85ee13ac1e186fb1839342e2c5881299fb1ab418e4cf98d5a0c6a402c6ab03b20c720c2c805030a312267aca2b03d62a7a672c41709592aee1b9837b1575337e5b48cdba05a064266bcb691b820642635c1bf18d5334e8cd907b1705151e2a3905c98e719cc6394ccf86e60c5a661c6fb04c20e1a367c39d03be1aac18c432b86560a9a072c6c1191502ee05d86ce819b039406640e781ce479a071c17305f240e206ec0e301b932fe7ae83251d8132de3c08752995f049418b4ca78ae640f2090c0710415046e08d81210041328e82083d2989f15c46274c9f863a1f142734c9b8c860a2a64bc39d06f60c3c1444805a15e201403687e2991f18ec6ed4185830a2014038819c8523188c0dd873d0bb209841c38291008222da645c5910d35321e2b2903c99030dec1b6838104c931ee1bd836d0631037606e802093732b9c09889b898ef0bec34b4bdf97be4722450c3190636011c0f1489f913e22842ec4c738796312412e80e9168641b427f82c498d70be401046cf8aea0632365c6cf0d95319e2b8849084cb411c132838698c701b48ca4c5385f60e1a52cc3eb14b1313e1fd8490989316541e68714988704940c6466f8cde1762365c6cb0bb1308629d8c2098831b042684c3b878a0e1a3dbc0430f6d30de0ec825698430fec2734b6b873e2daa60ec5d90d8a081419e46c58d761b142ec40cb85ee032a604c1d104ad301e2c584ae845308a47444bf38dea42a2395c4290e55094630a8250973f01645cf4bef8bde385218fc43f063d2f8e2148d7c96d71ab45b54bdb876e44c259dc57316752cae2378b2a97af177c1b34bbf87263e7a151c22305452eee1ce900c976701ac8e74baf805e424a5d5c0591c452e9e1ca8b6e96d3160c5b44b5b87662d6a5d1c587236d2e4e2c386fe8d7b164435e4b8f8ade47a25c5c0611d25129e30d84a6971311048b84b8780ca43fa5bfc21f222d1f5e02f87d69687164c5a147af8bfa1eba592c3e916491f1602587c48efb09243be4b7b88be3102409c07510251d2e025874a96ef0ee4817902b0b062da40c886b1025614625b9c5670972167a5b7c56b24152db6091818c96d70bdc87a4b6987721c025b0c1f922012d6e2bf8efe968f16241e3869a96870f24074819c967f15ec2ce4b3b824a2cde35684e4965745dc2494abb85f221c252ec12f0b4529062bc85690b3928d65c48b870ac527ee0a28e5c8dff15bc2d74543a15a0642195d02b0e061bfc2a1832b0f212796257854b0b5d26462c08131032125462be86f50b3e42a43ed8663205e206c05f8192927f1674458d0a70e01223e1e18d8890230eb433282d1102121c615e82c1011a3f9a386c39d1eca0c6235ec66d0d7a1c32437c52d0b5d209633385d88e6f1cdc0c947f18d7a46823f1c3cd22811ebe021828703cd1d9e243848b0ac51cf62fc872c8e571784840910a89bb416c26e460d80ce090c22d455d8b6a162c22c8c410a3b15c425f91ea864315c42378e0a863f088c16442b980ca4242128c0c7229638820f9c17302ea1f8a09ac3fb08d9030601b912c81730c941fb4023800615841c081730aae0ddc0ba802304a20c844478b3f169e0ae45958b4b063e15745a383e923622d0c21c851d16760aec14c80b9018222c40f980208183008c19082b90aba2d1c1f4831f000605cc0ba80b9018206e430640c180460c842ae8b47063e000c15c851d167e2cac59d82990172030420c837707020aec12681348c1b106401040b98ac2155c05c84ae8a3b094401183210aba2d1c1f4851d1649157615c8b92863f0c84011831e8573008c19082b888ab11546698ccf087232ba22ac455196e10b46594455884e) (ReplayFast.packedGroup 6 0x17dc31b86e10a4606b450f8a2b0a5228949038a1ea49b19444f55207896e02547f78ff31f6a194418481692293437c33745238c7218dc36c85f1143e17d43709149145612ec291857109ce13840888559097e125c51380970af2060c4a1924d02fa1f2c2cd51498dba1b845c94f2d8ade45242d745238a46289c2b88f2ca2eb3c2c2138f00a29f04bc1d88278a06715b429690329577481c32b86fb229d1f7e5df917513211cc616b90d885f70bec3388aba8d171a2c39887de99a7334c3d047978dea096c3cb8bdaa4f749ec2564f799ef2110c21b8f68a52703ec62151fd871e4a4a8a0c39323f944e6070914087030e04011864d06de0a3a208c061082125461dc895090e344e443847ab82561eaa871c63521c50c060b98300a54f02c46214e5d8be63972952c40d212d406e2bd901b0b394a8e2829280a5434254206901ca53f02cc621529d8b2603648db529b9b4a10ec6dc529989be0c5a94bc39503011cce3999020a22f445c0c0529586d20cfa949c39514ad4a46008800901794a3e2bd857d0af2275a946c55509551f1e3e38316a517134c18d528987562642943c07121fd4a162aa855f095d4a0e2c58516a50301cc210527f8eb2167a93ec6290bb149ee60384209ef33dbc2158f78a4c749846d292631b7136566cd8d930852365293cc39502fd48ae9158818916322c42cf501ba0361f6a93bc57b226d0dce1b98369063149d635684e8a4cb06e493252738a7611aa7b2c3ad17e5363e6c78f64a4e315542af84a8a4df159c512526d8ad22602935c58b14b1310e1cf8c4285f3130c17c4e1b85f6386a7cfc4431f6930ee0b88c3a9b1f08c47cf4d859b1e3612934c38f030149869308fc108563f7a933cdb31d7a055473a5265837a0a2a931c4291b59498621b84431f51497e6cc822d1dd149762fe865ea4b709bc1368dfca4b3056c750525782b63af292ac5f30bee0c620ebc1d700920c72929c3bb077a0d0a49fc57b127d363e11982310436363a08dc39f18d60c6c18c81b9023549468578514a49f0ed413c523d837248f276fc0af00410be617c8edea49b15a44a1522d8b7e48b2925c3ab07a549262b485671305491e2fa84e0a4871764920c01d029148f60dd824ca4731d445d352379fa63fb421b8db2a44b48940014f39871e0e344ab47598eb2064276dc38f128509e62be827903213a5637b82f71d2935e676d8237044635e276dcedb042a08b46bc4edb9db608846c04d85a46e3ce411b8d84a46f08841118d9aa46b01ac036901ca467159c4e75231871a228a917c56715f948ae3cc859e9bcb37941398ee8a42b15f41d58736a0f70ed48f050419b3205847354e879d4236640aa8e6a99a71e642d046a3a05640bc12e82e10786334a350c6a30d4135f623780b521312dbe5d3904121b12bbe04e865116dd29261da8990926f100c1064785959e1e141aa8a2a8f0b1e142c88acf21520d2c576478585de24dc3c249d38ad62efa3c2cacf034a274c1b4836d07321e1406d82c10cc62bbc4ec919b0b06292440c47858f0a2c8a4e9c3dd077a274c577c34b15dd274e57689d9153e160c4e94a498ec242d4576478593b229245768785153d29262c18a391492274e7438bda8f0b19942c1816d05ea0ecc37a82cd0722096c40a875b0f0924de1778eef07760db41cd8399034a24dc0fc849e926f2b3c49b8a9f059a299a49bc93720f627645918a67153e160c1dc866517b6205440b881907221e1c3b082f3132235f23c2c7850e0a485415349b993a626e27c5c1f90216223a79acf8b064e3cd249bc16b02da24da913c3071de502ee1d080ba96db15cc1d080b716d9488e0389070a2e30f0c8b8521f8d8e052a90bc58b16ed48561978190a42705145a151138366444c0f846938c4a1a4a392c3b107722bba1c8c25b07221c92907c2430de1337e1e181f90772160c5b08cdf0679483658c865114cd482e2fe8656a39f14f40bf4715878e16448e786670e29462635f9188a3cf05c419051cf8b221764365866d0e2947061e0871907b946d617f833ca3630b740fc83c30fe90c0637c8301070d46be817902b19a504d631d853b026946b632e8518a333105c2354365837206ec12742f386ca0bcc8cc51898a6244ca58fc581163d415e1de90569a3f0f1c68f4cb78c3617625b7d189196e2dba167c1f9059d46961e181f905c646943b0881916d2466c35886632381469617183b90b062e0c0c880bf025646768ce888ea3430f1c360919f8e321a6a625c3bb0e321b0462540e5878e03928cec37b16c1322e1e386c10e32322a8ccc33d03d20a9a8c8c71902a1460e10182baa2ef0974822828b008617dc0f2517385fe1d1e3518746a2e340bc8158cd706f6334a8b7c5f309cd45a62fb828c98c718746314cd38772334a418c75102fd1aa602588308d431aa42ec469d8086010418b466f8d4216cc34e46698cd219ba8b3c5e30399459632284b2a2b70c6c0238318a2b3160c1dc819097070ee45c14d279a4e2b5c1a88a14a2af059c6e1514d88de19cc2574d2b8b1634aa4e9c133025e274a8a5d1ad057d41961fd9064a28b17e432c514184c6466289cc1bd03760af2898c20322ca01ac15f512d88ea382a895c317213a078a892c5fd0cb1445e3998702a2071bec8b946718cd619c42ec5101897e14bc2e4c57107f61382196c5c90cb1)))) (q (q (ReplayFast.packedGroup 6 0xf048cf425188de1ff20ebc21504a1070603291d683371b74370819b084607042068eb483831b7437086d9226e066c0e08f2d1fed0706108842322ea3ad4124824b048610340e081d71f92404c7908f951d9200dc192805d1d1a1d943d190d303de404414c84a51c9d075e21c8a0683833d3421c8f62833744dc21186e10dba3e240cd81c11ec6090c6d88dbf081a056c0eb41c18382108c216854f1b62090c7a941c19fee3d7412181671b6d066e7c4913704221b6437086dd038236c4124824b16f614340cd8ff7200a02547ee8f8d0bda14240af8ec106420ae4191877b0ee61dbc2dd80f71bfd14267fb81651cf1066e36e86e1038214346d88b7b084615c489b824b04923e2410886d90336404c7f28f211f2a0c242f685110eca1e8c3bd87d506463b2428484e5210e130c74945098a120ae2288c1c90b7609bc70287f9201d142636e86e10db2404c1248f210bda0c241258f95042216dc288858f0b0a3b243ea83250a121dcc1ac876f07a216ec0d781831c0916de2668b7b0ece465a0cdc6e10dba07046d88b7b038a108c2b89137049609247c482110db210b47f58cab1e160c242f687450eca1dac3d187fb0d3e16dc7108ebb0336144434a9086833710b47f5819b02ca39ca0cdc4231e160c242f687451b62066c34a4745839216ec1378df70ff23fa20cdc7650ed61e8c3fd869f0b6e38845d58ebb1c82066c5c3469588461334405850d9a0633a42168d1a83833e2489b86d90dc21b7428681c10d2a340c68d8c5b088e09245b246958dba1b847c48423081a075c2ae8f0d0dba1b847c484230a9f10340af81d68a1b404c8028d47088e15746e241c18dba1b847c48423081a075c0e0836f0aba057c78645098f1a1e2c87687a3240d075e7608ec91856111c2ae8d7683831b7430c86d9038a108c89b8f8903d2070474081d7064a14220ebc3e703ae0c741b9831925421024266837d0d2a15c42ec84710ac6143428086d48a130c2421181c50dc21b7428485b50e8a10245c9854f09762b3a2a7c15f1fed14261848f8907ce108c0e286d90c321b8436e86b90d8e142428685d90a9e15743a28409231e11c43f7454f8a9e340c2d784bb15553a060e0840d037e0054006842108121b1c190836f1a8e30ac18c83091d013e261f38423038a1b6430c86e10dba0dc437c86fb1a3a352468285d9088e10b40dc81bb215a2d9c6758c5d190a16d420683090d8e30b4740c32511851d160248e808b6300bc13680991f121d142d8876d0b753e265d580990e861dd26d8cdb11f663e247f24fb3886a111c7ee4db19b7e36dc2168db09d033a046df81651ac53a060b381611d013ad675a8fb2a2eb45d46d48dbf087236da8bad175088e11047df51759f9210f47fb4f8988623fda75acf89081610b475a4fb39f663f9421c8eb4a26f071430c84230c7932ae7bf8cab195a1572870c2151e81437e13f87c49b3b185487041c5838a367275acfbf084e3f720e2d0df0e52071489b86390bea17c431b86190dc21b7420685b50d8e394475a84391e5b057c7604eb59d6a3d341928fbf097612dc5078f2d1415148e2918d9da1be071489b85f50bee1b6436e91752456109c6ce8feaa4573ecc2168fbe8a47437c2fa86370dba148c2068a0782be3ad2291d0df038a44dc2fb85db0db21b7421c85230eca025401b92b50399148e89b90df08721e8c30c86390e5216d43638e510c6e103486f81c50a461b74503815f1d51281e2068f5d1d8201741928a0705a207ba903c69f0b6e388286fc5f10dc21b7486f8ff7232f403c8a4c6871f29437e07e87289f133f242128ff68e5317d437086dd0e523f2436e86e10e5236fc36e86e10c6e44dc9038729838a17dc36c86dd02ce1ca46e28d831b3b00dc18491491d191ca636e85f502ce36a21fcd0df039907160e28357226e148c2fb86e10dba4ab41a8852716061b1c56c41c581fa0d5c89b85230be217dc0e282d5044e295c14680b5258a2bf20e2c3570a4617c42fb86d9038a295c3868355156d07162fb85f5226e1b74370852306ae3e5439481c507f22adc0e183491dc62b6421386c70b6a3b920e2c5f7038a35ea394c22d08823b8a1fcc6d90bee0dcc63d831d06ae44dc29186390bea18dc01d808700c601a40328067057640745458ad903d63ccc2138f30838b44dc31c85f50be217dc2ed86d90dc21b740e28f911ee24aec21382151b3a3dec79d92af0b6907160e281c30ca20fe47b984391f290fe67c48f6b07f21ca433751378a4618dc57b86370c720d5c50f4ca3994640822a0c57b245644da291c5f50be217dc31b86d90dc21b742a08522a14f15f42cf90a716d115062a0925f14b6465c95e8355157d465e1738a9103524aa48cb898115de2c3292fc54125864ae40d692c7257a497c16a835514854b1e95492c7097612dc58c52c7812a08b46d952b9835a150407e92b9257a4b1c25d8ff6a58f299c5678b1903864b1625b8094a58706b42948527163a1b1c1a88aeca58308546c1454b8ab2152c27052bf8b0a40022a8c5510b5d4af61cb837307b94aee118822d1dd94ae607b8498916315ec45852b78ae213822a0c2ed0a814ad604a830920094ace033820aa563204c957c6c720b14ab6790822d1b7d15061cc8540a557156463352a981f61262903c42b02b63f942068ec88a471b642f886390bea) (ReplayFast.packedGroup 6 0x346c3fec6df19991f5630f8775992219fc67d46418bbe33fa20dc67f1a8507be0f783f18abe15544a741ef848a092464c823b18ea07bc1f880f118ea306c192837f06f20cec1c182bb250a0fa437d86f90a9a06e43108d1b0bb233cc65e85fd1de2348423e8a7c83df092411d8c7503de1dd488a841b01e22ef402c80f71e322e3220dc2450492326411d8c7507e30a6c1f841ef849208ec63a805f0846103469683270c26091464c8211175607c45de829b094a349202fc24504760924108837906fe19043d1805f18ea32643ea8c1b0ffa33640f78f1108ae34b419e841b25451ff602f82490c8208ec57a8c7483df017c12482110c821e8c11d8c75048a32643ea8c1b0df21bdc3fe8bbd053201645d581ef21ce18141918bc31a591ff6124823b048a017c64c880b07d2084432087a318ea1bec2af83850aaa15340dc84a51a4a183c14d81f10ffa0c9c3498d2c8ffb15342ad8ce88fab01743ea832521a633640f783f19a06349202fc641218e1e8c122823b04220de41bf8ba90ffa1fac82d8b650676017c3058b7f174a388437c85550dee156c5ce8bb118520fc4607851700c21b54869861f18450fc637d855f070a15542a681b907d218943498d1b0bfa18046058c1f184a0fc46094bb1982e0c9c8dc8c2a974b2dfc3058ba5173a2ec461483270ef630ae0f88c0f053612946114bb19e221c846074ba58c16388202fc23b16ca19048638c05174a316c634805f0e112e965b2823b180a0dfc1bc833b042209143208ba923260e0c61586250c42320c15e8c7d06522ec422b8a7b053e2e92615cd4700d20fa437d86f9037217643008c7f1856320c194868f0d6a13b4279842108ae31c26a3c607190630ae7888bb182be31c25b2c211047609143208ba90ffa1fac82d8b650c0a182c6e28c5a96cb084411d82450c822ea43d186f90dee2d946158b7f23e60c8c6a38bb11baf18945e1c5130da92ec686382110f46434c8f9832316fe157c37c85550a9a1bdc2ad8bb10daa187c0788bc2976313b420980f11761351e10886410f46439c0788bc698572d9411d8641218e30ac3848c68985708ec10882450c822ea43fe87eb20b60de41bf8d47067a3714310855f0aaa30ac2574dc586fe0de411d8d47067a0fa437d86f90a9a156c0dc8d1b0bb231943008c7f23922f5415c850509c1351e1f486fb0abe0e142aa854d037218943498d1b0bfa18046328c6d18f20fc463f4b6596ca351c042840c9a8f084411d82450c822ea43d18dc501e2351a6e2c23b18d2016c5d2c0f117492d96108823b048a19045d487a316ca03c46a38c6900b62e926a3cb7f00c22ec25e2cc6d00c233425b2c0f1178a084411d82450c822ea43d18b6516fe0c9c5e34bc587d20dfc1bc823b067a0844122864117521e8c37d83830df206e46a382bb1b8a375c5bf829b178a188468d85d9175a17f48278bc108fa2ed26ebc3e90df61be40dc8ba5053e31f43108d1b0bb231942fe904f18f211f46364dc5810a29ea6a3c37f06f208ec19e8db107d2092437d86f903721bbc30085d91857107488d4ba98f460de41bf8c610c1630ac19e8ca9064e439c3bd81f100b232346a38ba89b63141488d4d478dee00146448453094a2b7c3328ca0985730ac3f5905b218e1bec2af83850aaa15340dc8721191a0fa431286931a3617f43008c89192232741f88ca49857182c0dc8c2b139232a46528d470db63252320c2450476092410881b90f4e1fa43208c9918c2182c4e48ca5185632a46a38c9509a632242f091ab09ae00d45ec4d478c16272465286fb054632243f0861f194219f46484c2b8c16272465286310bc2322468d84d3192a32448dc867d191a188465046418fd21e9c11d824904221ff463a864119b2457c124823b04221fa43fe8c750f4e190466c829d049234b411d8c750df61bdc14a829b1856349268dc6fb0df206e41f386030bb10fc62f2847d07e11906124823b048a1bec2af83850aaa15342ad81b907d2202c3208d2d0d263c44674c60109c11906124823b048a202c65e83df07d231d410886fb0df20de41bf81b90d62184c193833d083617642ed85fd0c02348469491c90d1e2fb43208d2519d2340e14c84a5177933a663a83270c2601a410881f10eee1f4c35a84ed220a0ae422b8c1b02be3422320c29b0c82444a20dcc75064e0e0c1bc8621057a349414d8a7b0836115c53f8d0909e6059460d82b917d9202e1f48c750df60e0c2af86f9070a15541bc854d06fe06e430184530d261764696833d0c420c9c15e8d25053629ea3fec6fb0df206e440583e919d2180c2ec86210ff933a61f486fb0df206e467485d90c0a1884681867f1989340e2f0863099d317f43008bdf0c161a1463c4bdf8d0a272469b480b8ffa202c5ef829516ca0a74655c68919a1316e304860b18d12f7e37d86f717be30ae30f867497bf2f7c61586891a0130ae19385b70bc23bdc6584bdf98d21d14632480b8df61be40dc83e70c061764302861f10162d963448c6c9017202c3448d0123723342405c9c91016281e3448cee9017134c3448cfe8ffb19fc3448cfa8ff7336465e842b16a91e3630a8213175640dc0b4478b84de375a3b5c5ff20651d162f0842922151a5627786110d6916de30586308a9f0c2c5ef435d87520b441e9835d055114463328bf28a1b0eac2be90b28a13)) (q (ReplayFast.packedGroup 6 0x2e410881b9166a319402985dd230a1e8c3f48b7f175b112465a4b7f8c161ff68a187fd1981177665886f90dee33242ee85130c4a10342ed86d508460c8c1fb4b3580be18b412a82110bc2110c598905b0fd616dc3fe8c790d0631b2598c5e1088645f22eec6fb0abe0e142aa854d199232c41f4869288232dfc5988bad178602e45da810504222cd42ee84110bbe2ee60b38d14882310dc2db87ed02ce448c208915100d62ee25e1c4df1769177602f862d04aa2f0c68d85dd0bbe2e5c69b827f091e48b25e1c21116fe2cc45d68b35086e311c2db4bb582ce05845f44bad96fe2cc421b805504222eb45da84d318fd2ed668d860522512eb65988b7f09a6346c302821109aa10dc5d6816117f12eb662389c896632dfc02f862d04aa2cf45da84d300c2346c02f821116be177c26a8b3106162eb45b190e70d1e47525dac05f1a3608445a8843323722d8c5d6c61f17592dfe68d805f0c5a09545bf8b490c422eb64008b5c96ff017c31687d904a92cd60b38c709017059c68c47d99a360fbc3fe850318d2337402985dd0cee338430f8ce7100e112c3ec84d502c22f82281cd1b0c060f9c37d855f070a15542a681b90d2618842818d410cee01f2281cd1b0c420fbc2818d3318fa1774029880708961f6426a816117e9140e33b81671a1a13540b08bf0853b1bec37b8675052a0a720cbc48307e902e60cb82470172140c5d881970172202c3fe85030cee253a405c0b9032e140c108880a929f056c60f480b929e1ff4303805321ce1e8c3f4815b1846307c8a18683088610dc4058c0e8ffb1bec3fe480b8c42346c65a47d999aa32e468886211a35140e123805f04222d5459e8b350a0620045ae862116921f64405843316a1200637d867716b21ff614091248a07084402f8d1b168a2004164c43b169902e60cb824706fe0de419d805f04221be437b82c901722d5459e8b3516c6182c74586250f46346c36a87e9168a140c85c8b508173253c05c86250ff902e602983e90df61be437b81b91a3617642ed860116fe2ec405c86d50a062eb205cc0b918512eb63058053017218c46058c25182e2eb43f54bb182b6306a5d6d05b17112dfe37c86f716fe34b465e86d50882140c6844b7f8df21bdc2258443199232e4315c5030da90b260cb824706fe0de419d805f042218ac68d82c90ff607bc5bf8ba9886e110c6584b7f80be202c5a442c99a762dfc5d48b55167a2d1419282c89753056c5bfc6f90dee306c6148c0f1816316c36a84ed082644ec3a2462b80be18ac59e894f82b63012315c05f0c56187c5b187fd82b630a2315c60500be34ec0cb824706fe0de419d82110c561ff41928b351836303c21b913d129d1ff6302824700be08442aa855b23e61de43dd87fd09da145c5bf8c0f02b62d225bfc05f0826202c21b8c1b0ff6055c5b2c4d517d9202e02f8b55166a10a40ab8b4509aa2cc23fec2110c0a47cc3d187e90b7e091c02f86fb1016253c3fe82dd0cb2056c5aa8b5d0cee2d62405c60500be084466c880b139233ac36b8ce290172d24225880b19a91ff6108860523e61e8c3f4824700be1ff44a7cb35183610dc4e48c2d0dae30923fec7fd084646a23fec94f0ffa056c5ae47fd8dee199457587fd15bd253e53d8a7f0ffb13c43fe86df1a1210dc5a847fd9a5e10dc5b3419780be095431a81968c8333342158b66832f06e41bf83790676017c12a85f7032e1bec37c85550ab6346c2ec83e90a3e1ff437386e90c7619044a78b6519d62dfc2158c0b198e13dc3f34b7f966a0c9c27b88e296cb2d8c673842b1991253e59e8c69085631923fec3e903de18ec320c5550ab60fa428f837f06f20cec37b88df1212244420dc6b319060c9461441ef83de2d4466a842b197107be0f78b45086a32c20f7c42708822d220cbc6fb0df2155437b86190daa1764370920880bf08ec122805f03de19040cb841b0ffa189468d8ba48ffb253c20dcf110ffa346c1bf837906761b7c361841b19591ff640584290ff92aa626b8bdc88371be437b86d50dbe187c20d41978c8207bc02f823b049208440cb8b65173a15542ad851f09a613545548c2902ae2fea554c37106fe0c6c1bc833b16fe30146348bd518fe0ca427b830b15512dfe1938b7f184a2f3460785df06161a3c8ea877a96ff2dfc27b815717c12dfe1938ae896cb2dfc5b28c0f02ae2f8426f86ee832f190402f84230aaa156c03481970a3244140789284832f19040f7805f048a08ec108806907d200f41c1855f06fe156c0dc80f701e242140108101021e13540cb8cc918ca32245be8bad0c0e39a20cbc3df0876304c6368b85176a017474581b30062022c0cb47d581162e7a320c05f084608ec1bc837f00ca1904206833d0faa14146d8910525091f5602f81ef0faa2e965d28cb9087633ba5d2c43f088a32d23eac64103de091468d86210faa325433f8d108fab09143208d1b0c42017c0f784450ee919060f7805f048a08ec108894f0faa2e7428384d50c811f561bc837f0faa0cf415c894f0c822e765ce842f087632c25ceccd1085232d2320cc5b09a62e742178d010c822f146368be519fe0c9c34791f3061647525ceccab19191f563ea894e96ff2dfc214843319712dfe66a843f1961253e4a78b6588662bd62178cee929f33542228cd08fab1f54405c6df19d51f56214842f0faa) (q (ReplayFast.packedGroup 6 0x7bc2a6855b09d2415430086e717da1bec341865717e12eb60028be2941b1ac4205855506f20dfc2ad8c1b0a3e0cfc27b832914192ea637d86f7055a412a5c4c23716b12dfe1ed871c90032004596c55b0a9a138244cc22123092006013916320a913d631985d883df009c2af854d0926078424841db89ea076c59681ef11321ba44004b2d965a13d40ed84d516cb2d945a48cd1088e33525b2cb65169a10b45a84b65886210d46774b2d913213d40ed80270a9a156c59686a920ea07ba596c37115eb0dfc67c4899913213d40ed88df96aa237c66c4aa997522d242148b449133076c27a87d9a19e2d3421b8cd089eb13d4031855503b6157c2554495892a0a4a39cccd9197a109467944f58846009c27a462b888a10b466c45dd99aa2bd46844497892e177466a842519dd177621c842719a1125e6588cb5085a32e20edc42303b6125c2a7c027223d076e0ed81d90846153c65e8293092a07560ec81d4892b009c2af854d16ae437c24a45bd804e0dc4354837f0bb9153e0ed84490896009c1b8837f196a1aa468d86210a9e1774688454f8372180c598840b0cfe1f64648449783b62d1468d862116ba07645aa867d169902e65ae8b3d07060de415e8b41043e02e20edc1db0876110c2118027223e2d320fbc1b30d1e0cbc2de920103ed076e01381d905922d54211911e83b306e42fb841081730a6c4f8405f8df21bdc312862a80a3416444c8812804f017c05c823d00a2009c3148d1b03b2076c5aa82c9887a33ca0edc443059107665a28bad1979009e0288027017208f402f8b4919b21124668405180a2009c66880b900a208e464881b901722cc42fe8051047a33cc06fc68519ed01460dc80b900a2180459880270e72059c0b08cd509ae2f82028c739017208e411e82110372125c55486291662346c2ed81db03b2037c3418cbd183600ac23e80512435037e03a80df165a1ef43438c89195232945ec868f0a9d2cb603a8bb501bf0fa42a6855b020a008427083830abe141487f865d01be3982554c4970c9a2aa439c8027017208e411e821119b232345ef87eb20b6059c0b08cd517c21354658802b1e25125e39c8027017206e424b86031662059c0b08cd509aa2f8224bcb2d15521ce405c823904222d942fe8cc1193a125c5ef4b65965a009c05c823903722cc459ac68919192cc637d86f907d249f2596c027017208f437d86f90372336469083e90c5217f42ec4aa9817208f411c8aa9004e02e411c86fb0abe0e142aa854d03722cb43448607191a32a464e83e90bfa1a4a596c027017208e411e86f919323364690868107d217f43968d2495531a1c3418c988e73009c05c8239047a017c37d86f903722d545a08b4907d218a42ec85fd0d0a2d62013c05f004e1ce45a647bd8a0e1e3a39cc0b9047a017c0138b5504721a245a04611a1b612a22eec4d52515009e05c823d0bba237c05c823d0bba015420586110e721ef439f8aa9004e2fb439dc4d511651ce63088d1b0c0a468a308c0b9047a177402a840b197a00ac5548739218e1cec02a87090c222cd4696473b881601542ee80b9047a32f40158aa90e72431c39d905b1a122e243b88d291a5a1b5c6974aa9817208f459645dd817208e437d86f90bba0f9c30190db0eea1ff6344867d1941177602a821117c61774663816702c22aa465c478f8df21bdc31383390da9177610884370c12015489444978fd6416c59843598d122d3218acb4d088a2d42151d04d0b6d075668d86211a4a32643408cf28173017c1bc837f01720a8c2ee87fd04aa31d45b2833d06b233640ea83150abe1534140827f092e12541494497889e22ca0eac3e916ca34b419386fb0abe1be42a686f7037232f418a81d5050209fc16e85d91a42125c5c68621090629f4692866515c90c564038105062a1bbc282908e86b3084415187fd18ea17745b28d2d230a1de4891805308160d6465e802b16590d663fe82a30bba017c12a8c7516ca34b410891850ef21eec3b88d090816448c029835904fe2e340128b2c86b334b48c287770f1e0c9c37b874b060a0d640b083d117da0c5437585ad0e392d960b38d09166b1b7c6974b2d99b2017c10880790ff610d40b08b651a11237e2188cf29167059c684480782c22fb23fec6350ff920063208cea8ffb06e42fb8411048e177437d86f91a3617643fe8cb10056200421e8cd09003084440086dd19d52006634805319ce48a48c247fd8aaa0de437b837f0ab61ff42158801067a201c31d891111be0c9c3598c8512121ba428a4807990632a4108838306f218ec14e82bd1a820a6c45948018a9a156c36c86e109c11ff63fe8cc90dba33323fecc65042246143bc87bb0ee232e43748ccc8bbb0a8c02f81b916aa17dc31a8d1b168a10442ee8b630dba2d9a2eecb49167a08441938ef7169210945a644118df61be41f48cb6854702e402f862d04aa10442ee8b3d168a1ff45a482a300b22cb440084a516b90a8e02f87fd1692182c10886f90dee0a8c3f487a321ce47cc5b183231bad0a8e02f87fd169201cc2f0860b04220a8c5a88505166a2d8c4038423100244145ae4b35881a108c31847fd8bc2182c02f821100c210a44038b630ffa27245af86d716cd1ff6214806122791776208805f0c5a095410885dd00aa2f8c21b86090ffa10dc02a913c8bbb104402f862d04aa) (ReplayFast.packedGroup 6 0x1254354860307ce1bec2af83850aaa15340dc8693089e425a03bcca1043a31f201ac0051a361a0c01a86870cf2326430b8ca0806b03bc03b80051a36125433c80f908d6188401a40f98c2e03e20f7c1d90539078e03b8d8e81df16f400240358d0619e46924005804e00140f18a3300ea26d400280ef03b200d40f787a883c703bc00281d903c600d40ed81ef197a31d401585e708fa014c1fa87b10e7e088403c41ef855a03be00281d907d2078c0ed86fb0df206e413f8cc11a4200ac0778d330c4217643008d3703de31e4305822500a601e489187ed139107be13f800501de34cc0ec8d21006a009c03a8ed70d123272077c27f000a009c1c183790cc603bc63c8a33243209fc00280ef18f2009c5198663110103be13f803503de330423f8b91000a076469081e30056076c1128f290cfe2f040778c9c83df00140f7802707060de40dc82ab19822dd42fe82810cc62cc46448235057a319414d89f4855700140ec81ef0f6e078c0158077000a076401a82ab08da07bc85f905b0fd62f642f0880103b61ef42db8c788f7b200400281e303b606e459886011a6e2f5c03e87bd129d200611b81e2855700140ec81e303de076c013855f143208d41408d21044a31e4519862900ea3b5c155927a846b08d400281d903c606e464c8c9d044a17f45988c60846b00140ec81e303de08d43dbcbd91a4100160f18077006a07bc00281db004e32c43db8cd908ce200466e81e105022e04646847f046a2862400c00519621edc66c803503c601dc23381ef03b6009c23e823714311ede0f18005196201dc01a81ef03b61bec37c81b90bee09fc66e847d0cf2338430b85d9120a33ac374846483c700140f181d90f6e323401a81ef0d0e2f6466e47b783c600140ec803503de1bec2af85550dee0a0466e86790f6e33820f1c00503c62d2407e8035000a2cd466c427f83de2f620f1c1ef03c609fc5ec8b5884ff09fc4004b7587d21bec37c81b9198233142fe86210bb109fe034803d004e09fa0f1c1db03c60ab465e80f1177a03f407b8c9920ee2e324daced711030aac94242ad8d0600d2151d1d709d109fe22b808683c700d40cbc68316a903e60b38d10806b1bec0f789b5000a33440ec8cf301f2001466881d919e600d465a85e103b61bec37b862111021a1433a8c9104fe0ab45c28c6d0546065a07cc67719f500d665a800519a2076467981ef03b6009c01a8b8503c633dc24180f919fe2dd451240f9996a120c07c4881846608dc1118c91169a463463640f9944a2c3407c823708ae2d320f1c6fb24b903e634c8b2c806b001466881d919e6009c02181e30c02076c01a8b2d0a76287a01ac23704662d3407c8c90800b07bc0028035110233cc2058ba919ee009c2af8555044631b433b84f519f52ea6140823319212dd6300802703c600f411b8b4c9103102c938840b0df6185c2af85550dee220201ac40b0df6157c2aa86f7178600d430b88818cea1d1606d84aa806b2f0c01a81ef17b2220469087450f531a1c64c474597b234842f381db175231d43a280ef0f522e32440cbc311022ea40f78bd9000a102c2af85550d0631e411280f316b122060f78bd9178600d420581db004e197c09b888106261e9c86387210d0631e2440c005004e04dc4408b7518c208d40758b3c96eb0014112821f01d62d02440cb79043e2dd23d4c7a9032d1f5e1118c608bd7157c2aa84f4806b07bc37d85eb197a17dc01a85eb197a32d420586fb0abe155437b86790d0e331464487b78c2e0ac633a82b109551d16205865f8abe4a322f5ccb5000a07bc1198c890bd60a0637d85fd0502197a2f5c683198100d632b8cc0800b00140f786fb006a482c6604035800a32d401a8683197913d609b84aa853b185c9384035800a32d40ed86790d0e3314644861717520a74632400583de076c01386fb0df206e42f587450bee001423e8a19110213d2002c7450bd6179c00280350222076c013905523561e9c8638161169a00f423091210dc2304c3eb8d008e8b0014088854d0ab648ec2f581ef004e1d14679847d14491d162f586830bd6179c0ed8027176a1edc5c2819720b61fac3a24bb58bd62eb63428c908bd707bc37d85eb136b482c67b45eb800a044482a81ef03b6009c5f1802703b614ec29c84b91439037e86d9270800b07bc0ed80270a9a156c5da916309c2037c002847f17c503ce07984aa800b037c0138bb522c6156c2a684e103de076c5ef80270bd6076c4da81e1171a18240028bcc936b34843048bac8bd7009c8b1840b17e226d45ea8bf503c217ac69b49b583b6009c2aa83790dee0dfc2ad84611c4a28848eb86e10a3e018c19f8a1b033a28244da86b318512fd60ed802717aa07845fa8b5897e3076c0138bdf88fa2f8a06fc027176a458c2ad854d09c207bc0ed8cff0bd6037c67985f717e233dc5f18483170a1edc6488bdf169a2fd602a802b227d2f8e29d8a1881bf009c5da916319fe07bc0ed860917b233dc06f8c9117ea2e1407c8be297eb17ac0cb905b0fd6272206fcbd901bd2fc62fb86fb0cad2f8e20581db004e1edc2fb8467143d2f7e1638bd9004e458c02381db07060dc45ef8cf31bb603dc1474bdf99ee33fc2f5860917be1fac82d819701ee2e120cbc031032d2f6637d920a97ab17dc37d865717212f365f18b8c9787102c9384bb597ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78c1f483e708ca03ac1508224908315a43eb873f108122be60a8c870b391596290859d067e15941be903c8f9715f42d18191076a22ba13fc53104fd04960a88597024a06ba284c3e907da163435f851e89f742d447483ab11b50ec61cb83dc82a3219c38c8151191613ec1d887ca89f715f42c885090d621c641e082c307d20fac474875d205e1cbc3ed84ab120a232c292813109f614fc2ce48cb91c60d2c4654905872e03d41ee48e9a16a264447148d18ad20e3c286486d886e368a430c3d1035d211e292813104f120060b786f70b22329a3fec2d321b11aa691c87dc824b049435447ed879a0b0a3ebc56712351f2e1da88aa8f8b166c3dec7cb22811ede0a583408f6319d425647a9999e0f7239fc3eb07ce15cc05984928d8703f41ee46a987ce0fb42b992748d3f15d4059818c8d2b0e5c35690a48d1f0e5c852467785ee0f1c84045e79f7e120c6ff45df85ee16f61dd833a8b63074418e43f98f9616821fbc3b720350fd61d6893e846b15dc2bd857d0af208d21acc3c71dfd079612481e485d3161c03c83e907d60f9c25580f108ca243a15cc2df20a5076e0ed8f7684973dec77282731bc107861de90cc80f3092c0f084230b9a17141f3835900f20fd421682e90c7a1b8c10882430dba3eec7a28fbd0d1e018415c43f580f20d6412581e1084617342e283e907ce0ba47d383f90c7a1b8c12482430dba3ebc2de8f431f620c2419384bb11a20fd44744079849607842118017001e109c21c8079010d0d661f483e71d690ba61f483e705d23eac2228fa685d310cc2168fb684970f9c0f085e706b216c412183f71e8e09242de824b0bbe08441748fc887ef0f9c1ac85e703c216c412485bd048608441f48425006e3d540308eb503361b8c7fa83f71fe518060788e4287ef0fdc873435987d207841f38fa90bce0d647a882430c010d661f483e71f5219dc78285e7042207847e9843b1fbe092c7bb80f706b211fc6f9467787d20f9c7d485e703c20924300cfdf08763f4a2f3c1e10846005c00780868bbf3e042128f6c8b7b0fa41f38e63012916de1368e028b6316c47da84291fd916c621784251f8116969308435089611047d54497884e10cc6d341e183c2125a2a7c5910a11140e17280db1f1509fe2c8827e892f0fa41f384971b4a36b42128db2892f0fa41f38497086210f47d4449787d20f9c7da842b1fa512562be83b124fd11562c38a5887f30fa41f583e707da0fe475a85ab0b4e125c22a856287f30f9c2d685a50b523334665903c87ef40dc74643f586e6425203cc1e107d20f9c1088fa7087e3f54124809507d20f9c7d3843f1faa148475a86e303363f647ed83090d1e01e215cd0e7064e1ddc3e9869483c307841f483e705710d6607b80f11be616c471f430d888640b2174c06107ce1b8c0cd8fc51f8e17b487387730ede399c07b8dea85730ab46d0842d1b450ab621c84271b55078622081e085570e6417491c085430fac1f3857109250a7617581d105190a06078846484ff0fa41f6886c846b0fa41f6886110da21a20f8c3e907d6164c0f842258972149448941f58dee162481e41f181b212aa0f7c6f70641078e292890883c30fa41f38447086a3e9a0edcf9309ee3a820ecc0fd01ee07566fc809504da3e020cbc6430c8e0b0207cc327053607c203cc5ed006e0fe48f2404f809e112403c40ef82c239f205ccf791b2900d6136802f0902072c85e8098804f11fc4234025809600145928878800b00940778cef000a346c2aa837906fe156c0138cf303b2186430e8515067a057c0b28c1302ce2f9415c8b4c804f00940778cef004e00d48b1816517c900d601280ef19de001468d8605004e1aa418281db19fe177c05c8cfb01f2272433b8233006a33da07cc02503b6001468d80270d520c140778cef19fe177c05c8cfb06e20dfc18d862d0fd61fa487690c70d3e1a3c68086250c4e33446368bc502be088c1fb867f1b3a304c1918c9109da0ae4235849481731884311861f19a22f1405c8d0081e71b0c28a403596ae3242012c005004e012c2af8555004a00d422e82a1010d00d60028d1b006a189430f9270806b00d43168005004e425c35440df84661f5a05cc68f22ba43bc34f4035804a0014079845f004e00d46908b571932117468480b919b2346c30183e703b61bec37c80f901be31d207cc21b237207d4696861f1a4903ce00280250172009c025855f0aaa0c3404340b9800a114c2a74077867a2d8c19380b8804b01dc01280051a3603cc0ea8cd9191a185c3408ce081e701dc0128b35000a346c31087fc80ef009401a80050c06009c0dc8b5719ba2d640ec8b310a063482012c035000a346c013840b004a125486f8b5716b22e4403b8d3313322e241108d210c3a31e203bc61724e5009620586fb000a0f9c37c860301be001468d802516820d643408b550c2e2d72012c03503b6009c01286890d0203e46998c7d00ee078459380f281f3001468d81db004e185c6908c7503c22c9c5c64025806a001468d8605004e076c64e81e116f2009407c81e321a103e630b8ca11e462662079cb7903ea2e5201ac03501f2065c01380050f8a19341c1837101e60a3c0f7855f0aaa03ac25541ef804e00143e28453016a0a4a07cc00503de346a079c0051a3607bc00284950abe155407c853b01e611aa07cc005004e) (ReplayFast.packedGroup 6 0xde41bf8c85067a0cec206845a80bf001462e806316ce08b4014837906fe017c19180f9040e321419d807308b733ac3bd87730ede3a340b38d491a3a1b642d991671a5d081e02f800518ba018c5b3822d00521bec37c81ff00ea081c6758451063e34bc21b9220863f001462e806316ce08b41b8837f0be617d492a8d490c82071618489fc81f30de41bf833d00e20cfa02fc06316ce017c03882a280bf003c02680150df6157c1c285550a9a321407c8d4b08b633ac039805f0d2630b468e81c50de617fc1928d2f063e333222dcc850c2a03e46a5800518ba018c5b3822d00521be437b81671a3a1b6c6a48e8d0eca1e8c5c58e21185a01ac2838bc90daa0a9430f8d4281f33214026800518ba018c5b3822d00520c9c87387730ef21dbc3dd8e8d1a92116c0398ceb01f23bda22dc06316ce0a8e0ad8c2c81f32d9c3b8864109a63472031c00518ba0e0c2aa837906fe156c07e8cad044e03e4031806700d201945e482bb190a33ac616833b05320c943eb8d4b0a3e13dc53f40f986f215341bf855b01f2148c274845b0dc21b9c19e860d04860a8a274c00518ba0c243738d4888b7148c07c800506e215341bf855b0dce0c642dd91d708b613a22ddc00f0dc2352c37d837f0ab6090c871923f190916ce0028c5d06120c1c2d98d488a4734bc07e85228b67135c5fe4523995a1a2468240f99a3a03e464285b30de216ec29181bb0d6a2cc2378c0f9190a16cc0cd80f9190a16cc68e85bb9a5e111468245b39a3a16cc0dd85231662176c20685bb0d6b17cc37645bb9a96001462e80fd195a089c69783670fd61dbc69f884e8a47003c0dd8d1d000a317407e8cad044e0dc41bc83dd0df60e0c37c85550ab633ac29185bb0d6a145431384ff0672176412186f30bf217fc6978d3d051633341378bef148a0d1c52746b59a3a33ac29185bb000a317407e8cad044e1e3c6a584ef241e286a2ddcd1d0b67057c6164523801e06ec37d86f90866109c6978ccd0c3a17d42ec40f99a3a001462e80fd01f230b42918ceb1002075a291c00f185a0174192837906fe07a419d86fb0df216cc31285bb0336148c46e85d88b7707a468e800518ba32b411386fb1a5e093c379831f10ea1f8466645b3985a07a468e800518ba32b411385550ab6352c28c84f3101e093c3d540f981fa32b407c87730eee1dbc3e98721081a352c30983270de2001462e880f09da1ad42d985bb109f03dc5cc472181fa32b468e80f90ef21eec6758721100310b468247d7800a27c453d819b1c2903e60028c5d044e03e46758615175603c45e440f9800a3174113840d1a96184c07c8bab1a8612945e4479786f20dfc358833d21851cfe25f852d09c11ca63f7907c8d3b003c1e1825d05ee13ac071817507021a74010923523050a5e30c87290c7909d614b80948387070c13a472d801e029c76f40ab801e02ac83040a3814604a2254c00f0bfa1cb2241c00f03e6020222ac00b221d0fa61f484551bf211f46f544558902120c7da43e99fde380c23f8fc285830444810428184ba214a112c2f719ad07c6817928883c7035c1e4807984ba0b84160400f88aa24a40f883e90b2e003c40081ae801f089429080790502003c0f14225844a165c1f481af0f2e1cfc05f80db01da1f5c621859d0fb640bc254885706a6213a007c00f24d5214e1e4906a89532e0c0c983b511810fae0788b4a87d30fa400784ad01b602fc1f584a90b2215dc0d28867125e22fc7118b8290830ee43fdc9910a4a47ba3fac3bb21151f2e2bd8bda8a230edc28847a5877a0b7c3fa4797801e0fa4256475f81620a223a2c12f09291a2e088817e8ba70ee44c845cd87b63bac1168d9a8b8b3b9c113821520b916a61db87968acb036c15f450981b612b21f3c27304da3e12140c00f07d212b41f3828089f7001404a826f192103a61c180e8892310bc2248da088ab003c22a4465872e3bba231c26f1bb90fe61d98bf283eb0fe48a0412581ea1e9200fc3ab0e61003e00f800f024a24a200bc2d107520f4a007c01f001e16241f583e90956005c07685a903ea03d404043ed816a41fa1aec68b0b41007e00f85cd0ba619d42e283e907d60f9c06d880d0926124405a8658803f17342e9867507d20fac00f85870e8903a6002828a803f0fac1f485d30b9a19d406d84ab0aee24a4074800f0a42198c3eb801f0b390ba655487fa854347c45d34235872a2bba112c57b0afa21a200fc7db2056219c8cd892e801f0ba449480790cc6174c2e683e907ce049433a80e9001e007c488890108c618ec1ab888a803f219c1748929046a01e41f483ed23360ee440c87610f3206440959283003e2644484401f87d20ee41748929046a064c05f880d07ce0fa423282e9125208d45b9801f07d60f9c07b8492801f0fa41f383ed01b606a4406800f09c503a61f483eb0b2603a425541e185be078200fc2e9125215ec1f483ed10ba0ee40c8812b25062644489400f803e003c1f383ed1da905460b08e58824b07c400f801702a2049411281490a121644150857d07d20fac27d875f205e1e1c3cd84ab095202fc06d86630aca0d2c46d835d11551596463835d114d0a86429834b109d09fe2b487c4844b219c13f82250262248a112c57d02a231042c8801f002e09fc0a586c1078e1bdc1f483eb0f9640bc3ed856500f222bc420859f0956)) (q (ReplayFast.packedGroup 6 0x156c28c841b1435018e002862d049e15342ad81c100c6138a14bc15f18010906686844519ed073e1848d1481330c246714027813203f401341c58652301202acac70ca2290a013c02700be026400283710a9a0dfc2ad81c516721ba402a82970dc60c645af8309039e1874923863c839f2d8c0028b3906f20dfc59e833d042a073a02ac24100aa1b8c5af4055967a001459c86fb0df20dc41bc837f0d320c2418c80550dba2d8a02ac00f0d620c9c19e88c300a90716013805f0dd2001418580270132017c0e2824105620fbc36e880b0dba2ee41bf8379067a00141b8831902ce31c4184832715490fbe01386e300bd0ac65b280270132017c30d86e3038a090437d86f90dba18e4228880f09da059c68a8d190fce31c20e2c6e9052e1b8c15883ef038a2d94223843d094e32e20e2c54d0ab6071422d84a709c10716002837f06e20c6468a822d0389116e2ad85550a2a00141bf8371063208b44fe8a1b061235142778ce287df0014185c16718890ac60028095052e1ba415885f5094e18f45b2822d06fe0de430e833d0ab6155428a86f71442286c50486b310150ac637186e916590266013805f01321ba415842e98612331a158c05f0dc615342ad924705610b2600282e885631be437d82b10592173c31e42e9844e08c459c42c98df21bec1588e1f082249c2158c00f247a0152114c6e30631075e0028c35061232920e3c005038e315c1858bd0838f0c2486540f9800a03e461a8b7904e6327204cc00f004e017c37d86f90a9a156c04c86e9038e06ec30e82430bb207042fa84e2838f017c04c837906fe071c36e833c838f003c03286fb0df2071c0eb80870c6a18e40d3924283af069c88841c78df61be437b81c72222069438e41c7801e019404386350c721c742ec81a52481026602f86e900be1b7404c41018c3a090c728409981e215542ad85190b6a197a02ac635237d01460028c59060e2fea013c05f000a0dc41bf82b100aa009c028831701ee00146268c9907060dc45c6828904da290a028c02700aa0014028824f00ce0d946268c99044e003c01d8005189a06c41c1855f01e203dc5de9085171a33cc01a808b004200bc1368d21020204140e38c1b0eca1da402b87430e3e02641ef847b1c0e32f2013c055000a01441278365189a32641138309059234a465e802701e203dc5de8b8d19e613a401a8b310bf23482013c005189a03dc5c6802719e5014602a8005189a32641138229197a014417489fd06120c1c6948bed0076070460d808700ce075c63a42e9845232f40288055000a0dc41bf8319062e00ec043806708b508a60028c4d1932089c1b8837f05921f1c11442c9800a313418483071a52137c5f6405180a20fbc274405180aa001462680690592014418391d717d90b26034800506e20dfc8eb831680a301540028c4d1932089c1148cbd00a20b2478886d716590b2663a837906fe34b419e81ce80a30de41bf881319e610e4684850500a101560028c4d1932089c1b8837f16aa095c02a83191a520c244fe82c9045332640028c4d0516277c137826d0a0d0156002825716aa313464c822700aa33cc2f9822918ea16ec3cb8d2c845321ec59885f90d0e348202ac005189a2d5401482571932089c66c82e900aa116c2d98cbd0bde05841148bed171a134c6968dc91419134e27f8bb088b700146268c99044e31d43cb86d71a590ba65aa8cd905d210d42698d088563001462680fd16aa08b4014852318ea014c158845b0b7634b487387730ede3a346948cf30be7111c21e8d0909a632f2164c2c9197916ee2068bb0856303f42918c75000a094c6268b55045a0de41bf87971a5a0ac42068c1b06763caa158c0fd0a4631d40028c4d16aa08b412987971a5a1bec2af85550dee49c430f82b08a472d545d88b550a46204c28288b28b67137c5f686e502ca3422291cb550a461cec403452396aa336402a8005189a08b465e82e90bde05845f685231b922e32291c005189a08b467984d7975e43548a341d7800a31340348cd909ae342421381d6888708fc8c684428a0f2e343fc8d2089f70014115821f18610c5618a8449089633ba274cb9d0e71116e3ec88de888722045194437993232442178c8c842708ac1098c7486470b1c151826f0c56343218fc54d0ab64602151c4fb19ed03e600282a301f23142151c26f04da2e42145c00507060dc414487f901d1081e07b8288818303043f540f984e22dc2031c03f2241017e0318b67051634bc02f80f919d6103415140f9800a31742f1820680bf001462e828b1a5e178c07c805f00c62d9c1168d4b0c0e0c8c18f8ceb086e442c0ad81610fd230b45fe90c7020a47fc90843238516352c3758d2f000a31740318b67045a321412988990f2e1dcc221876f199a1c4c26f8bfc8517018c5b3828b02ce3472145c28b0dc2352a145c00f01f2017c0028c5d00c62d9c11680290df60dfc2ad86e71a923a343b287a3113232140dd861d21c6465207cc0f9051633ac18fc62900c62d9c0ad8167185a4a8c68e428b801e03e40dd8063000a317437d83830df20dc41bf83231a5e18742ec831f0be617d42f89255048235243208d3d195a0a2c184826f147d0c8e0028c5d0bc6018c5b38207886e08b4014910b02ce05843f58d1d17fa1dbc74684d71a9103e6191800518ba018c5b3822d0052) (q (ReplayFast.packedGroup 6 0xc62259c58b082e1982254c57d0ad214a43e2445b87520b2c5b744519a5612b4095866319b5110e292859c886f0064009811a88371b3436480768827149452043f18ce6439426843ef882e4a0a142c25d05090de612e807905c20a1615d904509520a2210bc4bf20c5030e336866700ed014e21e84d6805300a410b8053018647ca13ec27d050a0e1a1b3c61913fd0ca619483251e7d0c8e75383271d2d0c7e85d9062811b00ac21e80532435003e0468041001d0c563608b468617190c310807685f7160c1dc902f20562e0c38180bf0cc62e8a0c3c585030d027e2be87590b35003e007809e8563003c17d411b801e046a151c00f18d50a5e00786a08523003c87b428b801e1c52132c00f0ce109060078668847f003c2804239801e3f9a073c00f01cd033600780cc83e7003c14841ed801e09920f2c00f1901073e0078d0e839b003c36541cb801e21c20e2c00f0fe1070600781f2821f003c39e40df801e307206ec00f0d89031e00791f88183003c83340a3801e44ba04cc00f21d5020e00790da80ef003c2ec4021801e0082031c3970f51017e01f806908a61084190840880b708e443c404d807a0792019c3270389009e0028c5906123512000c001004e1b7c02f402780b60134013803301ea018c07887d9094a01dc224877480ef0014316824f06fe0de403b406398da11240788b3c80b7009c019800100be1b7c372805b07060de415d80050c5a093c1bf837106320cf40418a1100c630c463f83091405018e002837f06e20c640028327195231646a28bc706120a644f7404d8066009c3168005009a40ec129404d804e037c019c063004e18b4002803304ae0132031c05f0002016e37b80508067000401983f080a316b45bf404d800200cc2f5800124e200ce29888128003000410880c100c6009c31680330dde4ac4108855f0aaa13d4108855f0aaa12cc06d86bc8067003c0dd86fb0abe1be42aa85ff16621842000c0c100c606ec0008b310bfe009c31686ef0182018c0dd8001166217fc002837f06e20c640e0810f157e10340dd8b310bfe00cc0af8309184900ce00282968003003c0e080c1021e018c0dd80270c5a001437d855f0df215542a6855b000230f4304803300a2026431385d90fc2176c0e3910b00921fa486380c708263004026805b215e0ce40828ba101ba41ba04cc0050dde137c0b28bd080a3018c0e080010ab6157c00285550a9a30f401980270182043c316837106fe01443588515157a4a643774051801e018c0e080010ab6157c00285550a9a30f40198027021e06ec37d86f918b2189c2ec85db03d900ce00284ed09de13c462c878f18010006007802700c6030408781bb000a1bec37c83710aaa1bdc1bf855b0bc600042ff84df0bb20c5c30286270c6214543f5876f00a227f45608abd039a08040198aa50d662fea028c00f004e178c031810f0df21bec0dd80c1000217fc2ec84df0c4e0704028809909de07b204cc30717c10006007802700c603040dd862d0df61be400085fb0bb2189c3774001804e178c03181c1021e18b404c8cdd1a6e182488583090fd61fa43b790c70dde07340638001183e104c276878e813300141bf83710632009c2f180630382030408781cf0132071c304910b00921fac3f4876f218e072c06380a2844704148f640a3801e06ec1848b97184a01c408280a30041073e002837f06e20c640878abe838303040878063004e00142af83710aaa15341bf855b188a178c11781c119aa442c3f5876f0e262fa426f83191a2a073c74689fd039200a40178b51146a08fc3fc8c9504de34320e0c005188a0304087806303760dc41bf8b310bfe0c640e78abe8183043c03181bb004e070465c80c11662088c3f58241081a305c0ad8b510886281c64a4241800a311411785e306ce3462111c005188a00dc11785e320b61dbc0e68223039d03060028c45045e178c0608cd4844717e46868f1319dd07060878063004e017c11182410bc60a2c658822f0c12442c3f587e90ede431c38980c702ce2f746058b45038208fc6448d3f01ee2df2145c22f0316178c1458ce309ba1fac1b386d719cd0a2e11785e3018303048854241800a157c2aa854d0ab630e461e809505162ce4120868918690a2e11b872a848300148c6867d18a9088e0318027000a088c120924518690906002844302ce2ce2111c027045e043c03181bb0c5a088c31482410dde10340af8c248483003c37d86a084471a640c586ef081a057c605410f804e2e9401380630376043c1118b310bf6343418a84430d0a3252111c62d0bb9043e219844519a211140dd8b310bf6090418a84431759018e0138063062a009c316800500c6094c06fca1f0107001411782231861018e013862d00be00141c1837106f20dfc07e80df049e018c185828b021e0ac44f186d7063227f40eb82cd0e82020a087c03f06f20dfc031833b000a18b412780df0aaa156c08782a3223a145a151c37f007e0a2c1bc833b0df61be437b86d50b7e102432c855f0a9a3832087c62d0dde156c2aa8519007e0a2c31680050df60dc42a6837f09be451418b810f063e0fbc20d843705460c8c61f441b8dee27844f689e713be1acc02843ef80d210842e7872d23d10c2e02f802701fa018c002862d049e037c59686d7174a0ac637b8a2106f20dfc19d8a090aaa) (ReplayFast.packedGroup 6 0xdbe1c78ca28677156424d8514863f105c18f41eb86d206f40dc81eb22c108ce43b884510422214119887e83d70bac0f58886855f0e3c2b5817e83d70f5417582e103d617542e782af01ea12b407e833b0b8e06ec00a801d06de18f436e84170f6d0f3e3328cda86df06ec0dc8d78867717542e383cf0e1612bc2378656846712e446841eb81ea0b8417585d50b9e0abc1ea8369078a0f342c981a7095e11bc0f58233115907ae0dd823310ee235c47f88f911e612e40f586651eb508ce119835710e90b4e1a988d283971d443ee8412828b0cec41e830f03960dbc1b8839d114605142c282d316de147448b42d391460b1c16980e1110d05161d583ad074e218c495814511d50cee183833a87b31c5c2c49186860f1c5c183433b861e072c1ce833b123e228c2bf8357069e221c47583d90d620eb40708701058e1d5219dc30f03960da40dd8015003a06fc1a788ef0676069c0a543d983760ddc1a043bf858e03821d2c4bf0d8e418a1cdc39d0395085e35f821686cb1ba41b243918dc60d921bfc75122810cae0dd81bf078e0cf2194c57d216903e60b880f8828b0f140dd81bf028a2faa193c58510dd0c8e088903285eb12fc298917a84eb15ec381419b8dea096c332832a8317000419040f98dee0f3482340e1a47a0d9401381bb037a06e407086dd0dc6062c07c832701e2066c15d418b86ca18ec07080010dd21b7491e81bb002a007407b808103160ddc17a814904ea069c79a8323097612e419089028647009c1a788f885eb0d9407086dd0dc6009c0dd81bf03720cf41b983c705930c3c38e4275802a00740dc8149112623740d388e5097614a40ec418b83760d0410c88ea81c348f401381bb037a06e407880e1031603e415d888f03370dcc13a418b8baa171c32c8365247a038407b8027037606e40c586e103360bd413a831d09aa14c424c83770b6a0e6c10c8ea3049601f427b88e084eb09d416442f586ca1b8491e80f10baa173c0dd81bf067a0c9c1a083c71e1e1ec20cdc1bb037e06e444a82f506a60cf41b9889083170d9491e863b01c203dc376818b0336225a0c5c365247a062c6ec8b7a831708440dc849907363e747768f711f0a3e4421c818a85eb22541a788928593230c1a988d681c31ab401380e081f303e444682d7115903e616682d11129009e07c802706d2072a10cc3290645084e0dd81b921c23bca07cc027077a0eec1e083bf074a228c49588d310c623ac07c88ba838314a48a740f985ea05b437a83910eb634e2019c5372211009e10c81c106e20f74013821306ca221a013c5d50b8e196400081bb001a06fc37186dd0c760cf41bf80f907b20b244398875038e009c111803287b3075c46942c981ee0b221bfc89110d60d24449421983820dc40df81b9043208a41ee421986ca07044438213837606e41098c99186a08646304213837606e427d8213189907261cd88a28383228c0e081c906fd0e6e328891686ff06f400a81bf0b720e1a0e4c3d903820dfc07b81b90392118c6f381c9837209cc1388ef2838307241cb923d0382221a0e4c3dd037a06fc1ec81c9070d0dfe0119047072e0dfc0e0c355034a07041a888c286ff221c1cd83970baa171c1ec8365061e18ec32c849706fe20ec207883286ff0d9431d837e892f2334464840f8976400a1bfc9251216069425d84a910c50dde0dd8015003a06fc0a59093029d0c9e0dd81bf214507060dd8015003a06fc1dd81c1064d0d761d383a911510c9e0dd81bf0b790c960008250861f06b407043078b120ac62b685390b5d0ab62c6918884eb0d2c1a788c484670d2c0e588d2839306ec0068015003a05c40b781cb025207240a4823304ea21340978c0317960c9c0b08165184e2ccc60a8f110dc214ec6068c11183210bc4644275803a00540b881c9029206ec0dc8275060e2ffc1928c2e84eb2f4c1928bca8467007400a817103920524006816f039604a41bb81b91052230c08b8bcf17960d4c184815f02b6235c5fb8be7165e1b9436141c986ee05c40dd8015003a06fc0e441cb837e06e479241c98676070690f833c81c3234c1a988fa817307e484a4043877a0e5c12e80b900860df42ab856107020c5c0e081c91105010e07083bd06fe40e41cb904704ba072c81281df00860ac20e5c0e1016a02e40708287063a17e41de865701da065a070c37f09d60ef481c825d072e40fc14481dd03960a8c07090f083970e5c12e8289077a0dfc20785fd18a6411c132881b00da1e9205cc25d06fe0e5c1de80b9192e0e041c341c980de01d415d40b9877a097405c9025072e0dfc187838703a2499434e80ed057641646e640b980820dfc1de80e304ba072c1cb864d0c86008c62980b90bf603b426b40b986fe193401184eb050e0ef41cb825d07ba13742df85f101da0aec05c81c91ca24164234822f143e08c62d29263055a125c6d041c989ba17c40e440b984ba0ef41cb84dd0caa03b415d85f10b7e176c1bf864d004613ac02080e303960f74143866304d60c1414a80b9039303dc60440b98b5a14841e88e5120b2119c11780b905b61e243b781c904ea454c04a40b98172286450e84b906b908be11885cd045e08dc6bd4231844e08cc1188d8089bb0ef41bf864d004640e41cb904700820ac21bfc39706fe001479244d781060aea269c2f70d3a1be400280e9021e)))) (q (q (ReplayFast.packedGroup 6 0x2d40b780bb0aea1ca211dc1651aa908e62c391548467190c8b2403d847600f2006c00d0951075e00681d684270034271400f801a003a104c00d0615030e00680c283d7003420d41cf801a1a72055c00d01550736006872c8393003420841c5801a0a5a0dfc00d052106f6006828a8377003413241b9801a09020a2c00d047d039e006823881c3003407340cd801a033206fc00d039d037600681cc818f00340e240c1801a037a051c00d01b902860068fcc811b00340634077801a0302013c00d0145008600687e08037003403b401580420036070801b037606fc006833d011a0284013400d803606ec00681b90b8a00543718373028a02341e3830f0e3a00520a2c3d70029038600d81bb001a06e42e286dd002b00340dd81b9002a086c1138ee0811b00341ab835111ad00760ac81631ad10056006801b0425003611981eb028a006c44380e10baa171c0dd800d037a005400e81bf037202340d781c9207e0a34144812906d2234c127824d01e2195c13583910dba1c74104833d0fc6122c843814e84d7006c0dc92271cd9082644381bd003603840e4903f0466003400e812906ca0e4427341c980360724443408d910e006c0dd81b904120232119c01b110e03840de81b9077d07ae1878887037a006c070903f039306ec0dc8208828b006c44380e104d60b4a07cc6bf1891023600d81bd0372472c013405384b641ca00dc5d50b8e006c07c80fd01f603d40a282ef05d60b940e48659058e06ec0dc849903d608cc479889b116a0e341d483d30f361e0c0468f6700a63cba046c25b0c9e19e415382c504e6360c0468f00858b37746a6840f1be108ce24c81b909ee1404029848108fa37c2029ce531b8638247e8805900a507260a282eb01f217542e3800d0466196c2048033058a072480184b912490b1648b823381f637640a282eb13b900be045802e83d737fc04a8e491f7e400c04585ef04e6179c01741458036221a07cc01b01f20bac44340f981f2171c2ea865901f6376208dc0b31a6103e61ed80f9028a1bdc08d81eb09d1046e07c8145058a046c47d414583561c7208dd23101f2067c07e82c705e2145c08d81ab07a61e841958799092e245c492857d16e5046e0df81b905920e7c1bb831881f303f416381b9023608cc47d81451e7220f438e82c501f20bc41d1832b06ee141c1ae831d0222328a119c01b05d60e6c43b411b80360b1c11982eb023508ce11988fb028a1c74162850684670b1c2cb871d058a245c2b3823308c6145c25c850d10922dbc40e4233846620b2162c0db05890dde0dd81b91de908ce44a8235115908b681591a6823721dc0a28232803703f41168377042206ec00680150372006c6bc86e302360c3c07a83db0e3a1bdc16283d509d20bc21bbc0f506ed0f561ea851886ef084411683db0a460bc428e83771685147628e81ae8a4708b40f583db0a4608b41ed851c8a4706bc3da83778422173c2e381bb037235e431e86e90dba0c7c1bb451d828a23ea28cc1eb05e108b607e81bb0372146411682211dc108b61168519837206ec9608d908a0306ec280451787520eac42545078baa173c2e385d711f2227c48a88b908b620ea280cf671eba377c1398481113513de04a8ddd09023cba162c1bb037a0f2c16244f5a0561f2a274c16f0742411a269c39d1d2912a614b84a8883b1fbc20385e881e712fc298858b083a03ca254c5730182421a1d7c33506620e1a1c0c057011640a21bcc5f70c36116431e437180ea1402199c32110250ba635686ec85b713041284223850609ec199403d807a389a0e5ca05128a28b4514810f83964502074c3c305c2480c12e82bb040613dc074810f07020e1c1cc888f142e0f0c170920304ba0aec03c84d3111e0eba0e3c353131905a63a7815702fd043e1e182e12406097415d820309ee03a40518173070e0e6403c84d3111e12a2074c2e101d21bec1e1807904ba0aec37c80830be20dc41bc810f01ee363a087c3c305c2480c1b886f906f201e412e82bb01d2043c269888f02d2071a0ebc2911685071e2aa8a03038e088c0ce899482d30dc41e186f906f2025c17080e90df601e412e82bb010617ec0878005077e1bdc90184d3040613dc331888f02d2280c1c581c70222088c19f86b1145e0eac2c18705102a1d440bd894282d30b8413582951406071c0eb82e901ee088c16d87890ede05a4274815b09e913de1e1836b05fa0bfc051837889a70e7426943e787ce378a19dc553067509f6002827c85d30ba427b405b800a016a282c1711b110c3621d830c8a030014483432b8d820caa193c56d064d00ce2b68032830f14b40c34437801610da27fc3bb212913ee2b6873e8447010411141e586ea079218ac717062901362fb804c81d30dc407444f7800a30e227ac005180113a60028b3886bf001461a42f386be0bca06fc3c301bd0e0e2f88e5c83cb0e0c0f244e3864237340ba8173083e1cb401084052189137617f869687df12fc29783ee85870f0438c82c28317477c0c544d7a4de15a44a180b30352310c254ca17075f0d4c50142d3875e0b4c16380a187320282169c3af11f60b1c050839d05a5125e1a7885087370d4c1cd8872877f0e843af43af858e0efc435802706ae2252050c5d50b8e06f40dc8289075e4992017c02f01424302231c38d071e208a207c5ef0119) (ReplayFast.packedGroup 6 0x14c476940b78d5e02da2a5c56912f5151622890788a472be455c897d0a5207d228ec03f224d131e0b984c687170e2c15645198afa1cda23ec58d08f9051e0a3813f00290d1609b83448a2f31ec144430b86162e6a1a2c2f70689143632a865300350b7612e82dd0511141e0028f1681334744186886d1f4d02360a1808d01324212280c6330c6e006a27ec34f06a62aba27bc32102f2000205bc403256d02a605480b6801b14c400644e98d620a42271c289051a17c474c41458782051205bc0b70029120617e801483030e4c0c042db8b862022066c6f70b2a0b6c0664463869e291a226c6f92135103e37c82da87030eb41d589d6802f005c1c041f7802e07da1f3c0170e4d0f9600b872285ff097c0df414f8002200a071c0e309d6053a021c2df00850a162b4898684fb4114144828505fe09f21f1c46f216e2c421f0c12b0d621fd453843dfa2e21f6a1b1c7f5250e13fa0a2c5910d361adc0a2435b875a0b448118bda855b0b441d490b2844b0bdc66f419d8d621fd20c9c6a916e505a63ad881516d24564358812b0fe903061dd8224802f030400b892c8067130c8474017833a00cc0c988fd069e23b43608c4902d2064c47e838f0ce6005c45e419d8f3a1d440b4819d055a408408887a10f321e7c3df80330ad20f7c1f08413177e248435f84bf0a62312446a8c770d5a030c8c7832f100a24644868889097214a4317844c855b064c47e403382d200cc0c9c19302d206742b4857d07c60ab4207859d06c61f6c3ee8279205e1d44095835b11fa04c45df90b51242235447686d10fe90ab61f3892107c61bdc0ce857d055a118c09585a3205e1f6c1cd83e487cf14940ce43e596e624621f1c0c1125900ce0bb8033035d0d6e0c7816902ee00cc430416b8a420f9a060c19d02d215a42408757177e05ac0b4819d0ad212043ab835b02fe044406083e30d2a23521f1c3b311d905ae0ce81690ad20f941f186f502d615ec7488529121a0f941f1819d02d247dc3ee8413124205a40ce856902d60f941f191f70dea15ec7488521102a0d72254c6ad2201125e3ee8b72818306742bd81690ad20f941f191f70fba1bd40b58e910a4220540608497082614a447b88f1097e481446c83b306b9125e0ce857b02d215a41f283e30dea05ac74884810eae122a060c4810eae0f941f1819d02d215a437a816b0af63a44060848b82ca4082060c19d0af605a42b483e507c647dc37a816b1d2214843ad881510aa466c0608b8322b22da433188f7017e04ac35883e6890305a40ce856902d60f941f186f50af61512228c4bf242d0cae06c87e2819b100c20280c3019a46da0d0c419217506361d080b1031905a60b4819d8066249a0c5c58f011a0672007c4bf096611bc832800f216d05a60d0818b0a4214a42928835107212fc0b4832f108505a60d0857b0dea062c2928839097e14a441a852107ca0f8c83186c710560ecc1ae88150696209c356832b0ace1e4c1a7816887cf478c603435d882e1c0c38086630d620d720d0c18b034224b429085290a4a243410b8920834306840c543d787f60b262a5849283430b2443281a111fa14944908d3506a62352164c2c90a4a2482164c521001b12fc148800d23b24a0a073c3cd01cd03061f283e302da1e541dc80c083170b24490818b035220fa0c5c451090215ec37a883f11fa062c48c856707ce0d4c43288d5069e0b8c476418b82de062c1eb4481907e0b24019891d006634d4467834b0746239a23ec6d108fa347a19dc52f067511f624d851e88a320fc16484511259118e49082c311f911462088920883704ac15644118d7e0a42207c3e507c605b42be8e9087d7036c10943e787ca0f8c0b68e90819b094426180cc859320fc16483d7833e2192164c2c9107e06a447e437780d244120c9c1a510c900ce0d6803311f905a60b5816d105e069440f40338a7215b4169892d02d224640c981a706ee00cc1ea4193834e05a4019819310b62164293885f07ab00041cdc321042603540924193834e00cc29081ab07aa00041d68169123220fc1c7815f02ce336c1cd83210426064c1f543d580662484293890c818303042798b6887471b1c148439b8f3615bc169892d05f621921c8c40909f50dde49082c910c905a629c837708f606ac0b442c98b020b24855928882d3246441f856d072205a418a834f11d905a60b486f512590e462c182d3125905a62b5838f075605b41f283e30fa205a4060403380660dde0d3886486cb14dc1ec42e385ee359a0c9c68107a503060b683e507c615143b18190806700cc0c783e507c21c5c496858303262484098871b11fa4a241a9813919b61d7481788d511da1994397879b05ee22f427e801f07861ac44529095067e037c367807108aa1d1c45b80c083271c5c49685370b060ee417180bf03262e6c3b086b1103240d420b835da2323c7a09ac08502690cbe35f906283d707ac27285ff23990cae2e48836861f3c7c3839062861702fc171c41708a10b4e2c487170b5d0b261f283e1026213e2162c39721b900a61978028852f186c256400d81e615cc0b7841700190a46079858b0ae605bc29884bf0a2a418c006c41f0002382c23a847700190a2e34687f3233509ce037880e84d7496c1f3426585ba223a120c63503a240941c1870d04c21a9400d423f87860b8c8e140bb88de)) (q (ReplayFast.packedGroup 6 0x33e213fc00d058615f402981a506ba41ec92785c5017e04ac1dd86c70836422c2f58ac904fe1512029c00d034a0d7402985690b1a014c2b4835d001a1f2c40c87990c0a168429485cc80a70edc37e800d034a162c1ae86070f961994288881720360f5c3c38521082e0c7c05f80d5097e4004029906313361b1c1cc89b70b9241bc1a58cf91355181e1ae85110c0b12ec2fed1df161917e60d492488b9b06a48ef897e8b1b06a449a45458352261229ac5cd0b390d7625c835c874b14a458a435d86ba0e942fc800c86bb003416183a50a8a069429a856706ba167c2bd89da86bb1f6c81589db0af60edc1ae43a58a8a16342b3857d0b3e1f6c81783a5216a2a0a1d2c5350749172e2b385da8b1b15142b3857d0b3e1f6c81783b50b1a06422a2c545001a172c2fcc1a5134d151600685cb058617e42a285291525151629085670afa15122fcc00d0b960b0c55085670b96176c2b3857d0b3e1f6c8158b690d6240bc8ac812b001a172c3fa81a903ea25922e5c00d0586159c2e585f90a2217f22fcc5210ace15f41da859f0fb640bc0c8812b0bf2162c89986c70b9b15f429485cc8bf315f42cf85f90fb517f60d285291399172e00685cb0c0a0b0c0d289da8b9717f400682c30ace172c302c5670a2117f600681a5058617f42b3851113b517f63638567249e04ac17a45f98a4211422edd14f1505172e8a78af083eb07d453a45b380e205222d2c623024110464d781f512710e2632889a0867725745d38a30842f24ec0fa89b0814b049c00a408da4a24a0a006c08d042e0cec20880a50b9600342d29232801b0e242d985db0a5200344e345dba036199454a45cb814a085c19d8411011a14d42d98353097e2cec00689aa8b670d3c1d18ae48823104404643d78976271a197c34f15c502960cf808d9e4e085c19d808d01b20cbc2ed808d06760364052832f865e12ec586432f882e42ec197400f8a5e003a111c57107ad07de002822280bb01740fb433b88f60cea104c5cb0411141e34385b286230c4428340cd82e20332029c2cd00a50b161dd82c4865f14d419743318662488a132c25d04c90dc6592837081730f0c05c437984920de2117c3db045d07de30981f68be7161c4f241cf873a073a2edc5eb0bb617722f5c4bb161d177625d8a8e8bb715ec25d897f071e0d6a2e1c353069e2a9218fcce50b86187c18f458d82560fba1c4c3a9075a2a5a0b5c57d102a1d6c3ee8b69233645645c1859d0d62198c09580bf02d5085e0468217067612ec579433b8972023210bc08d0676085c25c858c842f14d410b433b8a6a023419d83890fd907ae20b858b07de14bc035906f03d614522c7c9c3229e2b622c6caff23be26fa19dc58f097212ec57980d9082e170c67284ab0c3e0cea1c4c0d90bb9023604683890b1a176c1a98d3514e9176e2aa89a70afa0eac2cf87db0fba40bc3a881910bb625922c6ca8b07130e24046858d0ace48cc92485a5801a2c6a2c6c5110b1a0e2404683a913b615f42cf87db0fba1f9481787510e6a42d40c880ad06ae176c4c58a6b06a62b441cf80b115e228bc17b81d105d61b3c2d245db82ae40822c6c389011a16342b48567137e2bfc00689768b1b16341db88b10d6202342cb85cf852206ba2c6c389161511f695381ae8837105c6e6847c87130e242f5841b0d7e163414892488b1b0eac2be859f0fb640bc0c88a5d06a604ac5718677158d106e2f58389075615f42b3841a871302344d385eb011a0e242f989a10fca1cd4056438985a20ea42c685f30fca1cd41ab8353069e0f4c4ca89af13760e2417582f706b207445dd8d1f0402173c2ed45f38b4214842948217139517ae545922f011a270c1da857d0837167c3ed902f0836064211ac7db205e42d456c408d846a03644fd808d069e2a0a2f4c34f12e5062e1a78a4c811b062c0468235033e03644fd87ed0bd202b41a78a4a8bd31e743d087510f32168429085290bba26045868ba714b50236046818b8bc608d406c89fb0a2203e61a78af0814b03cc2e1408d846a03641e680a5011a067c4fd86bf01f212fc29885e920c6062c1d4838f06a62afc168852919a60f4a2f4c53118ee47ec20380c2846b08d454542a1a45e2bf4585897b14ae15ec1504235846a48bc2888b0a846b067c57e85e912f608d452b45e981b203e44fd8185033e063c052866d0cce12fc29881c5065e25ec57b85291c863d547f98df903ea022c02c866f018a1d343ff45e7974e2efc51e45e3833e49220c5c34f12e102b61d482cb21b102961e680ad014a03b40c545dd882e0b7a2edcc770d56006a104d0fd041117661a185d925050fde33283f68bb30d0c92845d78df644b22e1c4171b9a105c2c58ce50b8642ec2af40298c2600a22eac6430c2e19d22e7c2611935173685a8ade8b9301ac838408d8f6a04f40c584770119171e2f8916888f311e484245c593a2453c572451f80ca01a4800447d8b16170c25684ab2176147c23e86d30abd170e20b880c85bf162c25684ab223211d430f90e885730b7c12e839920320ae211dd04102ce08ea2dec5bf15b516ee6cc815f1ad116e67c385b31ff219fc7ff45b38cf61a147fd410782e6041a2d2cecd0519166e3228c068b2b39ac0ab8ea08467155c14782330cad157e32486748aaf0a3c2fe82888aab159c54a4553889610fc6d1454d897e) (q (ReplayFast.packedGroup 6 0x159c2bc85250b3a1f743a882c10fb640bc9448597042e035c132835703950b0653b914112cd0a862b383a9050215e4292859d0fca1cd41a9896b071e0b441e9428186a62b320c9c09b0ace064c2928b3f0fca1cd41d6828107460a8416087310ace14941fa86b3065e067c4cb42c18746026c140819316d60a862b38525167e1f9439a83f50d660cbc1d682a10e62159c59f87e50e6a1f743a883ad2036198c4a589970d5a0e3c81083d302220b1c160833b10a60dec1b6831a8583159c1fb42a18ace149459f87e50e6a0eb439885670a4a0fd435884b906ae0a8428189ea83270a0404d800d032615ec16083ad0e62118a0c9c3a3013600340c98b6b0745064e2bd819305830b043d04193875a0bfc0c983e109161cc44a943e18af61d4424b4193875a159c1fa8b3f0d621f743a8819301720f844a987fd12810f865d3835713cd0bfe2bd87cb10320b063cc8b728503026c00682c1075a159c1748525065e0fd480d86b30cc60bfc25c851113760a0454142ff85d60d5c50842e9869e2ba2160c3a30b2e026c1e8871d001a0ba495382c081970bfc06542c18ace149459f87e50e6a0eb416082c705d60f4c1ab8eda8583159c2928b3f0fba1d441d6901b0cc60cbc17b839d07c20d5c1f281d123620c5c160896487cb265414089f887c314941fb42e9a54e159c1ab83e1102a1f7493b8b3f0d62148417443e18ea20bdc1ce8a2703a20c5c0889021130d0e8e04d8567001a0e8c29283f50d621acc1a98aad097214441ab8a750a06280a1d1c35315950b3e35987c88543144451d427f8fea13fc22a807121fe44aa0c9ca37174e258a04dc193013606a4585409b8326003413f809b033e15ec2b384b9038614941978599136640343ed41c393821d1456a409b84fe064c006819f0ace026c19789c2825b0b540e1409b897215ec2b389c111ea0ee48538b730a2214645f986b10fb61f7454380bf0cc640bc3bf86a322b2294c095812d0ca20b3c50982d51ba2026c559427f8352064a13bc3e50e91064e0c98b0b001a262c0d28567251e2c84292859d0fba1d445df8ba70902159c0c589da8327159c00685970af6064c0d78b030a4a16743ed902b16b62b644bd85670af614942ce87dd0ea205c45df827709720a8406fc0df156d09de2b384b90a222a2a0c9c1a50326159c19789390ace0cbc13b8567065e12e428889a68327261c0d2857b0ace09fc25c8b730a22064c3ed902f074609dc4a890b5148d0e8e1fc89a484ff06942bd856707c22dcc0c987dd04fe26743a8804307450f862bd856709722dcc28887db0fba26948178751214e45645df83e081c743d4071448195a22a840218a6a87f3159c574812f097212521d1cbbf13590cbe1dc8846839f06944be418b876a211a04fc0df070a073a006c09f001a062c1d1832e87e312ec2d0437f86a60dfa1b0d22f229e2b4a006c18b06c2003406b89fb013e0cba0c5c18b013e2bf21efcbbf15610dfe1a78aa686c33c9c0c5c1a5013e062c1618b1a831706a404f89cf001a027c1738605031649242bd859f0fb640bc85a8ae2831749242bd91710fb6167429485fc82872a9c8a0896e827b24d45df89aa80a7194416b8052813f04f404f800d01ae0fc209ec4b9001a027c1b0813d033e035c4fd81430316262c5d3875115e21e741bf414381ae067c4fd8480827b0f2406b9083028604f44fd856704ba0b8403c802721e2198c81f83f901ae27ec12e82e10792420c09e8143004e43c481f84fc86c312e4006809f06c2067c0d282a086c30f2406b9083028604f40cf81a513f609741708079004e43c4331903f097227ec2b3836107be148a240c5670af6167c3ee8751069e292c5d3897087f33d9425a80ff010a170a1efc08501fd0d862bd83f90b3e25b43de8aa2838b0d3c4a54053871a2dbc1b0805281e703cc0e24291875a1cc2119c3c321b9027e1ef800d0466120404f91c50ace0a4425c86b10a820e9e1a789bc846b09741df4123869e26ea04fc09f001a0e9c240809f046626cc1ef800d0fb640ac8e289c523a60ecc2748700823b048c08e80e0846715f45b984810afa0f7c2b3800d0fb61f948178735216a12e411a801f242a0d4c525857d0fb640bc85a83a101620b84822825d0aae02fc32b8aad0c8640fc15f858b20b208ca11ac481013e15f411a454581b609f61e1816f0742097405882e104fa01e2240c3a307bd026e0e1809b002d106e06780d309010f7e04f8f26874f2dcc8e291d286ff0e9c398435d8ce60d7204fc1a9013d0d7606d8ce4863f2efc5d38a42813f0b0c00682e7013e276c173809f127209de2bd835d16e6010c3ee837f135d027e161809f131615f42b3819316e629ac3ee80430ea22efc568409f877a027c13b837b0afa2dcc3ed902f19ae42d44b8409f8afa0ef404f902f235e42d41bd825d19ae0c7a04fc57d013d0f5e331856486bb064c4d0431f8326292a13fc2e707bd09de2be91af013f1f6c5b94053974e027413b400d80a615541ae800d00a6027c1618a96813f0d7400681a500a6268c1dc91df151e177429488b10b42027c8a786b10fba04ac53e87510fea29bc8a081a912c1014e02985f90019014e13f835d001a069402982c313a109fe029800d034a162c1ae82c304fe14842948b0f082e12fc1f7831f0a2a0354363907120de2b941a58ac9072e) (ReplayFast.packedGroup 6 0x3edc7f684411b6906fe1c7858306b506f61c7813282870b641e941338afe0d6a04dc1330136050c1a78afc8287026c0de8ae2826704f40de81f3013600341e08719034a06a41d8814d249203f417782e70e1e050c09981851aee3a743ed8221205e264c1948a0a82872b841a88a22827b04f40cf9249027a06f404d81bf030a1f743a881a503860d3c0a141bf801a026c0de813d15c20d3c0df413d827a06f4006809b03a214940d4837f03b904ce0998131136d07761b089be83a32b841a58ac2827b06f404d800d24922c5c29281850fba1d4409e914f028506f60de819f03b906f60e882f703ba0e7c0f9800d0d8219dc1ac8071029643fc21b909d0d4a06f20e8c1dd013606a40fa800d013607740e881a9030a1f6c817821683eb48bc1a98ac683bb026c4c19249001a026c0f981f5162e06143f2873504ba0a0457e8357144a1b040e580b903b90a06924800d01362c5c0c287dd0ea22efc563425d83ea3c9a10bc9cf25122bf20facc8b03e7026c0718b1a83bf14942bd83b30d66077c29f893e81c707cc2f181f3033e003404d8b17030a1f9439a87dd0ea207d44c18afd177e40841d6873106ae2b1c0888a6101c628920fac1a503e7026c2bd800d03e614fc9198b170262174c2928cdb0eba198c332872f152a13e4205850883e7026c0f9832f139d07ce04d800d162d0746561835303a1077e5ad8133059d077653080ad152907460d48afa83870f7c4bb41bf834a2bea091d09f06b2169433b40e785ce0ec206ec3c105da0ec2065cba714ad02761ce8171078a0bdc852915b0632330c36783110146032a04dc00d01ba026c0cf87a10f32159c0c281c2813703740cf800d01360274073856703a206143ed902f2512048c62081be83a3298c00f89d4837f268405689a681cf03740cf80dd013a026c00680e706a606fc0e1cb730afa27520dfc9d50fb640bc52e85a302562b2c33b8ae881cf159c2bc85250b3a1f6c817928906ae0d4c0738122830b15e422140e7932a32bc4d740dd81ba027404d8567001a3ce407389870af214942ce87db205e4a2449c834f12e21b046248673030a2592073c0dd013a3ce404d800d01ce15e429284130fba1d445d3834f037e28ec6208a4a837f159c0c2c3a905a242c207cc35713d5039e0738a9b18820ba2073c45b14c5037604e809b0ace00340ee85790a4a16743ed87dd205e1d4494480f901ba0d5c0738c730385039e4b289f9204207440888cfc81bb0e742b385790dee0d5c07383cd09720ab41c7834f12e2250c17b80dd030a0d6436086cf1b960c5c35281f3189103e62b3859d01f212e462081be83bb261c89a84b9071e2a6c1d482d107a60dbc3d0879902ca16820e5c6ad0309070e12e893924d20d5c04b899505c240fa0dfc1bf12ca0e2c4b441bf871e0ab40fa418582e2134c06e8c7a81f303e44b8834712d103e63ee8751177e0d3c55640e78ace15e4292859d0fb640bc94487dd0ea224e41ab9021177e265408889af01c71ab42d8409d81c6003407c80e7013a067c2b385790a4a16743ee875114ae2e9c4bd409d8ace294c0cf8979013a2e9a073c0f901ce038c04d8567001a3c9c1cf8b030a4a061417b86770d820d6422a807121fe44ac05c8280830b159c2c740f9834a039c07180f9013617041e0871907620b9c0c283890972400a0c2c0e5037d03e604d800d1916070a073c0e7033e159c07c852501ce06a404d82a11882163a07cc0e70352003458140e781c6003407381a501f102763a98751013a1f043ee84b916e6194424240e78b2e039c0d740f98ace2c0c2bc85250b3a1f743a885e712f5039e0718567001a026c07385250af216743ee87510396062c18f919112c9039e2b389d50afa2dcc3ee8751063e261a071c0f9254e039c07c81dd013600347938ad90656038c175821681c70f340b886f7030a097406b80e2830b0e740c282c103a2077a160cad9042f0d4450b41df9db209320eec2ed01360f041ce83dd0e32026a0e1c3f913a903e6073809b001a03e40ee81c3033e44d42b382c1069629e40c589b2838707740cf85670972070a0eec567160615e4292859d0fba1d4410b40f9867606a4073800d01f206fc0d281cb8a4a12e420841bf8ace14940c585ca81f30fe40d289d481cf026c37b859701f20bdc073804309d614140b781ae81cf072c07c800d1606026c1ce86f7054230ec06e825f05ee039c18b40dd83a20372073c127023e06fc07340dd8dee0e7461d825f078e0bdc0b88cc303be077406e81bf18920d143f140f981f20cee89a809a81f3003407c81a9033e0a8417fc1a9160503e62b380f90af214942ce87dd0ea2085c0e5c193013503e604d800d039603e2160c9a9031629b2150c5670503270c0c58a8a842f2adc8a0897a8397069458140f981f22dcc2bb857d2342270207cc5670fba1d4407c819387320bb438c8eee81f325e45df8ab2813703e40c9809b0ace00340e582170af214942ce87db205e4a240cf83a6839703e45b5800d0136064c07c8567050215e4292859d0fb640bc9448353033e26c207cc1931316064c04d800d01f22c842b385790a4a16743ee875103262e9c53540f9839603e210bc34f15d5072e0e582170ace15e429282f706ae262c2ce87dd0ea20e748108111062e0744517421785ee1ab45dd83571451072e14084b90542))))) (q (q (q (ReplayFast.packedGroup 6 0xa2e0788006850b0dac94a428186a600b213fce1909c109ae087826b021e0cbc13cc353126509ae1a9897c818f164405a85711afa039c595865301a2031c8db866d01860e2c1be874684c714841b040e78ae2039a12dc57d050108d6170823483d7030453940cd860a03320e0c4bf03d506ee1358094836b11bc2b880e701a20dfa0cec19d1bca09c43c5419d9e3a16dc7c841858afa06ec2ce41698752269a00bc6f5077206d400b415382a64a4483480bc81cf05cc2618278816f2c2c09c8ad8815b18e461b4017a2b2005c5c1400d8b2e0c1406680b7001a010c23e400d81364a7c05b8597035e0c14066800d077a1c64073400d801a07040568a6b0772298c4ab8569108d02b60e0800d02d2262c59080ad0ad206148a787dd15e21d4412d869482d3070400680b7060a03340ce91a502d21a5413f875102221ac4165910d0262261a0cec19d0ad20a140ef8970833b1ab41dc8305019a0ef4423819d130e2ba429482e7072a0964588874f1842096e08882ca8383003412d8a6b060a03341cb82630d5a44044ab8a4b14b615a40e0425b801a0c14066839704b60a2c17b83cc851715f4356910106da262c088856905961d3c3a8902f0fba14d212dc305019a0e5c12d826385ee098c8d2838484b71ab4880853106da0444145856924da25c429484bb04b50a2e228874f07920b2c2948980801b02dc00683d513420ab44ea8939030a1f7434a875105150f5600682f7072e0c1406683cd8d8e02e413183858d5a2282131c6c705ee0e5c92a8531212d003605b800d070a275200fd031003d034e0a682f8819f034c09240a784c6033c23980a721090f2693c914f12e109fe17b839704fd0f1622a912a84670bdc119800506310a9e1d682a6816f026c18280b7019906ee41887dc816f15c40b88593081e05440dd855b000214ec05b43b388623f7a0ebc2bf0576185c0f2413d83ae04f20ddc1bb25390e6e92a88a085970e542b4817e85831abc35381ba823f047c00a41a1872e415a0a8c13b058103462b8846f01a103760a88d70819b068406680c101ba149409883b5031614fc2a186b113221d8440c85690a9e06a43e5898a81bb033401680c103420374645852516d60ab416540dd819a00b40d080dd070b26ec0ef89da81bb1c641e083b109da053404d80dd05de03ec111870f1376272c25d8cbe84f31bdc2c891ea836712ec57b419d84f204ac590914f127e067457441a1818203341b781a1013606a405a828501ba2c8428884bb07c5068601680c1019a0dbc4ea809b070a298c1cd85210a5215c43568b110366088c1fd81cd1da603540d0439b8ad20ed41fb8b210ad215f42ce91e10fba02fc3a89297012e11bc2c8837f86fe12ba1c2c1a9130d037638c80dc855345b400a400d855200321b7c12300190c8637b839a85970fdc4ed42ad8ad224e2154c4a907a9048e06283850735030653a802d019a048c4d381a90afa2a844b283b9018215a442387db1536167c25d91df15210306817832901822a0a091c9a7072e1c641e083dd05862a6c29281a912ca0bbc2b481230bb50a2e1ca868a84b747bc19440cd805a026c94f8f26805b00b406681a5151507be2378c4e83af05840ad8e5a827b35dc0ab8d62819b0334071c1130135033601680cd034a067c4bd40cd83e600b406681a5076e15ec2b4857102824a740eb8d7d0cc6025c8fe9116819b069458540c586420004007c00f07dd00b6066813d022600b40668a7701c607bc1d680c483df067c4ad402d819a04f4089802d019a067c4b4402d83e6164c06c8661236e18841c78171071600b2066c09b05520334356857107a205c42cb80d90b2611bc0a08661081e0ab48db8c670c421b542af871d09921bb20d9c2f9023e04348c74113822603361e686f70ae20334145411382e207ba062c0d9076502b62948525162a12a4590402d8b2603641d4818f02e211bc2578663005a0b440d9402d8ad20ea4165825b015a0dbc3cd879d0f06044c3a8910724d2022c01680c487670a9c331906c85530364259800104250a9e2b4901b04ea059439941b38ad20f4c3cd879d0f4240ac3a8879924d2025c13a841309ee2992062c2a7055206cc06243a78ad225a21d1c6bb22e50db635690f2857b079415e42a185420db21c5cd7d081e14321bfc46f0ae2426487c907c844714ec1fd90b708e212648a28222844315d4110436d959e0d4c583434586c20d120a9c00b0012054a1b0c3610aa6070a1b0c439088a111c6d343479b6a48dc2198daa868b4a6c6d9433b80921022195c07302950c7e18f816502ce358218fce7f02c236f200ece87003a39540ae8d5484ef002409440c580b209dc0624317819e47d2167c0db0b160b3a150c3db0f09034606880d5039a0a8400a42e98262336a167c46f0f5a158c26281ba85830f241f5828a828303642c9814083af03642c991e9028346dc10486608277035c4fd8593168611bc2578141027619840e69105227241f41fe81d6855b0f1406c85930f6a11bc2578141027619840e6820923d103361e280d90f6a050409d81cd01990a8620284928517164c0b8846f01b21ed42b1803321750336066907c8503160c58f425d8b22036c8a642218b1602cc0b7846f0e5106de317828a836b06d40db8790842f053475441f584e612ba0eec56d09c9074617090448387) (ReplayFast.packedGroup 6 0x70e0068aaa8383003456b41b7801a2bb20dac00d160106ce0068b1c831b0034583418b801a2ad20c2c00d159d06060068a6682fb00344cf4171801a297a0b5c00d14a905060068a00827700344fb412d801a27a208ec00d141d04660068a14822b0034515410f801a2552079c00d1439038e0068a988197003454440c3801a276205bc00d1625026e0068b08812f00345914079801a29a200bc00d002e14e45834017801a2c1c071800d031e2c1c04d8587002e06ac4bd8097016e05340618b0b22b2336c3ad86630cca1d4454580db078646dc03c80cb15f9030e00683d9160d02de00680b7002e2c1c04d8587034e270c0008af71d7a305425b8afd08de103c12884c301a212bc2558663220a01a466d8d71161610f406184031d5d026e006801716062c1c0d381311385025e05b8af70a42149c5818017801a005c58380b715ee13ec193809701ee1b8c01640978246003457e8b07064e005c27d84bf0ada161405b8af7096e025c55d8ced19661b8c4f94097801a2c1c27d856d244a026a00bc00d160e06ac0d3856d097e25ec4e1858505a62c2c5bb874f012e048c0068b0b160e15b405b8af715fa0a4c2b584b7174e2efc52b8ab70d5a0e7474181d1051a0a7454582c70cca005a04bc00d097e2c1c0d389c30b0a15b405b82d316162ddc3a781ab12f6025c022812315fa10242b585ff064605f206fc01108ee107205bc00d160e02dc299856d064e12fc0d389c3082e418c358830b16160c3c1ae86d108ea070416f40b7801a2c1c5818365001a2c2c07989c3021e20645838587077206ac4c8897b0eb61d448cd86630cca2a2c06d91b7095e2bf42b0856b174e02dc3ef80df14ad043e3b085d281e700340d38b0681cf17c43d940e3834e270a066c6f90df6006a063c069084103161998292818317dc124863c8137175c079402d868a098c01681c3087a3f02016c4491f3d005e50b8af7138606dc585400f8b0e158a006c00d018a069401680c1018a026c00b800f253a198c1538571024604ec55981df1545031600b89af06de00b42b480c1065e005c56540c1818e005c568402d805a25a400bc0c1002e026c2928529018a048c58840c5a2821d4c3c0809b0246026c09a8a2703de05e43268097016a04b453140c1802e026c016852506c1005e066857b0182005c01680c5034a24e2062c0c5069600b41a9896c819b0314066810f0696026c063812315d5033600b802d018e24ec0e7802d018e03142f44017818a026c01680cd002e25c40ef8360802f15f40b6800f052a15a41c981850b3a046408a87db0fba005c0c040cd818a03342b483930369033601680c7069625ca062c0c50af603040664017a05e005a066c0cd01c60694016893881c70314066800f234a0b9c2bd91710fb616741aa84d6819b00b400780e3019a484c13c40e381c600b41a9897881c7026c2b880c5001e00b4071813b005a031c156826a81c70d4c2a5832e819b00b482440c58136003c06285690ae245043a887dd0b3a048c04d80c702764a3a062c02d05fd03062b487bd0b3900b60cf802d001a26bc06280cd075a00b400680c703e60304398879b024640bc9448aca81830304016800d1485030606680c703e602cc00780a7005a15d400682e1033e063411a827d16da030408e8077202e07ec15f8663135e3a2455640cd801a031c0168ad0818b06a4016800d156d00b61a981a9005903061d081d0805b00b406381f302de0314581402d86962b640cf8329018e07cc2ba800f04fa270c06381f30166210411181b2801f003c0d280e7018e07cc060800f005a05c4062822d005a043c140895e8183003c0d280cd001e00b407180c12281038e073800f0b26031c0f980cd076e00b40c780d9253a050433086630c4209d433a88190df61e641a9818b03de14941f88974819b003c0d2800f005a039c0668353018e07cc007817101c5033601680c7021e0332073c19f001d0336140897c818313d43a7400f801e03344d7809b001e03040918939021e2752060c0cd001e26bc00783530352270a007c0e7001e03041828569021e45043a8816b15350c1600789650136048c073800f018206a40598179045a03041a9884109762a12116c353150d039e00780c70136039c18281231539039e06380c103520d4c54640e3818a2c12007c0e3001e039c2b480cd045a2efc56591df0a2212ec55f422d845a1d3a007c0e30ad2033404d80c701ce2b445908393022e061400783a481c70c84071809b01ca0d8609189868643038c17fc0c71315038e07182ff019a039404d8575016605bc2be91e9018a05e43268353157a12ec40842ff82de026c07280c505fd038e0d4816f019a026c06380e306420d4c0628acc81c7026c05980c706520d4c07184bb02f22b02194c1a90643031c58543058182031c0878966836b045c0c240e58cca0ba2071c3ab0ff502ee37b85910175031e07180e5013602cc2c880c7036905a61d5816884fb063408e827c831725e48f3893281cb3c9c072825d0135039e2b4818a81cb0334072802d018206a41d382c3135e062c56540e581ce06a407289870642026a072d1410e9e40bc38c82c3034a03944ea832915d1039e087809b035225940d285250af224e41da818b0262264429f875d0b22039c39780d109f2102c33041818ea20602165c0650295)) (q (ReplayFast.packedGroup 6 0x2a40944033800a012c1b88b2500b600940fc80b9094206240ca848d0a1600ca0cac00500962c94301805b012618a402f80fe83130014301804b06e22c9402d8025012607e405c82b7056618a402f8075003300140c580ff20e205241c3801905060622048c015029202443f780dc81730a9c2dc823101710296285850f0ecd024e002804b164a0294117800500962c94062844f0c0618a402f80dd000a012c59280a5044a2c9403a80151766024c25f917e814b036c002860300962c94314805f018a113c26d856d09b215cc2a480dd0686012c59286290c0606541988233215e06bc34b868f003602940f34233856a0cd41a142318b7219f43418f9a845f133440140dd82ae0372112c10d1005081603f807b002907b62dd816724b1058e0f6816724ad0576933815d02b2058c6b7415d9cea395c0ae8d58805b00b423680b682af055c0af815b1ab5080e30b829683db36cc0af8d6e83cb03240d741e384fa0f041d841d788ca09f20e5c24b0396374c1378df4839709b41388f08824f11ac09380b68317069c064417d82fa062a04cc467013202da0b6c58302da19948d385a9059a205c3c382f281d314b41ec40b7816e03a457b40b7835a02da0a1c4bf157503a607481cb016d03a658a81e514b6075c0f6814303c60e3c1d686a30f360f4c16c80db01d107b60f1838f0286160c1ad8a908287050c4e541e583ca078c0298b0c83cb050c1d687310f3602dc17d89ca83c7078c05b41198a92154206bc11906ae035a08cc11906a605020f1c1ab1301075e1a78adc83970d3c18a8adc83871dac20441c1893605420dcc7190761066e0cd8016834b0f2c0dc82bc82fb0d2c0e04127844a0b5411883051b59020e0d6808281e703340f640a58732330a041c0a5010604540d280c3234a1b0404b408381060d540c240b99f2e19e47cc40a5810606b40c281ad014a08fc05c407982fa336c03c400f8ade11bc00740cfa49a2892052c1ad0106061405281f901730d5408a40a587860b9c24f82b30215020e17383c300860e5c17b8465035a033c05284ff0172080c07982b30386458c3718115045e03dc0409103089a1abc04140f3814a13fc10281270fe902960798339014a03cc06782e708ca0e5c02182b30dae070e0fc820305ee0c64594823281e7033c0d681a505ce119417b83970786407408281c30d8e1b5c87f8b8717660c6403982bb0c961b7c36e80a30c0603ca0e1c2e705ee069406781270c3e1b4c89890fe819f06941cb804305ce0f0c0e580cf0c3e189c15f80f10c32075a067c39705ce0bdc0e5831b0d22427457a83c303da07940e180cf2305075e17b86d30c4e407412a83c483970e5c7148af505ce13fc3fa8203040a120c16282b3024f0bdc1739131072e070c17b82e7226206941e1831721fe049c0a340f388d203ca052c2f705ce44c41cb83c3062e177c10281c305f202920e1c2f707862bd4714831b213a120c35381ec837b0274178419f831a0e420c7c59502ca057c72a418d89f6012481941518ada382a099cd7302b23572089c11302be059c6b241139d1e056c6bf40d9869e0d4c0e140d786aa062a064c1a5031a04cc06c80d701921f8c26882b1238d032606c80d7034a063406482d705b2060408a8265033503260d2818d01b2067c0ef871d01ae0a54099818f195a38c4064874921da044c0f7805306a606040c2866f03c60b047d241138ae2054206cc1a5031a036404b819f03be0e3c0fd83a903ae0f4c3ce875102260a740f78111022e014c0c281810d5a072c2d881b7069a045206cc1a5031a07ec06c819b034a06344fd819f036606f40ef42b18672066e1a781b6826702740c08133012e06940cf818d03be014c1584133834a06341d6809d03020e3416382e105ca07ec09981b70336371a099c2e105ca07ec00681a5031a02740c0838d05c604cc0d942e1834a06341ab81148563044c0f741bf86ae005a04ec2eb05c202740df835713f106fe1768016813b027415881a703560bac17680170e2e06fc186c357132906fe1ab8943037e28ba185c35b13b50ac604e858705610c1616a842f1b710b561128231088a10b46d742318892111c1d9409d85da00341759293035e1ab404e826a844b0d1c91b844b086a3f5204cc22501320c34248422d821a052a112c099044a10f42128dae844b369c2188faa82d708c416c82d502d507160e2816b05a208b20ebc18d05a207ea0e2c2cd05ae032a0d1c24303ad050e0d380b681f3060453180f91e72050c0d389a0828715fc1ad8a3b075a04e452582f70786089466b89eb0f36050a07cc18114c607140d189a10272292c11280f8838b06045318a3b1b82068c40c89a10ec22922087c1c51262069c08741c5821e07140d6894c838b07141a989591292160c79c835b069e251c4a5822506ae24f20e2c10f0b121c5c85481c485ff0b9c0fd420988de161c6ea8209095d0b4e2df832c81bb03740b381651aa50abe535865116350ab61c489ce8463046416b812c81e708c412a8d8501e50a9e28385b90d021a2480a42a186d6209214ec2af03dd003600682a0850300344dc427d801a1e1213cc00d0e4909d6006920c84d700346934263801a33d2128c00d20bd08d60068ae6845b003451c41fb801a2a7a0f9c00d097907be0068b1883bf00344c441d1801a14aa0e7c00d1501) (q (ReplayFast.packedGroup 6 0x3ec07a817e838f3ae475e81e31ae106fe006856f01f60b220bfcb8f21f22e8a028c17f1d7a0144760417f82fe3b0c0288eca82ff04246b880511aed05f60f18fe082ef003404e82630122005c944902f069e0d4c3cd8aad14860c541488ad0812302440d3800d035624e2048c4ed001a024414581bf02fa04442b686ad166e130c0bb81a7063a091412380dd0656049a0bec34f06ae069c0be82e5132905f604e81a7001a05fc3a8879d02f905fe04e826323fa069c0bf89a70a7a0a7418541bf8a7200320bec9a113760a4418a89da82ef027408886ad193d02460bb81a704c602440df81c7131d024614e800d0a7215b40d3809d05ca02442c390fd02fa03f407d85c1055a000c152820f1b763fbc0b08295067639f2048c2e5001a14e404e80910c76021482892730e960ffc12985870c520d0c1d180f52122006a048c29d001a14e4276820f053e069c07e831f1b7a02440ad8ec682fb05f400642a5a1fa18ec23692730802188424d8419019a19d42b1864b09860aa214fc2e50422069c04e800d01ea03ec0be84ad0b820ab44098e4d1c061f547b0429d860e003214dc38f24950a5e0d3809d058e0a2c156810f1e720eac1e9879b0f3a40bc3a891cf03210a5611882251f85069e0d3800c821f043c32889828517098c00b4287850e3f247fb82311b7d0a1e1438fbf044a36a2143c05b016e36da141ce2d1c56016c717402b80563db47c082311b3109ee04181e484ef11940d7426584ea17040e28fa0847f170413a8fa0846f0324097c0c3025e06da104c0430192030c0db81fb025e0aac1e7809683a3348c2d9417d81ea03ec1048b8e826f0da48de40d981b205f2081c6b9082e4664280866b203d03ae72282331c6900c66f48dfb046637e2015c02b044a016c6c9402b9b2e02dc7b54007805635ec00381671dd100ae015803108a63b9422f8eeb0c1203ac0038ee902061ee43e781d0820703ac11f802a8063428477180eb012a00ac0038ee9006211fc04cc09903a103ae276828a81331f34132402b800e3ba40158ee5039a0252027c585211900ae04a80071dd20d7c619805b01d23b8c2ae8eea800f00ac0038ee504ee3bac04a84a51d0900ae04c827b1dc60a0c0038ee508ae35ec01582771dd6178404a8e170206013a04cc283000e3b9422b8d7b04ee08dc775400784f63b8c04a827708160264143800701d60a5413b8eeb052e04dc742429784ee3bac18987a7218e18241418ed100c2092a14ac08505050a1e297828284f70a0c22e827b1af50a0e13b8eeb050635ec0848094850709dc7758c33012a08bc0ed8ee31dca00fc0348087049e18a402f85fb0d063bb213dc4d502c2397a0f9c7c303e503ae0758dce84ef1ba4779427183560032131c1ad001907c60f88263053e0a6474d42639c1e0a6c70941f19d2e3a941528e1082d30d5c4a140e59fae060c7dc400d84c6039406482ef05ca003404e82c72526005c06181691e720f4c091879b03e206ca131c0e505de003404e92930302005c0ef805303dd0396006809d01ca09c41cb86ad0a6209ec17b86c70736425a072c27104ee032417380e507821c643878281029a098c74e40e585fe0324072427b822a0d440db42778192003413882ff0d2a0d8c36080e58366025c07280c284e30794949800c84d300fc0e141cb837606740e681ca84cf139c25f918f16f507ce21181f284cb108c1f941d188460742125c4230e1108fe21190c8816f110405b4233887e02da118c43d016d08be21d80b6844b111c05b420f8a4e02da0fbc435016d079e21980b683c710c405b41db885e02da0e6c42d016d065621580b6831310a405b4183884e02da0a9c425016d052622580b68213112405b40e9888a02da069c39d0a2d031617b87c680bf033402f40a9813a0efa024c0490812133419240938bea0cea009c01304ed024622a865c811f184c0cc404b81d2012a02dc439016d012e06482c30d7e173a019c71903c5009e0ed84f109de3a9a012ce9f03b613cc7be4019820a052436390fe800b012c301800500ea18a4592805b018a017c227809300320d0c07f8033004a09ec0fb80b10506009c1d782fd01ba0cfc929820f035e161c23a87ee804b0094019800500962c9402d80930c0618a402f80ff00320d0c3a5808f03520b1413380bc811f00643a58603009600cc0498005164a031402d8371164a18a402f80ff089e11d404781830fde161c2c981ae811f03748579096804b00140258b25018a016c04986030c52017c07f844f00ea0dc40e6848f01720094250848c806700140258b25018a016c04986030c52017c07f80190686113c00d80330e96386c13490af066e02a406e40338982001413d81f7050613741d784df01b90096084810d01b90066049800500962c94062844f004a180c314805f00b601d40fc80330312023c15982b70031023e301804b000a2c9402d80c5012600cc0c4802503f218a402f8075031603fc3d78287082e023c06980aa811f2c94314805f01fe062c0fc844f00ea054c05e82f9011e02447818587035d0626592862900be123c07f401981fe02a4025801901b902a60258603000a0c440c181e702520a0c0834033800a180c0258b2500b6024c314805f01fe00cc002860300960dc4592805b018a02e415b82b3089e18a402f807501ba0c440f38283020e) (ReplayFast.packedGroup 6 0x6bc1d080bb09c5009608782490c72001c0128047073204ec09740258192016405481af001a0e641034007801a009403281d7021e001c032802500fe18ec006807b22f204a41a085b5038a1b847bf8f95039a3e3203dc10f000e0194012807f001a01ec09f86c7012203847c54091801a048c132407b80ca009408780c9001a2e1c16582fd021a01ec1b483c304ca1a7c0f2407b821e001c03280250c72003419e812d0db21b8403d80f1034501ee006918f04c901960238025021e001c31c800d01e202440a2812e804b01940d4810f000e1b7403280990dd218d431c80c9001a1c7402585b5029a00940e281a5079601ec0554025801a0864012823481571b743a3407b8192043c00386dd00ca026438e804b029a05bc374807b0c6a18e41b5837b019e02ac07d8c5301b103ee6218302819f0dec1b580cd001a041c180818f034a071204cc0c9068206a438e83c700960cf417e82ca80cb1b740038635021e18e4032810b03ca0eec19e812d05fa006c10280f101ee11e2032c0c9018608dc08786e90dba1b8c0308065030204dc16b8251027a025a032c00d043206da030c0c900ca05348378266800f03ec0038061021e1df478a810f0efa003404c85f1113a196432391b3026d0266067811480c3089c08a4007821e1df4006800702e217c42e082d3113a11ec31e845901323d047d18f8d1efe183c03081028133043c230845f08b2003436e81671e663cc479b8f3f09de00dc04c4171821e1df4006800702e209d408a821518be3d043718f3d0612061418e80f70932151c11185f5009105c6087877d001a001c79d8167842a045207dc26b03ca043c07d811b0aea02cc2f882d30cb218f4322845f092503ee00680fb06b2035a08bc0c9029a003408b81558dd207b2087c10f008d04767678d750dd2059c762410f819200340aa811d010608dc0b8809700961c64087811682e3032409e80c282d70324061413d801a0f5c66d411d801a0474625813d0dba0d040a4c12b028303240a480c2827b00340eb411d82aa0324006812f00961c6408b8281021f05341d88e9d1aee0874087814106960472087c719001a0aac087813c82ab0ef41e083bb025f0324061812f0293025c1e781fa8277078407682dc826f060416681fa825b1aec8da4129801a2d8420d919c822f03240068281042d011e023818506a6005a023c19b16d60792020c1070252011c02082a0821f093412a80472375040e0f9824a81fb3e547b980b71b3d03ee38e816b047d03e611281cd00b6368207ac0f501f233c40a48b4a81f308940748b5281eb03e45a740a3882a09fc273401f8756007c0c8407d8276073c1a481ea80b30984051810a804f009c02d82331f05009e7b580e91edd0096013802480070394252849b06f203dc006849901ca16d4001828d00b20fa4686819d02a205c202cc00d051a03942da800300b2016c6608f711bde3bf471d808b04da01f41138151025901f60068f710422090c7a5815f03323acc309807c80b300341468fb91f0a37f40dd80951c8e022c07a821104861fdc7ac876500b20a648ee40f5801a3e1407a8227025903d667b80e50b6a000c0a840e581ea039402d81cd1f5903d67f78fc302a63f82067c21b044e3b7204ec1c1220901f6206807c812304dc82b407380e63ed46d181f71f4d01ce03980b7032a3f4a039cdab030636ca028c05b0462370c2d68dba801b0a741458357001a014403982e5144d01ce16381a700a20034138809d05163ce41c083d30f3640ac4ea8b21234e2a6a02ac10902a9003600680fb00a9003600685ab00e501560068055012203f401680730dc613ea02ac091001a03f42c280550ab203d4067810320c5033e04e80550ab203d41728177021e0a2c1ab80ce821f024400680550ab203d417280fd013a05dc2e08073021e161428a86dd024d043e24d84a7022e401c87d867d201503d607e80f5013a05dc2e0809100e60b7c20b810f022e3fbc6dd810902c2401c0498e7c822f057c0b281671aea357c28984df01261bba087c177012200340d58585034e098c04e82c7055a043c14591fd24961e6c5bb804b055d0156006858501ea435c20b8001098e107c603804b00aa43f489c840700290156006809101ea435c20b800101fa02740bb85c103560cec25f8e0b166e000c02a8157021e045c14b4177801a02742b7846f01ea03ec0bf849282ab39ec0aa8ec281f333b40848d0681df2cac16740918a5a0032039c32700190146006853901fa03bc0068051037e05dc04881a704c6027407c85c1026213b403981671ae901ce0de8073065643fc08686ad03b906f60a682f708aa1704093863b191e06f435683c3063a43fc038833d0dba455a077c051013a05dc0df85c1053a024409884ed034e098c122814d08aa0bdc07781270c76323c0de86ad07860c7487f8071067a03e436e900e81df13b40d3809102620a740df8245013a170403990ff01f203bc6dd40f9837e0a740bb809109da027414582af251203e4817879b0521091604e85c11d7a091c7624051801a06ac2768177012204c414e81bf041e014404e85c1048a05f4123c2af0cf2336a0bec17d1b75091604e85c11b663fbc0b0829680a30144016861b25023abc75e82311ae1014614986ad00a2024c18e4051a54a01420dfc177013a003429c86ad037e)))) (q (q (ReplayFast.packedGroup 6 0x467e180511fdd00260238079001a026440785b504e601ec008800901fe01c405e80250dc6138405184cf0706090470f409981561b8c04c404380de04944014025808600942f880632316195a021c00d01ae1474034810101e61934011806300ca010c00084bf01c2487408580470dae46b206bc10101ae010c07a80d8820303cc06b806300ca010c08080f5005a132c55d410180d20402085c563243a032c23b811e81e7035c02180f30b7e17ec016806901321082083c47f005d040e0188fed1f02390c0e98f5481e7035c02180f3005a449c05d8009020316f421040fd97660572079c06901e216f421086570f66166a06bc0630be21b8c32b80e70c8a035c04c81f481af17c489380bb0012203a012c043013a1474012409d81e60272067c0d7019d03e607880ac80e701cc07c807301fa36940a98dac81fb01cc0f182311f5103ee3448687200d03ce07d80e901e503ee07d81cd00b63eaa07dcfb703063f52079c09d03ce08cc7d340e380c205d482140d980fe0362070c4bf0195036e02082f50c4a017a002c255000a095a06cc0790285035e06b81cd00b63da206bcf7503063daa069c0271f1d033e7bb8f8102a63db204ec09d1f6a3ea40ed8fc0813b02747e981891fd902760a9822f1fbd001e04e800680a3014400340cd84d2001a065ce65000d013e02780068193046400340c5831a001a061c1c3000d02ee0cf800681670544003400f801e001a058c3ed000d02be11c8006815b375400340ab864e001a054c187000d029e8848006813717cc003409989f6001a04bcba3000d024637f800681072e4c003407f8b0a001a03ec537000d01ee2c3800680f315b400340778b12001a03ac717000d01c62d7800680cb16ac00340638b4e001a030c56f000d01660d68006808f06ac00340438b5a001a020d2bf000d00ce29c8006804b001c2d68126800f011c0198083000e00940c2403383f600cc0f780c90186010c04b91a7102a1d440038185008e06a44e981de8067048c020816b008600cc02c8061036a026c09881e5079e1514065406180b2020c0b58061026206ca030c04302810166021816b04b600cc0648047050209e40c88761103206dc02c91a719b604e43318fcf01c5016604b80438066010c0c98046808700cc006819b07324702003c033254e079403080430066001c006805908ca0bdc1dd908b0bbe1b7c36b8bbb1c3a28cc093405980b2010c097406180b2010c0a44059801a0f040dc40438066010c0234033800e003402c864d04ea02e43318033023609ec12e806280b30194038805900c206a402340618066036c00680c9035e0ef40cb89370cb1016603882db05a6019402c800d004600cc05980af00ee09ec02383bd072e018405380db001a0afc8db84ad1a1601d4151914b010a02b4079407780ca01c4169800d004600cc06d8077057e4a14256833300ea04d406b8083232901de03280b300660164030407180ca00cc02c811b000e003405c80618cc603240d7808300c10196003800d0b8202e433180590066011c04180638192018611b80c319b6025a02cc033000e0034339825d0b8202e2019c04703f6003401980c9018606040d481df072a04bc04b8141077604c40b686c7036501061e88046800f0104003818480830104012c34b036d001e0238041004a08240038025047a0324020839703a2090c0068061257a05540038025047a0e5c030800d257a0dcc02c8111019201040e88181026e06a40ef8395008206dc06480c3000e009411e8243001a4704374809702260964136874f02f501860208237000e009411e80c9072e074400686e3034204dc7544059800e009411e800d00c61b8c18e4041800e009411e800d00820bdc02c8465072e08a202cc041004a001c0fc80c9001a018413b8059195e0712030c04105ee001c012823d0dc6409c0f2405980820bdc0038025047a090c00681e5073e18ec06283190dce03f2020c0c9008206bc012800703f2010402c81c5001a090c0308d9f04ca07fc30e8639019a03240ad81611d5239b411090fe80c3009400381f9008201640e281ff0486032400686e90e3a012c11d90ff03d90166012800703fe08f40068059074202c405484e304be01dc34f405983ca010601281a903be0eec00381f90c3a18e406682430192003413e86e90dba1c640618185012e05040fd839302da04ac0ab8181050a0cfc1bd8040804b001c30e800d008e0094041820b024206a402c801304fa187409092b30099016623286dd0fe9009602380070c3a032400681011df6318c82c9195077a002403880251bb606a4030805907621ba436e87190a360a0408b8113023a19ec137807880c300342f881970cb10166003861d232a01c40808047002609f4026c6e901b90096003861d232a00246318efb008e00341cc804310360ae48bb80b501cd001e0328059000e043c07881e10732019407b8025001a0134146828906ea0f7438c86e90dc61754069806100fa08dc0f8404d800e043c07881e100ca0034026807b06ea0ec438c812e80f7043c1bc800701e207841cc80f7001a0a3c03f83dd078201ea03fc007021e03dc0068399051e0de407881e10e3201ee2ea84ac80cb043c07b8007001a011c1cc8eef07761b740859095009a0a2202cc26b004b03240878025000e0aac124800d01ee) (ReplayFast.packedGroup 6 0x17ec00080070171003e001800900ce002c05080cd00c203dc00080ee8017000c0048067014201fc00580cd000212fc199808c80170024001803f00ce021c050807f097e1764046820100be000406f81470d8e0bd2004c0030012003407f8045001e002c03d80010426030c20f8409083a126c3fc84150171003e09380ad0829002e001800d001203fc022800b081216fc94080dd001a002407f800b0006011420a80f500f600043fc87ef093602e2005c8130006003400480ff00f201ec03880010316025c05a840300161884195800f0dc6387c36e824d0e9603740b18e1b0092006c31f8011044a057c59940118046324c6898d17176e31bc60a85e505320172007c003001a002407f848900f600043fc80f50fde057400e80fb01d20894099400b82e6130c24640098012127403d80ed001a01bc04084a500f201c400085630166130c13980d1004a02e2004c00901da062c001800d024e17d406a800f0102102400580c500f202a42eb86190041002e09385f50812024c005845501fa08940e68d5702b235b2004c0130006004409385f500122d3c076818b001e102405d800b00f202a402085d721121b4c01040138006004409385f50316004c204809308aa01e402680a680270044076800f8006049c2fa80af001e3762008c00d001236646d984a50d0236f2004c00900de062c008810900260054139814b1a1201e42618042802b03b4006806f0102000c24e80150bea07240594015893a03b4006806f010234240594013802203b4006800900de0204001801300f212fc0a7401380de09cc21080550b7e01ec024401181da0034004806f010212940018cef1f023fc433d801109460572008cfef19de03b4006806f0102000c00880ab014a0092008c07900de062c11680428013062c00481e300263d54036816302c2004473a401381da00240f1800d0026075404a8003024e17d40c581e906ce3fd400a806b0032058473a4019815243fa00ac1c702ba00a426f85ed1fe5004e00180ed0526376400481e300060a4c6768cef090e013c00987670fde130c07e401380c63fda004cfd3001205f4076800d1eee000c09385f5001e1a047f14011a1fe0064054400f8c2e190c007801b00ee01d404885d0801f003456285d4801300347bb86871fa5000e0078003001a002407b80f10506390c10686871c9e00947264009801e000c0048e371c8608c46a84009801201cc006802b001e01bc09280ed041a004c14380250d0e0042009c07304e633bc0b1850b050e0194401400f801e00c400480e5001e000c03980f11c7a060c71a400f8012000c02d8225001e01cc6a7809904e5003e0e6805b0012000c07880e51c650026001802d0012003c02d80e901e238e2007c009005a000c07880ea801300b40018601005a000c0788e4b045e38da001c01500060144001800f002a028c004806520fa009407d400981ee0022001c0030012004c0608015001a03dc106802507d206741468a60800700240078015017e003404d808301ce45240014013817e080a007c0bf004e080c0138015001a3e047da8009001e030404a803500263f4a01ac02701ca0022013c00f002a00347c0800903d202fc7f6821f01ee040a009c1d90f19002605f8027005a026401680730c36003402380ff0842004c03c80091da602d4955802f913a025a013c02f0059005600a803100b608940168073004e057c6b54031805a01cc0b180278c3602649404015802a00bc00a803502ca00c200ac035001e003401d8037013a009c0348087042200e42068105002a022401e8233011e3ff201ec03b013a01a408280150112021c108800f1f6e182c0cc4039806a00e40af8eac807300d401b823302be3afa01bc0e502be00dc75681831d6d00de0c58b8701561b74054403580b6073401a803b006e03940af8eab0316011c5c3865d00f2153201bc035007603a402d800f013a32f465d8069010e084407b8ded01162e7c0038fca806b03a402d8039005f139c06586e30191003e007802f006a00dc02d80e9039a3d240728f42806f00d47a2823303063d5c0728f4e806b00d47a280b71b1500d602d82251b0d00be017803701d2016c01a80390c3a090c8b7863c80730594738403580ce00ec05e809d197a32ec0af881300f63ac40238034806f00bc03380d7013a204c03d804702ca00c401d815f164a00ec04e8037046633cc01a8ebe806f00ec65a8ead006b142c32e8079021500c673782331ced00be01680d300e5003e01a80391eaa204c0678813013200f44098ced19de00dc75e850b001e03dc04a800d1f023fb41158fb50bde00c40ea802f07d200940284037812a00347c08fed04563ed42f780370362015c07b81d90062430404587650eda0f9c8ed916a807300d401c822f046203640798f5f014600f478d822701c203dc70040f3806a00e411880d901cb02642da40e18bde09b408340d9805a3634069c099102500e601a80391e8d033e04c802c8073204c0068f6d01321a247e04035801a027403980cf01b203847a387110c3a090c05e8ef90c7a21f402c80390b8e126407283e90396034c52882d90069038606c8073013a054c06b8f5081b301cc04e8f5501af187412180bd0c7a00ec8b740d39bf237ac0a98df2817b019c25840a3801a034c1178f6c80a340247e4822f1fed)) (q (ReplayFast.packedGroup 3 0x60198000800b00cc00080850c7600340168005024d000e783820d016203b40174001800200240788003012e0ddc056400380f601e403880750006002401f80f1000210242df80c7001a0a4c07b851d051a072c256866314c600340018293001203dc28e828d0316001c107800b055a0ba4157400b801a3e4407d8fee800f0004004800316f616d407c40018012000c000812316f5000600180090002048c0664001800e01fc0018009007e003425f851f0316021c000800b0526093a005c07f0a3e028401f840301c6036c0a3906e800f12fc0018009007e019c043800b03f2062c007906f03fa0284006928300be) (q (ReplayFast.packedGroup 2 0x11c00281688003000c003804b000a00041a7835306ae0e3c004800d145e28942c1835b00a6002a003c009001a0d5c1a9834f000a289c0039289205e1e6c14d82d10017280c4f58a11013e27e2004c18b00060014186400380b2005a000c001000603dc0bc400380020fec03e80030059001e2c08131003d) (ReplayFast.packedGroup 0 0x2c80170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34447 : (runProg 6 (evenMask 217) (s34447,get4 s34447 0) p34447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h56 h62 h64 h72 h76 h80 h103 h104 h106 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34447 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3850,(R Z7810 u104 104),(R u1 Z3 1)⟩,⟨Z971,Z5347,Z971,Z971⟩,⟨(R u106 Z1753 106),Z6240,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2557 113),Z7016,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4280,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1134,Z5527,Z1134,Z1134⟩,⟨Z1940,Z6442,Z1940,Z1940⟩,⟨(R u56 Z2850 56),(R Z7277 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z406,Z4552,Z406,Z406⟩,⟨(R u93 Z1299 93),Z5738,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2220,(R Z6624 u104 104),Z2220,Z2220⟩,⟨(R Z3234 u64 64),(R Z7530 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5155 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1496 93),Z6068,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6800,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3531,(R Z7660 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4126,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z997 28),Z5381,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1815,Z6278,Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z7089,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4352,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1160,(R (R Z5586 u62 62) u126 126),Z1160,Z1160⟩,⟨(R u103 Z2020 103),Z6480,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R (R Z2972 u42 42) u60 60) u62 62),Z7336,(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R (R Z2972 u42 42) u60 60) u62 62)⟩⟩,⟨⟨Z502,(R (R Z4687 u62 62) u126 126),Z502,Z502⟩,⟨(R Z1359 u92 92),(R (R Z5862 u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2242,Z6656,Z2242,Z2242⟩,⟨Z3319,(R Z7551 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z5220 u62 62) u126 126),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1534 93),Z6116,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6839,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3618,(R Z7681 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4184 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1022,Z5434,Z1022,Z1022⟩,⟨Z1833,(R Z6372 u104 104),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R Z7144 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,Z4420,Z314,Z314⟩,⟨Z1198,Z5616,Z1198,Z1198⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6552,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u124 Z3032 124),(R (R Z7376 u64 64) u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z555,Z5082,Z555,Z555⟩,⟨(R Z1410 u92 92),Z5984,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2303 45),Z6696,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3373,(R Z7577 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z883,Z5262,Z883,Z883⟩,⟨(R u93 Z1583 93),Z6152,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),Z6876,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3675,Z7748,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4232,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,Z6404,Z1864,Z1864⟩,⟨(R (R Z2786 u120 120) u126 126),Z7206,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z342 103),Z4490,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u72 Z1230 72),Z5674,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u106 Z2183 106),Z6588,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u124 Z3086 124),(R Z7500 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5106,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1474 29),Z6022,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6760,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,Z7613,Z3465,Z3465⟩⟩,⟨⟨Z931,Z5315,Z931,Z931⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6200,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z6973,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3762,Z7777,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3857,(R Z7822 u64 64),(R u65 Z19 65)⟩,⟨Z984,Z5353,Z984,Z984⟩,⟨Z1761,Z6254,Z1761,Z1761⟩,⟨(R u49 Z2578 49),(R Z7030 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,(R (R Z4307 u62 62) u126 126),Z194,Z194⟩,⟨Z1142,Z5537,Z1142,Z1142⟩,⟨Z1957,Z6456,Z1957,Z1957⟩,⟨(R u56 Z2859 56),Z7310,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4568,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 Z1322 28),Z5746,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2229,Z6632,Z2229,Z2229⟩,⟨Z3246,Z7534,Z3246,Z3246⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z5185 u62 62) u126 126),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1500,Z6076,Z1500,Z1500⟩,⟨(R u109 Z2411 109),Z6809,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3546,(R Z7664 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,Z5407,Z1001,Z1001⟩,⟨Z1821,Z6288,Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R Z7094 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z281,Z4374,Z281,Z281⟩,⟨Z1172,Z5592,Z1172,Z1172⟩,⟨(R (R u103 Z2024 103) u104 104),Z6488,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u124 (R u106 Z2986 106) 124),(R Z7342 u64 64),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4704 u62 62) u126 126),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u28 Z1370 28),Z5954,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u12 Z2260 12),Z6664,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3326,Z7555,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5236,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1555 29),Z6124,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2474 80),(R Z6847 u64 64),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3633,Z7734,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4194,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,Z5449,Z1031,Z1031⟩,⟨Z1837,Z6378,Z1837,Z1837⟩,⟨(R u113 Z2719 113),(R (R Z7151 u64 64) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4430,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1202,Z5624,Z1202,Z1202⟩,⟨(R u106 Z2164 106),Z6564,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3037,(R Z7382 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R Z559 u76 76),Z5089,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u28 Z1415 28),Z5996,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2314 109),(R Z6708 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3384,Z7591,Z3384,Z3384⟩⟩,⟨⟨Z905,Z5271,Z905,Z905⟩,⟨(R u93 Z1593 93),(R Z6168 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z6903,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3719,(R Z7753 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4252,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1091,Z5502,Z1091,Z1091⟩,⟨Z1868,Z6416,Z1868,Z1868⟩,⟨Z2828,(R Z7214 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u103 Z346 103),Z4496,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1238,(R (R Z5696 u62 62) u126 126),Z1238,Z1238⟩,⟨(R u106 Z2187 106),(R Z6598 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u124 Z3095 124),Z7505,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z618,(R (R Z5125 u62 62) u126 126),Z618,Z618⟩,⟨(R u93 Z1484 93),Z6030,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6767,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3491,Z7643,Z3491,Z3491⟩⟩,⟨⟨Z936,Z5322,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6208,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6993 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3793,(R Z7790 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R Z7829 u64 64),(R u65 Z24 65)⟩,⟨Z989,(R (R Z5361 u62 62) u126 126),Z989,Z989⟩,⟨(R Z1788 u39 39),(R Z6262 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2589 49),Z7056,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4318,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,(R (R Z5549 u62 62) u126 126),Z1146,Z1146⟩,⟨(R Z1971 u104 104),(R Z6464 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2921 113),Z7314,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4588,Z459,Z459⟩,⟨Z1350,(R (R Z5777 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2234,Z6640,Z2234,Z2234⟩,⟨Z3260,(R Z7541 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R Z747 u16 16),Z5198,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),Z6084,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6817 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3589,Z7668,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4149,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z1006 28),Z5419,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1825,Z6352,Z1825,Z1825⟩,⟨(R Z2652 u60 60),(R Z7117 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z287 72),Z4382,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1184,Z5599,Z1184,Z1184⟩,⟨(R (R u103 Z2028 103) u104 104),Z6536,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2999,Z7356,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z519 12),Z5058,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1400,Z5964,Z1400,Z1400⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6674,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3335,Z7568,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5246,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z6136,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),(R Z6855 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3641,Z7739,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4206,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1038,Z5455,Z1038,Z1038⟩,⟨Z1847,Z6384,Z1847,Z1847⟩,⟨(R u56 Z2750 56),Z7165,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4452,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u56 Z1210 56),(R (R Z5652 u62 62) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u106 Z2175 106),(R Z6572 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3044,Z7489,Z3044,Z3044⟩⟩,⟨⟨(R Z563 u76 76),Z5093,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z6004,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2318 109),Z6741,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3452,Z7598,Z3452,Z3452⟩⟩,⟨⟨Z920,Z5284,Z920,Z920⟩,⟨Z1606,Z6180,Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6949,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3733,(R Z7762 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4260,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,Z5515,Z1111,Z1111⟩,⟨(R u109 Z1905 109),Z6424,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2832 103),Z7251,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4515,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1249 u120 120),(R (R Z5707 u62 62) u126 126),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2198,(R Z6606 u104 104),Z2198,Z2198⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7509,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5136 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z6048,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6772,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3498,Z7647,Z3498,Z3498⟩⟩,⟨⟨Z958,Z5328,Z958,Z958⟩,⟨(R Z1733 u42 42),Z6216,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2549 113),(R Z7000 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3823,(R Z7799 u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,Z7844,(R u65 Z28 65)⟩,⟨Z993,Z5373,Z993,Z993⟩,⟨(R u103 Z1798 103),Z6270,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2603 113),Z7085,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z256,Z4332,Z256,Z256⟩,⟨Z1154,Z5572,Z1154,Z1154⟩,⟨(R Z1976 u104 104),Z6472,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2946,Z7323,Z2946,Z2946⟩⟩,⟨⟨Z476,(R (R Z4615 u62 62) u126 126),Z476,Z476⟩,⟨(R Z1355 u92 92),(R (R Z5809 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2238,Z6648,Z2238,Z2238⟩,⟨(R u124 Z3297 124),(R (R Z7545 u64 64) u104 104),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u80 Z757 80),Z5212,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1528 93),(R Z6100 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2456 u64 64),Z6822,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3613,Z7674,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4167,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,Z5426,Z1016,Z1016⟩,⟨Z1829,Z6364,Z1829,Z1829⟩,⟨(R u124 Z2669 124),Z7131,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z292,Z4402,Z292,Z292⟩,⟨Z1193,Z5607,Z1193,Z1193⟩,⟨(R u56 Z2044 56),Z6544,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3028 124),Z7363,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z531,(R (R Z5071 u62 62) u126 126),Z531,Z531⟩,⟨Z1406,Z5976,Z1406,Z1406⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6682,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z3351,Z7572,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5253,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),Z6144,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2497 49),Z6863,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3647,(R Z7743 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4215,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,Z5464,Z1042,Z1042⟩,⟨Z1854,Z6396,Z1854,Z1854⟩,⟨(R (R Z2782 u120 120) u126 126),Z7181,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4471,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u56 Z1219 56),(R (R Z5661 u62 62) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u106 Z2179 106),Z6580,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u124 Z3080 124),Z7494,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u12 Z569 12),Z5101,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R u28 Z1435 28) u60 60),Z6012,(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u109 Z2322 109),(R Z6756 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3460,(R Z7607 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z924,(R (R Z5305 u62 62) u126 126),Z924,Z924⟩,⟨(R u80 Z1648 80),Z6188,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2521 113),Z6953,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3756,(R Z7773 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4273,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1121,Z5521,Z1121,Z1121⟩,⟨(R u109 Z1917 109),Z6432,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2843 56),(R (R Z7271 u64 64) u104 104),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u72 Z391 72),Z4534,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1286 93),Z5716,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,(R Z6614 u104 104),Z2211,Z2211⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7524,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z688,Z5142,Z688,Z688⟩,⟨(R u93 Z1492 93),Z6056,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6793,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,Z7654,Z3505,Z3505⟩⟩,⟨⟨Z967,(R (R Z5338 u62 62) u126 126),Z967,Z967⟩,⟨(R Z1737 u42 42),Z6224,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2553 113),(R Z7009 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3843,(R Z7803 u104 104),Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3852,(R (R Z7811 u64 64) u104 104),(R u1 Z8 1)⟩,⟨Z979,(R (R Z5350 u62 62) u126 126),Z979,Z979⟩,⟨(R u106 Z1755 106),Z6242,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2558 113),Z7017,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z183,Z4292,Z183,Z183⟩,⟨Z1138,(R (R Z5530 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1943,Z6444,Z1943,Z1943⟩,⟨(R u56 Z2852 56),Z7285,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4554,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,(R (R Z5741 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2223,(R (R Z6626 u64 64) u104 104),Z2223,Z2223⟩,⟨(R Z3235 u64 64),(R Z7531 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z5163 u62 62) u126 126),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1497 93),(R Z6070 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),(R Z6805 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3536,(R Z7661 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z4130,Z35,Z35⟩,⟨(R u28 Z998 28),Z5384,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1818,Z6280,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z7091,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4362 u62 62) u126 126),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1165,Z5587,Z1165,Z1165⟩,⟨(R u103 Z2021 103),Z6482,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 (R u106 Z2975 106) 124),Z7338,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4688 u62 62) u126 126),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1360,(R (R Z5868 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2247,Z6658,Z2247,Z2247⟩,⟨Z3320,Z7552,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z807 80),Z5226,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1552 u126 126),Z6118,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6840 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3619,(R Z7684 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4187,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,(R (R Z5441 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1834,Z6374,Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R Z7145 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4422,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1199,Z5619,Z1199,Z1199⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6554,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u124 Z3033 124),Z7377,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z556,(R (R Z5086 u62 62) u126 126),Z556,Z556⟩,⟨(R Z1411 u92 92),Z5990,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2305 45),(R Z6700 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3375,Z7588,Z3375,Z3375⟩⟩,⟨⟨Z894,(R (R Z5266 u62 62) u126 126),Z894,Z894⟩,⟨(R u93 Z1590 93),Z6154,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R Z6877 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3689,Z7749,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4246 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u104 104),Z6410,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2787,(R Z7207 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z343,Z4492,Z343,Z343⟩,⟨Z1232,(R (R Z5678 u62 62) u126 126),Z1232,Z1232⟩,⟨(R u106 Z2184 106),Z6592,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u124 Z3089 124),Z7502,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u12 Z580 12),Z5109,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1476 29),Z6024,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),(R Z6763 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,(R Z7617 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z932,Z5317,Z932,Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6202 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6974 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3763,Z7778,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,Z7823,(R u65 Z21 65)⟩,⟨Z985,Z5354,Z985,Z985⟩,⟨Z1765,Z6256,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z7039,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4312,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1143,(R (R Z5540 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1967,Z6458,Z1967,Z1967⟩,⟨(R (R u56 Z2864 56) u64 64),Z7311,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4582 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1323 28),(R (R Z5752 u62 62) u126 126),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2230,Z6634,Z2230,Z2230⟩,⟨Z3247,(R Z7538 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z715,(R (R Z5192 u62 62) u126 126),Z715,Z715⟩,⟨(R u29 Z1501 29),Z6078,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6810 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3581,(R Z7665 u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4143,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1002,(R (R Z5410 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1822,(R Z6290 u64 64),Z1822,Z1822⟩,⟨Z2626,Z7108,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z284 72),Z4376,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1180,Z5593,Z1180,Z1180⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6490 u64 64),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u124 Z2987 124),Z7353,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z512,(R (R Z4730 u62 62) u126 126),Z512,Z512⟩,⟨Z1375,Z5958,Z1375,Z1375⟩,⟨(R (R Z2263 u42 42) u60 60),Z6666,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3327,(R Z7556 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5238,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1556 29),Z6130,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2477 80),(R Z6848 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3635,Z7735,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4198,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1034,(R (R Z5452 u62 62) u126 126),Z1034,Z1034⟩,⟨Z1838,Z6379,Z1838,Z1838⟩,⟨(R u113 Z2720 113),Z7152,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4448,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1203,(R (R Z5641 u62 62) u126 126),Z1203,Z1203⟩,⟨(R u106 Z2170 106),(R Z6566 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3038,(R Z7387 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R Z560 u76 76),Z5090,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5998 u104 104),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2315 109),(R Z6712 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3385,Z7592,Z3385,Z3385⟩⟩,⟨⟨Z906,(R (R Z5275 u62 62) u126 126),Z906,Z906⟩,⟨(R u93 Z1594 93),Z6170,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),Z6918,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3722,Z7755,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4254,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z5508 u62 62) u126 126),Z1095,Z1095⟩,⟨(R Z1869 u104 104),(R Z6418 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u103 Z2829 103),Z7231,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4506 u62 62) u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u72 Z1239 72),Z5697,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u106 Z2188 106),(R Z6600 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7506,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5126,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),Z6034,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z6769,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3493,(R Z7644 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z941,(R (R Z5325 u62 62) u126 126),Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6210,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6994,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3794,(R Z7795 u64 64),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R Z7831 u64 64),(R u65 Z25 65)⟩,⟨Z990,Z5367,Z990,Z990⟩,⟨Z1789,(R Z6264 u104 104),Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z7064,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4322,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,Z5550,Z1147,Z1147⟩,⟨(R Z1972 u104 104),Z6466,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2933 113),Z7316,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z460 12),Z4600,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1352,(R (R Z5781 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2235,Z6642,Z2235,Z2235⟩,⟨Z3261,(R Z7542 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R Z748 u16 16),Z5199,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),Z6086,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6819,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3591,Z7671,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4150,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z1007 28),Z5421,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1826,Z6354,Z1826,Z1826⟩,⟨(R u124 Z2662 124),Z7128,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z288 72),Z4384,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1187,Z5602,Z1187,Z1187⟩,⟨(R u103 Z2029 103),(R Z6538 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3018,Z7357,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z522 12),Z5062,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1401,Z5966,Z1401,Z1401⟩,⟨Z2273,Z6676,Z2273,Z2273⟩,⟨Z3337,Z7569,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5247,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R Z6138 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),(R Z6856 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3642,(R Z7740 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4208,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1039 u92 92),Z5458,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1848,Z6386,Z1848,Z1848⟩,⟨Z2770,(R Z7166 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4462 u62 62) u126 126),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1212,Z5654,Z1212,Z1212⟩,⟨(R u106 Z2176 106),Z6574,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3045,Z7491,Z3045,Z3045⟩⟩,⟨⟨Z564,Z5096,Z564,Z564⟩,⟨(R u28 (R u12 Z1425 12) 28),Z6006,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2319 109),Z6748,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,(R Z7604 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z921,Z5298,Z921,Z921⟩,⟨(R (R Z1630 u16 16) u64 64),Z6182,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6950,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3735,(R Z7769 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4262,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z5516,Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z6426,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2833 103),(R Z7264 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u72 Z385 72),Z4518,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1254,Z5708,Z1254,Z1254⟩,⟨Z2199,(R Z6608 u104 104),Z2199,Z2199⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7511 u64 64),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5137,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z6050,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6773,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3500,(R Z7651 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z959,Z5330,Z959,Z959⟩,⟨(R Z1734 u42 42),Z6218,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2550 113),Z7002,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3826,(R Z7800 u104 104),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,Z7846,(R u65 Z29 65)⟩,⟨(R u28 Z994 28),Z5376,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1799,Z6272,Z1799,Z1799⟩,⟨(R u113 Z2604 113),Z7086,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z266,Z4334,Z266,Z266⟩,⟨Z1155,(R (R Z5575 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u103 Z2015 103),Z6474,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R (R Z2967 u42 42) u60 60) u62 62),Z7328,(R (R (R Z2967 u42 42) u60 60) u62 62),(R (R (R Z2967 u42 42) u60 60) u62 62)⟩⟩,⟨⟨Z491,(R (R Z4616 u62 62) u126 126),Z491,Z491⟩,⟨(R Z1356 u92 92),(R (R Z5816 u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2239,(R Z6650 u64 64),Z2239,Z2239⟩,⟨(R u124 Z3309 124),Z7546,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z768,Z5213,Z768,Z768⟩,⟨(R u93 Z1529 93),Z6106,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2457 u16 16),Z6823,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3614,Z7678,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4170,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,(R (R Z5429 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1830,Z6366,Z1830,Z1830⟩,⟨(R u124 Z2674 124),Z7132,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z293,(R (R Z4414 u62 62) u126 126),Z293,Z293⟩,⟨Z1195,Z5608,Z1195,Z1195⟩,⟨(R u56 Z2047 56),Z6546,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3029 124),(R Z7369 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z550,Z5072,Z550,Z550⟩,⟨(R Z1407 u92 92),Z5978,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6684,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3352,Z7573,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5256 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z6146,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2498 49),Z6864,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3649,(R Z7745 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4219,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),(R (R Z5471 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,(R Z6398 u64 64),Z1858,Z1858⟩,⟨(R Z2783 u120 120),(R Z7187 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4472,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1222 u8 8),Z5666,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u106 Z2180 106),Z6582,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u124 Z3081 124),Z7495,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5102,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1468 29),Z6014,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z6757,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3462,(R Z7608 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z925,(R (R Z5312 u62 62) u126 126),Z925,Z925⟩,⟨(R u80 Z1652 80),Z6194,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2522,Z6957,Z2522,Z2522⟩,⟨Z3758,(R Z7774 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4274,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1127,Z5522,Z1127,Z1127⟩,⟨Z1924,Z6434,Z1924,Z1924⟩,⟨(R u56 Z2844 56),Z7272,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z4546 u62 62) u126 126),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 Z1287 93),Z5719,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,(R Z6616 u104 104),Z2212,Z2212⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7525,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5146 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1493 93),Z6062,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),Z6794,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3506,Z7655,Z3506,Z3506⟩⟩,⟨⟨Z968,Z5340,Z968,Z968⟩,⟨(R u106 Z1749 106),Z6228,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2554 113),(R Z7010 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3847,(R Z7804 u104 104),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R (R Z7816 u64 64) u104 104),(R u1 Z11 1)⟩,⟨Z980,Z5351,Z980,Z980⟩,⟨(R u106 Z1756 106),Z6244,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2575,(R Z7021 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z186 72),Z4294,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1139,Z5532,Z1139,Z1139⟩,⟨Z1948,(R Z6448 u64 64),Z1948,Z1948⟩,⟨(R u56 Z2853 56),Z7307,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4556,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z5742,Z1307,Z1307⟩,⟨Z2224,(R (R Z6628 u64 64) u104 104),Z2224,Z2224⟩,⟨Z3237,Z7532,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z709 80),Z5164,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1498 93),(R Z6072 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z6806,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3538,(R Z7662 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4136,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,(R (R Z5388 u62 62) u126 126),Z999,Z999⟩,⟨Z1819,Z6284,Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z7092,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4363 u62 62) u126 126),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1167,Z5588,Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z6484,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2976 124),Z7339,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4702 u62 62) u126 126),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u28 Z1368 28),Z5907,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u12 Z2249 12),Z6660,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3321,Z7553,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5229,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1553,Z6120,Z1553,Z1553⟩,⟨(R u80 Z2468 80),Z6841,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3620,(R Z7686 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4190,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,Z5444,Z1027,Z1027⟩,⟨Z1835,Z6376,Z1835,Z1835⟩,⟨(R u113 Z2713 113),(R Z7146 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4426,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1200,Z5620,Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z6556,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3034 124),Z7378,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z557,Z5087,Z557,Z557⟩,⟨Z1412,Z5992,Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z6704,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3378,(R Z7589 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z895,Z5267,Z895,Z895⟩,⟨(R u93 Z1591 93),Z6156,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),(R Z6882 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3690,Z7751,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4247 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),Z5498,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u104 104),Z6412,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 Z2796 56),Z7208,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u103 Z344 103),Z4494,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u72 Z1233 72),Z5679,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u106 Z2185 106),Z6594,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u124 Z3090 124),Z7503,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z5113 u62 62) u126 126),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1477 29),(R Z6026 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6765,Z2329,Z2329⟩,⟨Z3488,Z7625,Z3488,Z3488⟩⟩,⟨⟨Z933,Z5318,Z933,Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6204 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6975,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3764,(R Z7781 u64 64),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,Z7825,(R u65 Z22 65)⟩,⟨Z986,Z5357,Z986,Z986⟩,⟨(R Z1786 u39 39),Z6258,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2587 49),Z7054,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1144,Z5541,Z1144,Z1144⟩,⟨Z1968,Z6460,Z1968,Z1968⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7312 u104 104),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4583 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,(R (R Z5759 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2232,Z6636,Z2232,Z2232⟩,⟨Z3258,(R Z7539 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z722,Z5195,Z722,Z722⟩,⟨(R u29 Z1502 29),Z6080,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),Z6811,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3582,(R (R Z7666 u64 64) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4146,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z1003 28),Z5411,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1823,(R Z6292 u64 64),Z1823,Z1823⟩,⟨Z2628,(R Z7110 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z285 72),Z4378,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1181,(R (R Z5596 u62 62) u126 126),Z1181,Z1181⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6492 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u124 (R u106 Z2988 106) 124),(R Z7354 u104 104),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4731 u62 62) u126 126),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1376,Z5960,Z1376,Z1376⟩,⟨(R u106 Z2269 106),Z6668,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3328,Z7559,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5241,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1557 29),Z6132,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2480 80),Z6849,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3637,Z7736,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z4202,Z88,Z88⟩,⟨(R Z1036 u92 92),Z5453,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1839,Z6380,Z1839,Z1839⟩,⟨Z2734,Z7153,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z328 72),Z4450,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u56 Z1205 56),Z5642,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u106 Z2171 106),(R Z6568 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3042,Z7390,Z3042,Z3042⟩⟩,⟨⟨(R Z561 u76 76),Z5091,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u28 Z1418 28),(R Z6000 u104 104),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2316 109),(R Z6730 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3390,(R Z7596 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z907,Z5276,Z907,Z907⟩,⟨(R u93 Z1595 93),Z6172,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2513 113),Z6946,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3726,Z7760,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4256,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,Z5510,Z1107,Z1107⟩,⟨(R Z1870 u104 104),(R Z6420 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u103 Z2830 103),(R Z7237 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4507 u62 62) u126 126),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u72 Z1241 72),(R (R Z5700 u62 62) u126 126),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2189,(R Z6602 u104 104),Z2189,Z2189⟩,⟨(R u124 (R Z3101 u92 92) 124),Z7507,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5127,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z6038,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6770,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3495,Z7645,Z3495,Z3495⟩⟩,⟨⟨Z944,Z5326,Z944,Z944⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6212,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z6995,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3799,(R Z7797 u104 104),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,Z7833,(R u65 Z26 65)⟩,⟨(R u28 Z991 28),Z5368,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1791 u39 39),Z6266,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2591 49),Z7082,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z244,Z4326,Z244,Z244⟩,⟨Z1148,(R (R Z5557 u62 62) u126 126),Z1148,Z1148⟩,⟨(R Z1974 u104 104),Z6468,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2934 113),(R Z7319 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z465,Z4602,Z465,Z465⟩,⟨Z1353,(R (R Z5788 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2236,Z6644,Z2236,Z2236⟩,⟨Z3263,(R Z7543 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5206 u62 62) u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1508 29),Z6088,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2424 109),Z6820,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3594,(R Z7672 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4151,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1008,Z5422,Z1008,Z1008⟩,⟨Z1827,Z6356,Z1827,Z1827⟩,⟨(R u124 Z2663 124),(R Z7129 u104 104),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u72 Z289 72),Z4386,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1191,Z5603,Z1191,Z1191⟩,⟨Z2041,(R Z6540 u104 104),Z2041,Z2041⟩,⟨(R Z3023 u60 60),(R Z7361 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z524,Z5064,Z524,Z524⟩,⟨Z1403,Z5968,Z1403,Z1403⟩,⟨(R u124 Z2276 124),Z6678,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3339,(R Z7570 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5248,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),(R Z6140 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),(R Z6857 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3644,(R Z7741 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4211,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1040 u92 92),Z5459,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1852,Z6388,Z1852,Z1852⟩,⟨Z2779,Z7176,Z2779,Z2779⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4463 u62 62) u126 126),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u56 Z1214 56),Z5657,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u106 Z2177 106),Z6576,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3051,Z7492,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z567 12),Z5097,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z6008,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2320 109),Z6752,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3456,(R Z7605 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z922,(R (R Z5301 u62 62) u126 126),Z922,Z922⟩,⟨Z1641,Z6184,Z1641,Z1641⟩,⟨(R u113 Z2517 113),(R Z6951 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3739,(R Z7770 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4266,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1118,(R (R Z5519 u62 62) u126 126),Z1118,Z1118⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6428,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2835 u120 120),(R Z7265 u104 104),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4529,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u29 Z1255 29),Z5711,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2206,(R Z6610 u104 104),Z2206,Z2206⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7522,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5138,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z6052,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6774,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3501,(R Z7652 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z960,Z5331,Z960,Z960⟩,⟨Z1735,Z6220,Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z7004,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3829,(R Z7801 u104 104),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R Z7848 u64 64),(R u65 Z31 65)⟩,⟨Z995,Z5377,Z995,Z995⟩,⟨(R u103 Z1808 103),Z6274,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),(R Z7087 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z4336,Z267,Z267⟩,⟨Z1156,Z5576,Z1156,Z1156⟩,⟨(R u103 Z2016 103),Z6476,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R (R Z2969 u42 42) u60 60) u62 62),(R Z7331 u64 64),(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R (R Z2969 u42 42) u60 60) u62 62)⟩⟩,⟨⟨(R u106 Z492 106),Z4675,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1357 u92 92),(R (R Z5855 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2240,(R Z6652 u64 64),Z2240,Z2240⟩,⟨(R (R Z3314 u120 120) u126 126),Z7547,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z776,Z5216,Z776,Z776⟩,⟨(R u93 Z1531 93),Z6108,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6824,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3615,Z7679,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4182 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,Z5432,Z1019,Z1019⟩,⟨Z1831,Z6368,Z1831,Z1831⟩,⟨(R Z2677 u120 120),(R Z7137 u104 104),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z298,(R (R Z4415 u62 62) u126 126),Z298,Z298⟩,⟨Z1196,Z5611,Z1196,Z1196⟩,⟨(R (R Z2052 u8 8) u39 39),Z6548,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u124 Z3030 124),(R Z7370 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z551,Z5073,Z551,Z551⟩,⟨(R Z1408 u92 92),Z5980,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2297 45),(R Z6688 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3357,Z7575,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5257,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z6148,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z6865,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3651,(R Z7746 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4220,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),Z5472,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1859,(R Z6400 u64 64),Z1859,Z1859⟩,⟨(R (R Z2784 u120 120) u126 126),Z7202,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z340,Z4474,Z340,Z340⟩,⟨Z1228,(R (R Z5670 u62 62) u126 126),Z1228,Z1228⟩,⟨(R u106 Z2181 106),Z6584,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u124 Z3083 124),Z7496,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u12 Z574 12),Z5103,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1470 29),Z6016,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6758,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3463,(R (R Z7611 u64 64) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z926,Z5313,Z926,Z926⟩,⟨(R Z1654 u92 92),Z6196,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2523 49),(R Z6958 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3759,(R (R Z7775 u64 64) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4276,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1128,Z5523,Z1128,Z1128⟩,⟨Z1936,Z6436,Z1936,Z1936⟩,⟨(R u56 Z2846 56),Z7273,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z4547 u62 62) u126 126),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1292 93),(R (R Z5723 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2215,(R Z6618 u104 104),Z2215,Z2215⟩,⟨Z3211,Z7526,Z3211,Z3211⟩⟩,⟨⟨(R Z693 u16 16),Z5147,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1494 93),Z6064,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),(R Z6798 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3527,Z7658,Z3527,Z3527⟩⟩,⟨⟨Z969,Z5342,Z969,Z969⟩,⟨Z1751,(R Z6232 u64 64),Z1751,Z1751⟩,⟨(R u113 Z2555 113),(R Z7011 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3848,(R Z7806 u104 104),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3855,Z7818,(R u1 Z18 1)⟩,⟨Z982,Z5352,Z982,Z982⟩,⟨(R u106 Z1758 106),Z6246,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2577 49),Z7029,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4306 u62 62) u126 126),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1140,Z5536,Z1140,Z1140⟩,⟨Z1956,Z6454,Z1956,Z1956⟩,⟨(R u56 Z2856 56),Z7308,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4565,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1321 28),(R (R Z5745 u62 62) u126 126),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2225,Z6630,Z2225,Z2225⟩,⟨Z3242,Z7533,Z3242,Z3242⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z5181 u62 62) u126 126),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1499 93),Z6074,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6808,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3540,(R Z7663 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4139,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1000 28),(R (R Z5406 u62 62) u126 126),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1820,Z6286,Z1820,Z1820⟩,⟨(R u113 Z2616 113),Z7093,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4372,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1170,Z5589,Z1170,Z1170⟩,⟨(R u103 Z2023 103),Z6486,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u106 Z2982 106),Z7341,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4703 u62 62) u126 126),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u28 Z1369 28),Z5935,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u12 Z2251 12),Z6662,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3325,Z7554,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5233 u62 62) u126 126),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1554 29),Z6122,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2471 80),Z6842,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3632,(R Z7733 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4192,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1028,Z5448,Z1028,Z1028⟩,⟨Z1836,Z6377,Z1836,Z1836⟩,⟨(R u113 Z2714 113),(R Z7147 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4428,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1201,(R (R Z5623 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u109 Z2122 109),Z6560,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3035 124),Z7379,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z558,Z5088,Z558,Z558⟩,⟨(R u28 Z1414 28),Z5994,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2313 109),(R Z6706 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3382,Z7590,Z3382,Z3382⟩⟩,⟨⟨Z904,Z5268,Z904,Z904⟩,⟨(R u93 Z1592 93),Z6164,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),Z6887,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3691,Z7752,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4248 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1088 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1867 u104 104),Z6414,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u103 Z2827 103),Z7209,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4495,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u72 Z1235 72),Z5693,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u106 Z2186 106),Z6596,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u124 Z3092 124),(R Z7504 u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5114,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1483 29),(R Z6028 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),Z6766,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3489,(R Z7626 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z934,Z5321,Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6206,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6981 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3774,Z7789,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7826 u64 64),(R u65 Z23 65)⟩,⟨Z988,Z5358,Z988,Z988⟩,⟨(R Z1787 u39 39),Z6260,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2588 49),Z7055,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4316,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1145,Z5542,Z1145,Z1145⟩,⟨Z1969,(R Z6462 u104 104),Z1969,Z1969⟩,⟨(R u49 Z2895 49),Z7313,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z455,(R (R Z4584 u62 62) u126 126),Z455,Z455⟩,⟨Z1341,Z5760,Z1341,Z1341⟩,⟨Z2233,Z6638,Z2233,Z2233⟩,⟨Z3259,(R Z7540 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z724,Z5197,Z724,Z724⟩,⟨(R u29 Z1503 29),Z6082,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),Z6812,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3585,Z7667,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4147,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1004 28),(R (R Z5417 u62 62) u126 126),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1824,Z6350,Z1824,Z1824⟩,⟨(R u56 Z2647 56),Z7111,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u72 Z286 72),Z4380,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1183,Z5597,Z1183,Z1183⟩,⟨(R (R u103 Z2027 103) u104 104),Z6534,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u106 Z2992 106),Z7355,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4732 u62 62) u126 126),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1380,Z5962,Z1380,Z1380⟩,⟨(R u106 Z2270 106),(R Z6672 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3333,(R Z7560 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5245 u62 62) u126 126),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1564 29),Z6134,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u104 104),Z6850,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3639,Z7738,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4204,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1037 u92 92),Z5454,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1846,Z6382,Z1846,Z1846⟩,⟨(R u56 Z2747 56),(R Z7157 u64 64),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u72 Z329 72),Z4451,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u56 Z1208 56),(R (R Z5645 u62 62) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u106 Z2172 106),(R Z6570 u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3043,(R Z7391 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R Z562 u76 76),Z5092,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z6002,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2317 109),Z6738,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3451,(R Z7597 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z908,(R (R Z5283 u62 62) u126 126),Z908,Z908⟩,⟨Z1604,Z6178,Z1604,Z1604⟩,⟨(R u113 Z2514 113),Z6947,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3729,Z7761,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4258,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1108,Z5512,Z1108,Z1108⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6422,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2831,(R Z7249 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z382 72),Z4510,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u72 Z1244 72),Z5701,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2197,(R Z6604 u104 104),Z2197,Z2197⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7508,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5129,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),Z6046,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),(R Z6771 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3496,Z7646,Z3496,Z3496⟩⟩,⟨⟨Z957,Z5327,Z957,Z957⟩,⟨Z1712,Z6214,Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6996,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3800,(R Z7798 u104 104),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,Z7835,(R u65 Z27 65)⟩,⟨Z992,(R (R Z5371 u62 62) u126 126),Z992,Z992⟩,⟨(R u103 Z1796 103),Z6268,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2602 113),Z7083,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,Z4330,Z247,Z247⟩,⟨Z1151,Z5558,Z1151,Z1151⟩,⟨Z1975,Z6470,Z1975,Z1975⟩,⟨Z2942,Z7320,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4614 u62 62) u126 126),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1354 u92 92),(R (R Z5805 u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2237,Z6646,Z2237,Z2237⟩,⟨(R u124 Z3296 124),(R Z7544 u104 104),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u80 Z756 80),Z5210,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1527 93),Z6092,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R Z6821 u104 104),Z2435,Z2435⟩,⟨Z3596,Z7673,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4155,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z1009 28),Z5425,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1828,Z6362,Z1828,Z1828⟩,⟨(R u124 Z2668 124),Z7130,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z290,Z4388,Z290,Z290⟩,⟨Z1192,(R (R Z5606 u62 62) u126 126),Z1192,Z1192⟩,⟨(R u56 Z2042 56),Z6542,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3026 124),(R Z7362 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z528,Z5068,Z528,Z528⟩,⟨Z1404,Z5974,Z1404,Z1404⟩,⟨(R u106 Z2279 106),Z6680,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3341,Z7571,Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5249,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),Z6142,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3645,(R Z7742 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4212,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1041 u92 92),(R (R Z5462 u62 62) u126 126),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1853,Z6392,Z1853,Z1853⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7180 u104 104),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z334 72),Z4470,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u56 Z1216 56),Z5658,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u106 Z2178 106),Z6578,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u124 Z3079 124),(R Z7493 u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5100 u62 62) u126 126),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z6010,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2321 109),Z6755,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3458,(R Z7606 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z923,Z5302,Z923,Z923⟩,⟨(R u80 Z1642 80),Z6186,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2519 113),Z6952,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3741,(R Z7771 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,Z4270,Z141,Z141⟩,⟨Z1119,Z5520,Z1119,Z1119⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6430,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2841 56),(R Z7266 u104 104),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4531,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1281 93),(R (R Z5715 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R Z6612 u104 104),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7523 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z671,Z5139,Z671,Z671⟩,⟨(R u93 Z1491 93),Z6054,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,(R Z6778 u64 64),Z2382,Z2382⟩,⟨Z3503,Z7653,Z3503,Z3503⟩⟩,⟨⟨Z962,Z5335,Z962,Z962⟩,⟨(R Z1736 u42 42),Z6222,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2552 113),(R Z7008 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3830,(R (R Z7802 u64 64) u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z996,(R (R Z5380 u62 62) u126 126),Z996,Z996⟩,⟨(R u103 Z1809 103),Z6276,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),Z7088,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4350,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1158,(R (R Z5579 u62 62) u126 126),Z1158,Z1158⟩,⟨(R u103 Z2019 103),Z6478,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2970 u42 42) u60 60),Z7334,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4686 u62 62) u126 126),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1358,Z5856,Z1358,Z1358⟩,⟨Z2241,Z6654,Z2241,Z2241⟩,⟨Z3317,Z7550,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5217,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1532 93),Z6114,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6828 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3617,Z7680,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4183 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1021,Z5433,Z1021,Z1021⟩,⟨Z1832,(R Z6370 u104 104),Z1832,Z1832⟩,⟨Z2681,Z7138,Z2681,Z2681⟩⟩,⟨⟨Z300,(R (R Z4416 u62 62) u126 126),Z300,Z300⟩,⟨Z1197,(R (R Z5615 u62 62) u126 126),Z1197,Z1197⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6550,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u124 Z3031 124),(R Z7371 u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z554,Z5079,Z554,Z554⟩,⟨(R Z1409 u92 92),Z5982,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2298 45),Z6694,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,Z7576,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5259,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),Z6150,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),(R Z6868 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3656,(R (R Z7747 u64 64) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4231,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),Z5476,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z6402,Z1860,Z1860⟩,⟨(R Z2785 u126 126),Z7203,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u103 Z341 103),Z4476,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1229,Z5671,Z1229,Z1229⟩,⟨(R u106 Z2182 106),Z6586,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u124 Z3084 124),Z7497,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5104,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1473 29),Z6020,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6759,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3464,Z7612,Z3464,Z3464⟩⟩,⟨⟨Z927,Z5314,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6198,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6970 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3761,Z7776,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4278,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1133,Z5526,Z1133,Z1133⟩,⟨Z1937,Z6440,Z1937,Z1937⟩,⟨(R u56 Z2847 56),Z7274,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4550,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u93 Z1293 93),Z5724,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2217,(R Z6620 u104 104),Z2217,Z2217⟩,⟨(R Z3233 u64 64),Z7529,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z5148,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1495 93),Z6066,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z6799,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3528,(R Z7659 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z970,Z5343,Z970,Z970⟩,⟨(R u106 Z1752 106),Z6238,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2556 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3849,(R Z7808 u104 104),Z3849,Z3849⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34447 ok34447)
