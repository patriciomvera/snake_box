import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986913385) (lf 101166210285606) (lf 57349)) (node (lf 85837127663780156267462668) (lf 11544059948) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1007677) (lf 117658348077086) (lf 1007677) (lf 1007677)) (node (lf 135804116164759) (lf 10403037198) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 40134926082057) (lf 3440927) (lf 9002758795676143108132) (lf 40134926082057)) (node (lf 57727649128485) (lf 7895909108658213191704) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595545776) (lf 8264952087519248678956) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 999920077649821850) (lf 972867689868099620) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1171593) (lf 3490125) (lf 8560262128882793775160) (lf 1171593)) (node (lf 131403384971431) (lf 116558433779736) (lf 131403384971431) (lf 131403384971431)) (node (lf 110514274869385) (lf 7822239241346715402292) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 140753864188020) (lf 7047258149) (lf 7047258149))) (node (node (lf 87421443301523) (lf 954852741401444376) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499191) (lf 1008892084881047580) (lf 1499191) (lf 1499191)) (node (lf 7718215763) (lf 7822338331533634011208) (lf 7718215763) (lf 7718215763)) (node (lf 7315497005) (lf 108861046964236) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1597587) (lf 1007723) (lf 135251742343216) (lf 1597587)) (node (lf 999903581552459926) (lf 13087703092) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1400987) (lf 95662746484776) (lf 1400987) (lf 1400987)) (node (lf 53332287348761) (lf 747682760227078164) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 11476770955) (lf 3391789) (lf 1153049058962374692) (lf 11476770955)) (node (lf 11745452171) (lf 819738698689347608) (lf 11745452171) (lf 11745452171)) (node (lf 97926090784102505085681668) (lf 7822320301741961707564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338135) (lf 1107976778201088038) (lf 6510338135) (lf 6510338135))) (node (node (lf 1220629) (lf 3490135) (lf 1153030369411907652) (lf 1220629)) (node (lf 3288703017) (lf 810733698323644444) (lf 3288703017) (lf 3288703017)) (node (lf 128107668906121) (lf 8265060178308352278580) (lf 128107668906121) (lf 128107668906121)) (node (lf 9003074085041038983332) (lf 135249057988616) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6715326495144419672198) (lf 107212853329948) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 10603528222) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 14362001486) (lf 64327135043605) (lf 64327135043605)) (node (lf 131407344877742) (lf 17181032462) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 13221568645) (lf 3227907) (lf 135253084520516) (lf 13221568645)) (node (lf 125905692565637) (lf 13423108168) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564735) (lf 900825483422728232) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 1098963531296833558) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 95118293049483) (lf 3424567) (lf 9003074048749571244070) (lf 95118293049483)) (node (lf 103915728511141) (lf 7527055291976643887128) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412670172895966150788) (lf 7896017207143898185774) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 193520556818524) (lf 140749837656120) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 117108257235091) (lf 3539297) (lf 9003056051943247773766) (lf 117108257235091)) (node (lf 16308953267) (lf 6715398554930970476572) (lf 16308953267) (lf 16308953267)) (node (lf 12249124504285601153036) (lf 8265006136212335362102) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911015) (lf 1153012773199069192) (lf 16040911015) (lf 16040911015))) (node (node (lf 48932092846089) (lf 900806791725080606) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772813353) (lf 6715425577628246376478) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705007206597) (lf 747682759421771784) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 8560262109091584475156) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 135255500439656) (lf 2617434119)) (node (lf 1035927981531652258) (lf 14227767363) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1564831) (lf 116553870327848) (lf 1564831) (lf 1564831)) (node (lf 1007709) (lf 15570264168) (lf 1007709) (lf 1007709))) (node (node (lf 43433863536651) (lf 3260741) (lf 8707836077074692112432) (lf 43433863536651)) (node (lf 61026184060943) (lf 7822284261949826400280) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646665) (lf 7896107279136445759534) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 140750777180230) (lf 1990885) (lf 1990885))) (node (node (lf 7822230220957885309074) (lf 3375481) (lf 1153051262549065832) (lf 7822230220957885309074)) (node (lf 99517816152213) (lf 7896026204447548293148) (lf 99517816152213) (lf 99517816152213)) (node (lf 43435743043599) (lf 109964048269376) (lf 43435743043599) (lf 43435743043599)) (node (lf 15638233288) (lf 1153029265873731592) (lf 15638233288) (lf 15638233288))) (node (node (lf 972878684850667668) (lf 109955995164712) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543145) (lf 7822284265248361283614) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151174) (lf 9396248588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1103514964915290292) (lf 1153018271696814102) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1106053) (lf 7986815033) (lf 129753513033766) (lf 1106053)) (node (lf 990895282651873428) (lf 864786790262095907) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1007679) (lf 819749693805658152) (lf 1007679) (lf 1007679)) (node (lf 8191327264458147414166) (lf 828747553117241358) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 79791760605869319544422404) (lf 3178789) (lf 8560081973902582349860) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 6420178589958019465240) (lf 31339370061833) (lf 31339370061833)) (node (lf 1153027620096901296) (lf 7896026213243641315372) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510321693) (lf 1098968479434702884) (lf 6510321693) (lf 6510321693))) (node (node (lf 1450125) (lf 3440975) (lf 1153040264211398712) (lf 1450125)) (node (lf 8781505959783715651750) (lf 6346391615862070296604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668906183) (lf 7379562419573154644020) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 6789077433839769534472) (lf 7852564517) (lf 7852564517))) (node (node (lf 100615985504407) (lf 10939990040) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508503) (lf 116558702215196) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430150867) (lf 7896161336625625464904) (lf 14430150867) (lf 14430150867)) (node (lf 130307833233580) (lf 130851279847436) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 1409359877) (lf 17248936127) (lf 118759604551736) (lf 1409359877)) (node (lf 319523) (lf 12215148598) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 11677319208) (lf 4362575917) (lf 4362575917)) (node (lf 6510288981) (lf 891797948303196180) (lf 6510288981) (lf 6510288981))) (node (node (lf 13624500363) (lf 3408175) (lf 8560081975002093977638) (lf 13624500363)) (node (lf 59926403964965) (lf 963853888912687128) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747322053) (lf 7822338316140471222316) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 891809493645049904) (lf 6376054815) (lf 6376054815))) (node (node (lf 46731190509587) (lf 3391835) (lf 8707908145663846449220) (lf 46731190509587)) (node (lf 106114751783085) (lf 954848888546983964) (lf 106114751783085) (lf 106114751783085)) (node (lf 7181279307) (lf 1008905279020580916) (lf 7181279307) (lf 7181279307)) (node (lf 7047274535) (lf 6789140484234552836104) (lf 7047274535) (lf 7047274535))) (node (node (lf 7896026205551489900678) (lf 963877533110681628) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968418983) (lf 774706002561171486) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974708232082422267924) (lf 123159530176596) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7315726385) (lf 1153003977911222292) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 129755660517446) (lf 11074183301)) (node (lf 1026919682161262724) (lf 954875284275494988) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228309039) (lf 963875879145439272) (lf 4228309039) (lf 4228309039)) (node (lf 123709622493337) (lf 11141341222) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 13758472325) (lf 3391803) (lf 1153022671488221232) (lf 13758472325)) (node (lf 130304812884133) (lf 6715425574329711493144) (lf 130304812884133) (lf 130304812884133)) (node (lf 56630687948871) (lf 819750794927980590) (lf 56630687948871) (lf 56630687948871)) (node (lf 17248821471) (lf 1044942876092203076) (lf 17248821471) (lf 17248821471))) (node (node (lf 86321931657349) (lf 3342691) (lf 1153055658313941062) (lf 86321931657349)) (node (lf 29140480991253) (lf 7822203199355556839452) (lf 29140480991253) (lf 29140480991253)) (node (lf 13758980237) (lf 112162400469046) (lf 13758980237) (lf 13758980237)) (node (lf 1908841) (lf 7969786148149640167432) (lf 1908841) (lf 1908841))) (node (node (lf 84122774184073) (lf 954849988058832926) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 810734799580200990) (lf 35737953558553) (lf 35737953558553)) (node (lf 8117540287063797563540) (lf 891797947497889800) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1108019665060905138) (lf 108861718052886) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 10134560903) (lf 3522835) (lf 135255768875116) (lf 10134560903)) (node (lf 26940786663461) (lf 14362001475) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187619047702584) (lf 14227767336) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1007699) (lf 16375832692) (lf 1007699) (lf 1007699))) (node (node (lf 9961448981879698046982) (lf 3211591) (lf 8707908134668730171440) (lf 9961448981879698046982)) (node (lf 61027123585063) (lf 7822320290746845429784) (lf 61027123585063) (lf 61027123585063)) (node (lf 57730333745223) (lf 7822338317239982850094) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990887) (lf 1098997066737025112) (lf 1990887) (lf 1990887))) (node (node (lf 1237015) (lf 3506553) (lf 9003083094431732973676) (lf 1237015)) (node (lf 134702859493557) (lf 864776895597117468) (lf 134702859493557) (lf 134702859493557)) (node (lf 12322920488879339946054) (lf 112163071557696) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040960235) (lf 1153030365385375752) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269787) (lf 548904) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 7527172388865490616350) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215052822) (lf 828747552983023628) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896951) (lf 9002983967960930648086) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 1597573) (lf 7852466233) (lf 101166881374256) (lf 1597573)) (node (lf 10551816850382935736334) (lf 11677491246) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 963864884028997672) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 1044920335231418382) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13490004103) (lf 3326245) (lf 8560118002699601379364) (lf 13490004103)) (node (lf 89464347826477860678582308) (lf 7526983234382605828120) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 680003) (lf 7527136367765052981292) (lf 680003) (lf 680003)) (node (lf 15101305045) (lf 828753601303609382) (lf 15101305045) (lf 15101305045))) (node (node (lf 82814444134824463330082835) (lf 3342675) (lf 1153049060304551992) (lf 82814444134824463330082835)) (node (lf 8781505959233624260750) (lf 7379409283991684235292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15638012101) (lf 7896071253637961613364) (lf 15638012101) (lf 15638012101)) (node (lf 15638241477) (lf 96766150443016) (lf 15638241477) (lf 15638241477))) (node (node (lf 118209782161559) (lf 89620666974236) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 774706000279437342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 123158724870216) (lf 14430134419) (lf 14430134419)) (node (lf 130307430383788) (lf 8707908114877520871436) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 2483134469) (lf 140753462083774) (lf 135252279214136) (lf 2483134469)) (node (lf 1466531) (lf 900825483422752832) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 954862082686615592) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 10403102742) (lf 5973385241) (lf 5973385241))) (node (node (lf 42333143932939) (lf 3522863) (lf 8560118003799113007142) (lf 42333143932939)) (node (lf 59926672416781) (lf 7084324427007554584600) (lf 59926672416781) (lf 59926672416781)) (node (lf 125907571875973) (lf 1008900880974069804) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321375) (lf 1071953478740197424) (lf 15101321375) (lf 15101321375))) (node (node (lf 29138736029701) (lf 3539291) (lf 1153051260133146692) (lf 29138736029701)) (node (lf 105564995961004) (lf 6641602571436743295004) (lf 105564995961004) (lf 105564995961004)) (node (lf 15772246155) (lf 116560312827956) (lf 15772246155) (lf 15772246155)) (node (lf 7986798631) (lf 9002749773083725561864) (lf 7986798631) (lf 7986798631))) (node (node (lf 31337759301653) (lf 774708756708950046) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 6715398556030482104350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530389) (lf 91269867986982) (lf 119311307530389) (lf 119311307530389)) (node (lf 202317522337840) (lf 118757188632596) (lf 202317522337840) (lf 202317522337840)))) (node (node (node (lf 1105927) (lf 3383707) (lf 129756868477016) (lf 1105927)) (node (lf 56628540153895) (lf 116561319460942) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953575599) (lf 109956397858856) (lf 12953575599) (lf 12953575599)) (node (lf 8265118743802991411352) (lf 13154607172) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 95118293049477) (lf 3408193) (lf 8707746005082144538672) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 8264952076524132401176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127008023060679) (lf 7379562416274619760686) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248821465) (lf 1107993270875504708) (lf 17248821465) (lf 17248821465))) (node (node (lf 117108257235077) (lf 3408241) (lf 9076843038133824847960) (lf 117108257235077)) (node (lf 64324987297813) (lf 7527082315773431414812) (lf 64324987297813) (lf 64324987297813)) (node (lf 15906480325) (lf 116560447045686) (lf 15906480325) (lf 15906480325)) (node (lf 860201) (lf 1153018270757289992) (lf 860201) (lf 860201))) (node (node (lf 119307280507017) (lf 94560953106467) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655833) (lf 98966650126366) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 1071941932593037320) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852564533) (lf 130851950936086) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11208351879) (lf 3424537) (lf 135256305746036) (lf 11208351879)) (node (lf 31339370061863) (lf 15033172035) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691389105) (lf 6715398563727063498796) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810635) (lf 2097179) (lf 1810635) (lf 1810635))) (node (node (lf 10671480967) (lf 3375433) (lf 9003074054247129382960) (lf 10671480967)) (node (lf 91277957880799342247591950) (lf 7822338305145354944536) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933166948361) (lf 11677581358) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 1099005862830047336) (lf 1925315) (lf 1925315))) (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702859460757) (lf 900805692616146972) (lf 134702859460757) (lf 134702859460757)) (node (lf 12322920488879339913230) (lf 12885540928) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943787) (lf 8707908112678497615880) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286299) (lf 810742494416699427) (lf 1286299) (lf 1286299)) (node (lf 864792845495992472) (lf 112160789856286) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122610110881991) (lf 1044920335097200652) (lf 122610110881991) (lf 122610110881991)) (node (lf 13798700558169410289718) (lf 107763145932836) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1597575) (lf 1693418338862694456) (lf 127555160834096) (lf 1597575)) (node (lf 86441664369572064459407374) (lf 954862087988478004) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 819750793317302312) (lf 1564843) (lf 1564843)) (node (lf 5973401685) (lf 1107970730014720014) (lf 5973401685) (lf 5973401685))) (node (node (lf 900803497552822404) (lf 3309863) (lf 8560262117887677497380) (lf 900803497552822404)) (node (lf 7181033515) (lf 8264852997332330070040) (lf 7181033515) (lf 7181033515)) (node (lf 1728707) (lf 8265006130714777223212) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 1044926383417786406) (lf 14832803997) (lf 14832803997))) (node (node (lf 12013723795) (lf 3359063) (lf 1153055657374416952) (lf 12013723795)) (node (lf 35737416622121) (lf 7895918118056491204636) (lf 35737416622121) (lf 35737416622121)) (node (lf 128106595131529) (lf 7896107282434980642868) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 118756383326216) (lf 15906676901) (lf 15906676901))) (node (node (lf 100615985488007) (lf 878300893853155356) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957911) (lf 864777994169024542) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 117661435084876) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449927759) (lf 127552879132686) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 4630814725) (lf 3162371) (lf 127556503011396) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 12885450816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 900819985864507432) (lf 12685058221) (lf 12685058221)) (node (lf 103971162662587912732344344) (lf 882790749182656534) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 9887797121270128132100) (lf 3424565) (lf 9002983976757023670310) (lf 9887797121270128132100)) (node (lf 90673421238059478307651596) (lf 94568200896536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172896167502018) (lf 116559775957036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 891813891691561016) (lf 1843297) (lf 1843297))) (node (node (lf 46732801187861) (lf 3440993) (lf 9002983994349209714758) (lf 46732801187861)) (node (lf 12282405043) (lf 774704903049543708) (lf 12282405043) (lf 12282405043)) (node (lf 59928551661581) (lf 7379562420672666271798) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 7969741112153366380552) (lf 15638257863) (lf 15638257863))) (node (node (lf 48932092846103) (lf 819744752982736926) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651826838) (lf 783713201815928862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510599237781) (lf 698134917183275016) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986896979) (lf 135249863294996) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 17181638744) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 1597518) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 13422362664) (lf 12819292319) (lf 12819292319)) (node (lf 1008925627771322520) (lf 14496235547) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 7527046286980775231620) (lf 3522881) (lf 8560181059691454447664) (lf 7527046286980775231620)) (node (lf 1433647) (lf 8264961083723387158552) (lf 1433647) (lf 1433647)) (node (lf 963880284776317062) (lf 7896071250339426730030) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 843811) (lf 1062958374113345606) (lf 843811) (lf 843811))) (node (node (lf 117110136348821) (lf 3391859) (lf 1153051261475323992) (lf 117110136348821)) (node (lf 93091568025198314593222676) (lf 98966515908636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15906480269) (lf 7527172407557188288576) (lf 15906480269) (lf 15906480269)) (node (lf 15638249700) (lf 7305793433487435923464) (lf 15638249700) (lf 15638249700))) (node (node (lf 119309428007061) (lf 107214061027368) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638497305) (lf 8264961087021922041886) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426915254295) (lf 698136016963354636) (lf 65426915254295) (lf 65426915254295)) (node (lf 134705544077493) (lf 1153012774138593302) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13356032135) (lf 3473693) (lf 6789149506826970382372) (lf 13356032135)) (node (lf 57728185999399) (lf 6641530511643681980440) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197728441) (lf 7379508371979579588652) (lf 141300197728441) (lf 141300197728441)) (node (lf 1826971) (lf 792723704772952100) (lf 1826971) (lf 1826971))) (node (node (lf 9597722761) (lf 3539273) (lf 1153056756349190192) (lf 9597722761)) (node (lf 131403519221931) (lf 963853888912998424) (lf 131403519221931) (lf 131403519221931)) (node (lf 12101532535098123534344) (lf 123156980039726) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8929278100447367282850) (lf 1099008059705819244) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 30238650327047) (lf 819738699561877528) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857885867424759956) (lf 7896125283639350624284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843401) (lf 8265105220901695832128) (lf 1843401) (lf 1843401)) (node (lf 7315742797) (lf 9003074032256896827400) (lf 7315742797) (lf 7315742797))) (node (node (lf 1286173) (lf 94568939372588) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 10603839518) (lf 516157) (lf 516157)) (node (lf 119311441649815) (lf 1107970729880502284) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 130852890460196) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 90117) (lf 7986913369) (lf 107763280150566) (lf 90117)) (node (lf 103914386137229) (lf 11543273516) (lf 103914386137229) (lf 103914386137229)) (node (lf 516147) (lf 123155906297886) (lf 516147) (lf 516147)) (node (lf 135804653068487) (lf 738675560569667598) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 9740061028098481635332) (lf 3473695) (lf 1153012775078117412) (lf 9740061028098481635332)) (node (lf 31338833158153) (lf 8264843990133075312664) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 98967589650476) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810525) (lf 1044925283906158628) (lf 1810525) (lf 1810525))) (node (node (lf 1450127) (lf 3539277) (lf 8707836081472738623544) (lf 1450127)) (node (lf 131403384971407) (lf 8265105198911463276568) (lf 131403384971407) (lf 131403384971407)) (node (lf 14564270279) (lf 7896026217641687826484) (lf 14564270279) (lf 14564270279)) (node (lf 7315693637) (lf 81372987424776) (lf 7315693637) (lf 7315693637))) (node (node (lf 100615582834835) (lf 954846689523949592) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772796967) (lf 10469621788) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933395) (lf 112163608428616) (lf 5704933395) (lf 5704933395)) (node (lf 130307900154029) (lf 118756651761676) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 7158066364012550996100) (lf 17249001711) (lf 17181311024) (lf 7158066364012550996100)) (node (lf 999903581552459918) (lf 864791188510081078) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 855787295240175770) (lf 954858784151683112) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 5973401673) (lf 792718756500865044) (lf 5973401673) (lf 5973401673))) (node (node (lf 13624254603) (lf 3457325) (lf 9003074047650059616292) (lf 13624254603)) (node (lf 15772016811) (lf 864774695634141208) (lf 15772016811) (lf 15772016811)) (node (lf 97926681079912863791333380) (lf 7896107278036934131756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338127) (lf 140748629696550) (lf 6510338127) (lf 6510338127))) (node (node (lf 15944596496403) (lf 3539287) (lf 8560262135479863541828) (lf 15944596496403)) (node (lf 4362477613) (lf 819740897712603164) (lf 4362477613) (lf 4362477613)) (node (lf 8560262138234951729288) (lf 112162266251316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 17180983304) (lf 1892455) (lf 1892455))) (node (node (lf 7895918115861830975622) (lf 954852741669879836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 6641602572536254922782) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 15033172046) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449976937) (lf 7231916388498450808846) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 10000375941) (lf 3260675) (lf 17181474884) (lf 10000375941)) (node (lf 810742502000967812) (lf 13422362691) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592311) (lf 918839882200645672) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509721) (lf 140747891458070) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 112710479093899) (lf 3506487) (lf 1153051258119880742) (lf 112710479093899)) (node (lf 97318390243469) (lf 7822203197156533583896) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630279) (lf 8264952088618760306734) (lf 1630279) (lf 1630279)) (node (lf 193520556818520) (lf 891820488761327684) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 99516339626131) (lf 3162467) (lf 1153049061244076102) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 7379481341585722294300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12249124504285601103884) (lf 105565330604086) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577781959) (lf 6789194527430081380360) (lf 16577781959) (lf 16577781959))) (node (node (lf 10330428896601853558792) (lf 900827138461597726) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 7084360459103108497438) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510330671253) (lf 792718755695558664) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 9002983966861419020308) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4764917767) (lf 3162383) (lf 17181769832) (lf 4764917767)) (node (lf 1035923583015338118) (lf 14228676692) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1581121) (lf 117653516173352) (lf 1581121) (lf 1581121)) (node (lf 778323) (lf 15838961772) (lf 778323) (lf 778323))) (node (node (lf 25840603750407) (lf 3293509) (lf 8781623053369664536624) (lf 25840603750407)) (node (lf 25841409253391) (lf 7896071238244798824472) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166964805) (lf 8265042160611307880494) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 1044953871208480856) (lf 1876163) (lf 1876163))) (node (node (lf 7822230218758660702340) (lf 3408249) (lf 1153052362060709992) (lf 7822230218758660702340)) (node (lf 134702322573477) (lf 100066027552796) (lf 134702322573477) (lf 134702322573477)) (node (lf 61028197556239) (lf 918839882334961728) (lf 61028197556239) (lf 61028197556239)) (node (lf 1925227) (lf 7969885227341442498568) (lf 1925227) (lf 1925227))) (node (node (lf 7969822186296669536392) (lf 109964249595944) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362543129) (lf 7896071241543333707806) (lf 4362543129) (lf 4362543129)) (node (lf 103366625961301253300994070) (lf 738675560435449868) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134705476960436) (lf 7969822184643240591382) (lf 134705476960436) (lf 134705476960436))))) (node (node (node (node (lf 1138821) (lf 7986683961) (lf 130853024677926) (lf 1138821)) (node (lf 990895282651873420) (lf 107214061289518) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 417835) (lf 864785690750451752) (lf 417835) (lf 417835)) (node (lf 9076798002144061571222) (lf 882790748645785614) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 9740205152083657170950) (lf 3195173) (lf 8707655926492527198244) (lf 9740205152083657170950)) (node (lf 57728186064937) (lf 6641539518842936737816) (lf 57728186064937) (lf 57728186064937)) (node (lf 565315) (lf 8264961094718503436332) (lf 565315) (lf 565315)) (node (lf 6241820749) (lf 1107975678689460260) (lf 6241820749) (lf 6241820749))) (node (node (lf 1450121) (lf 3457359) (lf 8707908139066776682552) (lf 1450121)) (node (lf 8781442908838841073806) (lf 6420178592157042720796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119310502125705) (lf 7527136372163099492404) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 1153003977105915912) (lf 6778560549) (lf 6778560549))) (node (node (lf 118208171548823) (lf 10201096216) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 8265105201110486532124) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 116561655005256) (lf 16309199059) (lf 16309199059)) (node (lf 1067481769849749676) (lf 135249326424076) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 2483101701) (lf 140753999085790) (lf 127555697705016) (lf 2483101701)) (node (lf 1351843) (lf 12214362166) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 864790088797028392) (lf 4362575901) (lf 4362575901)) (node (lf 53332287332377) (lf 972862741596012564) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 7453250302387237781643) (lf 3440943) (lf 8707655927592038826022) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 1008889885857480728) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713432342661) (lf 112161729380396) (lf 112713432342661) (lf 112713432342661)) (node (lf 6375989279) (lf 972874286937866288) (lf 6375989279) (lf 6375989279))) (node (node (lf 15944596496389) (lf 3440987) (lf 9003056050843736145988) (lf 15944596496389)) (node (lf 11879702701) (lf 1008892084880736284) (lf 11879702701) (lf 11879702701)) (node (lf 5302214667) (lf 12080234548) (lf 5302214667) (lf 5302214667)) (node (lf 7449927751) (lf 7969732104954111623176) (lf 7449927751) (lf 7449927751))) (node (node (lf 7896026205551422750854) (lf 10940022812) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 7822194193255813709854) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400518164) (lf 123159664394326) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 202317522370664) (lf 96766955749396) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 135253218738246) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 13691543628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 1008911876090232872) (lf 4228309023) (lf 4228309023)) (node (lf 119311307448473) (lf 11812429872) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 11611119757) (lf 3506491) (lf 7305793455477668479024) (lf 11611119757)) (node (lf 130303739076749) (lf 7084360455804573614104) (lf 130303739076749) (lf 130303739076749)) (node (lf 98530627489893313900199942) (lf 7822239238048180518958) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101305049) (lf 1062957274601717828) (lf 15101305049) (lf 15101305049))) (node (node (lf 99516339658901) (lf 3359083) (lf 8707908156658962727000) (lf 99516339658901)) (node (lf 33538930286629) (lf 7895990175650529263644) (lf 33538930286629) (lf 33538930286629)) (node (lf 130305886871749) (lf 954863182198456374) (lf 130305886871749) (lf 130305886871749)) (node (lf 860263) (lf 8560081958509419560968) (lf 860263) (lf 860263))) (node (node (lf 101715094462613) (lf 10940039198) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543159) (lf 7822230222052832739358) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406036) (lf 972862740790706184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 118757322850326) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208302727) (lf 3277077) (lf 17181802604) (lf 11208302727)) (node (lf 31338833174565) (lf 14362894422) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702576) (lf 1008923970718318632) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 104576584825608356753915930) (lf 16509747227) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9961593105863866925062) (lf 3227975) (lf 8781695110963702595632) (lf 9961593105863866925062)) (node (lf 61026049777679) (lf 7896107267041817853976) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166964745) (lf 7896125293534955274286) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892547) (lf 1108004265991782488) (lf 1892547) (lf 1892547))) (node (node (lf 17044108140563) (lf 3539321) (lf 1153052362329145452) (lf 17044108140563)) (node (lf 101716973625493) (lf 7822284264148849655836) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322848423038629232654) (lf 954868679756595264) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906726091) (lf 8560262102494514708488) (lf 15906726091) (lf 15906726091))) (node (node (lf 237595) (lf 1597480) (lf 237595) (lf 237595)) (node (lf 106115288719513) (lf 109961766567966) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441748167) (lf 882790748511567884) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 91270471270436) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1138823) (lf 7047159865) (lf 107763951239216) (lf 1138823)) (node (lf 10551960965571011592206) (lf 13087653934) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 1008900880973791272) (lf 1548459) (lf 1548459)) (node (lf 1777753) (lf 1062934733740933134) (lf 1777753) (lf 1777753))) (node (node (lf 10268778629) (lf 3162407) (lf 8707691955289546227748) (lf 10268778629)) (node (lf 89464347826477860678565896) (lf 711652309242986520) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1614019) (lf 864785691690139692) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 882796796832153638) (lf 15101305037) (lf 15101305037))) (node (node (lf 10134659219) (lf 3391829) (lf 9003074058645175894072) (lf 10134659219)) (node (lf 1450033) (lf 7526983236581629083676) (lf 1450033) (lf 1450033)) (node (lf 13490495625) (lf 8265006135112823734324) (lf 13490495625) (lf 13490495625)) (node (lf 15638241445) (lf 101164197019656) (lf 15638241445) (lf 15638241445))) (node (node (lf 100615985488019) (lf 878296495806578716) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104703966975552176150) (lf 783713199668396062) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8929188018558074372242) (lf 13690847308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1957999) (lf 91268994875406) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630618117) (lf 135255903944894) (lf 17181376568) (lf 4630618117)) (node (lf 1351717) (lf 105558351306816) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 1008905279020367912) (lf 12953559221) (lf 12953559221)) (node (lf 6510288969) (lf 738675561106538518) (lf 6510288969) (lf 6510288969))) (node (node (lf 24740957888517) (lf 3211569) (lf 8707691956389057855526) (lf 24740957888517)) (node (lf 59926403915789) (lf 774702704026288152) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377247941) (lf 11543363628) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827031) (lf 1098975076504469552) (lf 1827031) (lf 1827031))) (node (node (lf 46732801155093) (lf 3318163) (lf 1153052359644790852) (lf 46732801155093)) (node (lf 1466419) (lf 6715389547731715719196) (lf 1466419) (lf 1466419)) (node (lf 1053954476615417994) (lf 8265105214304626065460) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6912794663) (lf 1153011673687425032) (lf 6912794663) (lf 6912794663))) (node (node (lf 48929945346069) (lf 878296495940796446) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 7084333437505344225310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 107762542403652) (lf 134704470319301) (lf 134704470319301)) (node (lf 202317388120112) (lf 127553281785876) (lf 202317388120112) (lf 202317388120112)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 130856380121176) (lf 1006706695)) (node (lf 88858040197222780681601030) (lf 117653516173379) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575583) (lf 954873077803057192) (lf 12953575583) (lf 12953575583)) (node (lf 1008925627905638552) (lf 13154345028) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 112710479093893) (lf 3440961) (lf 8781532981377116962864) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 98966247473176) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 118210990497927) (lf 7527136368864564609070) (lf 118210990497927) (lf 118210990497927)) (node (lf 1153045214564942040) (lf 140750642962500) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 117110136316053) (lf 3457393) (lf 1153049062452035672) (lf 117110136316053)) (node (lf 93089501971846011145191444) (lf 7822230220953321111580) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 13758931085) (lf 8265105215404137693238) (lf 13758931085) (lf 13758931085)) (node (lf 7047028777) (lf 8560117987306438590472) (lf 7047028777) (lf 7047028777))) (node (node (lf 119309428007063) (lf 94568939094056) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953542185) (lf 7084369466302363254814) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 1098963530357309448) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 135249997512726) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13355835527) (lf 3375389) (lf 17181868148) (lf 13355835527)) (node (lf 26940786663433) (lf 15033983072) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197744825) (lf 7379481350381815316524) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810587) (lf 2097307) (lf 1810587) (lf 1810587))) (node (node (lf 11745222791) (lf 3408201) (lf 1153051258790969392) (lf 11745222791)) (node (lf 91277957943850287122169870) (lf 7896125281440327368728) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729259970569) (lf 7896161322331974303790) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 1108013062084804712) (lf 1925283) (lf 1925283))) (node (node (lf 30238650327059) (lf 3383707) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702322458773) (lf 109961632350236) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101173961) (lf 7896161332227578953792) (lf 15101173961) (lf 15101173961)) (node (lf 15772246187) (lf 8781695088973470040072) (lf 15772246187) (lf 15772246187))) (node (node (lf 1302683) (lf 878301994438541356) (lf 1302683) (lf 1302683)) (node (lf 101717040857240) (lf 954849988058923038) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804653084887) (lf 1062934733606715404) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577880279) (lf 118758262374436) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1204363) (lf 1693418338057388088) (lf 129754184122416) (lf 1204363)) (node (lf 122606218043535) (lf 12080021539) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564827) (lf 864786790262095912) (lf 1564827) (lf 1564827)) (node (lf 48934106603545) (lf 698140415546802196) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1138699) (lf 3326247) (lf 9002983975657512042532) (lf 1138699)) (node (lf 11745468587) (lf 86871619387416) (lf 11745468587) (lf 11745468587)) (node (lf 1613893) (lf 105564659515436) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 1062940781927301158) (lf 14832738461) (lf 14832738461))) (node (node (lf 14161207443) (lf 3408215) (lf 7969885260326791331908) (lf 14161207443)) (node (lf 3288719401) (lf 86871887822876) (lf 3288719401) (lf 3288719401)) (node (lf 15638143177) (lf 109963242962996) (lf 15638143177) (lf 15638143177)) (node (lf 16443547845) (lf 127552476479496) (lf 16443547845) (lf 16443547845))) (node (node (lf 118208171532423) (lf 878301993364799516) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669491) (lf 900806791724859422) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610181) (lf 123158993305676) (lf 64327403610181) (lf 64327403610181)) (node (lf 7449731119) (lf 129751902421006) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 129755526299716) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 13087801408) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 963870381587218472) (lf 12685058205) (lf 12685058205)) (node (lf 123709622509781) (lf 891797948437413910) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 10537246859) (lf 3522869) (lf 8707908129171172032550) (lf 10537246859)) (node (lf 97318390292645) (lf 6641611576436974796824) (lf 97318390292645) (lf 97318390292645)) (node (lf 7822338331541218279556) (lf 8265105209906579554348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348696) (lf 972878684984377400) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 83418980840614172431630340) (lf 3473761) (lf 1153040265150922822) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 7822194192156302082076) (lf 12148170899) (lf 12148170899)) (node (lf 12249124504285601153092) (lf 7527136373262611120182) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15638257831) (lf 8560036922513145774088) (lf 15638257831) (lf 15638257831))) (node (node (lf 31337759285257) (lf 878301993499017246) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 7822203200455068467230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771141) (lf 698139315229851656) (lf 134704738771141) (lf 134704738771141)) (node (lf 111830139851395719213236274) (lf 17181081620) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1543626759) (lf 3326217) (lf 129757942218856) (lf 1543626759)) (node (lf 100617059360903) (lf 963886881576763476) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564855) (lf 963882476215304232) (lf 1564855) (lf 1564855)) (node (lf 778333) (lf 14496784472) (lf 778333) (lf 778333))) (node (node (lf 1171471) (lf 3547567) (lf 8781541988576371720240) (lf 1171471)) (node (lf 34637904994343) (lf 100065759117336) (lf 34637904994343) (lf 34637904994343)) (node (lf 1035937878814244998) (lf 8265006131814288850990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 106994141370981130044981282) (lf 1071965573368102982) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117110136283269) (lf 3178869) (lf 9076897081329353392216) (lf 117110136283269)) (node (lf 101716973740197) (lf 7084369465202851627036) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306960629957) (lf 7822320312737077985344) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108541542600) (lf 7969876220142187741192) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 119309428007049) (lf 105557411561507) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825639465) (lf 100066161770526) (lf 3825639465) (lf 3825639465)) (node (lf 47834326425623) (lf 698139315498287116) (lf 47834326425623) (lf 47834326425623)) (node (lf 134706416615636) (lf 6789194535126662774806) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 7305658333200028598407) (lf 3522845) (lf 7969741127546529169444) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 6715317487938654404632) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728433) (lf 7527082324569524437036) (lf 141300197728433) (lf 141300197728433)) (node (lf 1728715) (lf 828752501791981604) (lf 1728715) (lf 1728715))) (node (node (lf 11879440525) (lf 3391821) (lf 1153029269094957112) (lf 11879440525)) (node (lf 105015240155303) (lf 10201186328) (lf 105015240155303) (lf 105015240155303)) (node (lf 13490512069) (lf 7084369478396991160372) (lf 13490512069) (lf 13490512069)) (node (lf 1876069) (lf 1099009161364930670) (lf 1876069) (lf 1876069))) (node (node (lf 47830836371463) (lf 864774695835664408) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002839869819446395028) (lf 112160655638556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034056904) (lf 117660629778496) (lf 15034056904) (lf 15034056904)) (node (lf 7315742765) (lf 1153051256106614792) (lf 7315742765) (lf 7315742765))) (node (node (lf 10478020865789331144716) (lf 107213927071788) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499763) (lf 7896161313535881281566) (lf 499763) (lf 499763)) (node (lf 135804250415255) (lf 140747891376140) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 135250937036836) (lf 16577650871) (lf 16577650871)))))) (node (node (node (node (node (lf 90119) (lf 7986913337) (lf 118758396592166) (lf 90119)) (node (lf 846763051944411276) (lf 13087637548) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516139) (lf 783720896249823272) (lf 516139) (lf 516139)) (node (lf 135804116066455) (lf 747682759824424974) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9740205143286557491204) (lf 3490079) (lf 6789194542823244169252) (lf 9740205143286557491204)) (node (lf 57728185999397) (lf 85772107743256) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231151792) (lf 7084369473998944649260) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510321749) (lf 1062939682415673380) (lf 6510321749) (lf 6510321749))) (node (node (lf 11879424137) (lf 3359055) (lf 9002983986652628320312) (lf 11879424137)) (node (lf 131403384938639) (lf 117657945423896) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638012103) (lf 8264961099116549947444) (lf 15638012103) (lf 15638012103)) (node (lf 7315693605) (lf 1153002877594271752) (lf 7315693605) (lf 7315693605))) (node (node (lf 118207768879251) (lf 963877532842246168) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930791) (lf 7896161312436369653788) (lf 34638441930791) (lf 34638441930791)) (node (lf 7718232147) (lf 963880277192065096) (lf 7718232147) (lf 7718232147)) (node (lf 130307497500845) (lf 127552744914956) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1089541) (lf 17249001695) (lf 107764488110136) (lf 1089541)) (node (lf 8191210140077751713934) (lf 107214598160438) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 963865983540641832) (lf 1548349) (lf 1548349)) (node (lf 5973401625) (lf 828747553519894548) (lf 5973401625) (lf 5973401625))) (node (node (lf 11476787339) (lf 3506477) (lf 1153051257985663012) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 900803493189976088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 109962706092076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338079) (lf 828759098861748272) (lf 6510338079) (lf 6510338079))) (node (node (lf 29138736029715) (lf 3277145) (lf 8707836088069808390212) (lf 29138736029715)) (node (lf 4362477609) (lf 864776894657396764) (lf 4362477609) (lf 4362477609)) (node (lf 1663051) (lf 954862082686828596) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 6125057697579801018376) (lf 7449944167) (lf 7449944167))) (node (node (lf 7896026205551489900690) (lf 954870333855924252) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 6715389548831227346974) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762089264516544363790356) (lf 8265105231896812109908) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449976881) (lf 8560081961807954444302) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 11074117765) (lf 3293443) (lf 118760544075846) (lf 11074117765)) (node (lf 1026919682631049378) (lf 13423370312) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362592303) (lf 105558351282216) (lf 4362592303) (lf 4362592303)) (node (lf 119311441666201) (lf 11007123492) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 10537246853) (lf 3522871) (lf 8560118009296671146032) (lf 10537246853)) (node (lf 130304007577765) (lf 7895990173451506008088) (lf 130304007577765) (lf 130304007577765)) (node (lf 47834058006599) (lf 98967723868206) (lf 47834058006599) (lf 47834058006599)) (node (lf 193520556802136) (lf 972885282054144068) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 117108525670547) (lf 3260771) (lf 1153051260267364422) (lf 117108525670547)) (node (lf 1482805) (lf 7527055294175667142684) (lf 1482805) (lf 1482805)) (node (lf 13758980293) (lf 109963377180726) (lf 13758980293) (lf 13758980293)) (node (lf 16577781927) (lf 7231916385199915925512) (lf 16577781927) (lf 16577781927))) (node (node (lf 10330573028832560988180) (lf 86866653634590) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655861) (lf 7379508364282998194206) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 828747552714588168) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 96767089967126) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4765048839) (lf 3211535) (lf 130857722298476) (lf 4765048839)) (node (lf 1035927981061849222) (lf 14362001443) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11806208975238779568176) (lf 123151745400872) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778315) (lf 15838699628) (lf 778315) (lf 778315))) (node (node (lf 43432789794823) (lf 3342661) (lf 9002983982254581809200) (lf 43432789794823)) (node (lf 61026049810447) (lf 8265006119719660945432) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259987013) (lf 109962840309806) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 1044953869060997208) (lf 1876131) (lf 1876131))) (node (node (lf 7822230220957683957892) (lf 3424633) (lf 9076897090125446414440) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 7379562406379015110684) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232104501263) (lf 7822338327135587500096) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449976939) (lf 8560181037701221892104) (lf 7449976939) (lf 7449976939))) (node (node (lf 972878684850667656) (lf 112161125400616) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825541145) (lf 8265006123018195828766) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151126) (lf 747682759690207244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 8560117995003019984918) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204357) (lf 7852597337) (lf 135251071254566) (lf 1204357)) (node (lf 8117414155484147122316) (lf 11677319203) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 94905178124558540946620442) (lf 900814488306286632) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076770979996205891734) (lf 891797947900542990) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 9740205152083657170948) (lf 3227941) (lf 9002803831672416895012) (lf 9740205152083657170948)) (node (lf 57727649128457) (lf 6715326495137909162008) (lf 57727649128457) (lf 57727649128457)) (node (lf 581699) (lf 100067101294636) (lf 581699) (lf 581699)) (node (lf 6241820701) (lf 792724804284579878) (lf 6241820701) (lf 6241820701))) (node (node (lf 96766553849992) (lf 3490127) (lf 9003056044246666379320) (lf 96766553849992)) (node (lf 8781505959783715651726) (lf 6641539521041959993372) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595147913) (lf 864790089736650804) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 90169080578056) (lf 15906709733) (lf 15906709733))) (node (node (lf 100615582834823) (lf 13087473688) (lf 100615582834823) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 117658213859356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 8265105225299742343240) (lf 14295916691) (lf 14295916691)) (node (lf 130307833036972) (lf 17181016076) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 4630585349) (lf 140753999085758) (lf 129754720993336) (lf 4630585349)) (node (lf 1368227) (lf 13087719478) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 900818886352863272) (lf 4094074925) (lf 4094074925)) (node (lf 5973385289) (lf 1044920335634071572) (lf 5973385289) (lf 5973385289))) (node (node (lf 1155085) (lf 3457327) (lf 8781442903887011250214) (lf 1155085)) (node (lf 26941055082509) (lf 10200875032) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377215173) (lf 954857684640317484) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321431) (lf 1044931880975925296) (lf 15101321431) (lf 15101321431))) (node (node (lf 29139004497941) (lf 3473755) (lf 1153049061109858372) (lf 29139004497941)) (node (lf 12953460911) (lf 10469310492) (lf 12953460911) (lf 12953460911)) (node (lf 15772262603) (lf 7896161325630509187124) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 8560027915313891016712) (lf 7449927719) (lf 7449927719))) (node (node (lf 1253401) (lf 10469531676) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 8264916051025648255006) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 85221547401228) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657385143260479536) (lf 101165002326036) (lf 1657385143260479536) (lf 1657385143260479536)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 17181491270) (lf 13221798021)) (node (lf 1368103) (lf 13690830915) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 12885426216) (lf 4228243487) (lf 4228243487)) (node (lf 123709622395033) (lf 11812167728) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 13758603405) (lf 3350935) (lf 7969876242132420296752) (lf 13758603405)) (node (lf 6936768500368374268044) (lf 810731501045317656) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98531217785703672605851654) (lf 7896026214343152943150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474265) (lf 1071964473856475204) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 117108525703317) (lf 3285391) (lf 8781695132953935151192) (lf 117108525703317)) (node (lf 31339638464533) (lf 95667980976156) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886871693) (lf 1008906378532208694) (lf 130305886871693) (lf 130305886871693)) (node (lf 860261) (lf 8707655911099364409352) (lf 860261) (lf 860261))) (node (node (lf 119307280507029) (lf 10603749406) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772715033) (lf 7896017198347805163550) (lf 31339772715033) (lf 31339772715033)) (node (lf 9002984002601856041108) (lf 1044920334828765192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679253) (lf 127553416003606) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 13355786375) (lf 3162391) (lf 135255903092846) (lf 13355786375)) (node (lf 22542605918217) (lf 15033172003) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047669808) (lf 14362001448) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827037) (lf 16510050422) (lf 1827037) (lf 1827037))) (node (node (lf 10671480971) (lf 3293511) (lf 9003056039848619868208) (lf 10671480971)) (node (lf 91276186993368266130636814) (lf 109961363914776) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259986953) (lf 112161863598126) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 1062977065811017832) (lf 1892515) (lf 1892515))) (node (node (lf 30238650343447) (lf 3187075) (lf 1153055660864077932) (lf 30238650343447)) (node (lf 134702591025317) (lf 7896071240443822080028) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920480632667160590) (lf 963875879145553984) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906726059) (lf 8707836055084459556872) (lf 15906726059) (lf 15906726059))) (node (node (lf 253979) (lf 783720904101576748) (lf 253979) (lf 253979)) (node (lf 106115288703129) (lf 918821190637289502) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415315) (lf 891797947766325260) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986798647) (lf 96768029491236) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1204359) (lf 1693418338862825560) (lf 108863462883376) (lf 1204359)) (node (lf 10551960982613777399830) (lf 864790088797028387) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548443) (lf 11543085096) (lf 1548443) (lf 1548443)) (node (lf 53332287348821) (lf 1071941932995690510) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 13490004101) (lf 3211559) (lf 9002839860469435924516) (lf 13490004101)) (node (lf 1400875) (lf 7822131139562495524888) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 7822284272944942678060) (lf 1630403) (lf 1630403)) (node (lf 15101304989) (lf 891803996086911014) (lf 15101304989) (lf 15101304989))) (node (node (lf 12013707411) (lf 3424597) (lf 1153051259327840312) (lf 12013707411)) (node (lf 35737416622125) (lf 711654508266242076) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107668906181) (lf 105565196386356) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 107761266884616) (lf 16443613413) (lf 16443613413))) (node (node (lf 118208171532435) (lf 878297595318222876) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407757334) (lf 810734797835272222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 7896161338824648720460) (lf 1744981) (lf 1744981)) (node (lf 7449960527) (lf 96766553096206) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 2483200005) (lf 17248821441) (lf 108864805060676) (lf 2483200005)) (node (lf 29140078370853) (lf 12885426211) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 12080021544) (lf 12953559213) (lf 12953559213)) (node (lf 6510288921) (lf 747682760361295894) (lf 6510288921) (lf 6510288921))) (node (node (lf 42333143932933) (lf 3244337) (lf 1153022670817132582) (lf 42333143932933)) (node (lf 90671650296583557193433100) (lf 7895981166252251250712) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747289221) (lf 7896161321232462676012) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 140749300785200) (lf 14967038111) (lf 14967038111))) (node (node (lf 29139004465157) (lf 3375457) (lf 8560262136579375169606) (lf 29139004465157)) (node (lf 3691421747) (lf 7084324429206577840156) (lf 3691421747) (lf 3691421747)) (node (lf 1679437) (lf 117659824472116) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 6494001586253917896712) (lf 16040927463) (lf 16040927463))) (node (node (lf 31337759301641) (lf 878297595452440606) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 7379481342685233922078) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 130852286586990) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 129752305074196) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 134154915053656) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 1335374) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581247) (lf 963880277192015912) (lf 1581247) (lf 1581247)) (node (lf 977398781112287384) (lf 13288824902) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 112711552835717) (lf 3473729) (lf 1153029268558086192) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 7084369463003828371480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127008023044231) (lf 864786791201767470) (lf 127008023044231) (lf 127008023044231)) (node (lf 843877) (lf 972886381565771846) (lf 843877) (lf 843877))) (node (node (lf 99516339626117) (lf 3482023) (lf 8781713147352444665944) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 7896017197248293535772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15906611405) (lf 117659958689846) (lf 15906611405) (lf 15906611405)) (node (lf 7047028777) (lf 8707691939896383438856) (lf 7047028777) (lf 7047028777))) (node (node (lf 101715094446217) (lf 107213926793256) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542169) (lf 819741998834958366) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254343) (lf 1107970729612066824) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 17181098006) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11208417415) (lf 3391773) (lf 17181884534) (lf 11208417415)) (node (lf 57727649128487) (lf 5829873772398985314328) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197744817) (lf 95669054717996) (lf 141300197744817) (lf 141300197744817)) (node (lf 1827027) (lf 2097275) (lf 1827027) (lf 1827027))) (node (node (lf 11745353871) (lf 3424585) (lf 1153052358302613552) (lf 11745353871)) (node (lf 91277957943850287122137102) (lf 112160387203096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57730333745161) (lf 116559910174766) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 140753058881640) (lf 1990851) (lf 1990851))) (node (node (lf 47830836371475) (lf 734172511369134104) (lf 47830836371475) (lf 47830836371475)) (node (lf 6936804533563976614036) (lf 918820091125661724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1679561) (lf 8265096213702441074752) (lf 1679561) (lf 1679561)) (node (lf 1071986469458493610) (lf 9003056017858387312648) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1269907) (lf 918828892922937388) (lf 1269907) (lf 1269907)) (node (lf 105565532897432) (lf 963857187447881758) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610110881943) (lf 1071941932861472780) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880247) (lf 127554355527716) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1597579) (lf 1693417238545760312) (lf 130853695766576) (lf 1597579)) (node (lf 855771350710796430) (lf 12080930868) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466539) (lf 900815587817930792) (lf 1466539) (lf 1466539)) (node (lf 53332287348809) (lf 10403086356) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1006739467) (lf 3457321) (lf 8707908128071660404772) (lf 1006739467)) (node (lf 11611234443) (lf 783709901133512728) (lf 11611234443) (lf 11611234443)) (node (lf 46734412161093) (lf 7527172396562072010796) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008927826794610844) (lf 1071947981182058534) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 14161436819) (lf 3424599) (lf 8560181070686570725444) (lf 14161436819)) (node (lf 4362477615) (lf 774704900767809564) (lf 4362477615) (lf 4362477615)) (node (lf 14564270217) (lf 7822338320538517733428) (lf 14564270217) (lf 14564270217)) (node (lf 16443547813) (lf 129751499767816) (lf 16443547813) (lf 16443547813))) (node (node (lf 118209782210711) (lf 900805692213452828) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 954849988058611742) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 963886874261880910) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 130851414065166) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 130855037943876) (lf 10000343173)) (node (lf 99517413499013) (lf 109956397858883) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 1008906378532012072) (lf 12684992669) (lf 12684992669)) (node (lf 119311441764553) (lf 1044920335768289302) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 11610988683) (lf 3359031) (lf 9003056034351061729318) (lf 11610988683)) (node (lf 130304007577771) (lf 6715398552731947221016) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412634141899923931268) (lf 117659287601196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348696) (lf 1044936279022436408) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 86321931657363) (lf 3490145) (lf 8707908146763358076998) (lf 86321931657363)) (node (lf 16308936883) (lf 7895981168451274506268) (lf 16308936883) (lf 16308936883)) (node (lf 12249052438445024641036) (lf 864791189248278582) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577847527) (lf 8707610875103090622472) (lf 16577847527) (lf 16577847527))) (node (node (lf 48929945329673) (lf 864777994370547742) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515577) (lf 7895990176750040891422) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 10402988040) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 9002839851673342902292) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 130857453863016) (lf 2617368583)) (node (lf 127005875364007) (lf 14227767331) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 1008918473160097832) (lf 12819226783) (lf 12819226783)) (node (lf 761939) (lf 14496522328) (lf 761939) (lf 761939))) (node (node (lf 25840603750411) (lf 3178821) (lf 1153030368069730352) (lf 25840603750411)) (node (lf 26941189316623) (lf 7527136356769936703512) (lf 26941189316623) (lf 26941189316623)) (node (lf 8486466154191170060422) (lf 105564793733166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 1098987171132375110) (lf 1892581) (lf 1892581))) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 1153055659521900632) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 7527091322972686172188) (lf 101716973740181) (lf 101716973740181)) (node (lf 130305886822541) (lf 7896107289032050409536) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108541542600) (lf 8560172030501967134728) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 828746454143238280) (lf 109955994943523) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639449) (lf 7527136360068471586846) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003799) (lf 698140415009931276) (lf 65426781003799) (lf 65426781003799)) (node (lf 134706416615604) (lf 7969786155846221561878) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1122313) (lf 3359007) (lf 8560036937906308562980) (lf 1122313)) (node (lf 31339370061861) (lf 7526974227183351070744) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197695665) (lf 810742496161595436) (lf 141300197695665) (lf 141300197695665)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667))) (node (node (lf 1171597) (lf 3440973) (lf 7969885253729721565240) (lf 1171597)) (node (lf 97318524477583) (lf 7896161310237346398232) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502125765) (lf 7379517383576880857140) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852597349) (lf 1108016360619688046) (lf 7852597349) (lf 7852597349))) (node (node (lf 47832447049751) (lf 918841536568459288) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 954848888547295260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 123158187999296) (lf 1728595) (lf 1728595)) (node (lf 7315693645) (lf 90169349013516) (lf 7315693645) (lf 7315693645))) (node (node (lf 10478164998020038606868) (lf 954870334929666092) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499755) (lf 116558836432926) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 698139315632504846) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 17181212708) (lf 135805189939383) (lf 135805189939383)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7986815065) (lf 127554489745446) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 878301994572759086) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516123) (lf 810742494416699432) (lf 516123) (lf 516123)) (node (lf 9076798002144061571270) (lf 792718756098211854) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 9740205152082650513412) (lf 3522847) (lf 7969786163542802956324) (lf 9740205152082650513412)) (node (lf 57727112224777) (lf 711652306692849688) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231119024) (lf 7379517379178834346028) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321741) (lf 1071946881670430756) (lf 6510321741) (lf 6510321741))) (node (node (lf 1155209) (lf 3408207) (lf 9076770962947600744504) (lf 1155209)) (node (lf 7010555477762724118670) (lf 123155503644696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13490512009) (lf 100067638165556) (lf 13490512009) (lf 13490512009)) (node (lf 7852564549) (lf 82472499068936) (lf 7852564549) (lf 7852564549))) (node (node (lf 87421443301511) (lf 10200834072) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772698647) (lf 8265096193911231774748) (lf 31339772698647) (lf 31339772698647)) (node (lf 102158438002440724053245970) (lf 13422411848) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 130307833233612) (lf 129751768203276) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 872488965) (lf 17248936159) (lf 108863999754296) (lf 872488965)) (node (lf 303139) (lf 954863182198366262) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 1008901980485435432) (lf 4362575925) (lf 4362575925)) (node (lf 53332287332425) (lf 882790749048438804) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 13624270987) (lf 3359023) (lf 6789194543922755797030) (lf 13624270987)) (node (lf 1417261) (lf 83568118530072) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 918828887218683948) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6376054863) (lf 882802294390292528) (lf 6376054863) (lf 6376054863))) (node (node (lf 29139004465171) (lf 3359067) (lf 1153040265016705092) (lf 29139004465171)) (node (lf 11215908654132681343016) (lf 900805692213231644) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5302231115) (lf 963869282075787316) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 6493992579054663139336) (lf 7047274567) (lf 7047274567))) (node (node (lf 7896026202252887867526) (lf 963856087936163868) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 7084324430306089467934) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 117661971955796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449944113) (lf 82473304375316) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 127556637229126) (lf 13221601413)) (node (lf 1026915284114751620) (lf 954875276826345539) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592287) (lf 954868679756480552) (lf 4362592287) (lf 4362592287)) (node (lf 123709622493385) (lf 11006861348) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 11610988677) (lf 3359035) (lf 8707691961886615994416) (lf 11610988677)) (node (lf 130304812916909) (lf 95667712540696) (lf 130304812916909) (lf 130304812916909)) (node (lf 56630687899719) (lf 7084369475098456277038) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321433) (lf 972885279906660420) (lf 15101321433) (lf 15101321433))) (node (node (lf 117110136283283) (lf 3309923) (lf 1153052359779008582) (lf 117110136283283)) (node (lf 31339638579237) (lf 783712102304301084) (lf 31339638579237) (lf 31339638579237)) (node (lf 15906480331) (lf 918834384776822838) (lf 15906480331) (lf 15906480331)) (node (lf 15503777959) (lf 7305703361494888349704) (lf 15503777959) (lf 15503777959))) (node (node (lf 10330573028832560988168) (lf 107212987547678) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558569) (lf 7527082316872943042590) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406084) (lf 882790748243132424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16309182643) (lf 101165136543766) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 9597689991) (lf 3244303) (lf 134156257230956) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 14362632278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 639016) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 680011) (lf 15973179502) (lf 680011) (lf 680011))) (node (node (lf 43433863667727) (lf 3162439) (lf 1153040263674527792) (lf 43433863667727)) (node (lf 34637770711055) (lf 105563317338136) (lf 34637770711055) (lf 34637770711055)) (node (lf 40136939708425) (lf 918829986730311726) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 1071975468972752984) (lf 1925351) (lf 1925351))) (node (node (lf 7822230220957885309060) (lf 3449251) (lf 1153055660595642472) (lf 7822230220957885309060)) (node (lf 103916265447573) (lf 7527136358968959959068) (lf 103916265447573) (lf 103916265447573)) (node (lf 61028197523471) (lf 7896125303430559924288) (lf 61028197523471) (lf 61028197523471)) (node (lf 109412288176133265261412394) (lf 8707754990291166740488) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 972878684850651272) (lf 1335336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719541) (lf 105563719991326) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511405016791359471638) (lf 792718755963994124) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986896983) (lf 1153022669743390742) (lf 7986896983) (lf 7986896983))))) (node (node (node (node (lf 1335429) (lf 7852597305) (lf 17181229094) (lf 1335429)) (node (lf 1302559) (lf 11678277678) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 954857684640038952) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061472918) (lf 972862741193359374) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 10268778631) (lf 3309861) (lf 1153018272636338212) (lf 10268778631)) (node (lf 57728185999369) (lf 7084261376612771282968) (lf 57728185999369) (lf 57728185999369)) (node (lf 614467) (lf 7379562415175108132908) (lf 614467) (lf 614467)) (node (lf 6241755165) (lf 792724802137096230) (lf 6241755165) (lf 6241755165))) (node (node (lf 1543675923) (lf 3539279) (lf 9076843020541638803512) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 7084261378811794538524) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564270277) (lf 7822284277342989189172) (lf 14564270277) (lf 14564270277)) (node (lf 16443580645) (lf 91268592222216) (lf 16443580645) (lf 16443580645))) (node (node (lf 118207768879239) (lf 878288799225069596) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 123155772080156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 117661166649416) (lf 16309215443) (lf 16309215443)) (node (lf 1067481769849749676) (lf 8560081960708442816524) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1409392645) (lf 140753998954686) (lf 134152767569976) (lf 1409392645)) (node (lf 1400995) (lf 900825483422728227) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 98961281417256) (lf 4094074909) (lf 4094074909)) (node (lf 48933972287513) (lf 1071941933398343700) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 24740957888523) (lf 3506479) (lf 9002803832771928522790) (lf 24740957888523)) (node (lf 59926672416805) (lf 6420241640352802766872) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 963864884029276204) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843423) (lf 1062946279485440048) (lf 1843423) (lf 1843423))) (node (node (lf 46731190542357) (lf 3490139) (lf 8781713136357328388164) (lf 46731190542357)) (node (lf 12953460909) (lf 6420241642551826022428) (lf 12953460909) (lf 12953460909)) (node (lf 13758980235) (lf 8265096207105371308084) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 8707601867903835865096) (lf 7986798663) (lf 7986798663))) (node (node (lf 13745439023113) (lf 13087506460) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 94568603549726) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771155) (lf 90170356359204) (lf 134704738771155) (lf 134704738771155)) (node (lf 202317522370608) (lf 107762072190996) (lf 202317522370608) (lf 202317522370608)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 127557845188696) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 13691805772) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 918844280247222312) (lf 12953575607) (lf 12953575607)) (node (lf 1008925627905638600) (lf 12349300792) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 13758734477) (lf 3375425) (lf 8560172052492199690288) (lf 13758734477)) (node (lf 8707709976289488486564) (lf 7896017195049270280216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 98531217821732469624815622) (lf 100067235512366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17248821469) (lf 1098986071620747332) (lf 17248821469) (lf 17248821469))) (node (node (lf 99516071190661) (lf 3375473) (lf 9003056061838852423768) (lf 99516071190661)) (node (lf 64325255864357) (lf 7084360458003596869660) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832738501) (lf 12214452278) (lf 14832738501) (lf 14832738501)) (node (lf 860233) (lf 9002803816279254106120) (lf 860233) (lf 860233))) (node (node (lf 101715094462601) (lf 13087522846) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655849) (lf 8264952079822667284510) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 1062934733338279944) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679221) (lf 129752439291926) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 10134610055) (lf 3211543) (lf 17181818990) (lf 10134610055)) (node (lf 57727112241189) (lf 15033720928) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187618913452080) (lf 15033172008) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1810643) (lf 16509788278) (lf 1810643) (lf 1810643))) (node (node (lf 11745222795) (lf 3342663) (lf 1153049059767681072) (lf 11745222795)) (node (lf 91277957943850287122169894) (lf 918817892102406168) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57730333745221) (lf 963865983540903982) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 1071984265065775208) (lf 1990891) (lf 1990891))) (node (node (lf 47830836387863) (lf 3219847) (lf 1153055660998295662) (lf 47830836387863)) (node (lf 134702591025301) (lf 105563585773596) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322920488879339945998) (lf 1008911876090347584) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943819) (lf 1153040260990173192) (lf 16040943819) (lf 16040943819))) (node (node (lf 221203) (lf 878297596391964716) (lf 221203) (lf 221203)) (node (lf 105565532897460) (lf 7822338308443889827870) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441748119) (lf 972862741059141644) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 101166076067876) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1335431) (lf 1693418338862825528) (lf 118759067680816) (lf 1335431)) (node (lf 10551960982613777399822) (lf 98961281540148) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 810743593928343592) (lf 1564851) (lf 1564851)) (node (lf 48934106603593) (lf 1098963530759962638) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 13490135177) (lf 3227943) (lf 1153022670682914852) (lf 13490135177)) (node (lf 3154485291) (lf 7895918115857467949080) (lf 3154485291) (lf 3154485291)) (node (lf 1663171) (lf 7896071249239915102252) (lf 1663171) (lf 1663171)) (node (lf 14832804045) (lf 972868789379727398) (lf 14832804045) (lf 14832804045))) (node (node (lf 14161191059) (lf 3539285) (lf 9076897063737167347768) (lf 14161191059)) (node (lf 3288719405) (lf 7822131141761518780444) (lf 3288719405) (lf 3288719405)) (node (lf 119310502109321) (lf 7822320306140008218676) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 108860778528776) (lf 15906676933) (lf 15906676933))) (node (node (lf 118209782145171) (lf 810737553593761820) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 819741997224230942) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369477) (lf 116561923440716) (lf 48933972369477) (lf 48933972369477)) (node (lf 7449960495) (lf 107761669537806) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 4630683653) (lf 17248813248) (lf 118760409858116) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 12886237248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559197) (lf 864791188308672552) (lf 12953559197) (lf 12953559197)) (node (lf 5973286937) (lf 792718756635082774) (lf 5973286937) (lf 5973286937))) (node (node (lf 42334217805837) (lf 3391797) (lf 8560262118987189125158) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 8264916047727113371672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125908377182341) (lf 8265096202707324796972) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826975) (lf 882806692436803640) (lf 1826975) (lf 1826975))) (node (node (lf 46731190509573) (lf 3408225) (lf 8707836089169320017990) (lf 46731190509573)) (node (lf 7717969971) (lf 7527046286976412385308) (lf 7717969971) (lf 7717969971)) (node (lf 42336231399437) (lf 123157382692916) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 6789149491433807593480) (lf 16577798375) (lf 16577798375))) (node (node (lf 48929945346057) (lf 878300893987373086) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 7527055295275178770462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007239381) (lf 135250333098102) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852679219) (lf 134150351650836) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617319431) (lf 3227913) (lf 135254426697816) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 639043) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292335) (lf 1008916274136809512) (lf 12819292335) (lf 12819292335)) (node (lf 1008925627905540248) (lf 13288562758) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 112711552966797) (lf 3506497) (lf 7969885249331675054128) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 7896026202248525037592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035945575462789314) (lf 7822284274044454305838) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 843843) (lf 1044943975603830854) (lf 843843) (lf 843843))) (node (node (lf 117108525670533) (lf 3506545) (lf 9003074076237361938520) (lf 117108525670533)) (node (lf 93091568025198314593337364) (lf 8264952078723155656732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832738445) (lf 123157516910646) (lf 14832738445) (lf 14832738445)) (node (lf 128108541542600) (lf 1153022668803866632) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 119307280490633) (lf 95668450738216) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543157) (lf 7822239229252087496734) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 140747891343368) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 6789140491931134230550) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13355901063) (lf 3440925) (lf 6494001601647080685604) (lf 13355901063)) (node (lf 31338833174537) (lf 6420169582758764707864) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115557171377) (lf 7084360466799689891884) (lf 106115557171377) (lf 106115557171377)) (node (lf 1827019) (lf 747687708499165220) (lf 1827019) (lf 1827019))) (node (node (lf 783713206178758790) (lf 3457353) (lf 1153055656837546032) (lf 783713206178758790)) (node (lf 97318524510375) (lf 954846689524039704) (lf 97318524510375) (lf 97318524510375)) (node (lf 12101532535098123534404) (lf 117659421818926) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1990819) (lf 1071986464089030764) (lf 1990819) (lf 1990819))) (node (node (lf 47832446984211) (lf 810737553325326360) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759972) (lf 7822338307344378200092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843405) (lf 116561118134336) (lf 1843405) (lf 1843405)) (node (lf 1941613) (lf 1153049057083326472) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 918841537910636588) (lf 1269899) (lf 1269899)) (node (lf 105565532881048) (lf 1008893184392675358) (lf 105565532881048) (lf 105565532881048)) (node (lf 135804250415303) (lf 1098963530625744908) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 129753378816036) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1335443) (lf 1007731) (lf 134152230699056) (lf 1335443)) (node (lf 999886538786652302) (lf 12080144436) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466523) (lf 918829986595848232) (lf 1466523) (lf 1466523)) (node (lf 6510288983) (lf 738675560972320788) (lf 6510288983) (lf 6510288983))) (node (node (lf 9597722763) (lf 3375405) (lf 9003056033251550101540) (lf 9597722763)) (node (lf 15772000427) (lf 810731499300388888) (lf 15772000427) (lf 15772000427)) (node (lf 55531042086981) (lf 900814488709169196) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826911) (lf 1098969578946330662) (lf 1826911) (lf 1826911))) (node (node (lf 7748434236364146507923) (lf 3473751) (lf 8707755023276515573828) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 783712100156768284) (lf 35737416605737) (lf 35737416605737)) (node (lf 15638012041) (lf 7896125296833490157620) (lf 15638012041) (lf 15638012041)) (node (lf 15369543845) (lf 130851011411976) (lf 15369543845) (lf 15369543845))) (node (node (lf 118209782145159) (lf 85767142006812) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505339063) (lf 1008893184392364062) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327403610133) (lf 14227767374) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040911023) (lf 135249460641806) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 134153572876356) (lf 11074084997)) (node (lf 125906229502117) (lf 954873085252239432) (lf 125906229502117) (lf 125906229502117)) (node (lf 864795044384964764) (lf 12214255656) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 119311441764505) (lf 1071941933532561430) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13758472331) (lf 3408183) (lf 1153049059096592422) (lf 13758472331)) (node (lf 130303739125925) (lf 7084333434206809341976) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670170696942895236) (lf 123156845821996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348696) (lf 1098979474550980664) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 99516071190675) (lf 3514795) (lf 8781695123058330501190) (lf 99516071190675)) (node (lf 12282388627) (lf 94568469331996) (lf 12282388627) (lf 12282388627)) (node (lf 12249124496039062568972) (lf 7896071254737473241142) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911047) (lf 9002758780282980319240) (lf 16040911047) (lf 16040911047))) (node (node (lf 48932092846101) (lf 878307491057238046) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558581) (lf 95668115193886) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771093) (lf 738675560167014408) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662547) (lf 1153022669609173012) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4764852231) (lf 3195149) (lf 134155988795496) (lf 4764852231)) (node (lf 819750800901554310) (lf 14228414548) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1564847) (lf 13690830888) (lf 1564847) (lf 1564847)) (node (lf 761931) (lf 15570526312) (lf 761931) (lf 761931))) (node (node (lf 43432789794827) (lf 3195205) (lf 8560262124484747264048) (lf 43432789794827)) (node (lf 61026184060967) (lf 864774696573861912) (lf 61026184060967) (lf 61026184060967)) (node (lf 1035945575395639430) (lf 7527172397661583638574) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925349) (lf 1107994370387132486) (lf 1925349) (lf 1925349))) (node (node (lf 7822122132367603810436) (lf 3277175) (lf 9003074085033454960744) (lf 7822122132367603810436)) (node (lf 134702591025331) (lf 7822239228152575868956) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854107422429315212) (lf 8265042170506912530496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638249672) (lf 8707745983091911983112) (lf 15638249672) (lf 15638249672))) (node (node (lf 972861642219094152) (lf 109962102112296) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953443865) (lf 864777995108745246) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426780905495) (lf 10403020812) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416484532) (lf 8707655918795945803798) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 40134925950981) (lf 3408159) (lf 8707610890496253411364) (lf 40134925950981)) (node (lf 26940786647049) (lf 702645109988229144) (lf 26940786647049) (lf 26940786647049)) (node (lf 869299194305118384) (lf 7822230229749414133804) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1663131) (lf 891802896575283236) (lf 1663131) (lf 1663131))) (node (node (lf 11879440521) (lf 3457357) (lf 1153030368606601272) (lf 11879440521)) (node (lf 131403519221927) (lf 8265096191712208519192) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147973) (lf 7527091336166825705524) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 1108019659154571380) (lf 7047258181) (lf 7047258181))) (node (node (lf 84023517546404981246148614) (lf 83568118751256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 963856087936253980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 918844280381472840) (lf 5839167571) (lf 5839167571)) (node (lf 7315693613) (lf 96766418878476) (lf 7315693613) (lf 7315693613))) (node (node (lf 10478164998020038606860) (lf 11543085091) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499739) (lf 8265105202209998159902) (lf 499739) (lf 499739)) (node (lf 118211661586583) (lf 698140415144149006) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 96768163708966) (lf 1112522164304265398) (lf 1112522164304265398)))))))
set_option maxRecDepth 524288 in
private def p39697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47324aec22905ba0954074889710cf257443352f78bf2137297ac00d00120682979c00903454bc6394806104ad135e24a84d686ff01cc26d437b86fe10441bd51ed80f247b2977c18b0d6a182a976c14d0d32172a975c5f709ad4ba628892e78e221d5a972cd1525c7109c2148c82a5c319b496fc45b105d06a60d48fad037a40a20d4c1bb03823ec20d2c1a9002a069296ed2dd25be3fd4141902aa5bf0a1c1478feea5bb3c6c78982851e194b6e115804504854b6622386a524c91f8e1f283e115951f7e089815c8f231f8c37087de8f1b1e4436f878c9147255445152d78fa635da96ac29705e54b4e38f824aa5a316d434052cf8f7a1c6c3ee4223882a103c3588222873f0e7c1cd8422a59b115c1d852cb8226068a964c71723b108de1138031056608da963c11302c546ce0f991b30d014b0e0a292c284cf1d14133454388a2150a962c435240711542424221a4060882460c96711814b0e34c846e841707c410552c18b161f2295fc22f053a008a952c05925494af6228847ea2b71ccc26651178e821e82266c48d0999441e88b880f101a441a88bd1171026456a95dc48d00ca133a95cc33908454ade0e981a2a20320144019100a56b105421082cca567012c0af52b1845a1d0437c52af9126214a956c0871117222c955c96f10a922d64ae88b4a55316b434052a7904e1a02952c48d099a4a8e04388e791ce25b442952a185360c1a48ac96712294a7e2498517008212fa94ec5150ead4a6e39a8758a5331d4481552978e9e316294ac007111225b441c52938d461aea948c44508cd4a3e49b86bea51b11142344965885611a2425c84b12c94a2e3a8881ca5131d4418d824f2151128e24584a2a50f25b44735285a50a4a1c80382691fe94a1e14082751fd54a167f6901904de3ffa941c227046d4a0639a8756a4ff39b472d88071cbd49f6430888ca4f71e8493cc29b084549de1a68701006a08e293ac11302bd49ce2309260a4e3062c35a8224a4df1adc2308830a33311648cc5265a4ca1afa936c6b30ff620ba935c1ed089605b410a526983da11340738216a4cf1b04932c46b24c724f449f88d6a4c307cc110525d8d5e49722a1c29b06520c3229fc53f0cbe150a92fc6850c4e1aea92ec83524b7115441852598bca059e8f5888082c305840068166891308ac01f871d06da0922243c489081e121a41fc04b097520f6003883f1079495e3b7853289bf01dc26f51cf8652473a438c96710e1137e24a86050e86137a92ac45f1065494e38884b8a4a31c4c3ad524f8e0208da926c22d2499489e24a9226a49b0e84132524b88b620b2924c5bf0ca517062d985c10d01491e116873b04c549163878758a4870d04211524186720eca91fc04b02c548f608981a6a47713ec9105239892608ac0268022a46f1624340523589fe48a2919c29b0599385670a8680a4631c7c02684bc91c724cc471522f92de222a916c7bd0ffd48ae28292298e724882913c5f90a061372912c11508452246024837302c521264248890815707dc055522385f60bdc2114925929a249226cc49509b1488624a84daa43f1cfc90bc7470611482e24a9216909f221c360884f128121f6905887ca43b15ac90dc84d1105486613387410e8a20ca90bc74709b548563a28264a42708b41335211822606828bdc69522f5483e21e8208a41b1a8c344856b0d822416482920b92e624d2904c157028a008a903c14102a2008a104c6990411481634b85c8a40704642115201892a137a8ffc4950e8e137a8f2c1f123c947f6116874704cd47ee21b8484a3f316242e7486192ba21828fbc6ff0e061eca8f1c1f123c547d644f91f392e62412435c94d10d547c63de87da9177213c45d51ef92de237a8f6c74704c924664b98918921721d449b484d909a242a450c9711141248649f8920a3d7212c48e51e9924224fc46151e79182259c48451e58d36478e21b820aa3c3238c499888ea3bf10d48e2517d8d3645f28eec8b912ce21da8edc751046a42228ecc7690f11475e82d87a520b9475614d8308a3a71cdc3ab51d18e1e1f7437487568ec31d84406880f20511d868158811209d1d7e3af86dd0ec140be81790551026417a4a9c84d12a5473e21a847ea39b0fb48c051cb8776472620e8310a38f08bc1188422a38b0a6c16951c38ea21ec28e0c8031002413a8dfc1df06ba07928dec8d108d146ee221919ca373234443ac97110e946de3f28793106546d62148ca4a367046c11051b191a222de4b888b6a35f125c24c8680a35b18642bf85a6a35715fc2f251a9896a008a8d3c339234546962158b72a3470a6c21c8422a3430e94419519f8876052c23748a78416081c21d816290a3233c42888a7117a0bcc2058390a33b0cd41c8519b82a6079a8ccc1f3031208828cbc735232b1c3c3ab51938e3612fa4a1c889112725b444948d9909e2362458c84f116120ee41d89430db522b64aa88aca323253c8c7c973114d46360898022a31707cc11151898b12172a8c3c8cf230b25cc43e4885927e22128c1c65f0add4606219847ea2ff10e4167517d83e2035c8bdc43d041545e635186c0841307c40a68208a2ef1bbc37381f30442062c0c487fe88df07c4104446d88de0fe4236517583d61a2421581fca2e707b4352844704291b1618e879b0f611b0e362865b0d8545c61e4844308d9) (ReplayFast.packedGroup 6 0x46ee38b84bca20302ec011502f8d62462a4b9c6950876082a4b8c695040d226e477889b04a925be4b7908904e241f24b7c279051641da4b6c2ff12cf1d04131495f8e8e13724aec73909b9183e39e860e92b301744ae48a783e2229a4aac72b263125360329362929708b490c47618ec240ba4a4c4932765251e029938c928b015c98e438b80ca0e2a49fc48d25f524f6032936a926720048804931844e493a0fec1eb03f908460f68210842f07b410b423b844e08ea11cc227047107fe0f581fe840307ac10041fb83d607ea250c48b0941129e24584a6925f0efc8dd421983da086210ac1ed0429084e0f6821284b308a412c42538452094a267c48d099d095611482548997123426548db89de4e92088c8db0221231646d88c4910f236c443487b91b621ea434c93f10d1243649f893c920324fc48648cd927e2402423c8cd108d216e466885a908b24cc42248ed926623b247fc95511fd23de4aa88f6913b255444e48f592ce23d245cc96711711eee4b887ba908725c4421440d92e2103247dc97111f51d9e4b98766919325cc46448bd92e622f2496c94d12bd217e4b7885e907325b441c47bb92b21eea3b3c94b0ecd1b6e4a486da9257251c36d4929928a1b6a335c9310cd5249e495866a922324b433548c9924e19aa434c92f0cd5210e494866a8b0f24442c3440d91921032088c8690221001e42180069083210400348399072001a422c845000d211e4238006a60f1c5498353b98dde1e229aec1f126b94ede39f84d6a6df017c9b7532580ca4c9298bc4eb262d0dfe24a837ea5a708ac96942378e0a08da8adc06522b549c60f99270a4af125c92b52698d5649a293bc28524ed20fe249883ea39f11448e752538926494a926c0752499489e03b9226a76b1cec928517b83e245ea08fc1f5023d0a9611782a484c708b41314261845a0982299c4970a6508160f88204840f07c4103420d83e20832125c22b049509261158248848b08ac12242478456091a12fc22d04bd12ee24984ba8983124c26044dd892a13721a1c2310685164e24c8592848708ac121421f83e6087a112c1f3044908760f9821c897b124c25e44b9892612e290ac07524294e0e3a19382a64701d499142fd80e20bf2936c45b24d947f603c91fca463124c91853b38aa612f29d8c0230dd6098a9d7c5890c0d4eb60c08022a75703b4011530d8d32058a16bc11326190b46168841305ad4ea609081e0a74f140491048cb8cd61034465892ea5fb13bc97e53a5806e4bf29d1c06d27431cfc91053498e2e4d228d3c457234d232e49f88ca9137233444d4397872e108a1dcc0410a2e0ee248ec66b123a179290ac22d075e48529cfc22d07461d141304265845a0994131839724454cd61169334a5d71d0c975539d926e244e4b88912a5fb122c37f92fca73746e42325391891a4e42968c1170d01170e2e192d0a7331c543c344a58916129212bc22904ad4e5e1d083f4a63308a49b782eb2631099e03a822d075e099a9cac71523e147b611691eca72700a40de8088a723175c267530984524c229c7c66b123b24744b3892aa3db0e848f6538d8e524c729c5c0a30d014cd63a29334a7131dac34053878ed21e1a9c2c8df01114dee0ea937aa68f4abc04146038c064d1a97bc07725ed4e0e24a80770c0a13729c0c6970b954dfe39c84db892a01b426d486392da218a9bec01b01ed075e0eb937b807a02629bcc5bb0ca914563888514a6ef13843af45158b7a14529bac73b0ead231e4b988c708194a76388929ca6e710e41be531d845209cc98e533b8e6e4cea9b1c5d726c54dc63d086ef0ffd4dbe395856709994db637787a0a6c7123413b873326c64dae1c39324a6d3125439c850d09b54d9e11691ec8ba3072404c45cd8b9a19bc2e853658e1e4a6a25fc493097d4d8e2fa84cea6c313349afc0eb10ce23aa9aec699040d4d6e3ac93598dbe1e829abc41d060d4cee99d87fea5cf1cec28c92e690db25b443653498926011c9a45355870205fa9a9c36706ba108a9a8c36f02c14d3e087817ea5ef1ce424a850925ed4d362c6868085fb0bf4923534b8dd61bb4011438b891a0e2c97d93250beb17d447653498aba12f29a3c5fd0d014d162fd81a6a6871acc418531780b24c5a1d6c7c108450ea61d483ad08454d06386932ea67f1ce427f92e6a67b237c042533b8dc21d6299cc01b01b14cde3868758811b1da43c5408b88be108a000c08b0002023299ac3a304c94cce245802d09494cc63b487a0a47b072c91e451589261452997c7370eb14c169828786a55721d443f48dfa556237a996c20302c94cae01693028e6308a4398838b04ad14560258514a6531c3c993c73b0eb14c96114873304ad4c8e39d924ca64308b4132531f88c21adc41745158a2a12fa98ec2dd04a94c6e16c80f6a63323b42fa8254a62f123439785d5099d4c5623093138d6e4982988c00900321c6c2dd84bea61f47bc474530d86de058a985c7ff0e7a49722fac933113117be2fa85ef0d014c2616f8254a60f1e24982c6ef0fb54c0e24587070b361292307c79d0df1183630686750c1d482e03c920aa60318fc97fc5890c154bf62ce84a4a53f1c6c2dd929ea327124c8c952f187164bc297dc72f0bbe133a42cc93310b10ee60e8806901310ede1db8417077149de1139276a5e308a497852f988aa)) (q (ReplayFast.packedGroup 6 0x55de35d9575921a25a2ab9c7510f6555c621e80cb040a04f40a494e90ce2023c01192bf2a8203fc055556d818e55b2ab7c29b0656117c186554587a65512ab6c0bd004555ae426856eaad31c5c25f55678fde24baab2c8bb122d558e42a8084aac31d4440d555f82d2077aaaec1d90da5556e22586a902fa1fbc10c83912ab3230444055578e3612f2aaac74104c154063579500aaa701c41865543887a550aaa8c58d023d553e13690a8aa9b096caa5c0f3060d552643d8916aa8f23644b55545864a119aaa1c69529d15506065820505a60b340a4953aaa7f1aac0738218aa7b0b34a9dc7190491543621a83292a1954e62c48608aa6f093c1c7553581960812a99c6ad0c861b4aa98c5270add54be0a98378aa5b1d4440b552b80e2008aa8ac4352a2954a648686baaa4f0dbc3c85525a43615baa91c6b12331541622e9504aa43187c361551f8e86135aa8ec435065e5452a7cd4f90add546e09681fcaa330df420e82ceaa2f1064167551588aa20d42425513a4ba1a44a7d84550d5e20bc9b6d30b0e7a4db2a88c15908dd543e196950d88a212122d7c5af0d01542e26285e8aa1305c41c854fb8d5a53eaa83c42d0d1602dc09c8200aa0b03d481755038c92540634886d2a9ff20d422a8695086e082c0848484a9fb1504a798200a9f718ec36954f9a4360862a7bc73b04c153d6458890ea9e723fc43c54f18e86136aa77c71d048953b6425881ca9d714cc34054e98196082aa73c2cd29cb0a7c3c354e3809646eaa70c7150fba1bbc3c35181889e0f9c8c054df8092090aa6ec5790ebd536e3898244a9b31a548f154d7848a090c36e800904c5535634a820aa9a701dc26c54d1889e0fac24154cf80ae13ac399808911ce133aa66c70b286d532e389895d807e091a286c50d12b953260298082a86b06eca1a94c7911600028c6c06f231953163998254a9874ab4a1b489180e250022dfc5bf11214df6037937d0355530601592ad293552fea008305033a03daa5ec6af105d52ee03993a0a9731cd492854b7805a07049c2d385260552d6014939311be4bf29e5c5a1279514ae8f78057045200b437f883d094a128c29594b38d1615bc4268910a7ff01c49ff489f868a08e2173c043265a05948e3910085c71c04015872900a62154429922f112624c411c89472812095c19a842d05c60b9c463889f057152c6374936ca95f00a4278941ca95b011412354ab8e3e013412352298a0a48a2a41c71f290552a68f485e4a94f09fc38483510106222c11c5469809251a2a52c6b52315528e0048248a9431c4c94d532d80864cb2a4fc71f009a5052a4ec0470975526e3809436a9331c7c02684c0a92f113c8e654958146495aa49c2bb29231dc4152548f805a0222a46c0272917014c04354898bf213f44af548780920dcca17548586da0922a41c04d097d52062a2854f28ff17c42f58680a8fb1514340547b83820002a3cc4fb129151de37f9470a8eb16f441f54738e2214444a451938096464a4a4c047129151c625284a30d1615fca37c54128db23fc488546b8e1250daa22c71128894c263969308a8d31c4ca33c36b049151963968944a8c30d3ca30522980ee48a2a31c70b0945512e39c944aa8ab1cb40139454a8c31c2411c545f8e261d62a2ec5110eb5516e2968774a8b30ce41da54578e5a0952a2ac2eb28a7021ca28d2af04a9513e28d875ca89b146c3af544b8a0a0dfa284c7390a121d72911c075282d0996a2482650dba0924123835b0576488c211839d04bd512616083650485511e282875aa88b13fc25e54438e8e098aa20c2bb084550f6029943ca87f1c4c993543da6de50ee4738084a873217405c543780620ab49415435806e0d3411c543380c20e1c12b5431922a249aa17c71d049150b619c8457076950ae336860aa85310e48e25427830a047aa12c27505ba3072a11c069039e0262a10c03f00d6505aa0fc713048d50762ce84a4a8370a0427794198e164a0c8f084a4a82f1cec3899415a642098c12491a7048d504e38f8248a82300fc121540fa45e0f1411c536980da4da261dc3bd076e0e1c61d540d829610eca05c69b08dd5026394827b04a90d2642a8853245e224c11c928304aa095c2168349052e11242069407917e0e42a02c05704f64e4aa01c83708e620ca250c03709415006182874124254eae08993ab25954ffe1828966a723018c9c853fd87d611fa9fdc5350f0d4fe62278480a7ef1afc4218936a6bf017c9b782e126bd4fd6089923ea7e718d430f8af8a7e30ce41ba53ef8e8a098a9f6c5c506ed4fae15186f8a7d3171426053e78dce1e1a050c77101420a929f2c45309094f8e39a9330a7c319d42e453df8e1a4a6a9eec751154d12862ce84a0a7b7116c21153d990ea45d29ebc41304154f561cc81a6a7a71cfc90053d188c24f3e35b918aa79b051c08f53cb8e0e12929e4c171099d4f1e5528c5502de2e6a9e2c2dd04a94f0e20783ba9083210407553c180824efe38884bca77b01ac04c53bb886e11ba9d9c33b023d25be4b7909120f209d4842484190ce21029d2d30f099d4e3635b821ea6d701ac4b651938b8a464a9b1c06d09b12576036895ca63b14bc05553199cfe1a028e5c45723954bee422889895d7187c31a8aeaa49f017416e872904a917d62fa9324a4331c343ab489b80be1ccc16e889b22b5) (q (ReplayFast.packedGroup 6 0x1cd433f929d0abe3b4c4fac6d10af5223620a82b108420b4c446867f0ce64a742af8ec30a7232aa446cedd04661054339841f0cfa3b542788ec300960df471485cb06a2167c63f400584fe1c14a1b888d10c20ac401289f501720014a6184e1232d27d601289f51d0b1cd497449f58a721c3c38287350eae09fc27085052986016476148b5916a0ac403e841508420b4c4fa8eed182927d6a5089b2916b26cc4d8841508420b4c74294a10e6a098c16c8289077a0ac420a841f13ea215c9b288b506ee0c9c1eb8c069def07dc0f98e9b860a03da742c9b30e6a517c73d93351d1651349b28e8110063a22709c41f0cfa4cd4b0c87c89be716841a88c7e9b9f0e8497a49fb8d4a57a24fac0250cfe19e4339867d13ea021c000805900aa070498c8e3325ee3a024fac0250cfe19e4339867d13ea53240418e0300b2512c98c49f5837607040da8e1f1d0238cc02592f71cfa139c73f49ed8ba60e0402a81af269d26ce3d28e669363105421082d313f226c420a842105a607d420d81f71c2627ec98d89f513660c34184822d004627b46e787a51be9373e29c945293db37cc74281012c4209fc6e749b3a63607d40fb89ed13663bdc16f8e9b276308b49d849b393da07dc0f980f703ea07dc765822d0046124c4d9545389261e94766531ba63658746f949fb9c2626c420a842105a619fc0fa841b0ce607dc2af8493004608b41848eaf1d9627b498d89fb1be54c6e15682b11d093b2e76582e105ba3a72765c67f0cf219cc33e8e0505be3852757c1f703e603da709c9b1082a1084169867f03ea106c33981f703e63abc6f38eb11cf23b2c159855f0926008c11683091d1a27b417580f71c0d26c620a842105a619fc0fa867303ee26c47578de71c2639e41598ecb0abe124c011822d1d1a1bb437289d304de51747564ecb9cf20acc0fa81f713ea14e47538493004608b43728e8d097a144c6e1826d13a5384e20a842105a627e24fdcde51bb2378c16e82af13d927e60fa81f713f526c6709841508420b4c0fa81f713620abc15889fb1bc527be0fb81f301ee0b64a2949b19c26105421082d313de19fc0fa867303ee3b2c2af89b113f2040477689fb848e08ac371802293f3105421082d3263527de223846893eb07d40fb89f513ee008a4d8c42103ea106c0fb81f3060e27b44d9802313f226c4b0f89f4936707cc4fd89f71366587e0738e0b0a72376298dc1f503ee274c4ea80229d97105421082d313de07d40fb84932472008c76589d31db21464776ceed04d209fc6e04eed9cee09cc6df4ed99db20a0413a8e769db33a0c1348e989d97105421082d303ee07d4249802313de3b6476586ed0dca0a04134875b1d313b660fb81f524723912765c1f703ea124c4e980229c27105421082d313de07d40fb8df31d36384c011822b1d0a0ab413489d29c27105421082d313de3a6c6f981f703e6124c24a8ecb1db200cc39980651dda3a14156870b04d24a0c70988889ddb1b8c1234e1391264f1412a931b1c2527be0fa81f7045a008c37189ef1be63bb41238e849ddb1b8c3a082ad2c3e3bb4b10827f0eb6147c6e75621855a2752b0fc28113a927be339867f0926157cb0f82af13ee58844f786e32535588637184930a721ea494d8ec8ac3f1b8c249961f056227dc29c82471cf9587e1238de293df1ea46f849ed83ea07dc4f789ed004558761578de2ac3705bc109549f8e8e01e4a4f561986da0912b0bc0b703fd53ce34380b703fe53ccb0156158e2e1c542e356139182234ab08c76f0d01583e117822d060d583634c80a70d01582e344951aac1306540cd8022ac0f162431e85c8abbf0dccaef560585420c32b01c6872afd580622c86b5033a4982affc45903120872afec6b50316087aafdc56b2bf3213448f55f78d6a062c93055f588b2066410e55f392161afaaf8c90b0d8157be10b95ed90fa1b0aaf5c67b0cee182aaf4c2172bcf21f435f55d38c7e574aaf2c76b0a65578e2bf861b0b4d576e21483152bb55786797909d04f641faa3ec6b328f9577e38e824a861f1acc417430b861e106418555dd829a4d72ad1c43b2b45576e14b82b8abb30c84ab955d78afe2322ad8c7fb2b6133f61eb83cb19f957563f2882eaba705342e455d18d1651baae7c45f10615736214832308cd572e34a919eab93033410355c78fa6362aae2c455106a56faae1c74504c157062c8811ea3b708d41ed875123b611f4848555d8d2a10dc2378455106a1abcaae8482ab7f10cc1f68482ab7b01c412f55bb862e0a5c3c095b9816e0ae2adbc317052e093c17755b5852e039c17955b3a706257c1d955b183220ed2a80c6492a0156be35786d2ab5b1d4419090eeab130f6cac455ab8fa64a2aad4c75118b1496e359925aab4f10b411a83db06b15696228832d08fd568e0a58204ab431c6412354f9889a1e6c355852701ce53e2acfc0e729eb0bcca7a856eab071144ac1559d86de1f728edc32123b5566e12d83f2ab331f0c2c95597874201d490855958f264972aadc33501ce556aac9d58d05e5564603a825eab1f1c64122558d910a22baa7dc69129f5562e2a086650d7556261908235056e561e2058354ab0b1a1431486baa3cb03348f25583865a4732ac0c297062e0ae2abfc5270a8155f62bf86190bc955ee45d896aaaf31fbc1c853fd889e4ff24b0c9611035) (ReplayFast.packedGroup 6 0x1c2c44788591dfa530ca4680571c223bdc74c4efd89c2139c9d08ed69df71da438c87889c270124aef49f98ed209cc13f82891d323a0c75e822d0e821c644fc8e1300221be2770c7491cbe1cd4002841508420b3438c87589c2f138470b84e725023b5a70bc4e125023b223a4c005084207d420a81f70e92385c74f9239059a4b2274fc4e127423a7c27a84f309da3b4a74fcdc909ca371a70bc74909c2392c0028421082a385c1668efd09ea13cc2768e9f1bde378c6f58ded00561c5c2a894e3097236b46ed85bb1bb237dc02994a7035a06bc77f4e9f851a105420f87a71d0e3b9c76682ad0e2e1544a7184b91c5e16ec77d837d06a2301a70bc7491c963a7c0fb81f52472392c2798db18f4e3b326d6c421083607dc0f980f7242e0dfa45ac85501051d2672581f503ee385c6de828d1b5a48e445a80270e9236c44a3872700b24a94043885510a647bc9438e41021a1a9c0f480db0f4e36d476686ff094a128c710c57f0a6e52ca707c7a71ccd36c63a48e4b1c2e36c4210841b03ee07cc28192210e8e0c2407b810c9b631e9c77349ef80a6015470792271bfd251e3d38eda8e93385c0fb81f51b5a48e46d88ed31b7a392c45a8027000a1c6414687491366388439187411d2a015c4f780871c1a214c44989469c431bfc3b480270f42388442a91ef27f6128a710c027291a021c7068057060a3a523a4c0051c2e36b46d88ee103ee07d491c87491daa38849d04ee18ed21c64115867908363b8476a84950e7e1be490087f3105d3b864d98ee09da73b144d98ec29b6336f47258e171b5a22d401381f703ea48e4146872700b2021c42992871c82174c6d88ec503ea07cc76988231da2202449f8eb7256e38e26d8cdbd1c96385c6d688b5051a009c39392a500b2021c42992871c821a9c42a91ef0dfe1294251868b0afe14dc086879303d207dc0f980db01ee27bc2b78305120e36c442148b583ee07d491c8e4b051a00143bb8def1bd600b475f8df5136622d46f6872700b24a8c72048b5805a26cc45a8dec9b5b392c6de828d1c2e00143bb8421082a0b343d38f011bde378c6fa802b136637b43938059010e214c9438e41116a4b246f548b580b21c9c6d6828d03d24a9404386a710aa22d48f78dd90ac251da780ce4b0f4e36f41468e171e0246a402c94c11c893c067258f011366399a780cf011d014d7e287855126a316ec25c53198c7e1372981d44f1c7146a6146867f0cf219cc33e931929821e9c02b80531db63a549ff8e0c9e030a34a6087a700ae014c7738e971dee383a77fd44f1bb93bf66e88ebf8f4e392a74fc7a71ba13a2e04e856726bd390e02f93609c370a04a4d4e179c96001421081f5082a07dc70d8e171b8e1c5c91c82cd0f4e47646e84e21800a1c64115876903ea19cc20f867d03ee587429180230e7e012437c88230b9250dc3e44e1980961f7a70bce4b051a184c002842103ea10540fb8813101a201c7109239059a38647218df71d7e3a24a6087a700ae014c77d8e9f1c2e0e8ca004e19851a37e474594c10f4e015c0298efd1d423bdc70c4e43a72a1c5c24981f503ee1e243c686f323513886339867d1d6e3b3c7108ed09c37184c72580050936204c40688071c860a3470d4e438ce619f46e28dd31baa388638a93950f7a56742e44e1b800a392c4038813005a390c70d88dd250e1e9c78093031c423bfc02c8e410c4a0222710ce210e7e1d0c77e530380ae021a780ce4b000a390c3d388070e461c9c3948e211dff3b6c76f88231dc1390e40387a710aa47bc37f8efe9c8301642674e218c2619e433e81f724023884750860b1dfa37e4a5f948d1c31388626f8e211046517471f4e21a8ba390a70dc28d005a1bfc46d84a5260616547278001010e06b470d805703e23a7c9a88e209c3707c40f98001010e06b40db80591c36565c0b0836f1c81386e71491ed1c353bfe016932b0946129429a85952c423bec77f88231e01588638a9395270e3bf2b0fc7692561587624984950a45531e38b9196a8bb06dc000543ba87624faa29c6e70f15513e0fa81f30bf2068aa1bc421082a4c1c3c8934f847a0b329a5c05900ae01547548e8d23da38da98dc28f050e3a94a338e78a53b1c5c28791978aa212f2715c059050638aa74dc2771c5707040444db983ea07dc9a54ca98e1a513a64ed4c7046d31ee38e9618800b392c0028e629367140c9d049b180aa06bc04140059362105421082d31366001463d8e9b012a19f43398041007a172433f855f1b720ac48cb853919524a747158c9d274238a294ec59d1cb5465e02087a90ebe3b22776c09d0171327633f86730936138c2af8c9c9d3700146de4c7b882a108416989b1136600146de8db900823944339867f0082157c01e82b10a7231ec29c86730cfe157c28e93a1193a38a4272944d1c5931ee28e93a1193a31ec6f9ce5509ca397a63dc041007e00f48cb81f1166e1054339841f0cfa0df42e78c7b027232a26dccdb9008200fc01e931b0f5237c46f987350a3e46526f9cddb1bc637ac20a8673083e19f46fb837d0b9e37ca002c0051bbd22d602c81f703e603dc1828de504e61ccc4f74005800a22363d48e5e800b22d413f8705286e223c42c89b3136200940fb81f324560014a61948d00b2015c7068e9b1d290016002873509c2223427384eb1dda4ba47624eed8ce6)))) (q (q (ReplayFast.packedGroup 6 0x1da43c385350aa202e470b885f2ac513362b995df13ca107c6e5800500e21c640048247054e36ec124836b00ea01447078ea91c0e13347118de71c6e02742b38029035e3ac4042876910aa217c9fd80b8883f107c75682871cf1107e146827f1d0503ae3b48573083e19f44f287411b764934266828d04fe3b5c7088e3d1d06123402c87191b9600146f880190012009c04e92b10492091c1b5836d054e38b43e481af021e4e7c16c80eb10ca219c42f883d11d6215c77686d925fa021429a8ec909c248c2266c5731b76383c71b8ea91d5a4d2c14387271cf2133438c8dcb11de00146f3885b0012009c042931b035e388a6ddcdbb051e0a347524dbb9b763ab22b9d3410ae5278e7458e8c8ae74cdc39d87350e1a510c6de89e30dce374c3af8679280615cc3c34dd3a88636f499b873b1d69278e6e989e31d19374e13982771d49372e02294849b8f108420d939f2aa64cd2250ce6309421c34997867908365892250ce631c9e510c2508ddf0e320b14b0c8dc71c1237346e5880d1ba5382672f827b1c91371e7318ddf094250dc0048dc69bbf510c6de8e4f0942510c6df8e7b1c6638247718e8900f23b5c27580712c463a0c01581b7287a58846ef4e899c9e1284a218dbf1cf638cc7048e8300563b8c0db80550cf219f499a8ef30c163a24429808509c213ac4af8ed69d134a1c98b91ff1dad39ee0fa86790cfa07cc03a9215074247b430381aa9c4b20347444e09850e3912250d44309423824a598e7a9c133714a5f8dcc8943510c7279437058a0124012804d020636f470480531c4a3b8c75e8ec91c5a13c40e0808510b623942508e918a6a1e32712c0531bea0a3c7128eb71d7606f499e88da9b833a446e68dc104f23712704ce11051e3822b12d3df1065568638693df1cef4cbc4194dc792da371a6dfce771b7e3732acec7fb077539a6ace8dbc9c9f5894aef95a10e320b14a268e5f04f60a3c7248e4f266a586473688011cd15686ad095deac4b577c00494372b41588e70882871c0558863a082ff266138ce71e82871c65577ea218dbcab2f393c1478e5e9d23565c74855a1a89a567672282871cbd39ee75e82871cf552ce14794b29cef39dc74c826d1d0539de13d82871ced3a4675e827b1d2136fe6e0826f1b7d565e14782771d3152fe142828f1b7d52ce6e682831d05526e0c881e0a90b1c641658246a8ef03e407f8004a8cb00fca1b49d783ea07dc4eb545d8bbe33baa27c73d0f41510e083810b000a0244035875f1ba950de16295a0a803237c9c953b58e3a52129b0c2d9112609529a8c27305ba06d41c394c9255e094a9a3c88b24ed282e38d8a0aa5fb139c26652ad83ea07dc1168079004548e63858039232f4ab494145098e261422431c26d010d1b5e03a83a104bd03a611488631126095412980e90dae05cc41c4ee78c9a190c26b4db99b72488276cc00901ed1d2676d8e3f1d3a1d247734eb59d6a09cc7514ec5a30e11a2707cead09da3aa26fac4f309ea3b126f9c0792885378e45188d49bbf3a1c1438eee9bb3106c33c88309bab392c72f82751c9127964f28e8d051a3a624f2c27304f63ab24f1c2891d21264639f93308a6f14dc464494d89d625323a4c1b70bae533a002c0050e92274c4c849df80721c2c6fa94cc93af1b8c372802293a71c5c0208513232d26469a392390e92392c210841513c608ac11682cd1db2274c6ea8991055a04041168de50836583c6ec82dd13ad26460f889910dda08ac6f180b713ca15d491093b513bd278e9a8841508421d244f1803f059a00f401293472472392c9b08ddf1ca238741568e1b111e238c97e8e5b0a3a30346f993a11c1d4d8601f8e44a6a31d244f1803f268e392c1408e4493c74d1c72581f703ea008c4f1828b0dc61d240028421082a4d8428e9351059a393c2448e5b101a39a29b0c27505020a2c9b08098a76b139473f53619b7239147248e4f04920fa499049e3892a48e4002936113c64e566f98e50a6c31bc437185750f0d4d4637886e30aea1e2a9a3ce5f24731d248f0c51f0ebd37d68f084a29bd71e9c6fa4dd59baa37aa90bc73b243146a673b82dd1c053abe210841b1d5d37561568e7c9ba30d3c6034dc9810e4abc98449f980ae4d1c98447498e9227e472f4dc78cf2106c99a88329b770a2475e4a0b8a1e4d424fcc9f91c96001421084150e1a46a41668a0b0eb237440fb81f52472108420d873b0e721cdc6dc8dc10612012416f944d1b7637546e48dc70cf219cc33e8dcb0c0e17242ce85d519e5282e20a842123520b34002870d13f2392c20d9217061a4ddc505851b276a1d6c7658739183a09cc7454a0b93f2106c33c8a0b182f1cdc4194a0ba6ee392c90b842113f2106c18681f703ea10548d482cd247249f411580050e1a07c4339867d288e098c7658a0b004608f402485c91d1609cc02b8b1f182e021c61188530272224c71794651bf93a2e6f28e9d1d2a3a2c7024a0b9d96276450582731d3a3a542b38e04a56f498c8bc4eaf86123aba93ec027005a37aa90bc0050e1a27e40fb8421083607cc07b9327061146a60028eff8e1a1e343c486e71dfd3c0693e80b89dff15d43ad49f9800a4f7c4fc4ed59daa13ac2738ec49dab3b0c2788ed49dfb00ac0138de29dc31c3494049f9800a3b8496487491c9637c46e68ec9004e27e477d8e83299a) (q (ReplayFast.packedGroup 6 0x164075808710a6224c7258e6302ee1c3433993270a5519ce02c808710a64a1c449800500e201bc33984cf0db24c2471a851b0bae3a5a36cc00500e201bc261851b0e9119ce39587331d39128673181771dc20164075808710a6224c725870d09424dd4295c4c313c63b2ca6244a180b2021c4298893000a01c473393091c910b8e28894c681ab392c0bb80d50e760b8a06ac4a1071600240028e6302ee1c3407580d5001200140238e931d2a139c0128e9d1d5e1cac6e38e0489430e2c0048005008e05dc0758e63049a015c2508ed50a563abc765867310a6224c98482550e663b6a339c025010d14ae00480050e1a0352250ce63094205da06ac76901a9128600480050e1a156465486e7018e1e2a06ac78701aa1e221c5c1770e720b8e99b8e6283d31ce4386944682ff2224436817e82ef01f40758e63084207c420d817703d213849a488671cbe13b42798df50ab23b0c1718009004a010c0228e9f1c4e39f47668dad061a1c04705805305c22c7c1c5808313f221544298e93245e21b43a3895f23fa08e491385d30702049c0bf8e38871706b40d7930285c712540758e6303e207dc95680d91d2603f415382cb0e52382c73e89450056250c49841e99cbe05dc731838b03d200b40158673094107a61c581771cc614ac171886503d2398c2ac8495098603ac9568ef7008e010c0228e0b1d4e389c73e80531da6021c0de8855294e48bc4a38ece85c705dc1c5852b092a0b8c95680471b623a9a171c177071614ac0758e630ce63a9c74986d900ae0b8c04346738e2e51e2171cea71d96215a0f4ce630ab202b407581e903e207dc004805100f201cc06c82cb11d639f40438db31d260b8c705452b871605dc0758e63084207c420d81f70ce614ac004805100e60c1c2ac899101b20a9c1658087247239e48d488568a5719cc1c581771cc614ac432c4210836264407e83068a5719cc1c5849502ee03ac210841b061214ac7468eb100ae236c0218e23296a3aac2818dad10ca307246dce630ab203ac0fa81f103ee008c06c822b054e48e473c452b8db23b2c2958053010e215e42988932812215a36cc0db0a571e9c295467382ee0e2c24a92ad008a010c03c80eb1cc619cc7118e1f0f4e15647178ef71bfa014c91c82a70f1919ce075838b092a4ab40bb804500f2398c339885523de48bc2ac93cb11b61b640758e6313663a04774894792621c54153808c8db3108420d80fd061a37ca339c74700f2021c0008053037a27bc77b8ebf0a5719fc33c86730cfa03f470a44cd826608e2250cdcb1cf90e2e0bb838b09420094016802b0052398c0f881f70ab203641658e7d1c3e1c5c260929d0b8a389474044a1899a398c295855901d601640438855245e47bc7318769015a07c40fb80d9054e0b2c49884a11cfa1c5c3c3452b81d6398c0f881f70ab203f406c8e0d054e0b2c0298e7f010e222c49844cd9cc61da40638559008a010c02380ad01d607cc2668855010e000402c805700aa06b47618e291cfe3a5471d86ff286a373c75c44cd81d6398c91784cd1c4e39f438082390f160d4438a8ece899b47bc73184a11c524f2c76e87150f15128637f848b01d607a402c8727010e4a944299287099e14ac40f88211b5e089c41d438b82ee12842668947015a03ac73181e903e207dc02c8727254a021c42a885323de48bc94384cf0f4e36d436c852b1d9a0e2c2ae8931054e0362295c6a70dfe14ac25146d99b6a1a9c05681e9008e01147668e870dfe518c295c52728e113367318025005a00ac3d3838b83e207dc766838b1d0d12860bb80eb1cc607c40fb80fd1ba60094016802b1d4e39e41c5c55d059603620bbc005099a01c41c5817710ae3a320bbc0eb000a1334038838b1cc61b642508db702ee009c6f58de682ef1ca4002805101d6021c4298893281205dc16f8ea90f364a920bbc00500a203ac394808710a6224c12b928710aa01c403780db0012398c0f48edb1c7e36d43a4848d254a133c35385db02ee4a742958ecc9b6f00140288ead1be23a6477780271b911286002800909410e2e36c80050012398c1c584a19c0e380c2508ed6871713347318769000a01bc03886d900a203ac1c58db71bda3a5471d8027010e214c449940925e20b64a278ede9b6f03ac00280510db21334038806f1cc61da41c580091b6e37744118dfa9b6f1c9c06d80eb004e021c952885510a6224c9438e310e4e133c353848d1cc61da43c980eb03d224fc9c885db1bca502499282d902ee513c6db8eeb0a564a747684de59d42208c751438b9dae37c474c8e3d004e1ccc1c580871de6214c9b0944e9bbb37c46ee8de51bf213b41c544a189c213cc2508ec29c231da42a887869c1f1bfc2514e098e662512703d2b5000a00247078e031dae13cc76192c9128d380e27684eb09ce3b8c94e8ec89bbf380c9b78e869ba7383c7548e071d5a3ac43928dc78ace4a924f2c7fb0c2123ae27d94c690cf3ab42798ea690cb0bac70348579d321e9c74e46d9800a01cc266c07d021912862a89230883f1cfc3d040eb9cc612842b995df13ca107c6e5800500f215ccaef841f0e32372c0028009048e0a9c6dd824906d62794038807500a2108433c841b0cfa13341468ed71c5a37c471e8e11005206bc36c80eb1b8e0c3477786111de60b84a2e46d9813a3b5c38c85671dde) (ReplayFast.packedGroup 6 0x36f2a31c75925361cdc416545d8e9e1ec2a2dc5930d015156a2a828304ee3faaa2acf0f04d63c32a23d44704f209dc78d5447a00e0a3c7875443a0a2414c3d1904ea1c7093c8715441850a3faaa1ac5932c215096aaa95c31059507603593eea8370c341838741283301ac99050e3879e4002870d0e321be1e8c8704edf88be3b7a8d5c61b235550260b68390a80b05a493041598d320562a01d5c323fa097c03a860ca7f73ccc1378f76a7d7110c1e48468a7d305b47e242ed85da102c1c653d5906e40ca9d2d3a51aad4f3e3fd88328eeb233c236467f8cfe1dd29e5c15306f54f1e1f4949aa3531e7c92a4edf8f3e1e7476f48db9bc6576a0c4c45b07d20ce40c488db076a1d148d453c58ea24062883c4610d6e441a9e0c41905a94eb69348da2a74b31bc1278cf8a7371e4c3f28ea0a6ff074c93053758e9e1eca9b0d20b0c194d7e0c784d30c194d6629384c510ad4d46337867b0abd4d2e1188ee0a6831a0c8cf5339853e108a74ec1872759035e06b8e9ca66b118406d93cea65b0604aa852ed8c7e1624976532b83ea0cec8d1531b8c8a079298bc837263d46a646d81892352098a982c8a310f14c0e48088d6a5fb01d413152f18d6e4662975c69d0d014b7e3ed8378a5a7050c0aa8022a56b1f6c1bd52b187c20f2c61e52ada37211aa93ec44707c63b144f75259a30e085a927c3e107c62aaa8ffc769059d46a6038938ca20f252c03893cea20b1b749ac4efd82e2071277bc423053e1e8276ac41d0826108476a4a99960605f454c4ef3827e008a6a9d2612366069a5eccad91aa605bc5ec4eef867a1f22775c37706f201241234ee992a62352771d06b20de1e8c8314ee18676008a76fc4392346471c19e86f89dbb49a422695929d3b1a6c10647f98ff23a7276dc3091da20c3276bc52d0a5e0a923e1d2550d021d0c3e185fd0ffd3b568e393eb08453b4e022941e9da301c49904ecfa37211b21adc42306b60b32766c33d08453b2e37086dd0ffd395672a837c9d93108c8e3829f0df13a9621c8ea49d8701d44a54ebf9d8a49aa75ed18708c93aee21c835b28813ae600d81a69d6f513c98f4eb580d6097a758c40b05dd3abe05282a49d534c7ca27926e9d4f08f41684ea5859e3a8e1ad84229d431adc230883282b305641064e9f8f3e1be274ec7f50df136de34c8db69d371e4c3d84e9987c230ca74bc29f28b53a5635482169d27111c10b4e8d8f264952745c8d908d53a2622c84229d0f0f8c2344e8382d255e26fbc43b1bed3a060be8e7f8d52085273ec43902b2035c1064e7b8ea2418a73cc3df08d9395620e82d49c9f0d8416a4e4586660de271fc43b08dd38f613f94c29c7736ccab8439589ca0e5271cc05726a136b60818dac9c6f07c4b064e35886253ca719c0571d3538ae2758e2a9c5f0a04a604e2d89de52d2714c0392835389e02e94549c4b114c4aa49478d42251a285c7090a15388e02c92fc9c3f116cad84e178b12574a70ac6a92c3526c601489b09c1b10bca8d4e0b89ea5012703c03928312bae01b941c904304649ea481f8c662baa0f7c05d278904460f781108ecf20843b345878922161a3ddc81f0f7538162188dda9c0700e4a314dff80ca53126fec4f1265537ee01b93ca9bf310f4a744df78d3254426fac077291137c613a924e927f1254975406380c624fa6f7c453205d202688388011012201c8824ded886e082236cc71b0db137ae24a92ac9bd314649e0495f80f2257a6f3c04d25a5379622995f69bbf1a1c3604dddab0e0ad26edc68f2c2d374e347939b2c2d373e34784692372585a6e4c689085e18d435f890b2c1536e69189349059936de237820b013e48226dac6af25bd36ce06595a29b630334aee4daf82da45ca6c6c83724dd32a635086890d7d2c7e92c821493f310ec10449ef8d5205bc10a49e38c421b0a4aac32f0909251e30a91aa928b149c345866a91b7062422c83b090cf0c24186809f2a55156e34d820a8a97152c2ad868090cb1c54b0f4395805a1bfc39383950112215442991ef250e129430c8e40872b1c9c01686ff0c6218949d284a487270e54201839290af1a9c2bf95fb0bc5080e021820326724cb23a4c05728111b6602593e88cf314649bf467380721c2c25245c58c6e18d43128d8c8a571c54982450b86a208e2250c71726bd0dce03780f681ab03546de837300ce51da1b9ce6306e61284285806d13a6394472d84e31ca912861b980eb0a16108433c841b0cfa07cc036809100d601a404783070c1230749e384a08a17041c00244a19c6e38d416e8dfe86e70dcc295806d0a1612846dc452b81aa36f42e2852b289a398c210841b13a6041c002806b00ce0c1c36c86731c951b660338e008ce701ac9ca94251c911716a268e5e8a5714741b944a1801200ec002438b80ca25521b9c0d51b7905de01c870b2505035673180d506e60e2c0bb84a105c63b52250d44d02ed0dce73181770e1a0dcc39c944686e7395406a817703ea07c42508027005214ac93e8efd1bb61454a348def1bd217140b283730ce517160bb852b0942009c0148ddb24fa14546f78efd28d237a42e28673902237da295c4a1005639146e58e628943016406a817701d6398c0f881f7094214ac171855901fa036415382cb010e214c9438ddf2472382c9b78ecc8a57398c9ef81768943398c0bb93df0942))) (q (ReplayFast.packedGroup 6 0x1c5c25c56d7adae0f841e58b96ae03053c02756ff800a1a029edc42b08522cfa57ec63515f9496643e8214a1331a94af382149d47111c92c4afd8c3e18a457e436586ca3a8a83dc33927b541e635086be9e53077c1b581e49e4b41ec83c8f2904de0a1c7925079a0f60a3c13c8f249e533ca413d9078a0f741ec84c826b05063c9284cd0b104da3d4a83dd09120fa09dc7964f2ba1323cac13782871e713cae795827b20f5426684c8f6b04da42dab7ec6350c662a92b7dc71b0fb55be621c8047009639527a1c41d08260df279acf43214e42a41478f349e875be47a582791e855be613d827721895bde30f86291ae51dd68c28774adeb1ba42c956f380de01c4a5956f18d0e2fc2b77c42914015bb6918836d0b995bae3438d68add315fc65c56e7887607c4770d1c71dc2108ab72c2e105ba402ab71c6e90dba1f6aa44c22b0462522254ac6350c522a52b70c62917f9156e066855aa9131bdc3729488adbf1a9422396dd8d8221f410b56db887607c43778eaf1d992b8631a8ae0adb33b1410b56d797320f3c5e956d5888a56c45d756d38c6618a46ad56d18d0e1a146cb4bef8c522fba570c62915c15b3e30f8ab4abd31a9422395e88f7b0de43de92dfab0e4b7ab66c63510353ae60098eb8ad971bd437587fead931a646fc56c7802a00240b242198d5205f410c51b99c0a46e4ad847e18dea1b8c3f04ddb816e1e046ed495588aa10d44aa56c585a60124a9d56c380ea1822b60c3eb090d5afe11a8321211d592e3e9964aa1ef1e44b4390f6ad7b0f848644bd9a5b6537c1024a9995322f62901c437240550262259408ad771d249578e0aad731c743ee5687ad0e34da70bc6991c2d5ade044888b25052ffe34c820a95332ffc54c56b58d321722b59c0d102920812b58c3a507e15abe1a18422aab31accae747c58f8a0d0aa9bc44b2ab13ac612783cf1d6254dab56c25f1d6a01d40ee569f8d360524b4f40d7887a035a108c16d04215aae0b492ccad531d7c8314b87825a2e1ab53c6b525fd5a96a77958f25b6379cb51d4df2c7d5a8611a8fec86af109c1ab569f81a6081ab4ecf491e9613a47a3569b82660d5ab3fc8b72cfd578e09995e2a81322044609408ad330a5c216840ca7cb10dc9f25409866a0f0ca0456979b361e0465f5695acb6584c1c95693866a110cb2d9613071d5a4649783bf2c26596ab47c3d708d95a3616687690e321e1ab25c42f2c95407680d901d0f464062b25d64b2cb95a2e3f7861910315a261e18390ad0f1f4c6d44efd8c4a3bf23e0c7c10fb95a16217812d11723832b41c7fb26015a063e3859106854c16b4093051a255a061eb83c51a8159fe090835286ab0cd41aa564f866a0efcb274b8782662e1ab3ec3d529863832b25c1392c954bee24692faacf705bc0e253cf88b64f3ab3cc7cf0fa21b6ab3bc1390fa60d5ab3ac79b0add4c161e58d04844b11641124ddbab024c146ed5625883a589297dc06525f637fa108c44b117a46141c68211049a036c1835593ab2621dab39c3d708d10c0e21180a586060292b38d26f263e45dca27566f824e04d4423566d8e320bd2b35c25b060d59a614d91c5059e011602296678e26092217ac03f04910bc617a840505e15996259963eacc71c3c3ac86e90fb9598638982d0acbf1cec768565d885e1a3409c81fcacb7110c23456598eee0b3a740c44b1d01595e36e87dcacab570caaa8832aca721d40fe5651850e4442a09c04d282522e643b88b906a555660be86a90722556410a564f88ca46c41aa564d8e1e1f72b25d1dd06ad592616982cf008a50ba927d24f2055591e022804306e9591638b85229d3f1e7474f56438012057a902c4b502b64812b20c3a51d4158fe34b855f0cf6173ab1dc43b2c7558f6b13803f06e958ee0a594ad2b4558e63748758ac6f1e348354f4184f23d02b1ad4632c671c4c387837a97ff05c40b68bfeac631bbc37387feac5f18f42c4962d89524812462c8c512d558964119624ac5708bc1168308ac531acc419562786ea561c123562586020ecab11c5890c7a1a5c25485c6ac371b9c3c441998332064c0115619ac1a585e03a8306ac1b0c3418395fb8e824c82aefc697246d524678d8f0f04de3c32052c0a52921576e3188da491b7236cad855098fde5422ae9c5910d0156c6214846aab2f2204ac9c871038952b6ac394ad06e9561e1ba871d06f13a2619c8e88aaf30a5ca954eeb86ee1c647754ed79dae108aab8d3050571558e03781a0856b0a5c15a55538d4e47cc48c856f0cce1792aa7c4532315089635a819d044954ae3cd8edcaa371fbc2bf861902fa1792a88c3391c3d53ce98282b4a9d30a148544f259e6e3c941428f3aa98f19b42e44c17a88e3c4c800827b20551cd639a8c16a98746e423450898fde15fc58fc6a9163d41de34694c29e4f3c9c844954f1e953c9e793827b050e41da40bc8170b3e206aa62c68d0856530e09781fca49f09bc800406780ce01ac1834ae5a49e312c1f28ae4a983545c24054bf8ea243ba793cf2704de3cd256cc3cf07ca2b62a5ac289051a09cc8584dc59eee0a047994dbb9b7637346e1828b1b8952ce19c83b0a94f4984037918a9f2b3ffc7ca82eb203951de21c9476a9131f6c1bb4e77a53639daa42c24f079e429aa3cc41d05994fee9fd8f409cfb1a6473e5477847e1c3c1bb5471ab2e) (q (ReplayFast.packedGroup 6 0x4134be084e520c55fb670297eb92161b0abf4c37d03b20ddabf3cf2304da403abbfc2351fed0d3e82a9029069e3fcaa2ad4552efd298e51d97e70c52298abf3c495092618d430f898d14d6385c0a990b7031606444d78169139e28b42159173230e5e22bd2c1f12f49477e19491deafcb398c8d757e18af25f82bf1c8352b5d5f863ae8a44afbf1ab430457dd8f0e0b42bedc6b30c11529622994a48f1715643c557d987da4af2950c45125411d763ae97db09d25f6424997c120715f6ebec8495092640d2becc75d09c613bc24a97c1208d5f5e34a86d2af431c14bd057d5855e05dabe9c0f905a11d7624a904509c21bac371875d0926413c2729036a23b433427390d6a237446c27584f509e24472be8c6b30d013d7627184e91eb95f3e53187d314413d962778f64af9b40dc82284e71e314966352844b24b15f2e197847eaf9311748c557a58d2a5e92be3c6cf0d015f1600c80112f515f0e0978fb0af83138437586e30ead5c961f49724af7f159c3d557bd865a4602bddc79b23870c6c8e157b990ee24542d257b787c64a32bdac43309095ece37586e30eb1296e30f8a5aaf4b1abc8d757398da239ccb5bc6c70d9646ba46fc6ff09e6237c999439d8e0a5ada1cbc39d072d531e3b4876d0619514e36e9452965304cc0968b28964330c4590812f153d4dee035937aa8770154a1d53c991264a1c9e48256a32f01640159196a87700ac0da8283011142de2c494c72a7140fe02a943a8bb342dcb9c45d78e065e922eac5d51f92176482545d58bae17547e94fafa07e3ebc2cd8fb6a07f167c2ce903eaf631724aab85caa52b043c94a57af8ea21d3c62b57ad80721292bd5c93722f15ea60ed809891bf237cbc0545184e6015ca289780af4b00ccbd257a780b200a40dd8088a8cf0124a3352fb84524bea69cc6ff09e64cca67eccfd1a720f1468445f58bea4aeabd2c5390945523e279948eaf4717e4a6949438e6609a40f7894302ed5e861579282af3f004c299579da4ae1a02bcdc6cb28fd5e6638d9188af2f057cadf8164af2b10dc10257938e320b248ec57918e260b1412251b5a9220a1c13d8feaa34b46d4aa191a4af1f04bcac99076af1b111418e846b07fa0bcabc5c4470d4a499aabcc0e72af15e261e5965aaf0f1ac42299260af0b05b493583c32b2d5e0e016870309495ade157827f2d6d3bde21c91a31ded1746034803d0ba1225e91794609117222ca30486183de3bb4430889690c700ac431578180ae09cc0434ed385863b4a95dc73325755dfe7f7900104da3c4abbec03904755deea8287a0a55b4ab48ba57798d2e157abbbc95f07615dd67a284e31e8d2ffe21b8bfeaee719ec33885c6ae6710ccb998480aee35dc47978f5504d63cf2bb8d771050609dc83f5771a12609b4859576f8d2e171ab21c0152c85530621a94c0aedb033c19782d0aed71e0460a57698c6a1b0abb3d39d0d7958560b6844b21314626348863b23114e26b0a93890f0d4aae70692ab13dd5d9619195b0aec71d441e7881caa5f0ce41f4952eaec31ebcbafc95312755d76234975ba4c61b0abacc3bf08cd24864908968aeaf1ce426b57558722206c3d383fb08cd59ce2139672aa4b039ca9257538d42187c35f552b81ce54aaba8c42f03f95d3e0389246a16f42dc27984ed2195528e130825f0dba528aba6c243048a002436e9320aa371aa4a8d439580b20e526d6d4bb1b5938ae0158e2aae8f10acba3421988960862996c1412659142e01a850a9c4b10d4712560b885e582ab15c42101aa1ddc20a82d2869300d41a44867ac56219a6eec42d1bb903a602d80e8ab1310b4ac45541887a550261dc16918754eae03793aa9ba710c46e955b380ee56caba0c42b2e815cf62fc973cad9f18d4b67574b8d1226baba4c43103fd5d1e2188c9aae0308f4b8057458026002406c57439c0a3212ba0d4c303fd509e09f9426ae7f111c4f747c9867a1f5c3e44965888e2592b9ec07709b9496692c86c0ae7724dc36056f9a42a181a85bd0cf09ce43627b5d6f909753d6e88d8f5a9ec710ac9334f5b9eb63d8c7b54f39a16e3dac13a8f38ae733d2c7a284e51e8d5cde33d86710b955cd621881fcae67105c2078376ae63498c236572b84565caab97c68718bd4af621992bc86771a245b94147801a0cec0a3962682b310ec0ac53cd8b1a4f32927cf11203209ec7ff4f37867a493a744c1f31d11373e2188dce9e6b3cdc79a572d885607fa88dd11b2246139c89a572b845e0b3a7b1c4e51ec5446e27684f322355ca63428a62ae4f1ddc06a54278b22509ab92c19129655c8e91884b9107e1c6c1bd57218e1e1c4c1bb50b784e60a3485b571f8d0a35dab8ed1872b612dde34486870d0a2ddab7cc04d2df12fee30f862917f552d6343868514913d4e218831f1ba53cdea5a8f5304ea0a2c79b4f53a96a3cec1388f52ae3717242e587d909795c669ed89f6ae2f05a484c42138d4a213c1095715ac8e03626aec6331ab95c4e3198d8eae232e9c7028b0eae1f0324011570d8672116c1d853cd86764f32a13c33b284d579e35295e704255c2e223846aae0b4e7cb8283f4addb0dacb7652c18d121a1c5bd524f8fae4b022dbd24f1fdd16be2db85aea7073a84230938324c13b2621c8ec8ae131a243428b889de7010c779570790ea3812b82c45b1065546621c9518ae07) (ReplayFast.packedGroup 6 0x10c483b435d87ce5162125c35d049607c423a86f10dd61b8c010801900220074085832d0212091c3ac82a527625e540b189eb1e4a11c49a9435dafde29cc1ae91e5309e092c37186f50fb61bc43c48475131a419c3c791812f9d0d7621b81f1092e1bc401086f5003a114cbf8983d0d6e3a849e882a524e603f421183a52f2a0d741a1478fae52008400c81a12fb628b4b0a89ce84971a6424984990496606c2e3424b8d3247946fb91e301fa0424bf484e1309e0044371824b020e1bc43c7851b092e125482d8f1d20ca3e6c7fb904920360a04392802b1b8d42c69fd826d050e42fa853d7e71ff93cce14782851e6525be4b790a704fa0a0413490b0a14f429c13594e8a71f1b8c37a84932fe9296e3148a5a9b7f3e247fc82b320c9288624b8ea10d6e600a23aca211b7e11f423a847b021660344f54dbf80320084008801d14420cb49d8810b0dc6091c22a946313d6008437a8f251b7e0fac1f68343271d20b622a882c944360ec2ba8097309e1bc437187890022091c37a97b32c3a192c4f587db2f4a2814190908b046a2882c1dca450dc61bac3ad86f10f12125c4f5875320ba416c3d29018afd35fbc2bd57a588665e94bf458098c6a1afabffc43727f95fbe24b925ca71f11c423b832d30753cee13f826905023cea8d5d38f2355429e853826f21895f261f591ceaf8b3af4b9f57a5882e47329fcc43327f1480e2498499029a60228d7d7eb2c15392e7b092031ed11d7607a97c8892f392c3ae8011003a46bcbd284970aee03628d7d7c5235e392c3ae861314e61b0c4a088d91476273c50297e5888e5d92901c4e51eed46bebf791af2ffe392c3ae86f10dd6480c359864f0f42146cc1f5203afde480c8d797ff1c961bc437586e32fca15d43d08757307f0cb4c1f51afaffe1d7436586f10d5e613224bc6af0d961bc43718789092e124c8d7855f309e398abffce4b24065fbc41388352ffe5f9637886e30f121a74c2797e4afff20d4bf7875d2ffe15d432c57ff8aea392cbf797ff106a209c411875d0dd61b8c24a84990eae193c30881d303a21bc437586e30022155c3d0832d257a043412583051e4a27aabffc6f1106a209c3ae86eb235e15d420a864f2ffe1962bf7d2031c961d7437886eb0dc6125c249984b2fde20d43c497c530a246bc731984f0aea157c3ab8109111961464d786970d0629cc3098a05149e273c35297070d75613e5028781149d5de624b84932ef15fbe72592030eba184cc2786910d2e5fbc539584fb0961bc4c26c6eb235e1e8420a950eb0971d7437886eb0dc61bd424984990cda209c3d0984b065a560c24387dd03b2173ac25c6af14e61acc9018e4b0eba184c32b85752fdd5ffe3d086b30eba125424c950f2b4a208cbff5203af4a1d7437886eb0f42480cc11857b0a3610dcad281f11c961bac00c984b06020e5c990584b80221b8c123832d30934a144f552038de21bac3d0832d104e480ac1fca052b5a27aa725ce4b0de21bac3d0845f1bf210f40f886f10dc61a6c3c3832b3095392e37886eb1c960cac3d04e4b8de21bacc1f8e4aaf8b1bc4375983e9c971bc437597c50f42117cc248a730aea392cc26584b85361bac37180190022612ac26c6f10dc6273c3c3984d147626bcc1c832513d5613614d86eb0dc60064008843530970b4c16780fd282a0c1abe2d8490dd61b8c3ab875d2f8a20dcbe08a44af8b1254249843508aa11fc522874f2072411cbe297fc9c97006400280cf0eba15ec28d888d81aa22347255849ae721d72c23c64329a24c2abb0d7610d855fbebf789aeb08b0c8cc1c584388620ac40ff4ddb8862376a71ac7811c694a8619492a0afe310dc23f475d8eba29142ba97f0afef05a492c57f1afe2125482286f10dd61e84bf0983d0af6008400c849920b2208c41390570c0e5fdcc2081a31f96177c53557f1afc21bac2bd86e32fe25f8453984950042006424c9841020226149e886b30c0e18243fd81a0b083025c2bd583f8f4260f607a93d08d7b1a2435e49bfae7e461c4fb49b5936a0c744df583b8de200742428423065e0a92b57c2a52d5d60e6344842b2f155f0624997c1208560de52c9269142560d63448685134960ceaa99831926a1aeac17c4c50ad160ae270982ab05b0c7cad8582b8cb21d72c14d26308d15c1eb83893693cb1acc24a849913c9609e24a849914d628b435989e583222792c01d199300560963c98568afb7125424c86132fb62bf24e3c6a30d4a271a35ec6bd1216582ac11c1f10d3646bac10c6970b9d607e22d86b724c24c7c1d2848689070f9c241581d90fa5da24c2c6350c3e2612c0dc6e30dea1f746fb87dab0331d448b058178d2e054c2e751ad8d1a1f4c8d65549acba55242d3581586860c0a76ec0e71db9604e0668158b0231ddc2af580f86363c9ac06c6eb0dc6006400895a508fe098c1978759048e3c92c05c36f0b915ad624984992d694fe61f393f89faf3f5c13f8fdab0131a642e758078d6618421bcc43306f160163d08ea0a68b008400c83a52689600e37586f50ffe600623095f6afff074c30855c98d365722bfec4e71e3554de19a83c50fde54dabfdd08d210209cc79857f988660fb4adf8487082e0cbcb1357f78dd61b8cbf8c49509265fc2bfac7dd0b995fce04b81e6afe31d64291437986720f9c1bc57ef949e5fb450257c1892a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a760088e9c9d3f004474f4edf80223b7a76ac0111da91fe600887f89b6f00446db48678022219a903c0112c3d21960088864a4070044b0451e38022481a880c01124110b9e00882e6a0df0044ab64e3b802238ea81fc0112755183e008860e9f43004495f46f980221be2011c0110045020e02a81b50105390e3948057050600ac72182571f420f440444fa18e02503c42a4e4380ae1c04141802b112a2264917885904720f740444b29a4421b9c2994b21805a139c81f4aa3a4560024a224a9f8ebe411a539c06d274d298e024941694b75004a574a4f83a6143c50593790a9e15142f74a3b94763c5c2718f14947713c42759034944b128cae884a4944316f40e693f4942716f491f4a07808212ea4f9d3ef076a097a4f2c02b00aa02224ecd4f10c11275669187811905273e03581d6938f1ceca0c49c38d463722431c05710c526fe3a3973c9377571c68d49b7822e46cc207846e936b0f544df499b8b1218ec2e349998022115c14d8339234e4cac0fb962b2c8e008cb79966a932b1154b144993802202fcb87498f8022031488047e19f8e3c4c0d78fac8dc71b8c55183d7153d1b8e1ee83e3185512665948b20892f004438c961e8007390c00192a4892b00349794493a49e124c78d8273200d124e14682751e1d0e3e1e9831f08d9004651089cf149e29cc51d84471336124c0088689085657a423480db07c20e3c24a976513a9125624b956f13b10e3e51d8a4f14e6266c00ec689088e1a94215831d24c9004600884931336293c5398a3b2fca264c00e974b2bd100760088a21092e036cab7898f1329004600886e3071e19b48cf8a4f0fc2007441b97cf20e50e3e1c78a4f003a125c41b89c68927293c539899b2eb50e3e2498a3b07960e3a249c99b149e29cc3598011092618fc4cc84950d4a1afc4a088d9092e28ecaf480db13ca289407397e5140e55bc4f9438f8d660044249863f133212544db816914261f944cd8a4f14e61a9435f894111b224e44258935117a28ec22385d308d211b440d83fb09320e3cc1344998626266c5278a730d660044249863f1332125424b8a3b2bd2036c126827505ba0c2c4ec44958022124c32286b313ca266c5278a73144228ec00e8497138626ec3a783cb0d8624e44a0884b11b2206c23687e524aa26d2249c6b3002227944cd8a4f14e6288451d84950932181c30487e502d2124c4cc89b71376110c1e586c3126a250445e88d907220fec23449b79336293c53989a9147526665278a73296a608cc1a449389321254359860902d2266c5278a73144228ec24989990b921a0c4e789a9888e42624ccc499092a1acc304899b0022288451d81530396266481483d7136d266e51089cf0c26293c53980111336296c53189a9029a5ad2531ca4f14e6266c52d86a514761a2453181212be245d2531c613149e29cc00e8a63271d26a65278a730c3e26a24cdca4f14e61a943098a3b092a1264359860902d245cc8c2893513365d2c360499b949e29cc00884931f4126665278a731476126424a86b30c1205a48b99185126a220446086070fca00444f286a50926266c4cc8fa19c2e5ca4360499b949e29cc51d8499092a1acc304816922e6461449a86a50d121b024ccca3b133224bc4cd4dc787d250b26ddc5df208929ae213954494b30f5cc144a5188565e22510ca2100211bd607a95fe8dc737dc00886e30dea1f749014a4fae725f8251dc01d14752916b989768945b4f6449b49a581ea11744c6c29b06560c324c2c42707aa11a2395c6b50eb91bae357882a8a870caca144019921641da008c011148a006453997e10dd600443718757092a124c9ca96b680331ae400c801d106e5f0200cca45002315e400e88370022125c37586e30eb241bc83187a70216408a008c57914e62694270854320661cac00885d3131a261482c40118dd61b8c00c80110eb2511c96e8263048e50541958dba8e57125c24a849320de410c8268f230e5600b402c8e4111de216c04283e5010d284e24a8499300d271e418882b08b65b2a4d7c45b1061269624a84930dd61b8c3ac85230af2150c00c8011131a39cc7919063050e0a3413d8ffd20460994807498d89c2125c24a849320de410c8268f230e5600b495285670a363e8483181030f4e408a2a1c01d106d092e06d89a4803b092c00e85428497092cbf78a730d061a246fc89ae803b1154125832f0dd61b8c008801d239a1d6412498488a875fbc5398a13138e284c4e797ef14e61b0449a918508aa125c4c686352c2a150c06d8a4f0d6620cc3fd8a2c8a87092c24b8543306d293e4c68e1514d529263a88a3f86364062509c45304960cbc21a847f2fde29cc24b983d1d421adc5109261268a125c52c8a13131a1e6c31a905286bb113c1ae4a0587ce4902010c635235d007612584970dd60074228832905365f2476d401d80420064008801d276127f6228832923a92686806906d05d63e7a4c7c98f01ce26824d2d6e51f2925f606582cc8de305b492c4475921a5da2125c97d2fde29cc23a824b0d121bc43718789140a26344d289eb90ea24dcbb449a59c0a5d2452780ad2ef1092e12589ae92fb092c4d7897d08ea5fbcc158a4492fb5fbc539824b08ea60ac4d298350aea2814bf78a7308ea296421886a31c6a25f4af89076934b27f451f89a50aea292471a8a508f1f) (ReplayFast.packedGroup 6 0xda615c80eb002e18ec1b483bd088226aa1b4c6e5001e007c37b822b02be4ad200bc369057203ac4d582310456262443b83e306e2005c1ba8121085608b41188469119e23448c2887503fa196c52a8981139649ac9348ec514525aac5074017935603ac15c836913120f8c1b8822d0462103c21c8a01002e28a43fd83b286e32624372800f003e1bdc3ee815d143a462409691131f79005e20a82b913120f8c075887706d21ab44d5842b0dda005cb2d8dcf288a234c5258a5f10e21a4c2c4868106e2488452095390c0e18dc0b487e52f82071c27690fc86d30ef415c80eb13561b94007801f0dee0da43ee815d23121106220898886d30ae44c480eb06d21f944cb86910b124d1491d980b1335265e1de80eb1356110643b944514bd0da622083bd057203ac4d586e5001e007c37b898910ee51141b48a5f0fba05748c44877888e110c4e597cd14510da64c483bd0d5a10ac234944511a2297c43a85890c1605a41b4819d13963b1432d8ebd03fa1f2cb9e43698d5a0ef44c4944514be16243058691045e005c00f81a103e62604230868126a60da4b9b4441877a0ae407589ab0856003c00f8989088204840ae83670ff6260451489b9139605b45288ec511a2196cb294441877a26242208a5f0dca1bdc8c487dd06d2262421587fb130228a44dc89cb02da3b143558a548883511422187fb14510ae607589ab0c860ae41de899707d2110443b86910b12054cb7985c90f963a0c3f28ebd885611a446989e7109654b2741c64324764d1243bca5f0dca1bdc3ed80eb057226ac4cb83e908820ef4215868d08d2234443a81fd024221dc2bb97e888831104afb89b8932f0ef437286f70fba265c52f842b143a5974b258875080646f24cbc6430d5a1a444cd9189039648eca9c42b981d60ae432186e50dee1f7437687590ec10ae64d58f7d08720ae243bc23104564dca075c5770dca1bdc07587dd143a26ac525868f10ee38347a7898890ef26ac53380eb143a1b9437b87dd1efe272c75e840f07ae1abc4398877117a21c47418989132e04b4a0281c49d0728741eb952314524c4c22183351d053dfe525868f07ae10ac22392ab13123d3c43a88d113ed3d3e525868f08561b9400781fd2cba048452f86490b9a15e425e4ebd94960f5c4c089cb088e54dc514845b238e3af46e78a009d7b10ac75e887511a2119418997272e5503ae53389ab1e9e10e44c089cb088e1aa40758ebd10e64614b9f8e81042a262451481691efd3af6525868f08561bcc372822f045607fc056949081d73d3c21c89811396111c53389ab085608bc11580cf05aa0b343bb831313ce03ac83d8a291d020f1c75e4f4f93560ae650085770571228e3cd94f485730c8c2158a4b1c0a02dc8dc8879080a228c7a782b8afd328044f38f5314953df6118822b1ef90dc6007801f095258b4bb9837102b95f9e3fd860aafc310e416a548984d20a0485e4f7f845a08c411583e92966103c7bec37502a65222158d24b1f0e0ac47be82af1efd5f6e1568e28af9f1a9493548198c4a1fbc40c498183e62602844c17d211151162159444af9b11641168231033a5672be4c6a50d1211a4be1c8d7121a1b024dcc447088626e2b9ec12123112866312973c934718ac9a5499793121894533498188c2471a4bac99712ea26024cbc99713462862be0c4692a8f551c40d57b394023d3e3c08a4a92ef5fec4bb90af04da3d3abd6d09f04ea4202bd2c6ed0dca08b4115875925095de631597c292ef09fc1348f3e92eb25dc09c8974a9231e1c16a49a3825a268a51dca3b2f9946d68da9491200e09b47fa574bb07a1e84937523b8dda005c91d4997825e04cc4cb573d8d5205bca61567d885e59f2ae8d5d108d95ce622d91c69d473a8c236568983723c62925c2b11fee0ab480d42b185660ac47f65113943a1f4c52f5103866a5a22402c7f92495125e22b829b061a07c421e8423067e0d0424b80c101a2008a401c8052206200c8894805900a202c8ab5729921a230a903c30d240e0c1ab87d36713f93d667ae8f58a33b05f41e287ef08964672844c61921113b167628214ad6f004c00496b6ade7054c8c445718d4e13142b856e782de188484c56e588ba03d410e56cb862a4a42b5bc6b11d3a03c410f56b58c421afab35c7591e4959969a983f2ac8f03b400855c7886e1a54a6a95c708dd587e8c594a71b6d5876350934a8b4f1f4c2d356098fee1fcc37c55ff8c4232a2ae8d2630d7d571ebc3809f1bdd125e14d8496ab5f0a6c4c6832b092f0c1c8e284970599565e31883e32f1d55b6357883508aa20ba70cc5cb1c32171aaa4c49d0a7555168c29172aa4b1acc41554e98d6240bc0089260a987111ca5ad597042951ee8c29268a8c75494934544788560f8ca22d4c320ed505e34a95aea81f1a3409c9548a8030afc164842291cf1ccc72088e72f014fd61399308a7df00cc25253d9856202e204fc09f008600429d8c4f128f54ebe8c593ab881e082a9d3c9932cc9133601a91ef245e1334bd649e5835e27929cac07309b14e3e6f892af29914de63b4873f0df14d2e34286bea36711848d953458d5a4eba979c74105fe0e5c13052d3a0f61ffa953c76b014614ca8c6c547254d0046008918c9d93004476452bf80224d2a770c0111dc1493e00896e69de70044779520980224b4a0ccc0110331)) (q (ReplayFast.packedGroup 6 0x3a440f7cffb009a4ed40f74e91877a016439384c3037a13d40148e6b1cde1c04143808910aa214c83a922f250e11f411c8e4127220d142ea8349201a0e841f74e2fa4164032708c0030e8f042c810472385163a42156d05728f612240f7c80d20e1000e710906100063fec3d3906d0e461c7c708400380063e7c71082ad1b9641a4790906103de412c27680591c5e157607e8f8a83df03a4806906103de1d1c1829330855b41844e9872280070ab400185131e41000e15684e100063fec710906105023ee401a8053291638bc98488551f1641a491787170aba24c4153808d03dd4c267108dcb8f524182156c0031ff638848308dcb1e42014c3d4906926923e2c71782ad0f4e13b4004906d2742412a6e5c041055a372c7c54997a416412a156c2810e02027415689970f5214d48dd90689b974d2439140039c4241847dc8003005e3e2c6e587238f5241a2001c71f009a38848308e6d00063c84391806b10bf50543a081ee8e47000c790871f1c4241848068df1112a217c28989d32462252483485351f1602749ec40038e3e013471090611f7239b41469309037606bc0de90311fa6415c001900d1be2226442c978109c213b4a02904b0be2534a001c3a123da01d412f932120960b64391874109da000c2b3906ca6130a34736938f201a4c24a4f904aa6134c24270871f0f5250f48348e1120d94c2691887a90aa241a2941d43d20d948ae03e933f00f6489e39d92e89d235ea48184e218a221d7a70dd32920e13826a26905693bf142c8384943a53e2186407907083df1e9c83640e983de412c0748f2103d301b4283906d24561e9c83040e983de412c015894320822184830873913be13c482b922728963f4c7cf81e901d23e2a4efc86120c2250c820870b0056015c0f7904b1c7a3e2c0f4944b1f3d21864a1904103de412c3d488610f4e41a416c899120d9250e02b81ef209609a44a1906113be4c246f8906d1f3e13eca5d49df80562254449922f2a5a386cbd084e11f164d24834494383de155e99f904a83d30b740f7904b04d2155cbd0906910c207a4830486180ae09a42798749112654b20f4c1ef03d2412a2abc2dd00ae39b4444888f112621649848255291641b439184e109e2415ca2284d728fe5e6c2ab857a81d300e416e8269299a0274074888883df09a4032894303de218479084e709d6410482b94731f163a1483693090f4a2254834922f094251ac83841ef9c12250c3998065005607bc7c58e3d28a21c1495782d920d24f8c83641ef8056250c134947320821c2c0f7888911ba5e849418e0320d20a9c74841ef8e66224c0f795409287019483087012af2277c7908e3d1285277e83095790f4e09a47358e6f2b5e386c444888f0f52224c94388e320d237c48ad92bb13a61a9c82089df1c4219caabcd57920c156be83089432af313b4704c8611e41250e7c5806504d2250c790952d11263824aa0c0fd1f3d54b60158853010d250e38082691286222446e87a920d2274c820803902ee19cc11c82a70b2a1f4c98390709287224c07c8df11f3d21863998269020e04047c58f9f055a00c40f788611286225429a9041245e37a44989060aa1318342ea8c54a55f218c9578f94a96f1e8c83454919026415aa3dc81320615116051854924ad4eae10f821d0cda4eaaa02c4bd097e153c2a292a88ca31a04a3f86c70ca14e1601684f127094fd627894b6a747003400481a6a70700fc9de53738da2146c32b534583ea41bcb155313ac16242caff52abb07a4aaa95ac6a30d42318a955d3131742111c22b832b2c1e0a6c183825b06824ad4b158423084a26349558c3518ce0f5c3558ec502d20ed44119032a627115c195960f05360c1c12d8341256a58ac211843518994ad622b832b2c1e0a6c183825b068241bc0fa8423086a031c05e80cf015a125c95592b5174206649c652b5989a317c61a8b2d088e0f5c4ba434188ae104419f834120de56ba956d2432b5d4aae21c8998a54f10ac932523b87ae28727dbc6b31f6d471e21588cf11a2461443a9173036607f27bfc4271efd3df62138f7ca37b116cb1248db862a236a8d9cdb32a8146b635b91b2a113112c84449b5884e26d287ec13923593d762758f5c9f7b0c5cabc4fb783225a0a7cac05727e9281631d9344939f113c502499b8d22266a290c521139d3e4e385977c9dab106476a4dad80e636b22a6c54d254d3a5e3c18e968a0f141c9d14d53a94e354a758c4491d613dfe1df96929efb110cb2748db888a236a61dc24d18753daeb818f6a9e9f0f44a844efd87a23bf271ec0311c793c0635b93829d7b1accb04882e9d17235c48695209ccf399c5d0868518d25cbc3448b2d0cb61ae406691e51b6205646268aad186a111c21383d51d8a26d40b68c6d187e3a0e41b926c9ccf1a24596868518d2279cb9795c90ab6055c2078e01a626591c9e84a41888a196c32f856f29ea243c1fe8e8a943b60a435f49b9a8f624d24bec43d12f9265e0188f01250526061258f951f3a0b7c7c949758d1e5d0243bc6f30dda5d2a1abc3bf066a0d5a349ce491c020bac733461d88564ab2220c6af10610dd62c994ea86e31d3cbe043698d1245e215cc42b0d1e07f2075c6f30dca45f43c3401f801e29ba00bc61d1951003e007801f01d60ae400b863b02be0da44ba863b22261b9437b87db1f6d) (q (ReplayFast.packedGroup 6 0x37f47159071290e3fea01ac1c100b2000c820802d1cd639bc2b385610aca41b417f902105124ec49fa885510a641c48f7922f250e521c7208ffb0daa0e7433994cd0b2e2892013c0270a3e1742013c06b248e1ceca0c8457285a0ed428f803d045a01ac39d9419067e008c9238e6d28423fec2909057000641040778341132e130c271860d18aa346411a8ca28007009c790803520c2000c973900c8007009c790874700de000c01a90610a2a415c0138f210a3217442ea860d1fa603a47fd9469206209c461d4035804e3c84289803480df009c79086790a0200d48304027846e41841718fd3004e412c03b9234804f000c11b906104ca3feca3490311cda012c1718fd32446403413b81130a2a415c0e0822b09d60d247cf806f013e00447c580a7004e0004a6788530ba6224c99283810356086c2e1851129050d261328ffb046e4184736800300960b8c7e99223201a145482b84eb28d240c413b838b1d0a41b2171c003046e418428a905704ca3feca3490311cda05a4171904b129a4034531807124550b8e001823720c214541328ffb28d2415c81884ff232620448384265846e41842ab823720c20994136922720190996001823720c2145482b84eb009651cc1718f8b20d21c141599196846f000c01a8265006a1384001850f0aa6154482b8f8b20d208dc7fd8287193a06b40db83491fa5099636c9071101a09921a4c113009612a42a9854f114e49d2132c50f20ad08de001871f28ce40c4a48850f0069089e04f8f8a83df0a344b69020806b000c8c99071101e00d20bfc079274100d6001919320e200d47fd94830b7a089a01ad03102fe3c840f7900d006a13b44cb4035806a31620f7c003232641c40f781d9044d07be001919320e207bc113c80d20ad07be0f7817f1e42000c0258e6d0b7a20fc25f86dd044e13b4825948109b9089e001804b0b7a55a4834883f02fe3c8402b8729006a39b455282270aa615142a781171f16194411b904b11124f240898fd283df05fc7908035000600540f7904b00ee3f4c132822720ad099627a81b71549089e02585bd142620fc0af83670aa6153c10541ef802a015c394802b006a000c8c990710dfa13b455281ef1f3e01bc7e981b72792415c444889f142507be0749021071641b408491971f160a9c15992c920d105fe001937b201a03a43a34035800600d4818817f1ff60a1c1378f2126f640320bfc71f28cd00d6001804b051e0a1413c8f211ff640349c1871f2906054c12440039c424184001902103de00d4818822702fe0a3c14282791e423fec8068041253e4e0c38f9483048e0924160832b2a5e3ad20bfc035206238848308861044e05fc8258035206207bc71090611f724a7c2dd8f21290613b4bd393471ff5089e28781ee82ff00d481881ef1c42418427e817f1ff6520c2dd886082ff07bc01a90311c4241840bf89431e4105fe0bf8035206238848308227201a13ec721422783de13f4905417f806a40c40f78003204238848308fb91cda1c9c39487252096403483684fd293e37d44af936b05fe3fec7e985d31e4247f493b8055035e043c1c0817e806b000c8108e2120c200d4393938f209500d60f78003204238848308fb91cda0d2480682271e4200d40148ffb009a1c7ca24949f04ca091c825807100ea0aec2768f9f1fa64bcc0d79282806b07bc287800320420d2480681ef044e3c841dc896d20da38848308287006a3e2c9a494b68773388483082871f7207bc03c807520963f4c27689e510aa143c917931113bd089e020851703b64ef201ac00320420d2480681ef1f72089c838929f1e420ee401a88ea877338848308fb9077221bc91784a0844f000c8108349201a38848308fb90a16222443682270e020ee627084ed209647b49b3895f13da3f4a113cfb90a16223c42c822706924034001902107723c84475c9e5000241d47e981ad08fa4e5a1a4ce2120c23ee411483491ff609bc47583b91e4227844d9907093c327840238f8b04520d247fd8e2120c209bc47583b91e4207bc7dc8e6d006a27945278fd2806b07bc2dd8e2120c23ee401a8855245e24c411b82a7260e41a24f0c22906923fec710906104de23ac1dc8f2103de2784838871b0b76143c25f49e19c4241841378fb91367142c447885910c50ee67dc803503de000c81080410a2e4a7c07f81db0772026408289e120e23e7c7e980511f16142c04e929491d70d247fd8003204213ec380c10b1e4113ee2708e2120c209bc12681ef0006408402b84ed209613ec004804713663e2c25088891126095408189a0894307bc7dc850b046e41c4250906889f7000c81088eb20d213ec15985f182123e2a27dc8eb20d23884830826f1f7200d40f78e6d12622224449825505b213ec3d1906c89f71cfc3d084d70dbe17c4a02434980064084026871f048e39b41248ebb286e41a4710906120ea1e8c414906c83df38848309057261240c40f78e2120c2000c8108e9120964c24818938f20ae38447908fb9005239ac7378701050e13ec80680571c160d2442a885302d248bc44981df0472095c1a2838107e211f483a44fb9c4241847088f21050e3a44825930920623ee482b81bd09ea47b40ef84fb15494e3e3948725201a41b403c896ca6133884a4890609d23415c710906128f638848308fb920ae384479080032042) (ReplayFast.packedGroup 6 0xde47488550006410401a8f21005a009c830828d0f4e522c8368f9f2976412c1ca80590e4e415c267948f0ba606b432b86d120e900d60019041004e418437f848b006a4034035806f20961c9c046810b2042020c4ee81d71f7200dc04d88e90f4e41b4083874127fe41d47c5932104c63e7c368805f013a133c2e9864f0cae1654aee81db03a21294593942d11ca59bc616409b800641040418035201a01ac0eb8fb902164084046802720c21bfc8f7922f1bf641c404d903103b6122455284cd1ff5026e035802720c239b493b8ffb007e1c7442f40838216408482b8083011a009c830806f2a12508ca3d408d804e41840468ffb05021d1a046c06f006a4034035802720c2000c01f810b20420a2c391903120ae1224a11937b0baa17347d7860d1b11020e01390610006410401d803d007e3e2c7dc8ffb0b3a5f6a037c0351c5d019619f95c0806b009c830803504ea1d1a01ac0351ff6000c820802720c239ac737806f20d2519438c90210106412c3d3906d0ed204047cf80651f160b2c3c540658dfe37c40328729113223b4267889523de226c2b0856505ba00cc04e93ef1c1e4bec4ac868b0c3215fc0ba891c810700d47fd806f20d251940f4902080df009c83087a90e8d00d6013906104de3162013c02723c23c82013c0032082009c2788e08804f009c80680032082382403780351f72020ca508ffa8107015c385826d14b500d60378e09006a40c4013900d28d23fec9b28003208241c46fe88e510b6218a037ce09006a40c4013900d00ae000c820808320d2023404d94690dca1c3c7fd907104da166c6fe93851c0e23740db82b311263f4c7c5809f00dd026e836808320d21d9400190410e06009c806872d1c1200d48188057005a08a42458e6b1cde0234a348ffb04da026c838859b1bfa4e1470388dd11ca06dc449883b1092095412b87b704720ba4b4c88bf2205026e01a9031011a58e41b7964c811b009c8068e090006410404190690e063ee4a578057005a06f499e40839c1200d48188027201a015c0019041005a020c13682731ff64084a3497911f720db40de9071267a37ea041d06d1c1200d48188027201a015c001904101063feca348fb914b64e4c383885320e2224c1b68f952f224082041c027201a41b4074902102123e2c713803982063e7a01ac027201a015c0019041005a39ac7378277006a3fec0418039112a22648f7885911da38cc0449057035a06ec0da8fb91fa6044c97b85bf209641c495d915b0e0e1a9c25193330a4e1a2c2cc91aa810700d47fd800320821384273904b0e72494201cc027201a09dc02b8003208200b401c808311c900e601c904b011a48a47e9408d8072412c01a8ffb004e403413b80570006410401683872866094c39682d920da4f8c83485d71f163b4ca2590211c723e7a01cc027201a09dc02b8003208200b495180388107216c0434039804e403413b932507060e046ff82d9127a3f4c01a8ffb2576456c2e9803920d24f8c4d08ea126f900e635380570006410401682291cd639bc3819783094615fc34585270072249c42a91eb1c66179201cc5270d4e3f4c11580032082122c7358e6f0afe127c345892723d617945758fb90106012441e809b01c200447cf4035804e403413b8057000641040168e6b1cde1c2c01a803910aa214c8f7922f11264a1c701867302ee08e4a30868b068e0d2c046944b209637fc99292bb22b60a5c1c2857f0d4e149c465408da0e21c3c15380032082380c29a8893004e4034074902100de023483485d70be1020e2c18111128901be806906d1342515a01cc027201a015c0019041006a09dc0168086806b009c80682770006410401684e109ce13c482590570e724bdc7e9919520e2518444788590105009e01a91e11e42000c82080271f7200dc01c82fd1f3e014c037885523de086a037d377010900e601a91e11e42000c82080271f7200dc81080391f3e014c03788e510b65324042827f09ce13c47fd904b0a12415a037d1e104363c8201cc03523c23c840019041004e3ee401b944b2096139c02c808510aa47bc6fd8e1a806b478479080271f7206ec0d7903126463f4a013c0270e76000c82080391e4200d428d850520ae412c2ea805926464bf4818806f27ea49148384035806a3822113d43b0506222a01ac0391e42000c82080270ba6257c82584e70e764864834822d1cda1754991807525fa40c4531803500de07047fd8f9f193a089a01cc0270ba6148428f850d20ae17442ea4027804e51a47fd80391e42147c9bd40398006410401c93231fa6015410d88e111ca249442d944d2652415c83884f1036e166c044863904fe1ae4810907508fa20da10dc0032082513499490571bfa41c2013c0270ebd00d6818806f132e1cec90c90690006410401684e7006a408417f925120da1d6c7fd936f0e1e23a444b9070806b000c82084e7005a522c42a8853245e4a1cbea936f1ff652e48364027804e14148254027804e3c84818873b098600d4ba7924725fa09847cf8fd32bea06d428d81e50c1a2b1454b80e715f100d60138f2100b2138400190411cda00d403882fd14c640847fd870b1c7a157201ac0351f3d01be736828305123fec8108049283e599c17d8361234500d60138f2100b2138481880032082146c82b8035099623a447791ef10b6)))) (q (q (ReplayFast.packedGroup 6 0xc9423644ffa2223ddc13b90be89f713ec89684e7228513ee27984ed2241133618e98388997316c3c08c10897f21f4a9044a1891e1244421449f87960f441e28aca892f0bf49eb80aa88eb1544b81444183e226dc34044039d42116cb148494877304141dac2a101550eb621e820a8757105c8e443a783a60e941f940878e2a1dac11c400f801e021a1cec00f26890e560078ebc8717003c700409f801e027a1c3c00f2d6d0e1600788048707003c9bc436d801e58221b0c00f29d10d2e00793a68693003c24b4347801e587a1a0c00f2b8d0c16007899885fb003c4c742e9801e264a008c00f00210b8e0078ef285af003c9044199801e0662165c00f1d390b260078e9e857f003c3fc42af801e36da156c00f24050a2e00791e284e3003c8804265801e41ba12bc00f1c750956007903e84a7003c3074239801e1be2011c00f004501860308730846f4234857826f21d908c61028207081e19b4930400f93ce003cbd2422f906e43ca116c8d91d0d08ae07f93d08437086c85d826d1ee1086e143826f1e7907a621d855a801f1bcc37686e5045a08ac007832f0436042c4f381d70f121d6c0f485752f65086e007847d13ce042c37286ed045a08acb35401f8ea242ec7b8826d2139003e51b821b1312007c1898231001e550cb7789cb088e11ac467918514aa1aac117423194de272c2238313046e26ac0f88a550d4a111c1179185119e11ac8b884252e7228a2117c447045a08c4934926b2e7e08545078a2914ce05a422f959c81f71e6c0738a412dbd03ae23a88d6813749ac8c39170803f03ac37986ed0dca08ac52a8a6f003e5deca82809b27a2283c3c48a0101f61e6c6df40eb8de61bb435c983d01d5086e117821b045e29bc1898239046e26ac04d96ef08d6235c48689cb0d4a377c52a8a4b22f236c43428a5e8473111c4e542378d1210ac189846b11ae24348bc8a54845f1bcc37286f7001e572c04d822f0fba1e2488985772f66419a117c1092bb9086e41b887681d71e846c6409b81d608bc11580cb013507be986820483d308b411590c3214a09b47bd41d7a1624fec841827b214105de21c907a8223117c22040e98806119a070c83720d5026e21e82d4811b162431d860a811352ac02485cc810f478c9084083a0463c8c139900e80df4d9cb7c4063aaaa570c4154055847a4afa01cc3ab074e108a01bd30f00c500d6087805b1071009e02d809d1081000e01390610006410401a84f31e421394825850720da042c3d39020806b000c820806f1e4200b401b803520960164043802720c200d48258727000601bc02a902120823c840168e6b1cde215442991ef250e34e470780571c821a2c293857f0d4e24444a9810302123e7c7c5936f0bae1eba01ac055204200e401a850320ae009c8308037000641040378f21005a203483880531c5a3ee40418d391c1e165429a808910aa48bc40990310a5641a42eb87811f1624c402193b51ff502260378f21006e009c83080032082014c7168fb9291a523c7c581ad038206dc021903105ae3f4a041c06f1e4200dc0139061000641040298e2d1f72203483888e510b65234a478f8b038206dc02190311fa64ed48f68ffb10c6403202bc7271c45015602b900d004e41843d3906d0e82020c834876900aa0c143d04055804e418402a9057006a140c825872701060c4c001904100de3c8401680371cd639bc7cf948b10aa214c95291ef250e15942b08d391c1e3904345857f28de02b40864083804e372a02ac02720c21e9c8368057201a01bc790808320d2204c818808900a601547cf8fd307422242044c02720c220348388813206201bc7908037000641047168fb901123fec38e9466811300b4157839d0c6238a2041c027000601bc01a86130a46015c80690411e4200b401b90610ed226441828f9f291621548f78dfd1c1e41c429a939880af000c820806f1e4200dc01a802720c239b402b80e90f4e3fec836822b0106412c28190571c5a20347dc90711c261c743d4906920ea4de416482bf10520eb2041c02720c239b4189806f1e42000c820802d01d23fec3d3906d006a130c29187a920d241d40419071101e40c436888df11ce16542d085d31f7207643294083af261b4438c88291df620dca00847f06be1f02037c035004e4184085902100de40340748ffb0a3a0ab2037c10b204200d401390611cda1e9c3d4906d20d241d43b4851d20ae2034838871510ca1efc02fc7870aaa463201bc0270ea2418201ac0351e4200dc01390610006410401691ef1c1e14d469c859500be415c40690710a5641a43d485d70be2408202fc0351e4200dc01390610006410401691ef1c1e14d44fa9074806f00d4790802720c239b444a88e9006e408402f828f04f60a1c818900d1ff6482c825808320da07bc037801300125554a249493072d020e9b7803880bf00dc810889510aa00d479080032082009c83086ff00be415c1ca880d1026412c838903120ea4e3c23e8083291e296c0d681b71f723f4c1b791ed07e240341c082568107015c02a900d23da3f4a02fc8550006410401a8f21005a41d402f81ad0112015c02a8059201a3f4c4df904a80df009c83082d905fe1d24806405f90aa000c82080351e4200b401390610e96017c82586d10cae17e47e98055010d017e47480351e4239042e986d10cad) (q (ReplayFast.packedGroup 6 0x101a10ed32d0cf20b2c10e42318bc214ec1188149027a19ac4e646d58cf24eaa335c67927a108c653089cd0462031405d8638846312342478207040a08c4336840f02d2462c06d885714ad14ee32885e10b4a1b9435481ed0916123436a8a03087a032c1028a6102420524335853a8dcb1a143438a468dab19442d286a930621aa40f68491091e232436a848b091a394c72b8e5d1bc2526427e8e472e060acc73246d589161234062866b9ca6395c72e84fd097519462f083610d3636c4066919f04165724b4f8411081e29c4328866a8b3f082c2078679043a4ebc0c3859f059519e607880ed004519ae1c589cc8ca31a8409085d3091612340f68a610a76394c72b8e5d0ada13f451081d92eee28aa2b6c491091a15b229dc48b0922123c342853a8c730b2c98a45e18bc2262a307c5f708b21a6410e918b032619dc17e84970b4117de07895f4880f124424786bf080e24d420083ff119117862f0816f0a7e2732203c491091e2874203840927ed17c6343860e8bcf273451c86b7068d17862d2848d09221a842f191eb12721b0a2dec56127a116961b08a708b4309c49ae459f8cee125a2b0c0f10b790d1e21b8453068d14fe0b493148a2f093c1c943618b3e0d842ca853f0af2145c2b089a70be216922b0c5e10b3e0d842ca853f0af24974ab687930fca16842b085e70be3557432a45e78b3e49743c985e12ada1f942d08517133d158628b85f10ac1178628b85f106c215e430985a50c2e505c4ce45a58a2e17c429f9417134d145e28b853f14d1145e2f385f70d520d84346859f09161244246956d0fca178448d89130a2e262c2d295c50272287a2fbc61906c1179e1b085790bee270430c85e68bef0d842cf86170bee179e2cf8def01b60d84246848f2f0e05a442b868d09161244ab687e50bce246c48985a5025e04e44bf95c5142d17de92e956d0f261f942d089c48be320d42cf436186c228e453086910a7e1abc92e956d106a1e4c3f286d30c26295c53485a18922123424786a70ad257e42f0453f8a7e168433586390a7e190c32885f10a7e18ec2fb4673865e4602328c53f0c7619442fbc9c90a7e18ec32189830b421234ab6883524da17ec2fb8a2702da3f22328c6390ca21a3c29f86430c26122c24885a5122e21ec4c585a10c721e3ca8e8a028cd75e1c2fd956c8ca315dc5264639935a53fc2d0460fa3ca29322f8c12f131516861b08a3306c216844de853f0baf4c542fd86d1263d16861b0853f0c26190c4bd857914621ab4355848d091e1684478918523e649ac2b48a230f264f3a29fc53f0b3f0d8451c453f891615e42cf85350a7e20d482c904329f6494c25d9063008213d4791459f906a1ab42bc848b20b2410c36994fb0a9e12e441f8a470e363eec2cf90728b371244246859a8b33122c24685988a271f4c28943618aee0d8452645d194a225e22dfd3d129763c022dec0ed04e257222d0c48b091a11ba046c6ad0119160e1458023096a17222b6c17d1d02059c2f1455d89ae136436e80090979155e304874306fd14eea1885a486c314fc29d8361088e122c246874f0aae262c31b84f711f22364bb295431405155e29f83610a761d3c22395cb143e0f5c2ab8a61241e280c3c083232b9a3ba43d945578e9e122c246868b0c5a15b427b88f511f914fe2bc8a428a7715e41b089ad085614d42ab8a430a7606b42d0863b24fa29a229dc3610a6a155c29d86ab0d5225fc3218a528a770d8429a85570da226b41b0842b0d1e14d42ab8613088e07b42bc848b092212342478e751086244446888f3120e23fc235853b0b061ea42b484f7147911be3a784f686c327342ae848b135a1a541b0856d0d1629842378a030f0214fc056820708c2055c1c5446f8d6210f4230834686c315744d689cd0af2290c1b08a030f020c8c47d895126e90d8634a843d22f6030423780d108c20d822b6c48b091e14ec29e8781015a45ec501455d8ada28ac22d86af085627342ae9505088a28422b6c4430856273435784610abb123424795052316284452b80db063a1e6c23593030ad9155e526855d0aae26b22ccce531cae4cfc7304557888e15e4245848d148616f42ab898b14ae1d3c2cc80db01ce28442df8a2b1f6e29a43119045206e2a8c82745bf8856123424797890796233c6e791f3140615a43c9956e8aaf1abc215927d07c629a42c485568abb15742dec6ab14ad1686530898b0c5e16822aec9ad0d1e10ac2238579091629842ae85bd230a47cc10a821702d2036c2df88d110ea07f4a6281211316394c0ef8093097516fe2158447091a123cbf2846b14060c74508956f304a295a2dec42b119e11ac19289e88abb10ac22381ed0922123c43488c90aba235c439816913ee07f4a6283bd024207844c545a1935a29842d0898a8b5706743fd96a68b531f4ca0745a189161244346812f2f7253122cec33907d2387a2cdc4a11236178a2ccc48d091e1aac90e82168b2f2364bf245838916123c3d2853a8acb51b429e4561a82e267a2aec1ed0922123c33588870429155e4fb88cf230a111c762926b02d25f9c51545558ff64bfa290c09703bd147e3fd860c83c7025c0f145198242077a28bc6a90a2e248c44381ed094210244f74517892212340b785e28a2b10cc95c45138b5219742d5450d8e8629ca285c6a3143914263e5881c8a03) (ReplayFast.packedGroup 6 0x278682384f31e2d277e81a903909da3c524eec1f52ba52736020804b03bd272e215859893930a7c169408b8536022a4e2c4472ce5270691887111e4926fe41b9058937b1fcc4d5834326720db24dbc6a32a6126ce16982d100923e824d6c837221126ae36e86e10dbe0d0c93d49a78d4a5b724cec76f132f029c2994993a4da267424fc997093e264a4cbc49f132d26860cf81970045267e35c8837133b49b41f8903293331ae4741499787c60f5c5644979a7fe25e24c9cad507ba33ea4c8d2d71a29263e1f0831908d9262e1a186e9264125fe4bf8e16931319bca15448bac0e4b3c24549838cb241624bfd55725d925ee20e8e4e92f30ce41dd47838f0a1e0c11c494dacce2516a0985229083210427f49439f4202aa49ed23f007a148a2e3d413285e171a498d0fb1eae139c87f44fb89f6392a496d6111d2d24ae259976e925319c40554925a41652ec8ea48e580361644a7540d1831e2392060c0c101a124762138a590d8123f631a862915ed142e221850a91f319149af48efaaaa570c4ca48ebab4259a2472c1850045238649c83db0ea253b246ec6a32b09236e16682d10e1a5392465c6291aed14ee29d9602917f0f3c12787511089229e00a800902c5227e0d78fbe91372bf4aed8b02912f3b3ca6248918c5a1f4c40e45a595fa1692447c62919691fa623683e315691f3634286871b29034606880228f7710ac2138b548db71e042a0458182521fe436d87cd0b021fa43dd45a78c62169a445c79b25a921de4a088d92d1d0d461a8881c90db1e6ca984869885e07fa432c6e12771218e194829b086a477c166871928ce504c2e64861a9c2592242fcd850ea6318a29ec49d0a79216e1e5928c90b310f4b5947058d4a1c12427d5990d01212619497d8908f1d441ed881c908b4004a7b902a90830a3c7a0483ba8aa20ec60b483d85760b04211483b8e2639da41cc14901a25e52414c78111b5204e21c871c8f6f047c0114231925a1eda01ac2310069009e1188026901f08c4b3c4805846259ba003c231000d1fe611888468feb08c441c47bf846224aa36dc2310db51ede11889288f1708c44224789846220f23b4c74f10351d963a796a88eb72f8c9348d6c8e9306dc7ea4747a93a20fc4b847438da240da39cd32b234e069a398c6a316fd1ca63518da08e4b1e4482a47238d462be238fc4a90cae5cda38ececd25a51c2e3448b8c8e0f0f2475f47058d462fd2380c47d1fdd1bf657e8653202d1b965b08e0d1a05194631a89fa8ba31aac3cd80e724d2486ca9845aba81249aa2d3c1330b4d169632990588b370f8c5224599863a111493340fb863a03ea2b6c31d08d9146622383152e3a49a2287c24329de0222248cbd91fd9123eb838dde891b1d3c36242ed917a463c22182ec86d31cf49b842ed8632093c1764231891e123411885a50922187c2878a530ada4f441b4450f8922184c1b4850f0b56169431a84610a3208c4344848d091e1664351920d0d82036c4a0927111b217444bd45998b4a124431a836908c257dc4bf450f8b4a12441b484610a1d137e3a184de8adb036c906436986d2273228cc369139a14642d28de50ca2146498a81691bca08c42d2868903d629a42cc86a10b3514662d2898b0c6a12462d286e50462169434481eb0922123c2cc93f689431fec1ae43698462169434483690b3215b21b4c6130b4a1a9411886890942102420086350c66262c52186fd042a05a452b809706d224dc43a851903f90da62d2836904611bf62d286a504621a2442744a1846207ac2d286890d4a1284b9d41e38c96078a287d5f70a1d137e90084df00e64e3237cc42b02fa1aa476246f788b61fd441946f38b1e3bba376c335078a592a1b0c79b089a56d2118c361046229c204fc4530d6a027ca52420d887a032c106450da3620d5a118c2311359107e2139788846308c428686ec81a70db41ca952508be107a061c0c301a6008a376c62914c11436118850d0ca3187c534450d8ca2184c3768e17095e14340c781850046162434c81f10d661a0405195dc8ddb18cc521450d9c2e053435993012a7214340ef46518c6a262a287c6350a1d17e62698270871711841c5421d84125774208840f018a02ec10e459fab92033434d969f027a167a2f8c14b284e568c17e818f011e077a2f3c6b50b121a640f8821f275e4e2c156450f8c52260a27ec43d2a69122e34c85890ca111a63e58378880f18fc82c423186c229c411889ad080e1a143438a4d14c217c451c848b1b6228e41b0898b08d23a0c515446988865d6c4c28469143e10a473e8a02880f08c420389ac89170ef41e583d707c628ac50f95111315101e2878a39091612342f389cd0d4a15b42038e5d1ca6395c1e583d707c613f45158a1f1316482c22d97248bcf143c51c980113160f8c37284068a1f118c245848d0b3215b44e685e730024c5437685f90a1e40d2376c491091e39649fb86e58d46295a287c3610a1e19622ccc48b091a39747298e5709fa16643a78a42813f027c93046518c7a172a118c23114d1178641b882e8adb124424781ed0d4a4fda0a1c591032a050c9d94231846226b229dc8fb251d08c632885e106c208c46f6814d04125774208840f018a02ec10e853b149a1a1c538453b86c229c44e686a1147215b4515853b0cd6041c0ee466b8306063417e453b877a))) (q (ReplayFast.packedGroup 6 0x1b0449a9185158e36bc35c8e83199d17d63be82ef0bea0c7407d8e0a8beb18143be82ef0d4a1a1c36085f5126a46146d786b30fe24f3c3fd8a090b360c946104a098f26111c35286870d8224d48c2821502d247cc0f685270ad2130c308857d1192100472147f18b360c9460c46058efa38dc2fac5f50efa0bbc22386a50d0e1b0449a9185042a05a434386c112822364b398abb0d0e1b044a088d90c0a1fec22d9459153a0ef428046058d82250446c8abd0796140454e45f58efa0bbc34396df01ce1a94360894111b2263c55342ef8efa18141778bb71c6e2a42177c77d0c0a0bbc544859b064a2e4a177c77d0d6618142e987f1279e28243c983811c6e1a1c360894111b224ec4a9893523e6463c2228a930a4e1b142b4831d0b32263c3a783fd0bea0bba3f8c7f114131a8c71b8a928fe31a1c71b87f090d70a7414f85328fe31b044a088d91c662a32003c86b000d1df63028add19a633545d986a50d0e1b0449a91f30d662afc8c2926b198e4f3c3c985270ad218d43fd8939109624ec4a985d30f262afc50480030e5e306c1f28751103a1eac118c7b50efa1de411887f095bb181456e8c431ac62f74c0e926898871acc3028c43279e1a1c57886c11276254c49a91850f26311469e92691c5a38ba622cadf24d23112621c60515e22b746218d6317ba34ec0b6926901ce1e6c92c88830cbe55aa621c60515e21a1c3608935230a2b746218af10d0e1b0449a918524d62f7c3cd8e099276254c701cadf1a7b1ec43a88b9898872f4c9348d3c95e31a8c3528bde95bf0c6c5cc4add95ba2b7c5478687137129ee343868515e1272eba18b5a8c0b29ec6768a7b1886181465583151c05181653d8c4315ea181422289cb0d46391c5ba49cba582272c5bd4a7b9c96310c53d8ac719e21a1c35186c1126a25048f988d91c3631d4667842927d529ee7258c4314f6393c7208cb3062a3822720ce4102864b8a727cafb0d0e1a8c360894111b238ec55c4e4b9886181453d4e478856390a720c4450d0e1a8c116c22d0d8129ee53d8cf115f639045c14e438c6a0f8cbae4e41885603ae07597b694f71a1c35186c1126a47cc70d894111b229ec5a68e3d94a2333a53dce370d0e1a8c360893523e6386c4a088d914f538ee2228e3a955f2abc7028a769c770c54ad8422d845a250271cc3230b3538de18e859a94f738cc4e58a7a9c670f2c2b64e2b8f36384a302c1f30d721812621cd712dd61a8c7158cd30d8224ec4a997bb188538aeb758e2a9453031c05e8a289c371ad49e782250f26386a715c6a30d7220dc93786c10f2638aa717c7b1188b0c6c6224e2d8ea23112715c93523e638a699a89b69c271e047094e27838a0f441f28c369c470ab49304e2188525b2a4dec6b50b12179c71b80f101fa1682302d315032a1ad423081432c0210f441b89bc8bcf1a6435a85e7018a4eba0a1c6b50286181406280bb0cf20ab410f46058d6a050c0aa86d5055a19e43024e1b81b626da0aac43b02aa0812709c3170f5d38468f9886c9c1f0a5c18b94f49c17166c5774e098b362bea703c443088a333a701c59b15e918168c5841912524eba268c6b509a217fc30286811d421dbc3d04e01ac661d626ffd2e3143937f631e92fe9bf7208c76d4df59012453a6f0c0db02d2084a241c44f0905372e6f9939f074218326dfc287211d36e680b900504e63c6264ecc9d200a405c42082690e6a517c7f94d039a061e826dbd2311b720b3a46fc02d11bd36163cd89b69ab70a3413f90a0913f227c7f349bd905e26f44184d399e663dda68ccfa10599340e14f91fe94cf10d453382ce9993073c0e5804f01a10c3ea27830e996b1acc411861086930ca4950825b0691328e5e887d317f9327628e851b0925318e3fd89ce98b737cca01851f8322147a61dcb932f9e3062608c70d2cc1272699889c896c31acc9e74b5588a63794b0083f308fd01161f6804495ef46bc5964aeb853a02aa564c041007a17224e4c9c90f412a96034806d2a712a8e3448a22952f099c3044a7185a629343c34a6fa41653c41db49d993b22622032c19700c929a6359894b23fa5b0a533c41909092106827900504ea405a2dbc5b7108209e4a2048419fea09ac80344ff89fe21047ab827b2169298e194829b086a54f48ef41a983523c0c78981bf1e3112c62588a5494c319b433b855e94bf1b749f34a4b8cfa292a52dd4bb2e1d2966228829b086a477c52694c70f0d295e0fa922494ab539c1684a538d0e2bd2527c6c3126a46145df86a524d6333a526c2d30e320b323c1d2430f05292eb4084228183008c06080aa948f1a1c6764a458c7e54e2521c42f16dd28f645d8940940328048314a3981ce269a1c4c815071220724dcc9b922f128de0a9962e946712e438d8f6a944b208c512492b8fb224aa518c5890c0e01dc97f4a2b888611146644a29855a4c52513c6291711289674b836c944718cc5b94a218d46149c2b54a1f94262fca50bc6291439284eb2e86292fd528463fa885c941f1a245b74a038d121a145b54a0189ca41324fac60b0c0e063c9d045578aae4f424f6c42b16b127a6a4182d08df7356c5b2965d1a11155e0c586b50aae4bba24fd60107e2127c81944ad895e148a0e4c4e10b2a1bec256904326662bac79181c91f75279e02091ba93cb1a9435f49df93be27864f084e52ff9) (q (ReplayFast.packedGroup 6 0x8c421a832d0d0e0e043978abf077a009414d86a50d0e18d4b0a86bf187e1acc49d89390ea2254c42596cd103a31f63f287cb24aa1bcc3c982c90f5608fcb2c472f8de2341a118cc3b04610e063528dc8846318d41c086a50d0e174c35f8935126e24ec49c91f310ea254c4258e0d1a56286c2938b61186a1e4c1f287510ad25b3440e87ab0e5e08c2622c687301130ee1f38abe9843099452648a38d46149c4514bb7aebe1aea268ccb319721e6c26888dc95df0cbc5aa4a9788921a8c293879b1c1d29fe21880b70ccb1e0433248e391c6470a534c31b2ae5238e8c888e28ccb1994452958094730cbc65648e797a20cbcb648bfd0f222e843e9831b0ea24394a2690ec91c71124adb46db8b121a645ff94952fa1199e18b8297089a149c3cd959e8ccb1a1c48688cd2b15194631986ba8b4f05b41e894b48a07381405b957089a710dc065897d2d8a5e52177c90b0f1d00960128ced004a0bbc2698503294a036c32d865f1b261e6c2b7884d12761b0c31a8a528a07196c32f8d930f36518cb7844d3804a2bd431a82ef004a134c3288d930d461afc49c8871126e244c49a91f3231e529406d84530d6a49840b496010a061e6c2b786671b2e35242d383d11a4607140a1812f16f5140ea5284530d6a49840ca867901b6580435c879b220e3524224850306260cbc96a8caa8a07140c2bd4651804a2fc2308c8e30f7d134e22684d314722bba269c44d0ca2364a1a7c0ad17fd092e33286da832f4b1c102402585de092c0cb8bbf294a040c1778025032e092c21b84d3177d009670582ef032e092c5df84530d6a4984a5280ed055a0254b0081f309c21ae41a79107158e239c34e86110049239e5639601220e114c35a9261294a03b4156809509c218f4012c635004a529406d85d30d86405c78c90051b7224d44738c2123e62882125c24b069f0bbc1978313032e31141a7847b0d850d3e49d8953174238ccab9424b85de0d3c21b824b09a7050c5aa424b85de0d3c21b81f1032e382c5348613152a1624b6492c30d322ffc3c68e3305fa03f426986b32fa23e6c54b9445049529a6177834f032e382c22a97f10d8624ec4a9893523e62fe4715879b175e26dc06580db1d0d0d3e0cb82ef069e11eca5280db0c6a2bec46fc6a31bbe1e6c268c93523e626da23dc63515350d3e1a781971c16138417785d30d721acc22a847b03e65294076910724c20ab401280950a061a742688611202e401478c88e7208918462fd85ef24ae2652281c0950b2a162431e84af202e41648028f19206e38b441188df0c0e1414827447b88aa1acc5d088ef19390d3e0cb8e0b05de113cb0086b316c21fec3c9847b0d860d3c49a893723e623ec5fc97f10f2626dc06d86110a3a043405680cb1c66580a23dc613152a16243038e6f09861a8c2938ddf120a15a21a7c2ef2c02065c8c08e4e832f140c0cb8635158d065e28186871cda0bbc0cb832f0f1a140c7058b610ff649b472c847b08fa386c5ec8a6920a204244ea8bff0f220d3a534cc290216146c96e41978a061a1c35286c1126a46141078e0b05de065c359845511de327461d45558d0e39b20cbc2ef0a062d843c987fb0d661a1c35286c1126a47cc0f68e0b19e2149c4db856901b6130c2aa8169033e065c84c840927ee15f43038a6905fa39e2534c7fb16c20bbc72c8e1a8aab49b43fd8b6106ba183465a8e1b0c7a19bc2c8843704164eec45382fc8a071a9434386c1126a4614934893710ea0bbc2818555065e042447e8bff14fd155634386a50d8224d48c29269089a08540b485550c2623f435984550b124bfc5348bb694ff18d453f4bb78d0e11344d386a50d8224d48c2926904961e4c4118bb7258a32ca2aac61311fa1acc2aa45038d4a1a1c3608935230a49a417785031d221a1c63e4e91865e1a9434386c1126a46149348b610f262edc65945039c160bbc28186870d4a1b0449a918524d231f2743c6111cf314740864cad87e65fc263ecd4f2c2a2bea281c6870d4a1b0449a918524d211344d380db042a05a45b08793176e1fec1ae84550d6624dc4898e792fe2140c3084bb79276254c7094611a02e2edc16e90048a0718f428e8503021a1844065857d18fa32b42d38ab29cf31a9434386c1126a4614226821502d21fec1ae92691cd539be31a8a929cdb2b1cb0a8cce9cd72e0c57d80211a55399682990170f4e413a6d7cdaf0a6530ee61d8ac69cb311541f38c6328b2395e3a092fc9ca707dcb8a80049c9f2a6c725cbd1235e2c6a723d745021939063c08ab89c671e045d74e2f8f023232716d017200a0b7c8294e1b958e2d348d78cc49c171ae42bd42e18e9e4dd417087aa952f2a5c3034dcb8d4a123a53fca7f1c0a2aca649c453192536be3b984229a7b1a8c6ef4ae98c6a18cc3148ae8958718a45614c93890a311608194a4945b06c451640c19f420302176c3c705d91be622586f898871a248e34bb79b96500a4bdc43912f52b7630a961c8a2b113c28a422787c21402015c02b044d290e2138a42957f0ca495e435ba39e0a6c22883292c5610d41ad4abb888e3b1240cc3d1103112660d68498860b10e41824a91888a111c5db4a7594a229d2544c42b04592826344842b1439194607386508fe33814649477d864a39e2302c6890d0e2d122fac42b22ea06c44fb42ef8efa0bbc35285f5148e) (ReplayFast.packedGroup 6 0x9941ce833f01152ffe5c680211a69239e19797f08d7b1af447386da95ef066498a48e7877a116c392c4352f951af601286bd11ce35ec31086b92d922644329872491cf009457b86870c421a8435f893910e2032cbca81211cde07140b4931511ce2efa57bc6b901960cbc5ff86fd19ee0c6c63646bd804a1af474f86bd0c421a1c35086bf126a47cc49b893910e22bdc75ec8750d0e2dbc7068d1495ef1adc22d8435065e4f4498a85f708fe036c0b4819307420e940e382651d4201f44e487930e6a26dc2498af7185d3a7e74f8ebb96da00846884e9f8d6e07cc22d8435065e4f4498a85f708fe03b40c9839907420e940cc826526723a843d086dd0e6a295401f849318d91af635e8e9f0c42392a74fc6870c4228b470d46bd8d7a1c1462246bd926a24dc8c288750d7a2f34b058b188d7b1a9434386350d7a49a4693cb7f1c1a349a74ec939109624ec4a98751238646dcb664e9788160d4a748c16f038d3a1e1ae89cf00ea068a12ec25d13f939e60b887ef0bc939be310967a9a7f327449d4be397c61bc469f4e6d88a6032c6fc832f2f2a19b4bf894a7247a498272cd6170e71330634386f11aa91af666086bd1695394e58c8e0d179938d607a96192dc928b622696e6804b01940128af480a31a1450e402580ca28b467f80250d72014471c8caa945b33fc0328d68837310ac34486a5088e06e435f8a1d145a4262485c90b22f138b6191846c99ff019457a80250e56009467f8c6300ca2fc43528e2d0c6a1b0c49a918524d63522716c32d230210dc248ccab1a46317c11a8321092133fe0328bf100ca009435292c1065a1b0449a8937230a49ac6a48cff16f64b0461d93f907ce10cc43a8cab16c21284ba491bd033e02b4002907a99ff2dec0108d2298fb0c84b504c4399fe582c5ae4b13962638345e34c21846a0ada5d2c781064617d2599d73122f126a66468d4f1c6a2d8a1e4c3c92d29019603286b50eba00922fac4292372101428140658bea019454d499998420b224c9c321046a422a1a7c34f2c0517d603285f513261a1c35286c11282236457397e51571264e0128065132617d62fa878d004a0cb4720901b15720c8455648678fa6419a2fac6870d4a0094360893b12a624dc631832d133217d49628abf08be4cac47d829b065a0d6c05680c704ca219c07987930f3e4a849269367196a19f475287772c064f743d545f58d0e1a94360893710ea2b6c5428ad3089621a42fa89a693331a1c360893710ea24d48f9802516c230ec3c98a851cd62b4c293856f10d217d606d80ad14b1019634389a900ca1b0c36086a31cdd094e21e80cb06564714621878680cb250446c8b33133226a42fa8065004a117c359859b06261ae441b9559105e1fcc1298ba5188710f414d80cb149925f614d897c974b2f6c1f1965b08522eba599c06513522f9a0abc7f510a505160ab814513d703bc079802293531a1c3529809133226a43528935230a49ac4a088d9044e30fa4d4c06513321a9449a918524d6350a0dfc45703e210f414d80cb255906e621581bf188627dc43981b92a8906fe8ba842b188606fc4fb45f580ca31f44cc85f52ed224dc4a0887511b25c444f5846d06462c245288ba48beb1a9462286a50d0e24d449b8941230a21d446c863524d6272c4d497e50bea2cca707c2271721328ebf28b3098fb019435c805100492a561fa96d72065264e35c8051906e117c359832b05360a9c73990231326573c21c932b1dbe293411f8265059e3ff402880670e1a1c5c7919063208609fc2799238933301944cc49eb87c65c423f1c3f720661b6e37183d90fc5019603289eb004a31f436d8a950d7211441968c632fe207c43438e3317f21a8c29386bb126e23ec2a080ad2f2a4d4c15082d701e60434048857a8db7009403289eb0db611441968c7d18c65fc41de8a950d0e2fe435186bb126e22dc6518bdb17a22ff45d78335085a5a6a63ecdf718f9382e3c096028db700941968c6323021a1c5b086db152a38cc5fc86a30d7624dc45088b719462e845e89589175d32b63c88e331946419a4f5c9eb0d4a00940328c630d0e18d4b0a86bf191a30fc49d8e2f193b254caec49eb8d4a0094196845100ca5fc41de9181164627ac343878d0c6a1e4435f893b1272254c4258c9d1906275461a83212035327664e8cad0fa6407c40e87a920cd32b663487812bb1327660a95ab197127ae196845113d6096c0cf80f3060e1074ace4c7d865a1144bf881f10b121a645ff89eb2fa202ecacd80f324ae0c2a631c32d053611ec26946db83e21b6a591c32d23020a6c26949eb886e2ffc96182fc88f7032c1ad42319c1a38146414065804a019458d8231175e27ac7024231853610d4118832d0d0e11ec5ed8bf90d660f448bc8e4f127624e44a9884b17421d44bb18c7d2d9908c61188baf1c6a2fe2118c2310d462fe2397c48f175d08c661d8dc917a1019634386a50462019439786352c2a1afc599893b0f02254caec8b228e5f2cfc5b087810c6a1e4cbb08321165901963528687004a019408ac6f116c5019621a832d16c2377c5c18793126a47cc4db80db2542296412d839d04ca022c08a80648463009419682310e5e1a9434386352c2a123c646472f8d4a1a1c1c086350d7e24dc43a8e0519062d842508c6308660ce41f380750602394c01c4231804a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132c14d881308c61ae441b926f0f2624d48f98e291cd5132e03084630d7220dc01282610c421a1c35086bf1282236449a91852e7e0f2498f926f0e7a07cca58944f0ffe0a7c0bb8e1b088a16644c289ec8793118c35c88371c962c6c7398e3714a22efc8d38bda84c3118c35c826103e6118441b931f0fca132c14d832b01ea4e34183816900ea09341d787391aaa1eec1e444cb8d0e1ca42658a891719132e2228cf684c330040dc8b8c832f513c3d08741139d056634386bb1276254c3c095d917410186130819700c2009426580251af6188434386a10d7e24dc47d878d19361ae441b86210f0235c4b019159015a056432944cb8d0e35ec35086210d7e24dc5b788751c0a326a130c19700c2098401286b703e610cc22a983d27a24c54a5380ed05b64e8c7708eaf08d3029424042dba7a2040c8c04261832e01841308621004a1ae416d878d08d238cc6fb865320a111a616d878d0d0e188401286b902de28b46fb865320a23f2c0d2918107ce0cb481483e50f02301216dc6a105b61cbc58d42db8d0e188435086bf126a461474089a90d0e188435086bf1276254c49b887508d2381416d44698d0e5b9c1fc86210d421afc49c884b126e21d459f8c1503fa1d441f2812108d220721e6ce0518e909860cb806104c10d3e35c85a484c31a1c01286b904c237dc3c68c0115fa194cb0a9051099638bc1f383e52051098638282319bbe24dc43a8cbd1c0a2e320cbc061032e08c43c686b919361e040704231804a1ae411886b727a20d1c3c680db15fa194c828983d0f02134463a4231886e1e3411882612b4a0ef434386a10c421afc49b88fb079a32b4719834f17f10f3634386a10c421afc49c88710f1a009435c8e6f02424eec34c865320a227543c081331971098634386a10c421afc49d895304c231d43c095d9185109863438a2d175e38ac5fc4231804a1c146ef893b12a632f43c095d918d9065e1188687004a60f49e880db04c21a8431081970d7d09869e880db307a1af2118c061004a098434386210d421afc49d8953126e21d41188b3f05b71e04aec8b2c84631a1c11842618d0e30043528ddf126e21d41188b8c832f24d48f9894b1c35045698a93d12746095410240618ce6065c03081150d6e118421c8687004a18d416d832b220e0fd413086a10d7e24d449c86e5117a21c44258171079a306c22488190e12389a1e6c3cd038e01f441d42db822a11840f9802505b60a6c07a8e5927190b6e0128635022a1adc2308439220e155434386a10d7e24e44258871126a22f41fa86e502e20b6c60d84491dfa2064384cf4f02421f2c72242db879a071c0e2807d02420b6a372ccc7164630da2aac6b708c2098666c8bff2ed108ee9168ea0822b1a1c01281a50dca18841fa811517a630dc0b783e51f8d0456b0a817117320f341fa8fc680c30454018c45508720d1415380250d720cbc23d8e6d019637dc47381a5040a2bf437e865306d60dbc7c18ff320aa3f2c52a88db00621c2436e8ecb209e08ec130800305022224802889300c11206b188ea085b73cd439a8e00822b115421c8687004a0cbc16d86a10c421afc49a893923e621c408a81f30d6e60f488393d1262a11fca5380db02d20ef441081c7267201f424084931852361463344818d6e1cd499d9804822b0b6c1978025034a120455f86870c421a8435f893910e21ae408a81712c2a229a08ac6870c421a8435f893710ea24d48c28bdb2dce38541fc80db14b202b40ff8114890300940d2868705b6188435086bf127221c41978455087215545ed8171149e3f8424083bd038e50945d082731fb1293e16d86870c421a8435f855517b605c401281a5127221c419786b9114e2e841e681c71fb63f8c14693731fc9229e1de81c717423f2c7e2828d0af6146c7e642db804a229cc1e82da914f009445386350d8624d48f98cf71b424f4406d8d84914f009416dccc11801065e339802505b63a7c45386870c42065c6a1961517cd229e74f86e5032f032c21e93152d924e8c0cb46e58d0e2f8a16dc67305b6318c372983d0d0e1a8431086bf126e21d449a91850652229cb7396151c2a0fe406d8a59015a07fc5b146e5804a60f43828c630d0e377c49a8937230a21d4372926b1ca50b6e3398025149e0b6c34386210d421afc49c8871086a11544738e6d01960ef410281211cde07140b88bda949f19cc01282db0d0e188435086bf126a47cc2aa88a727a2386c06d894b90da39aa453c6211c9d15563438621145a155216dc43508aa1a1c35c832f188a39b40658df9040a19b434c88a71136194c37e894b200a293c16d82dd134e3002622ccc118024f4406d86bd8d7a24dc3948c448d7b1a1c43a8d2711be33da339c6b90d7a19cc3add1a71ce630ec41b46738ce61af4012875b067210e422d86b91d3a07cc99c8d8d106e3ada74ec6871d393a2621c8e89053a116c19c81f3267208fc11e82bf03323a844bc938c9d3b3374624ca2d17cd1d6e22d8cd90c6a1b0c3ad86b717ff2c8c624475b8c6a1b0c49a91850eb52c8e1f28e9c8ce719cc35ec6870d7a2ffc5918ebb0d42188435f8935230a06fc06d80f51c2a2f9a75dc0251af52ffe0128bff1d3f3aec34386210d421afc75e893697ff1af40128bff307a1a1c31086a10d7e24d48c2829b086a0ca422d8e4b1c2a036c1838a5904b6) (ReplayFast.packedGroup 6 0x10bcb3b46c589021b1465a42ed85da201a693c6f508ba38d24d8c83719591b16362983d18061b1414d832b236620dc811832518ca26c45954cc78a5233e46378c03088a4f4498a92f101b605a49588d5705da233c66346c5906e32b460184470a5233e463783e10ea2331c46a89530d8a368a663d29114d610ac69b8db3171d330e047802299830ce4b1d4cb5ad2e1e340704cad8d6e1184b384c4593f20ce48cf814b08761ef49704c439902330c3338d2892c31fbca8d8619123225821abc13906ad307e073886c9837116c92094591cae20ca40bc751102d2ffe1eb95cc97c70f5c94648b58f1222d25e9c13f029e008a1abc7d306ad2d963af9018949f0c941e9846c9363111c21589b108d60c9463749b18d56111c46788d5230a254c10b80db0d7b31bcab783250d790c6618c8a4e8f2f0b24ae747958f321e5440747678f261ce465a46f386da1bca294c325063a309a0abc17902ae26c214cc5290f2e1de414c8766963f0f2c37c45a98afe18642d44b13800e04ea558c43315130fcc2434a598c2e4d62527c3e108cd27b6468891321f926fe35395d69353470c556494ba31e23a69e880db25a914f634585270a79229e08490f291270c7418b8ab0911320c441794b10e7a513c3ff85ed2c21219e3538527305d204e35a8e228ccf1aac3334807919e111418c83c708c9197632e84d68fe302dca798e048f770afc419474b8d1e5cb239cc4c30ad11cce00191c120aa201c82f472fa09e200482a4673a9320b5220dc32b073a0024195829b08360e746f5954a8cbb4e54185460f9eb6446c7ac430b8e7e482c185448189022c1a2fac6a710d912062408af529fe2a14347951d1572390470280b710f223fcabf8afa89032b9c583865d15ea12043c68ab91c820c8c2fa8a850c1e2a6c0aa827115a61e444338b008c1f0c8c33997e48903116c57a9543150a10ac2408a9b2a0a5804563902f160a2bec18e844501b61a9c235930310d91206aa18a8508562bd4240860f15f61aac223846b119e23548c28953042e036c556956f0d7b1d4474d465d8d5e2b9c57a8adb0cba2a6c2309505158e40bc930831d01b605a435e878d1c82040c80d46bd863a110caa18a85085611ac46782ed155919765738adb08862bd432e8ab91c820c8cbb2867391aa254c9ba857915d9197657a848115ce550c542842b15b6110c4c38af515f6149c35583cb14a225d437c8abb119e235405a80b102e605e48c291f312a61e2410b88e901b655bc3c985690b421ec4307c325155916863a5874f099d120656385d115f511a60b487fb01190d260f8843d01150466aa989348063168470640298ce60d240308025005200c46cc8d490232118435b8115262a4f44c1e94a71d724e8c927839388d20a9208cc1710c421cbc32e860f2de100c601486730692018401286b91bee00c431a86531b3235240b88fcb034a3ae49d186b727a21d741c5867902321202014c34900c200946cc86bd0d6e1d749e8931501b605a46a483d100c20d243108d4925820ffc49c884b10e224d448c88bd0d42071c0e280290fde0e4c2f496cd0e6613b413d92a5183e1e6caa946bda582009403083491b3218846a4961517e119ce1a480250d7a19cc98a8eb90e71120623081f3086e5e5421180a1854a02842404739a7a21adc2308349004a1eec34c8d53133a120429946bd8d7a0d2401281a500c23664350862117e205bc39c8d690f761a646fc93bb0f1a04847e789d52f0a352235ec34900c200949608d990c420ffc49b88751626585462143498d7a0d243f88155a62a17dc9e8819305fa055433c47f186921af413887bb804a1ae432980610c6a1e4482a8d970fa6348a1a4c06117e201841a480250f761af46cc8df72da25b9c2238d688f7701845f883490f7618841f386bd0876018401286b91bee5694b688653145a40a41f28c1e8f770184248c0251b310d2635e8061004a0d246cc87bb004a018435e8d990e5e0d266cc83492de205bc69186210d420f7434184371bf24eec2488121065a52d42268a4686930ffc49a918517e228b470a80db086e33b41a4832d09211eeeb7896eb0e7326d469146bda582009403086bd1b320ffc4a088d91ad21df462f472f87fe24d48c28bf12e7e35a2384c63507c6574235ec6bd05b619ca372d3d1020611fa35ed2c1004a01846cc867307ce10cc0308bf1145a56946764673a58200940308d9907fe24dc43a86731c1a348a339c06116f5183e22587ef163d169615080228b4304b41ee95928a7f21c429f81c48aab461c71044d18e3a107477b44cb991e38145b242af8fe22da2138c5f70c1e03b415785a104e2104406282fd03325542200ccbd1c7633da1ffc6a12d690f26214823186465e2a030c0611c720f241188061004a5b3c26586b7197a0ffc3ae8c7487ff1a1c35086bf088a24dc1f1822d1bfe32cc20083ff1bee149cb74884289971a1c65e86a10d7e24d48c2973f175d045621e80cb02290f26118806108c6009435c96c904c32bf432989be8497092c247423184c20184343802504621a8431086bf128223641e483e308da0c8c59f43c980c2098401282310d0e188435086bf1282236449b88751c0a1df460a42319b421a8c1184261804a018413086870d42188435f8935230a5cfc4a088d908c61ae441b83c903e61184937931f0e7a)) (q (ReplayFast.packedGroup 6 0x1ae441b926f061e2b1c67a8ccf0886511a62ed4b1133a516a1e6c3cd19d91fc634486bf19521a8c67744d1958e188467b415588c61ae44d887f1004a118423181f30d7220dc937931f0e7a13443f8802518ba05523f8cc5d198e07a423186b9106e49bc98f873d08c207cc3f884d1887213423f8c445063a1fc2663c4630d7220dc93781e918ba1adc23081f31c560c3c6904c5d998e317274bd75b14a1317634481f918b938ae0678439263e49bc39e826b1391331e23186b9106e38ac9368cc69c57118c35c8837263e49bc39e937108c61ae441b926f0d6e11840f9830f088a16643518afb288e367a0aad3d101da1adc23094a700522a140aa82d70d6e1184a53931527464afc9e8843b1bee5b6c1c992de970b187c3148b8498bb00a40128a85160a10ac62e4e018c4e1b0a187d5df0a5a0c3a3f8ca85171a1a8431087f10b7a4f6c5428b8d08d6498c4f14d21ae124f6c222831d150a2e2431592650d462e0a663c5990d421ca22ccc42b0d121662391c6a10e4525e6230822516c21fec0ce8978976f2edc3d74c5d8d42166215ac429062a0ad208fd19f2b46031405d811e98871a245ac4bcf8f361fbcc194a6d8d461662474c6152be51c263518708912b45e45c1482d8d72207c32b90588fe34f6cb8492648f6f10a455c47b38d124a9a387c043007a04321c9c1f310420e4c21146c588a607cc1cc83a508f2108c0528ea08bcf4794128878d2115160e22397c48ac30cd42249699280d119e226953e88174674462968a86b357740a68e0085e31a5c2c14259885a1a3c3f8840b2d09094621b8bd880ff024c0ea87b6803f09ac00f832f00fe007c1968cf883874cc436e91d880ff32fc6d18fbd1805007e6be8d3707ae007c03f8251084e0c4c1958cf92522234c43888d1116e233c8c7844522fa2e3c637820f262a05a466393d11b462c1c06d879b025a0bc417981c304da3a5a128c07f307a32fc03f8427062633e42229291119e463c4748da280ff109c1898c03088e119c467918500fe0cac9d68cf880ff32fc00f8c03088e0c4c2138467119e463c03f825119f231bc11a88d1116e46146d186ab04b22c1c4da809b042a36ac6ab81690ff62d8417f82790ab509661ac801e84a332fc1898da301ce222a03fcc03171e31bc65f807f1c562c1a03fc313003e15846d18cbf18de01fc2ba8d9080ff1aac75180e501be109c2238467119e461410a823511a221d4b2e8da911aa254c44e8a6d0ea60a4c14887b30f6201fc396877b04a2355c12c8fb7112a36ac0ba878884a3109c223846714da09422b0ccbf0a32368a1cfc5610bcd086e10d8f31213e09ec8404359ab9236c4090968706b10a16852847d212509e620893c284df003400481aa803f007c135c10327a1086e10d826f050e3cfa10dd0bd04da3dd200fc6c5065e0cb462e810b003d00ae015821b050a09ac85d421ba13a09e483f402ba216424c13790b2803f1b14197821b29b6007c3c69697065a5dc439d92fd0ebe4c9c270870f0055086e00f86c5065e5a5c3c6832d18de086c12282430dba002413182a59e9e0a9413c828f1e790a9685d82771ee1086e10d82a505060a147b842a59eaa0a1c885421ba12642741478f2e803f1b1419796970f1a0cb410d801f29b63fda00fc6c5065e0cb423e8c5d08ee5a5c3c6810b003d086e62e821b046a32fa10dcd2118862f3a00fce6308aa086c7ac801f048a090c36e86df00161e84152839f10593d669cf8397105a1dc488b421b9cc6509410d95e1048a090c37086df00160034b574c5d982631745cf8c270cce3192362c6c5035a20dc3f14f4fa2163d5413d90b29e073ec47d381b71e053b6602584bc805740b478e8fcf20ce00ac7fb4e4580ee068a5d6cbad1c8a2f3a04ac00b1db1024604a809100453d06b4391189e43044c9594ea7818e3a9a294c52919b60c6c62548019002000a780d3a30fbd392e0d68e4a9df700240ae4673ae0619ca435c86b0d013bce0f081dd012e193a777c18d03060992769c07503c92246abd889085c70cbc9fe423b8f4208ea08fc2cb0cde19b4930821f082e03c433c82e3023d22b693480e71106461445688cf0f365e32767d63d03b93b1618592209d7f03bcb024ebd867e0504aa84e2b87ee38aa75dc7fd0775395e3a883db1cad3ae604b864b03cd3ade1f383392e421d649938737139d3a7e311950a9d3b10c4add4e9b88621e0405b886d23ea560274cc431067207f4090963d03ce15d43274e6b9ff24a047fa4e598fa604e4b2e91dd2b4d395e86294db2109394e1e788169c9f0c849e2484588fa2112725c62511351c1e22187069c5704b411a8e2b1f59391611a8b9e9c7343f4ab288068ed3188c3b4458187de078a19bc3370b0138d631183708def52c437b48e98f3623a2717c217230a233cbb24e29888e38a2715d4df1fdd38a643a88d12ec9389e1eb8e9894330f8c50c4219a6ae0eea0b3d51b02ce0862711c09726350cf620e833d240d386e14581de8aab15549344d2786560a6c8d94c4587d23112128c3cb11aa227446888b7085208d419a82911efa0d4c1288805101d1b56195829b1a4d030606586790daa061c0604e018cd607726ffc32b05364714166966d021937ae05e826501a2023c0f24d85831e061413246c58d8a35f2694d1e7072132d63f783cf02fa546c8f48516900f) (q (ReplayFast.packedGroup 6 0x660648019198a348408cc4530715032600c811f198a33bc66e8453086607a40f986b7262a05a408c832f02b6460423f8393220e0ef40648a77153a2b143918abd09a21a2411d40c98d7213445a687f1126a24e448c88711096071c0e2807d025e124c95a8c1918460324612423b8ea21fbc35d822baaea206a08ccac718ea07a45a68689023207a45a684310d1210cc3c781fd19ea0484115869727a203b435b843308a607ccaef82ad1dae12d48fc835f0dc9046643a893722f233c2064c6971cf23bf440c857d02421f2c28a86808033047c35c801908c21adc064980125e24f4498a94a7070603b40c082cb0126046411d855f065e10d4132847f072615ec0e9852309630134258455fa7a2036c9788d2b1a46341c54b8c8284774c540b493d101b64bc4c008d1119f6343468586a108921e6ca98890f11620b7c63b80c104750b7e18b888a8233032400c9801262a4f442ba859f02d2036c9788b590d1234ac69a8d071a361e6c30f87ef0232194211dcd1119f634345a786a10c3e1fbc3cd86893065032600c818900322b4c00c85cf27a2036c98a91e50d6e03241978435061e2d64344846108fe033c076823b03320e941d08ea1168e0b7c34b84b50c5645e43e3893b0a4a254c2af877714d230d2315ca49185d0b7e35c81610ca62bf4bbc8841186108ee00c85cf27a2036c98a816923ca0324197830f16b21ae48838f010476194c57e86fd2ef2401416f8d2d1a4a34043f7862a861f10d457740c98b9e47949e880ed01b64c5400c86b916b20c3c56987db0d2e08ec0cc80c9096a1a246418d2b1a6a0c5c3cd87c70c425d84292981084771a5c98a86b708c23c046a987710a5a08ec44fc6e92cad1f6e56986b902c2194cbbc8d30861f00642e786b7262a05a49e880db08c22b4c8f28b592c021a240f9830f2bbe149469587c78d461e6c8bc89050add0c3e8f2830e8c5718ac31081188ee31adc23086970a2a354a397c47d0216079a38ec7c7068518aeaff8b588b9f006408f8d148377227c0dd81b51f51137e4b794111e69127e22997f083633c2c7ab81b11e09006623080191a420e2e13591cc8707137c9e98ea0814b4f4435b84611d5e02948bb8ea0822b24ec4a997ba80331adc230811f03e64f4498a94a701b603b40b480190872056c1c1832f230211fc88381152746069c91e88211dc2046c99c829507160e4c24f8a850d12173c309881f0c3e4fccb168ad715e62aa4224831b1145173e2e78751063642a41278ada8b9f1c8c5538aa9179e2a8224fc6b915fa194c55687510636437a1c9c6b708c24cec5a38ea087174c5423086b7294e069c08d923d2746441c712832f03e61ae4014838b0d2e1a0428a93b50a8e5db21c5c6b915fa194c802901705be414c41187a1168e000cb71872e870700640ad84390d7220dc38e415ba7a203b498a86b708c207cc0a1802512f238ac51487711026441c1978ea70f0a289473b8ea129623a9c0128785070608f421c82cd083a056c2a395de82b71ae43ed837d1e4200f42ba8ae90cb23d6c7958c588033056c1c5801915cd056e00c897915722bec56d8aad0f36238a00cc01902b60e2e219822b85b64f4407684610d6e529c98a93a307260e2c95f962682b7006401486b9106e15d44164019a7a203b423086b7294e4c540f98025032a204c17480190866127c34b95df0b12056c25a8ed70b9e0d8c1af804f045611fa24fc46112f2050c98a816927a2036c187d709061e127c3cd9179126e24ec49c887512a621c431591c318d118ae315812f0f1e07141e88c8c893f23f46598d9f093e353a187c63517061a8c3cd8901115e255c53c831716822d8a00cc979004a050c35c8019106e0c3a663c3170f361a8c224888b1697240445747718d72009441b8e2a86d30c6c3a987b0861f1adc23081f324de4c7c18783688033280c5b797471ae235dc00c91788a2b19ec28a42ad855a4e349e686788e3f0f3cab0449f87a2127a28ac6970e3e173a0cbc1970ee214525a3c73526b51c7623081f324de4c7ca27873d053e1c725a0c44911152abe30f8d5c9203243448091830d7529e68e18b1c8d3f33fc04fc69b2776027c10546518d46194224fc4310f1e5e3c43a8169126e498434f89a2823f047c66284630d7226c408f8189155e1adc08f846303e61ae453c95c90b7a1a6c98a8837093e044c937931f0e7a52c4a1a87a094f338dc53c449f88c61ae441b849e959b0c74350861f0f652abe08f8599085611147218acc893f118c24f45998d461662060c4fd1bf2216409e867101810626691806115a505563d0873f0c0d047e0aa8cc7155e38f408f81890c0a2d0422183cb30024f4498a8b4b168e036c0b486a10c3e1fbc35d89351272250445e955310962364baa4e3d998e33be0148ac6955f331c3448aaf03126004677894111b238f2677d75319d634f46774ac191ae2434ba98cf6955f07e4012802909a22b145608ca9126e24e44a0887510962364557917514a210e40908abd06723a249f8837d077a1f2c9458a9c998f331c2318d218d7226c2663c1e9169a331c21584630d7220dc7428afd0fe224dc43a8d2122e93a16937931f0e7a1adc34481f30d2e1344a2793310fe21dbcb08893710ea07fc056855f04d63a142d690e722a61ea48ac4d21958e04bc67a4cc792f2118435a846303e6) (ReplayFast.packedGroup 6 0xc743d98b1a89a305545078c4888032a3c7408ad482ab45f4014406580c2132400c815500ca224c573844527b611ac467918507ff2a6c9348afa80cb055403286890f32283c59f831d089a5c74b9f4065945a01920aac3ff112605542268ae7080237dc58044018d421a1430a87b724c90ffe0aa8df7089a27bc8c28935119e28b456e971f1c7632e20aaca9b00ca37dc3b1406589a20ffc4a088d92daa2f9a030c4c9003214540328155065e4be40308c011162479438588e282ab132403281550a6a01843c68cbd1bb61e0418b901b171a0424ad140618a6a018458241558032132428a806518021cbc6cc91e50e1626e465791e50e160fb422686a502aa100435f86132e2618a404b919b1b4d1cbe00c84c90a2a019460088b10e5e1a24471c9b91b411cbe8f28155967a3ef45bf40658992055447185150a6a01941f684550d66167439791cd2caa0cbc45fc44d0d4a1a1c6ef89a7126e24ec43a8953117e381464690e3182922fe29a878d167e1e0470982eb20111cbe28a81550a6a01941f684a082ab14540aa88e309920fb4250872f258226e46c9472f87da1284397843308aa11fc197859d2e1226e41f68b8311fa352c45f8c6091fb26e422686a52b0a32cc200c93710ea24d48c284312e9207f405684008943509c0a595a30176031417e80d1011e07720aac51511c60554264436d8d4a5c2435f893710ea58546a88c8d0f1e2d8a0aac02523ca263c19780cf2c560094359844d11fa162434b892d02aa184c50680e715f62e0c34484a082ab1624359892b06da05544ca4a0d8d4a57ba47ec44d2e12269c07388fd15f6128684c961502d212824c7c98f0d122e0c7de8b3e931f263c4dc8cb2931f11344828635213227ecb0a816901ce12862508d4e920b3ef457d48e38a2a132400c890511c525e61e78ba0921f024c661490588aa1674adf884523991cbe22a91cd2b7e18fc0a9872e908b2f6c5d08751079e093c42248e38a2a132400c802523ca1e644718a930f3645e449d895323862a1a471c0250d6611548f2879917f245e45918ba085df2fe48bc82ef17f922c60148af2914718a43198d8091170ef40ee483ba4d235aa206c6851b4d0b96172840c9053054c31f93c6903318cc6c347f18c5232e23f4c0e719651f6e3198d608b3f283c226859e8f8f56146bb47998d122c6a3b8c6890d0a2c5a3b1c68517f91d363148b6a8c57033c168456d80522b8a28ac4c90ada006428a862b099a1b9607d8b828c5713245b78689137235c2313c5cf1ae1132e2658d588b9f57b4934456d8032132428a8be7163616645fc455f8b322fca28ac55f0d4a15b428a81e91b6600a45798ae31bbe250446c898f155116163428d9e8adb157c2b68d7b0b0a568ca0680ad197a20a46cc45859bee2bf422686a5063a369c342934b24ca250421488d90fd115b635285cf0b0a509c0a589f92b4650342f896d1018a02ec17e861301a2023c35f81dd12820ef446c856c8b0b173c0129813089a1a9407d831d11fa161446b890d2696367a2e7c6b9106e173ca1395a30be20bf4322808f1e463134198875f2046179614690628b9f113401298132e3e2b842cfc9fb01ce35c22c2d5b108da0f8c559455f9802157c18e8ade8abf157c28acdb30a29157e35c88370662408a28ac1e90049134618e8317174d13260648cc4880304841af42b78c2a189c670419794223bb2064c0c900320adc0cb43cd97a6079a15bc3ed056e184c319862919ca33d40a997f2856f2efc35283ed0866115423f8c2906260cbc3a88c7507162d3421883cd0d12123c0a986bf19da24d449b8697230a21d44509749015a0d7c202844b199e0ce475b93f11cbe08cca558ed730220ada1e6c3ed0866115423f832f18ea30a41c58b4d08621a9435c8cf5023e561449a8937230a21d41e6974903fa02b4090835f0896333c2ce8e9887170fb4219845508fe0cbc8cf814b2f2a330433696ad020a20ea1afc3ed0866085410b816901b60774767808f0126107498e92be855b00bc589423b8d121a145a44197855a065c30f8cf6832f006406482ad177e1a9466e8447047627e46d9811f1582065a19bc22717250ab60648019177e1a9466e82ad0c6618a46728cf5146e0cda156ccdd0d4a0ab419bcced1bbe250446c822718510ab622386a5281a08ee5a68a0907c230a20e3c74f26ea1ec43bd877f0f320cdc3df405188520142064c0c91989065e66e97e518e9032600c80c9158e00a48f28bbf0c6a1a9429a8b4d0d12585435f8ccf126a24dc8c28875038e0a9c19780cf2c561a245068cf1032e2d8467b96e71c2a0fe407280df03fa07fc091812b0fea50e20e3c63500522efc35291e5169a1a2435f8939109624dc43a893512324614b0a8ccf18ea10c4ba481fd016602bc090812306f21f2c1f383390866561c506845519e2071467b816f1c2a03943c581c728b21254b1341c78fca0afc2f485e5102a1d8c26485850e9a1efa0e2c3e70d661fec60d411f8d0a33d2064c01919de1ae441b811f19ba032473e81c681932b1c5df81c50872502c09080c9177e1a941f18a19298633dc0b6926d199d047e08f981319ba071e5df8ac7038b06e45a6411f8d7220dc0648cdd177e2b1c67a84470d4a1a149a596152dce250446c811f24da10020adc42906461a1496c411fafca31c2064c6351585)))) (q (q (ReplayFast.packedGroup 6 0x79c0ee86132e2d0b2601b836d029610ec0f886b908be1bd430986fd08c620dc38195a3233e57242f88c45018a19b441795cf1d9647c426082c91f5e408c18f8c688e07184c2f885968dfb1bd4309836d006e560c2f896f68deb1a9401b836d02961ae437a865908c6111c37e8429106e467c82c86830c9e426450e809702d2222a37ec65908c61bd4352836d006e1ae42f788370d7e24d48c28c45191a3a0465e4659806e0db40a586b90cb2560cae488370f1a35a43c0906a8deb00dc1b6814b0d7257242f886450af5196601b9583193517ce1f48cc08bdf1a1465c45e59282236470745978c3e223a0bcc4310d120c8c96c4157926e21d4ba480b32e6a04a405781790f1624ec4a981c70b2e0c840ab436d86da11741b680372b06326c2238b3f2e8e1a94b8487f1143a154e1f08c1486db0db4b84983d006e560c5f38bf922f2250446c822717410db61b697090d4a1afc4a088d9006e154cac197e516dd154e1b697090aa5165e49b88752e9202cc057973502521e2c49d895311ee1d3c0e384f930865efa2a9c6a50d7e250446c80372b06154cbf28d768aa7154c2b6c6a50d7e165c4a04553806e560c22f86b9106e1a9435f893710ea5cd40908d710aa635ec8448d4307d258d42acce7b1899154e01b95830d4a1afc49b88751c0a35a451a973502525d2405780b31276254c2ce95591a861e4c225925913f6016c3c585751ac21d3c0e38547b0861eaa1b6c36d144e00dcac18629308a35da252c629167511ee3448b3e88bb60f45d7440188525e2a1b6d83d2dc10146350805106da30dc8448c4686db1a847338447213228740be836c80a32e645ce8b91172e110c02843b982fa2aea1b6c42918110d6e9b3865926410d3e1a78d391ead0d3e1a79651212d0d3e1418f3321410bbeb72818703021d7433b86f501ea117404982cb07720c320e8c1d1262900de01b834500ca1ae43ad8037068a019419582ef0536117c19e80250e460d3c12986e70f3a3b6a1a7c36d069e0bbc43e8a110d8224d44a0918511b210041ad8e81044e2a821b6c025069e0bbc579856d1bbe250446c822715510d3e01b834500ca11ec17788fd10fa0cf401287230d8224d48c28b05069e2a6a1adca7515190d3e7408ada867b117c99584390656033c19e962b01150bbe1a280650d720bbc41b803708be4cac01484391ce6022c19ec43905360cac06780bf0a060b4c526833d00450bbe01b834500ca00a4067835a851b1a1458040e1a2f22fca01bc03700521e3435c8af51c82038401b802914a621f41449753153624d48c28e8115b60d14bde8064851300a40128b048503235c4869752806f0a342ba834500ca00dc3af9063252e0a040858f22850339cc147827b050e40cc8078ffd05f627ba01bc28d0aea20b401b861315d20d3c2c4892b05021d7cb7e809900d60db2140c575006e0a348118f230ebe1794b7e4037806e0a342ba90230ebe418c94b82750502403c9c18ffc806f0d14032828d0aea20b482c86b910fa28944c1803701b63c8c811882d24da0a2201bcf230d2e16547398559021a41ac2a485532bbe17bca3f90430be63f54826802d0e06000c273803709490a261fa8a9520660a2473395e913f6112c61b428d868a019435c82ef0d7220dc146834500ca1ae42a38575103e195c3af86fd209e1f64765880120a902fe15080ef0a5e02fc05546fd865a1f242ba86570ebe399219ec0f30679151e14685890d2e0d1403286b9106e0cb495e86fd145a1f64259875f23f20dac390877701aa151cbe84745971a3a045b147058d421c1237ec995131e3cdc50c428d851a15d457446598e8a1832146c6b9068a019414682efaf7a20da146c34500ca19640f486b90ca621f441b832d0d861bf449b8875146e210414686dd05dd0a36993904f05020a347f9895d1e31210680288411b7209a4a658ff2946f31a45968aad0f1e3052164c45f05920be4766465990fa07a41a280650d7220dc1969181132a0bbe35c85750ebe19641779017209e210414694191e310db6942895d09250bbeb848b2d05de0db455642ef950e0bbc5c8498f88be208c3f9898e932b1e7c3fb8994945b588c1b7962e944b1144bda4a1985922652508c6890d0e29f2506d653126d183e7ad860f22363d747b249ef85ee0d924c7ced51db5169678c904f09e640da0ddc1bb1ab637120ddd0ef1b7e3d420d8c1bb03610c362d2960c85470a8c186492d88621a240fe47c98592162c3e448e3a1c2238c3d287a72295238e8aa87a9229915662ac810c8f93208c3e482c890fb0d14c1e80648a070cac14d8439269d0ffe03b8382869f162490241718862140a032c1710032018403288e309920d3c47e83ff10fa5d4a47ec68915090ffe264817100320ffa1a7c3e7089e10cc2e986b923ca37dc4738a531536194c57e834f1d6e1e34226909902d20d74411944291c705c4030801911632a6c56d84bf897e3a02241c433090505c60308065099200643108171089a57b44f747b78b9e2e0a397c3d109a105c60b883e708663adc5d083e5253105c62e981a517b605c41e884d106362e82268cfd51f8e11f47e2415581ce2bea032c06109920064032815515ce134422286a1063a187c3d98a8489a32b9c6fb831d16022b744a088d908da0f84556415589a2055439781b90dc91cbe31086a1088a) (q (ReplayFast.packedGroup 6 0x4c540b480190c2a158622483350d420f1430f87ef0ac20e4433494a88c2b167c344983d003215d46788ce5078a1fbc32895750ed1167e0c3821d307a4f4406d80190d422d342ba8b8314462dcc1e287ef0f361da448089688ab357f407880ed0516062c31f85210ab1165ea9488c28adf334c66a80b71c1515662c48556830f1ae4c1e8187262a06049e886790292118435b94a705fa5e544d8455386462cca23dc3d712822364716441f864621dc8bc42b78fa60ada0c3d801030e107c6d38689307a11ea280cd9d19e616646b9441f830e2e22177d18f05bd061ec1e801930021a14177965d10ea24dc56e841f030e368469e8d98883f60f400c965d10ea23449789801126e2b7420f868522f235b2177d3d101b660f4c0092f105de2d3220fc41f199a38ec64444a187ae285a23dc019262a05a497886a11aa233d419a84490c3e0f143f786bb2e520e421c5c6150a4e1aec49a91f3123215bc9cd8946856f0f14b4541879bca4bc415b81870c524f4406d836d9aaa32f46638da0830f061c00c93151bca0ffc97880270d7218543c885750c9e0de46a78d450fa6131489c42f38d422f3a15bc1870032379467a82f30aea0ada179ccf70d420e2a177cb3f052e0db45c18b8d16c61e6c18b861508920bca0c3c2ef2dca03d4196818703020ba4086445d9d42105ea58981487175d9c87e4379866a0f1471c436d8d421cc2179cb4b05e50d7e5f387810646229a19dc1531d710ab68f693230a45052e29992ea81bb2ae45568af500a31e0469f86ba804f01440a582ad068a009c00c80dd0f32018406497531282236471d8be7068a009c030801901ba00dc02881530ba610cc1f6833b0672113c9f88eb91d9e0d7c5f5433b868a00dc028815307da3ae40138061003203743cc97531272212c5ed8beb0fde25e43b442ad868a009c00c8baf01bb0d1401380610c3e03720a5c9f9006d037601b805113f20374344814b068a009c0648a0f08f638ec467918524d22e0a06ec051006e27e41a2802700c21a8435f894111b224dc43a80c9089a42640ba89fb01c60374073814b00a2165419d8345006e06b459c974703fa07fc4ff82ac867738ec2cf414b868a009c030861f068a00dc1f6843300a237b40a9802700c2174c0a58689042a0ce422793f11d723b3c19d835fac7a52acad98eb713bd052e1a2803707da10cc0288ded004e0324226815300c21a844fd86bf2132039c49a816902fa461437a8ecf082e0ce4b56847f020a22fc1af8d4680a30d1401380610d42174c00c80c900a22fec3b186bf128223640a58be71c762eba0a5c345004e00641b68051163600dc1c58ba080a30d140138061006e0de430f8051068a009c064844d06da018435080370d7e42644a0817d11b2052c2f98d431c7632320a5cb3f1c762dba028c345004e018430f8345006e0de401380c9089a0db44fd909901ce05a435c834500c2174c028814b17050de69a09708856b38ec6f182b486db0d1401380610ba60064064836d17f632a44a088d9175e38ec5f38345004e01842e9801906da2fec654893710ea1a245d79735024200dc35c843307da014422e8339089e0de43de96e325fa0eca22ec6b9068a00dc01380610ba600641b68bfb195224dc43a8689175e5cd4090805107da10cc064826f2ff21154422847e86db0d1401380610c3e0db41a280270192113434480610ba600dc35c89fb195242640738937128205a443a88d92e6a38ec09080511ae10db61a2802700c2174c2cb80c9089a1a243f489fa80a30fb47794027804e00dc028983d13f22c6c01b805106da20a434484a1004e60f4140cc0105022e821b6c4a1004e60f41b68bdb0d12294446b890d2ea630021b6c4a108c6009cc1e96d717b6128423186b9106e01442c480370c7e11740138153307a110c6e7836d27022fc222ec02708b912860138037307a560c5f3421596c612fc5c641739af612fc6a14027806e01444fc815302e60854223802707d24f6c2509765119e46148b981691b8e078c3f285010e16399c19d83e11c6914060288037004e0fa40a9821513f2111c0b984a10a025d94467918522e605a40f18a230ad91406028803713f205cc10a984509410a061408226894311ec2509753197912864a088d90aa65c62013c215088e05cc01b805113f2009cbb288cf230a61143a24027842a00dc02889f905b2009a10ac051006e560c10a83e908ae1ae441b81532c6a1ae441b8558842b05cc01b805113f2560c2508689042a1962250cb5b097e2db20b9c03700a227e40a982d910521bf401384470b1218fcbb288d311ae212c48681730d064b0473385cb07c258bc3a887cb154620720b9d8451129009e35284470a02085c8b9847b191a128459f89ff182a0f1c0b988d7064a5d04486861d005e45e401346fd806e01444fc95830d4a054c64d8509941e162431f8b6f1a86313424787510d820f3c6b489392c5e4e0442587db0a111966ba98d7a842b08546bd817d1a8514068c288cf09432cfc5288c8c86db1f643eb86b30f2d08563528935230a45cc10a844b1a850b262218bda80a300dc1b685f30296572432c8463059260f435c88370f1a41ac37e84a117f63004b6b850100a112862f884a10c8a0ef43af846d0e071ea483146fd806e235c48686fd0be2184c36146fd8ec62fec83c8c008deb) (ReplayFast.packedGroup 6 0x24346ef81e3168a3ef45ba41e38c6615d45a18fbd16e104ee087800701c204ec0f1984502f310ac34486a50d72092c49a89371282461443a88d922e645d44fb816902f1092e6ef9179194d078e352802703c62cdc59882ab1bbd078e35297e511ae24346ef8b510d4a5f9446b890d1bbe234446a8953116e228446783230852111c0f6978b0cc2187c5bc8fb70d660a545ae413b821e001c09d98450c6615d46524197804e320a09dc0070aea288a087c0e1000e043c0cb813b0d12061c20f8bf8832f1a240c382a90f9104ee0c38027174604ec2218bc11f6e187c5e6413b864610ac344846b11ae24348bc8bc8821f061c58d4007821e0384013813b000e1a2434383b916a1001e09d86a50d7e250446c893710ea111c84c81692bd216540d686b92eca001c2138659143a45d40bcc3bd0242078c2bd413b830e04ec2f286c2827704ec0138187032e2e940c38bed07ae0bca09dc027030e05e40cb410f81c2092c087868902760ee636182ab888e250446c8a6b0c0904ee013975b1945043e29a85950d4a1afc4a088d9126e21d422390992bd206b4bf280070cb229ac8ba972d026a0274776885d13a200d2003c05b004e328c4f891752e5a00bc087813b013a001a125c6c304960aa64a088d9030e383a125c6c312822364191846d07ae061c01386f4825313244dc8d0c81c303840c381290556092c5f08b6b192a372c6b2424b9406009c3a682a910f221d447f893704961a94360424b974e2f7405b824a855704a40708a03030e009c23d86a50d7e24dc43a82ab16d61d1464a42ab81c2009c0948a03030e11ec35286bf126e21d41548b3516ce014459242a98e8a1e5a094c0e1025215d4b6941298aea03840138a03030e185435286bf126e21d4094823b0df504de35281370d7d08ee3a7875f209d056e1df83b881c30384094815b0d1210ac11d82a914265e2c1928c0e85530384c22815a847708ec01398450c5231fa11dc42b0d12111c3528a0921321afc1de8169126e21d49d481fc82b703840ad84a501c204a40ad84010e621d6cbf288d1119e46148b9816911aa254c45b88a123e6111c35281ed16fa45e407d865f0cc208ec5c286b3052a2d7c5b087fb0f261ce4306429587ae0c8c2138335118e0a543b487930f5e1ec415582a9101a37723b4c45f24aa0c443f2824d1efd1d6e314815a8e63250446c838f0c0910060138b5316620c8c342840082b7061c3b4815a832f2e8c5e38ba5161905e60cb86c281c305e40c3875b0ee21ef43988a1301c11f268bc8ba88eb7009c3148bca82f3061c0bc81870ee21ef4398875a8f7b061c58a819722f105e63b88178838f13242cc8bc882f3009c5e49179128223641138b94825305e40948b770c26061c013847b0d4a1afc49b8875038e1ece3a28c950f2f597463b47459c0a24b46b281391a15071e3098129030e05e423d817902522ddc3528b67166a071c592447b961e2e9cbf68bdc838f184c028417982522ddc30981790d4a111c35f894111b259cc3098b770d7e250446c8187004e056cbb287b3064a301a0bcc1290c26061c23d802702b62e8c5d28bc6825305e45018613030e009c30a86a50d7e24d449b918510ea1d14094965d038e20ec66b41c78c2605e45018027030e185435286bf126e21d43a281292cba32542ba845f0c26280c35286bf1272212c49d8953126e21d435c86fb0c9e1d3c3598c4702af0c841ed87b1236e206a094c02718ee343430986a50d7e24dc43a9749015e24b4687893b12a61ae42ba81290c9d04de92c844b02ae27ea094cd090e9e04dc0948a1518561d7c1908f990f6203943c9878b16c2071c67d474582f2184c5018027030e185435286bf0aea2d3c5b587d31272212c49b88750c261bec3a7881d07b62c9230aca031786185443a893715e21aea0bcc61302f21d143b4c4470d4a1da41eb8a088ed3111c32c868516765d6cbb2475d88b60eea3a2c74502f11d6e35f86a3143d1d160c3861308f711ec3618731926e250443a88d92cba2eac37ec3232d1d11ee0c38b17032e2b747008b190c8a2c420cbc18708f62c220bcc6130dfa111c3528535030e009c0ad86892bd21afc84c893700b621d48ba972d021e00bc04e817913e2065a37ec187004e2f2c5d186f515ba38045e6864517891bd6191894111b211b4334c3e11729196622386a5084e1afc50e894107a62364302415b804e2d4c598815b16191856587965d17c1181622397651639167e0138d148ac305940fa92d08ab3013ca6d89de8a7712bc2e694ef009d0abe1578d628a5f1a5c340852f05e112b61e2836d8fde1da210ec58d2701061e0c3821d27a2036c97885590a7612b4b89836c8a77061c10e8559307a33da179c6890aa508760c3821d0b3e4bc4179853b16c6323430f8a7f1a910bcec1e8187043a4f4498a859f003205a406d853b25820bcc2b0865885e7187c1798b828ac307ac2b0453b830e0874c1e859f0a7631d2256d31527a203b416580930ab20ffcc1e92f10c960e4c256453b8c0a1a846768b4d19e2187c3c080b70a75167e2cf92f1191a061c97884610d6e529c98a8181307a4f44076828b0596024c25a82e9009e167c667855907fe15d41358d4f1a8a1e6c18b84c50bb252e486d459fb07a4f4406d931502d2167c344861518ea1966659861f05e518562cf81eb307a))) (q (ReplayFast.packedGroup 6 0x210c2938b8282b7056c1afc6a11801056e58d868702b62ff2109d7ed16b1056eaf9950681d3001c07491e502b6366400391e5004e084c3c88d97000e479401387d305e635241f5835986b2317a109d1e51a45056e00380e923ca061c5f840e9804e1e4400381870d72056c109835f1426365c6d3953701d235421afcb89171a061c003802702b6084c3c882f316c60fac3e98027165a0d661ed82350ea24254a6d910c84272ff458d8c010fa604e487e89171176569c5d0415b97a234d469184bf0f221ae468380e987d615d4327807f8ebe1d82003c15b1936001c0748359029a4d74062821300fe25fa109c027030e056c0038359029a4d745f38d1502e6060c33582fd011e077c3258d61189a4b6c109435982b6009c35c8791132220dc83943558fa60f6c3aa88912b4d0bce3e983c50815047e2168235023d056e179815b01d232ac34386a52f8627140cb42f382b608260c38bae80ff053470b807f26ba12bc05d80d082b7056c179815b030e009c1aa8bd080ff053431f858904124d740f081df082202ec047807e86ab2e841c788d7121a34f45fc42e1888e1a9448e415b82b603a40038355004e061c0748bf108525b446918d97088e0b821aac14d0c7e385c9ae8047017625fc0688520846314341df415b82b608c4179c68707910ad6350835484f311145df4231830e056c0038231029a4d7407486b90f1a20dc1af415b81d23664118842901d2001c0c380270d4209e45488bf11a46056c6a48183029a10a49ae80ad0cd60bf4047835903be0ef43098a1d148e399c11a82b484f3001c118814d26ba03141048027030e03a45f886a108521ae43c6883720d627540ad8d49030619ac17e89eb011e096c0ef827900f6192c49f42938d0e0a4c6954231878210a4179868704610bce1e084470d4a10a4074802707a61f3468f82f324750f4e07480270c3e111c2b686851a3a3a2cb3943c1804e061c0748bf10d721e445e88bfd0fa61e3441b878122d90efe221975886ab187c91d43538c5218cc6c442f38c523652157cbd1046a2e82114c64503bd047e1e0835481d303a408f8c9a81c303845f3411f81d2001cae480270d72537c2cf8c4d046a20dc7fe40e9800e156c20984252b9204f4b4f80cd1b6203a43528447023e17bc15780db134d047e2ad8413084a572409e969f019a36c422386a50452047c1df82afa63a008c04792670626043208fc58501f6047a114c027017e27ac0118575011e537c08683132f161a147338d311b16084e11a87530ebe3fd2074c187175e061c0038db10ec6156c21295c9027a0484b4f80cd01d204ee5fc8a6d177d03a60c380bf13d6008c2ba808f021a0c4c5f5802717f22f445fe8ba10d46497c11a83d3126e250445b88d901d20d4a087ca131aed001e200868903d60bcc00380db030e009c578813b0452269c36082130812112c49a893723e621d415787b3021e3244642852714423edc42185db192d043e01382f3080208a409d8689000e036c4d383f9030e2bc4360893710ea07fc25087b30b2a07f409080ad055e23ec226844b035a15bc70280ef01e634ec0c18fb70046359c049861f021e192c29d44a19a1602dc63b422985e6326c1798401004e34542508d7702761a2400380db134e112c6a18fb70aea35ec557822889431a24b2e88752f5635c223dc321203104ee179813a883f07940ee864b02c9100600382f3030e2c3c2008b670d0e1a940f680db16d2149c6ef89a7042624d4204844b23e623245ad8a21136e176c3c98b6116d910061798007166a2c9419087510aea040c5b2404f896a013cac794ef2c7d0ee60e990de85e70ee400382f301b61a24b6f43bf81b638ba0c1c1831d790bce1dc8689030e0bcc5d485e522f10bce344818705e6235c486917917f10bce01381870dfa2f2433482f287730ee4352800701b6111c10b9185119e009cb398ca28773061c0138b0d0f321ef21c4c4470d4a1a2448e42e18d4a1282149c9b909910a466b889b919b9092e1eb8169157505e6170874f0a7213dc2ef84c7101e2052070cd711f7a3372003c29104961a240bc86a5000e038401382930712324463b8ddf085e24dc43a81fd0242187c3198c9709963edc4e5925902d216021c4c6a5091e187c6b38fb71a76009c34486a50d82496449b81690c6621d46ac892d02421602149c291000e15d43ed42918522092c003829319350aa63a883db103620743f58795101e1de43d54293afda35a2087d7ed021d0a460038c9b04961a240bc86a50d7e24dc43a800701c224b409082291af63edc2844229804e34546b885750a6a16540d6810e81671a2435286bf126e21d449681272e9202bc0598939109624ec4a9844b24b20f144d3805b0712206c402878b0fa21f3c3f687950f7e1dec3d5410f8d121a9435f893710ea24b40939749015e02cc49c884b1276254c47b889d02f6043c5178c410f120c8411a875107b621540428292821f13143a784f709f20aa4190823507b6043c11482908553276c45a417b81ca05ecaf3424b800e2dba0f1d19d118a12b20bcc0070277061c5f3410f864208d4aec83db0f6247dc148877b10361cb425387e70c21001e09d810f000e03840f1824b02f218cc2ba82a8855707dc29742a998e6166464f424b800e043c09d984503c7078c59780fb1671078e35297e511ae) (q (ReplayFast.packedGroup 6 0x36cc09d824b084e1ae4b6f978b01b60c4c24b424b899203ee07d8d2a8277089c0038df90d06349c6d980c117a2109c09d422796de089c25682e125825c2422386a5084e12d438586b3049615d49808aa307ae2dcc3f28370896b111c7338e8b14d512b625684b50f322d3418e8b830f364f4406d8a40896b089c21384ad0d7226c45858a6d162912b600384a78daa2c6a113c4a7095a1a946ef894111b2089c59644ad96b2129c25686e5099112b6003833d16f5129e003802b16351296352861f0b2e4672250c32b0d6655bc24b8823018e02f4068860a892f610408642f18fde187c2cb892e85570aac178448f8d165522245c6a71d3d11eea4e867288df10cc75b4319888a0c62212c32f09a50226009808888171a1c9494409886e1a7a200c6e10de50f4e2138be2879336cc2f943c1818e140a1dfca7b09010ede0148a1086bf10dcad2409f886e027a171c43505c50d66195897c86ab294c2404051854e0142032c34500c901861a28060823b047438e40c9868a0322014c1ad00510d4622f88ea869b10acbe442b38d32122a0c3c93d02c505660fa88e48113006c24b402b8daa0062003c2b302b21a94015834d0c96025c00380511bda02240c38027167e320c6ef893710ea5d4409097f303be0fac0b4925919190d3635c80890af50ace028808919550916bfb81de830f1a243438b36811315d40288ca501121a240ac86a50d8224dc43a818700561a5c028802719065d440908cbd0c66162431f8e5b28fa1722104c4c508dd061e2ba8051194a174c003857502b20224344805119661d3c4dc84c518ea0cb432e8a9e82b30144104408980a2001c0158ded167d01460ac82450d4a123c0138007005601442ba878d012e056412286890d72364c7de917919da24dc1968875030e5d24044924a848b0144003802b1bda009c3258159170615d43c68b7b0f02199c5a6832d16b2143c4c98b2c830f1a2435286c1126e21d44969749024202b40ee8de1021901463af815900a2001c3528027091e061c68d824502b63162122c02b004e379cac792db29be53bcb1f8d82830f056434480070d4a00ac01386c1126e24ec49c887512a6212cba4892d015a048415982450e9e18cc0c342459bce090c12294110a1e156400486dd26310ace61a83210ea6576480c906305660cb423e810b1fea535c60b4051800e00ac6f6802716b21d7c59681590d4a001c0158ded004e288c0ad8de72b1e4b6ca6f94ef2c7e4b040288b7a86970404a0d41879fea0d341a84159800e00ac0c3802702b20d2a1a9c79916362fe448581fc82b3192c04b82f317a20abc0ac8ba08697001c0c380270ebe0d2c1a98bc502b62e6a1a9c74f055e3fd21a5c007005637b40c380271bce563c12182452822537ca77800d00121b741a585cd0c2618fc26e89df16225fb45f442f384864b6ca6f853a850b200c83442518c661a84abb84ac82b71d440ad4089848653bc10980890c9615ea109cde718f6563c96d96a2832f08d4190908682b708d48ed90a0805700ac65c862902b600ac0cb87d30d4a561449c884b108e30520cbc02b032d056e0c3802b175d05667fe8137846a0f6c3808c7c823f211c59640e990e659745b940b3a9be50440f3402b823e009c003802b04a20ef48f280b30f1a18a4698813718d208d40748284826f31a48f2835f01d31e046cb402b8166184c003802b012e047c21b95a523ca009c3c680e904a2187c6d38c5b18d205646cb402b800e047c8f280b3004e228c3c0878d0c52056c01583bd04a204dc11a828506bd00ae0598027000e047c8f288a30f021e34314861f06a610dc30995a504a21d7c62d802b026d056e3198d1682b31e04bb8411f8166047c0748a270d4a056424785751b2d05663198d8a826f18cc629411f830e2ff4074c6290167009c0c3800701d204dc3c880b323ca5b443c6825102b21a940ad87d3023e19148ab909b046a1e0462f415bada231a40288d96823f001c01387d3023e056cbff83eb16c20c4c1ac879305e5056e6a48051187d047e3e986bf078a24dc49c88b71096047c94b881c82b32ff45f882af0fa61e0485140b381d2001c01380b307d606445b087fb1c3e0edc20893fd12da4dac1aa40b381d2061c0038027026e1e440ac815b0c8a41543e98b8918d229746cf8751016635420add7090ebe279449b83bf02b6084c6348d8b065a1d5423d43bf90ea2d8cb2e8d50842707b4225833502b631a46c58cf50eaa3984b4c415b8fa621d445b965d023e2cb20accbfd02b62f6c1f581911c4605645f5415b8fa6056c5d0413797a234c434286a504262d64218838f026e048468383eb03222d843fd8e1f03ba0edc208936b27f9084e8f28212826f1a1450d97ed1a4615d468d81371a550e3e3528a0d0d7d056658d8bfd02b22e82109c2131a450d56b6381dc85e71e045db415b823e55ecbb1415982720d52074c02702b61e440ac86a5071e03a434383bf05e6014463443bf8d0e014463642f38d4a1a1c35d8937122624d43c081ed085a14d43c68007004e15fc179832d00a21f4c6148ef90b4614dc33242f3886e4ff41af82f3187d0d7e11a83210bcd0566074818706be05621c7c0e9030e009c5e886a504271a1c0288c3482b703a429a878d0d0e061c013821302b607b435297ed0f022e2435d8b8d126e15fc3c887d31df2) (ReplayFast.packedGroup 6 0xd40158017000e018419784550aea47341498d2281733edc1f74061818200ac01a84c90d1202e40308129006a132401584cd018102e622680c10d12187c4fd80e7017235c2015c035000e00ac09a832f08aa47345e84135806a1324003802b01821a2409a833682771d4409d41358992001c01580c1026a01840e34135888a2b340604035818200d400b8007026a05e419782e30aea09146c9844d0d4a10bc34481eb1bbe269c49b893b18ce353c4a9831b23860cd472682e4848b1a244dc4179806a03041c48689052104d600b80350182284c04b8007026a0b8c0bc8cf1048a192c3228cf2848b1a248bc893710ea5d440908245199d05e625f8cce826b00d4060838919b904563449179126e21d443480b12ea2049c09a8939109624ec4a9861f02f6129c40287891e920aa44598326806b001c00b80350aea0cbc060868902f209e41b982f117f20454949837117dd0dce0038017006a05e45df4371adc2102a178c017012e192c2ba8c010d662fc45fc80070d461e6c29382f110da15a406d84c3021a3614a9c42f1a3e6253c8e18ba084f31a8430f86bb177e04565fc8115174105e6197843508aa11fc171809727a24c54c0080ed07260b2c1ff81d30a46031c25584b0806b0304344803505e205e413c833797be1e6c704917884f3030401a82f102f2284c1a28689088a59cc46888d710ea2434ba881210abe005c06086891d7245e41f78fb717e905e6509868917662ee413c92b702f10c66ac28a3d100d0bc61a2801701824f44c0092f101da03c414c8a130a0100d6060868905e20c4c1359753127625044a988d92d1e2f7c01a8bb285e3187c35080c1085e005c04b868905e21aec49b894110ea236443480ad021a15d406d833706322f7c46f8bdc866f0cdc5d942f18c3e1a84060842f068a005c34493d1262a4bc407680f101b605a42ba86bb126e244c87e82f105320c646b288df1ad50c6622282b485330a2c14c42f181821a84344861f0d7624dc48990fd10ea0d1400b975102420a6466b82f119950a661f78eb884f32ef47db8bba849f0fbc0f3401d85960dca00bc017000e007413c88491a36001c13c832b258a0b8c12780c10d12284c14c845f000e0a6c6a28d8b1b1e496435989950c7e16240b48edb1046182a13cc24f1ac21a9422380c10d123d8c1928c58849f001c36a8bea84971a94223824a803b093c0608017003a1d7c003832f05c6339414c8d8f11de09e214cc4bf1a89007614c8d610992007430f80611a350a661a28ce5063233f46b0844d085e1a9414c96d901ce206218cc689085e284c672844d1ac20ad46c58fb71b1d093e00b8007049e0cbc171875f06322ed45248b9a8633441c67282799a8a4a2462c424f802e1ae44d88bea81c7208c4fa4017802e117c00386b901c60b8c424875f049e0946067857a849f10d414d832b23be0b3410a966d282624944ef40e38d7220dc3b240c997ce3a5c5ed402f885e1a245f38bf917b60f5c2854017800e005c22a875f065e473401784c901c630d2017c0c1002e001c3af80c90d1218cc35286bf126e21d419782e3142621a4056802f089a27ec06d810d0e9e0dc2017c633005e33d467b874f092d03260038455065e4734064802b09922e54071c74f147d03263198007065e10d422a847f05c60324071874f04a209e45d08c010636093c47790a884f34c54c00910703a6073c6368f3921bd09466aa8de517b5038e3198007065e10d422a847f05c60304344874f04a230fc5ed831b07724c52064c0c10d1200bc5df980119ed00be1288cce802f03043448633005e0d1428a80c9002e250446c80e301720a42071c007068a00ac18c80c08173007406040358f36380a017c63301821ae4690883704f20a6468a80c10d1218cc35286bf1272212c49d895311ee24dc43a893500a2284c43497511aee00bc0938cdd146a11344fd9099013a038c01a87f9080e217405c8d7a84f318cc3618be704f22f4214cc689094905e6528968f063a2ec205cc0b9053205e2253c127005e24e4425893b12a602c440282a91169129635286bf1282236421589f725b20f5c18e84c886332f9c2158319174109e64a088d904f259ca24bc63f209d0dc675a875f20320b7480343058ac6039406f88c90ff217743dc858685c304e424e851284970f5cb6c422b8c96386a113c3e906090856a0d810c818303040038435065e1ae410a825723ca032c6d982051072043409e857b08aa5fc40ec91b31f4201cc4a68a5511b659141684215800e03041718b630456092c3438227042a001c06082e3086a0cbc22a8b2d06361d4412782e1163612945c686b311de42a473b87350e26340c5c1879b21590b866f29107072642a2125c00701820b8c5b1822b042a001c06082e3086a0cbc22a847f16f62cb4067831b0ea2093c2ba875f1446437c85481db2b7a0432115c2151699089e0608007065e11548e68b58842b001c06082e31a4e2d8c1158687044e1a9400380c1086a0b8c228950d1a4e212414d832f1706149c10a8ddf24b22654525893502d23b6c8f987668457001c0608d2716f610d41718d2710920a6c19780cf23be15d46ff82cd0ebe296cb36941313be2dca113c0071a4e129a09dc61f0fde08ac20540c1800e089c0608df91a4e1a0c09d829117cd04ee1138007019637e4341917d1a4e))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c1e8bd108620e3c091812b025e34ac50d817b0fea256c61a863507ca57643a8877f2d9a20743da87d48277055c09d86b3004a479422a8031167e18d4bb4893b1272254c42582271659055e0128035307a071c35291e5000223f43608939109624ec4a9893710ea04ec359845503922ae4542892d024258bc57686330e9e055c556413b804a00d48f2983d00021c1409d870b0d8224dc43a8b052c162e320adc321108e1d443ca87b0827700d4c1e802523ca04ec31093130d8624e44388b1b07ba05e459680810aea2dca09dc027004a00d48f2832d00022a1447e813b16022ae430f8aad2d4a056ca2681968453009c56942278ea2055a0fcc29b065210d48ef962b0f0500d601a81ad00ca07e400c84c9005247946218bd1137234aa0fcc227006a00a48f281ad00ca00c45c68b4d0c6a07e4b00830f27a22e0c5b18b3f01b6331a0fcc02923ca18d40fc40318d1200a48f28229262a05a431a8030845304b41c0842f06a5089e01a9313005247945a6802923ca4c4c1138b830c421e6c35093d101b624044ab91c31659089e31081f98f6e2c6a01ac03503f200641a2800100c20c3c58241f983f2000447e8ac7153626e457d40358312006435b8007004e1ae41138409068e194c3c88afd006a4152113c00711fa062455c8ac700c24c549e88b0515f6067406d917915b624d422482ee8313071c11380070311089e0038ac683f3479401241c9950a284c58041c7800e2a6a0c4c905157105e63108e9082ab01a40d1413b8d4223a4b2e413595ce16ac6a14129a5b6537c1034115933a1a02087c8b92ea103c6165821e81bb4d8c26c80c980e60432060c06100324c4c4f1894111b226142228b4c80c3000430f86a127a260f406d8ac715f61e6c48089571351014635089a30d0a1f4c9ce95e28057109c0008a9b02aa092a012c00100520094582802900022bd4000803700522b4c0288001005200ac30f83552ea624e4425893b12a624dc43a8987150a21a4ba880b115f605ec40282a915590146000802906aa00ac352861f0d7624e44258aad01ba211cb6480358fa62c02017c00100522b9c000802f006e0622017c427000200a41aa802b088e0ad4144402b80020184c1e803500561adc1a3802e805700040148017006a09ac028802b051100d60008029153660f4014800115ce000401480170182009435c84270d6e4c5423094a706aa1c8c563844524ce0c4c01a88928183000401b8189000200a45738001076e009401487230d82250446c8a4f155900be000802f00c300a454d402f800200a401293d1262a036c0b4802f16090146c1e8001004a00a439184530d724f4498a80db01da03c40b4805100c200bc5628a8109222be474d8ab480c3114c0f984352672208423f40518d3a1adc0f985330296354c8d686f70b2500be01480250e460efc0178050806b13f408980351b1901460148af4806b0bf427e843d1392297c4d9402f95f60e2c580402b800200a457a800100520094391802f262a05a49e880db08a600ac21a847f077a00d457d8adb10da0cd422487ef1a5100d69e880f101da036c35b931508a607cc37b8193006a0662015c02500521c8c542802b1d362bea01ac001076e0094014872300ca10d4132847f10420e9499c84030f421b7452f87dd14aa26cca0985cd0c261aec49a8e1115f500be0008cee805700a455c401780ca0064545400181820004003802b05360cac00b81f90d7200bc21a82e32a1e473c42484510aea218401a80510d6619144ca8a4b06a23b6c250879d104603bc93f860b02960344063886280a3341c25f8d34806b001c0178017012e15d417180010182284c01a8d9714261a943448ddf126e354443a84bf24b25d446d38169024208a201ac0c1085e001c015802f1092005c2ba843505360cac43091cf00021a94344864b10c602b4af881fe805f000435280c1000e00ac14d832b002e1a2422f8035005e01441e0932b13d60c3436083072c3201e449c884b1a8605cc62686b30c8a23e41e787512a721f94465881a80a300bc01a86b9106e00ac22f80010d4a030400b86891a8634546b88173021e45e43598645268615d449a92590f2635a48f981690a4e1ce4a9c402f806a00ac003800101820cac16c8017012e1ae4017883724da15d468a8051035a35a451a8d71021e35ec3258114806b00040608447069a0f2c1f08c3f01820004003802b088e0d341f08389005e30d2000c0070056000442486d517a2001c01580010daa473c1de82e3018201845fc80350d460cd418c8bfc80c3001c01580011092005c2ba843505360cac43086d5239e0ef4a8782e30c96218c06380bd17b601845f88ba117f204ec600406188a21acc4ca80d11bf637f201acbd717aa2e5c3e9862911c22372000c001000e00ac36a80c1006a2f4401796e1019100d6000800700561b5414d832b002e025c325845f006a2f441e08153265627acb0c81de806b001c36a8bd1005f0cac1134001800e00ac36a8be7000e00ac36a80c114262ff401586b9106e00d422f800701821b5414d832b00020c1c126802f0d6620bc3f28f7f17b500be600861f005d000600b864b0056117c00386d50656025c27081ad01de03cc14590231e4641640ef83250002187c42a91ef03923004aac879d072900d606080070daa1a2493682808057) (q (ReplayFast.packedGroup 6 0x9e018811f0aee15e406f8baf17f22fac26286230e9e035c5df832b0cba048c32486d10f22009a06fc3d70d5225942d488cf230a47cc74980db01be049465c8d9f1b2e362cab7879310cd037e35483d712ca233c8c28e9301b647cc2138abb02ea16a422386af03d61924a8180df026227fc6528cab1966188c71a868f12ea02d44338e5d060904c60b4832b2ade197441185d51b76000a06fc6a90ebe037c311874f209d037e6c18d8701be3392095c0970ebd04960928bbf17fa27b41e941258b5233d44568d9e823f00c459f8b1b0d52047c32480e10aee15e4311874f17062dec26280df169a0cac32e81238ebe44d208fc4471712047c4b588d914d62cb208fc7d30c32047a087c6a924d2149c26280e7243903eec1e89b08063000469b8b591a6a10ac0188bd12a46541498a93d11a0e381c6628d2b02d2036c3f783cb10b60c743cd88508063320c69a80fb0062048c0878cc48247000469b832b186a1d441929019202e19343af410f915a34aa07dc0011a6e34d432485791a56346c4568623098a3314822832b0cb903ae145824e81cb1cd497440e180022dcc2bc8b8e81bf0f4c9818c1e81af123477483d28187030c6fa8809221a202c8b240c38f9624cc40491511022443a017c69b0186008c017820a818300048da8c56817f00043c88f40815f00045d640658002389c68983db1895018663487d3186901468a0912b09c6453a01bc00121ed00d63e9823080631864698402b99361e046b4402797fa2fe45f587d3098a4522012c0011a6d00660008d7c802f00046b74007819e477a000c007000200da003c019000e009c6218001002e08a40038c831a560c8c3844017802e001c0138c43003200ac003845f01ea4e34018829b06560c1c03a960d134a1e4c07a8025044a0e84955877d064a235446b8953121a15d43d889e322f2217a018c29b065603d4183807500020184567819d2c1900ae0008007004e00645698bd103722d62013c017000e009cc1e8bd0804f001c0138025000245f497282290056006600380271a29005e00384c900320004018831d0b36005a018c007099200640008065000e03ea00cc00709920064013800100ca2f0c56586350b9e3432017c413263900a63f7957d12420ada010c4470591001e010800707ba06b41a28027133d00860038021005206b401780270d7216f4130402f805e008400380310e0a00d40578c0100a22ff2057c427136a111c206822c806b00a4213869b006a390c2cd844306462f6c5d7820d028a06fa01ac427005500c60178007006233dc4da8bbe8063109c075402f800e009c0108635005e00c45f380351aee04cc1ee8d710d461f1c29f8938806b0e7c01440318d66001c0d680270d721a940188cdd08be3a0c09a87e50bc100c60138626805f001c01080271af601446bb802f0b7a00a2017c027000e35ec51a83dd0c6a00845f38173005e35c4a908935127624e48c2895310e2212c70a8e6f01b6037c0728125026206fc3fc8c9b02b63132017c007004e2f9c0b786a107ba18d4010802919ba1134a5a812101ae038464d4021800e00841ea81ad068a009c35c8635005e00c401a80af262e3a0c07a83f1017d02be0038027004200bc01880351486580405780eb169902fe9c685fb135902be344967d1b921a8c5154035800e00840178031004e290c35c80350d4a06e43838e8316c500d658d89c317f100c65c687291b9100be01080271486001c0d683450d724c4c4da883716364c7c06080f5271a390c2cd96b108860c8c1928b6325562cfa015c4471c850086003802700422dba003c007004e0004573842707ae00ac563802500622a6c01789c506920d6406b88d1066608ccb3f403186560a6c22f806101ea2c149c682252c3100be0008a85004e2b9c1c48a9a8057001c000802715ce1114b3988d111ae21d4486802b004a01848be8b0511fa2a140e4975102422becb17865115d900ae000802a800f00bc003802715ce2ae41eb8031004a16f457d828d0aa500c6013800715ce0f5c2138ab9005e1ae454d81ed0d4a111c4e2824b1576233c46888d511ae036c0b488a1116e254c486802500622b1c05f8afb006a1984a908b050d663a0c56d82950d8500d6ac28b01004e2b9c1eb8427068a0ad450e8651160a184c57686b30b12182ca9c85f9056500c6003802b804e00ac573402f800e2a1401786b9004e00c498b87e5000e290c573806101ea2c149c6822502d25a4456d4031804e001c5738ab9308a2a6a017c007150a009c017818900c2001c47e802715ce2ae40e48ac7160a111471d831511ae2bec30e890d0ca20484b178aec804f00d40008025307a479401380cf067a02bc0188c4315a6341c3788bd0806300d4c1e802523ca009c0878031019e02bc196962b086a115414d842306662d8c58d97690786084449a410f804a47940008a85000200948f28035004e0cb4c1e80cf053610d416980af116258ac22a8423067a29343e0811d06660b341198b050d66152c56d83c5085e23f4087812130420722057c45503f21e7c12e40278002009401a813b0452009c8f28c43307a2d645e88c83086218d4bb4838f2c2a24dc49d8121025e341c43a89531a6202bc69a8b612c5e1e4c68d874f0a8e5172057c02523ca2d646219769126e21d4ba480af1272212c49d89530c6a) (ReplayFast.packedGroup 6 0x45047ba84e7024d060e18a830d21d9049e093831b03050cde12497dc864f1044a3c400180022e1a18fc0010a51007e000801e86330004240431580025eba187c00115310c360009686860b0004b4b42f180024c12177c00115b10b960008ae485c3000495842c980024e9215cc001156d0ade0008cf8856b00046cd42b380023692154c0011a090a660008d40852b00046ab429380022bfa148c0011ae90a360008da88513000465d428180022e2a13cc0011af109860008daa84bb00045f2424b8002357a122c001190109060008ad0847700046974233800234ca118c0011a2508b60008b0284530004541422780022c1a112c0011915085e0008cbe84230004658420980023262100c001196d07e60008aaa83df000463541ed800230ca0e4c001184d071e0008c12837f00045cf41b9800230f20cec0011895065e0008b568313000459541838002315a0bfc0011b4505ee0008b8082f300046a64175800231920b9c00119b5055e0008bf682770004601413580023642093c00119c50496aee814d0306192405d866b121e077a091c9cd0975047e1fb86e309323eb208ac009002a07bc1d6410f9e461d2482c40ef85365a348e2405b800235f401586d1000235f40878cdd2a0a2f9c22f802b01de35ec3218ae70c7635dc309926d297a35c46a187e50d56112c09a85a71a2a0484097805b16dd043e08789531ae21e6c09d81731ac1043e6b88883021e49a45f3410f800235f401580ef0bae35ea077c0010056184c09d8d611afa03bc5f381f30d62541466e810f1ad235c426286a70f36219c48488f523d6082424e8d770d224f4498a8169091604462f187e50afa0454750410f800215dc6be40ef800204ec6b08d71005635f408886491aee184c2bb86d11ad2043c24e8cdd041203bc47891f310cd0446000802b1afa1b440008ae702de1aa4015813b1ac235f46b884c50222247c491884d110e119c66e80ef10ce15dc6b441118002184c6be85e90fca1fbc6da8d42805704ec6b0802b1af6188c09d823b1ac103be0008d7d0f260442015c001024a198c2be8d7d0aee35a46b880ef0276358408f8ae70aae2f9c0158cdd0f3605d2015c00101de35dc09d8d610c5a35f42bb8d690a4e048c5b7812711f6244c247853d05c21ddc01580ad02ad049e0008d7d0d5a15dc6b480ef0276047c5738d771ac218b43a7849d11e6258c27b84c30c0e147c3f28d430e3e3132092c0011afa15dc6b48d710a4e04ec6b080ef1aee12740918b6f0d1e07ac08f874f0c5a2b9c093980117ce1aac2b281251222249c05680b7120e23fc48a8c9b183e123c1708cdd0eee055e2a18d1481df00046be86ad0aee35a409d85891ae203bc3fb815b0c16281466e81690b7e53e45f340ef800204ec6b08d7d0e9e15dc6b486911ae2149c2c4812316de1a3c0778c9b2e8e00ac3c680b70a82240c43d8201024246242e491950e3625247c840ef800235f4a7d86ad0b121a442bb813b02ae541422f832b02f203cc07780fd06fe0e74a9c8a0527121fec3f9942905a2003cb5c918882f30cac14d956f060e208c0bf8a0482af00046be8d710aee35a409d8d6119ba1e6c0ab8be70d5605d660f91f3129e05ce1b48c4c82af000409d8d611afa1ab43a785890d2215dc0f9855727a21184514826b0d024e2457380ed133a20cc16886371026453412091d2824700046be86ad1ae2550c64d85771ad204ec09189bd02ae2f9c0ad866719b9048e0008d691ac235f46bb8747093a18b4091415b8fee46a20abc0011afa37dc68a813b1ac21d3caa185770f1a35a464d878102ae48c4974909d046a31320abc0011ac21d3c6be899b1c2e46545738637229505160558090827700042bc8d7c826318c42d341279d8e494c772412583d6149c72e8842824700ac3c69124823f35846bb849d0e9e18bc29a811f0ebe448a08fc0011ac235dc3178d7d107e1d1c9298b6f025e3f02075d0ab1e9a09dc86340e188be52f206fc6a70afe185c26285e281af000463740b1800240a47898fc703ca06dc240405b8d2a38fa018cce72a0a2fb2013c001006236ac0188027054e016c5c68d3507ae300422383231ba615dc6cc4031804e00c407d8001004a035c05880b481af000401283d7016a300c0008447003e0a9c6e78d9b18de5a9418f96a0816b00045c740b18b5236a2018c027054e00c402dd5232a0a4c540528181087e4f4423081f308461f1422e4031804e00c402d80b10aee16a45d28d96816319242bb8579174a360c311823a80b7009c018857700b6111c58d405b86462ffc5bd80e111aa1e044a9937480632d642bb8ba51a45009e00080271b56009c018842700b60e1ca919505171a355467b93d110b6368407688d101ae22dc6c783570532369a02dc3d7084e06b465e8a65171a30042238965119e23448c288752cba369c32485771b42366445686ab12ea0ae467b8abb042e02d40588121024e117c14d832b02d2016c06d878903be21bc9aa941a804f000401883d7004e007c5c78cbf106e03ec601844712ca233c46a918512a63a5406d80df0d7a33e206fc31d2045009e0188027070e548ca8280df262a4f440b4818101da19e4049811f0c9203aa08fc11f07a633d41bc8cce823f233c46888bd1226559c87e8d5081bf381c1eb842716c62d3498a87ef066a216c0b496130721))) (q (ReplayFast.packedGroup 6 0x40c57580f1214e0622015c10b095e049c2bc801e800709ac085818d0342000c063820d06560cbc2bb81e303be079c015819107dd08261d2873283c7002400580f703be079c0068439047a0fa43af81ab04be53ec356858901c6074416a93891cb6397c7248e1d1b7a1a4cb5d41d1884221aa0d0c6910319000e001818d865e05ee3af817a80071abc2bb97b102161d7c08181090aee077c106832f0cf619f408d858b0b122baca6980230596063403a81a10872000a0d0c10b03be046c08481030cf62bac011818d03ce0cbc1f7400383ce0ef4b76800305aa3d0c2e0860f236a31545cd8c4118721be45934003857a46ec52f860f25a646d40018c550fde30e201cc0392b2100ae013802a830304ec0bf82b50ba20ada0bdc837062a418a0acc29d017a02ac2988a708293023c04981070202250c487408d8d221abc9d0922116c21b9c3fb81591d4206840464133ab9607a418c411983c60c941908208814b04049e8404fa7a203b42308133102501360bd84c505010076026801d0d6e11849e8931530020744a53937f01da06040e68639014a007c07d847f0c9e10d42bd82e9009d0296c1e801d023226c2026c01d007a1adc23093d1262a529c0768181121e03ec02683ed079901362df931503024f44076890f0c7260f49789801009a079c02583930c1d013600f85bf01f6099c98a818127a203b4487863930024bc4c1e84610d6e07cc23c83930c1e01342bd85450aa2153c3158681014a0522133d83d1959081e18d8317038d00c6b1e81e6803b00f406f820700620c7400e419983325dd47a44199a23a13c427590ca803b15dc9e880ed262a060448798010b7e54143588cad04ce066400e86cd0ebe0cc41074267a7a203b498a8181121e16fc324826b0ebe083eb4e820f21ae13d486c420f89d613b486f420781be016a00ed31503024f44076890f2a0a0074c0085bf2a461ac4656875f03321b34307804b1466093a0ccd31503024f4423081f303323174750419983e645dcacc94ea807b04d406f8d61026a4f4407686b108c2529c98a950503e60b5cb0081930dee0664107869504e20bf42bb8593040e1a0401e826b133a14cc75086df04ce0e948e98f3518b1083e16b820f16e50b5e6a28135234a04d4018844527a2036c42d88cf231e0b5c5b9954305da361a16bc2d727a10bb616f8ca485af036c107842b026a00c498a81691a8a0bb462c420f841604d4b008459205e036c2158031088a0c7423588cf23e6361c6c785f51b05082e2bb813482875ed454440df9bde541441a80df195a58040818ab1192504ce19784351d4e2d52088d70313d1037e41a826b022100c6018883501be00c46f794fb02060446a82981f01cb49749b6956c81bf00c4008820b2a0a33d45638b4d0d1a04bc41a9505006200445a68cf10aee38946768c750a4e10c405b878129f900c606f80312a0a1ac49e8931502d204cc0728cd719aa3364348857919a2189426285770d4e036c0f98cd30a4e15ac48491eb022217a2099c20b00690396a82857919ca037c09983e30d621a4498a83ff27a21184a8281f301ca20c498f8ea90da652c439e87ff2c2204041d285ad1261039606f931507fe1d3c31b86b127a2118436881011476039482741338062541467a40df8062082ca82803519ea4f4407681f30d62541434885890c7615e42bb826b2fa216fc9c492570a66181c36f91d311c618dc67240358aee0c62018c03101be082ca828ac700b64c540b4820f2a0a2d34b0095052a86050c63a92e3198a333c19181330069083e215959681bf541467b4031aa0a33c402d931502d24f4406d820b2a0a15e42bb83190c3600c42938857098a3392018c20b0aee0c6430d8579262a05a49e880db0ba61654a8286b103e6337c01880df10ae246c48f852510ea2134a628571168a1e4c34a8441109e3a82105c20b2a0a15e46724031aa0a083c01884c519d5082e10595050aee33b2105d31503024f44076890f01b660041c395232a0a082c6678cf719e233d435384c50a4e0a2c324856b03ce24241de884b06d909562308a5f26623a848bb8ecb0f0d08867b3913709ea13c489e80e5223d082ea82980127a2036c98a816919ee29646784195a8323b4c9904187865a0ada0a4c11d084503d605b8f90818b1b74b0d40bb983a15e40e4409f9c662fc201dce1d1b7a06bc71840118176004422986b524c206541a394a7294a027cb008341086e07c4182878d0e56050c33c82fd003e00ec10280490af6105c2708ec3061a1e4485190f122d23de495790c08177114c0088de52c02050c51c403b807a00ecbca40a18c320a4a008c453068210dc8f2801104e217dc1a88205041619b48cc954f24c203b4081825503260b5c24f93e50092194c1c186c50af6236c0c34011a7a2004473680f5018a02ec33c80a1044100462298437040a082c336954f24c203b4008814927450d4606280bb15ed0886229843703e2088422984370cda295c9dd434d83f205bc0df432788be0a6c8be80cb087a03bc76d41e3833a0c8c0e340558872108c7708055018e0c9a093c0c72e0102fe41b82f1017d0146028812681830c5406081e31e4e3cec83e82731e59078e0f781bf03da078c0dc422b8c961734007822a831307bc0c481bf03722c7c0ce43498c1e03021a2c63f0f220c3418a81832256) (q (ReplayFast.packedGroup 6 0x60f435b83f3003a15d412a405380720c6c22986b705b6004410b800300a61d44ad0901880a760f401c82db0022085c001831b009e0e4c9e2403b80065f4cc074039b07a0ada008d83d056e0a9c9e880db262a05a4c1e86b708a607cc0bf829508920b7c45588c1002210cc06b82c9079e145c1c687e506660c0c4194011802202d40bf93d101b60a5422482df115207ac18b983d220e007c01283352d320b24747402b8642308200dc2bf0765000e135802b04d60cbc195800302e6006c0298793021615dc2bc875f007200ec4ef86370b4a1b4449f86ea807702ec62740398d5e023401c970525b900e6357808d05760b0401d94710072018c22d83a91065018e35783e500c61b44058403b87ee1b5c093836b007502368da8c17058a0aec1fb83f5024e08fc33f811e810b1b4483140538d5e006c19580531ca240f4882810b020615dc2bc826b25023c547cb9039010a023427a89df206e1d0c9db85eb0d965844069408d81760232042ce51050e0a3c13d8ff1204a03a4801405386560344a58910502e6550c001810b0212040c2bb857904d64a04029808501e21d4462740f181a215dc2bc826b06564414a58810b2502000caa181730212040c02980850ea202ea074c2bb05820e5caaa40bb817631442e88b9a810b13cc4f084ef1b7a4edc39f8f192f361dbc11c4053a5023c6c7c28f9900a613c44f08085209d014e9408f1b00a60a9c046853920b60b14b108e6b236a48e2042d3b727425e8c31d964301090346195810b0212040c2bb857904d63c7c7c48f9d01a213cc3af905c81a3014c153808d0a7241941628ff9247209b4143900b242e4172046ccdf1afe039c5f44059a0a63c7c0db8fd0803705dc0b98003065e04242bb857900361b4404680d10c76125402c87e281a3006c2bb86d10af205cc001832f14661f8a046c01b0d8e15e42bb8a0b0d961b449188109021605dc0b9954300060cac197808d097212ec51992530dba002413191b501d10236a3a92310b5a0234163871701a20dec1be833907e902360d881d12fc20fda00dc5770af248c4084810b02e6550c001808d005a012c41f94e30b6a12f434886df021e1b240e882d5082a10e4340815d003614ca046c5770af248c4084810b02ee05ccaa1800306560cbc04691bb097612f434887110e3603c436994fb0cea06942e58e1912f610e4104837681e312f438d910509761a448dd92310d9206040789189034903c60d480f1234106062da87df03a25f82046c0090096125497a81a9074a023451983f6811b02345024177800607cc3588109020615dc2bc902f043e088c918841901e2116423d91bb0d224e8c31d8589271105ce0018034824f0fd40bb83f6823f116c3dd40f1881e4f02074c161023d03461fb831901a21b6c323864102c2130424a87e081a30fdc18c9475097212f436d87e10c76125205ccfcf1e3a06bc7da40859f9a06bc7d940598872282c94e94752462395202bc1c11f9500b6781802d035e06f47e5402d9e3206cc7834003805a15e4001402d865e03ec015c32b056e04ec0bf832f115a0062001c32f02f6015c016832b0216000c01585770ebe1d3c82e8f1b209e441427884b92071015e016832b021600ac02b875f0e9e3c6c827810309d63e6482382eb1be6401a02bc32b000600ac016875f0e9e33d4316904e805b00741958beb0aee360c67285d11b0d00ae01586d100561abc2bb832b0c9a190caa18003021606b4043875f017200b488284b8805b0a9c27d8e7120c639d482690431e46016439386ff005a021442a885323de48bc94393330946015c267868b0a4e26fc0748f931ffa0b0c1628f8d0a7241aa05cc75f135e20acb188ecb0f0e3b8a043c93f276e1baa015c32f005619140bd404d862a5aa2015c01f0006042c195832f106e03ec00b802b009a0adc0bf88ad027501360b9829104f2097465a8298805710e41f4833908b600ac6ec883d26720d3ca3b83848057116c19c83e9087252c496f81cd2e1a51643a0944f1dee1b7c7608dd7264e0a3c77a4017837e06740e488ad02e9000e085832b065e0c4c001863f0c96192418a875f003e20dc21c8db3002e19243258135056e1924015879b02fd00ae324864b0c7e458c9db84fb228616ec026952f08561ec41708ee92521005e0b9824b002e09e43cd84c522c64edc8a140038006054c0a6832f005601fe013805a8057000c0158153065e02e2015c00302a6007c348814d02a2042c195832f03ca05a401580270b12062c0c781910aee15e412f875f0b8e3c9403f80871736313c62894f90175021e36c875f02a6183c44f922080570cbc02d40038216077c04380d10ce2000c0818aea8007021c3488697000600ac195812681a3021c3488697000600ac085832b017a049c0ef4087800600ac085832b010e033c05e81df059615e40c04087800615e407880030aea0834015810b0656007c19d81df07d2034404397370b961634093801315d603b40d5412785960602043c32f003e20dc195833b07d2564421c810b0fae4ed404382cb031214440eb40878026006c14e81ab05aa19e452f808681a3007c001833b0216077c21c85750056162406885cb03ee0a749da82d50d664e22043c087015503c610680032c0e172433a867b000615e4197801f106e1734015810b0676077c15693b507d2) (ReplayFast.packedGroup 6 0x98203cd80f056d017e00182cd021a0b4414e95bd01ee01cc02f8a550aea15443af80c1068a0d2202fc2d10f0a304438a87170af6148c325830d0436035a022c00700220b8c0018045021a025406b96672946124a022c00705c6528c00180450926035a003c01112aa11cc171800300f210d414d808d015a017c00382d32c9259a4001829b018e022c00a80fd2c19022e001829b04921b7476d89ab083603542bd894d0c960c3477887a91d65017e00184350eee54ec38c80d5001a0024045834313160474377805f13f902b614d8003059a0b3c05e80cf0eee538452f80d51db64cdc04588270f3a4e1c08e814b13561c5c0a085cd002a192c31f93210181023614d82e30006034a03cc955086a45f441c80031bf2095c69380cb05c636cc337866d040a043409e807908e607640e591b3053e3e840398609066e4414765883280f3115447340558872000c1e0845f067a0a6c99589eb131a0c1c0ac879d0f3e01541298067011a01d49c680eb014a02b402d8b6316362cb4192807927d20c6203ccb2d000610e40ac805500ea01e42bc8b731b6e1764a2680f8815b0cf40788d9301e203ac05283c108be4cac4f5829b00060c1c19e843902b2015403a938d011a263407780ad0d1e016c633802101da353a07cc4391e5206540ef860f059e15cc9a940f181e21aac07580a50782117c99589eb0536000c183833d0872056402a8075271a0234033898d01de02b402d8021085603e462f8d49064a0f1c23288cf11a2461443a926b1d0207ec18c8d990242190c0ef40f981d6029402d845f00060f0499589eb067a10e44c680ef015a1a3c3a5887911fe117c14d800307824cac4f5833d0872263407780ad0f3e55fc3bb82cf047e1d644468ede81e303ac05283c108be4cac4f5829b00060c1c19e843902b2015403a938d011a263407780ad00b62f6c5d08bf1004203c2076c3c72e8103ae1e0845f265627ac14d8003060e0cf421c815900aa01d49c6808d131a03bc056824d01d603b400c829501ae008415a80f1878e25d2076c849157e0c641de817f02761aac14a844b02da49ac43f888110ea23041c682b507f61a3c0ff40eb8782117c99589eb067a26343ce8253016901561ce805481d314640bf40a98152108a06dc30b09b5034ea0d809301f2298a068d32713f9029641a80618136114419691fb2a1a121420980a50aee0184068814102a227acb06974504290346a868451065a121c24280a50aee01843c685790ebe5ed4a6f81d5082647ec04d883f2d8e080c06884fb05622cfc63c8ca10dda321a030c32d090e114424280a50aee104cbda950d2a0a026c074961903a6073c079857901a21d7c03084fb01d61abc369866f01a601bc2498c5881a7036c13780d3048606ea075c69127c2540a030d61901fa03cc06895052a02379c3c6875f2c3212ec25c826f0dba1ab4768806105624a14606406183ae1e443c68091044201848af84e922ad03a61968451090a02942bb8413013615e41a5875f03be190c324865d01d213ec25c8ecb297903a60528649065a15e43af845101365ed48fd80850ea2314c6168b270dda30e2069cc53173630e40b38c5481a3487c91040a588a20cb40a1809b81a20cb4052809b2f7a53fc41a95152d82121c2bb83a30632034c59f8b2d2b5a536cb5f40d38f1a04b4835900f20463eec048826929be3ff2068c32d014a5ef441a95150aee1e344ea906a817702ec1ee83db03f102ee0f683e50481029606b97bd004a0cb40528435042e31f405284352f7a009404d832d29b6537ca088493075e0e8c0ee822707b21f82052d7bd01361144196847f07460e6c05280bb0926375493c941081771c4c99740a588a2121401292850e6e4cdcb348137042d026ebde832d2ada009406b809b016a479421b8c6317b21e341828993042d026eab6809b07d6089cbde8451065a02ec10b8435014902ee06b8025077a0a9c19082351cb2096414682b5042631f2058c74f2b51029614d808d073a022c9218397067e2664184409b865a5ef424391cf013620d406b8217046a0c8472b409b865a121c41a97bd00490246bb58c5e811b115caa6406388ae0862029c01907be0c940bf803902761aac236809b119e0a548c2973f1d060982027c039027500ee097823a807360f4008883724de4c7c39e80fb05ca1adc230826b03e60c7c864803924e61e8499896b1053e3a9201cc01101f60b9441b831f00320adc222926f0f26085c710894b119d00a62ba83048023035c01c93d1262a60f435b845300a6007c0318029002210d4027847f07fe023475083a7074a0fcc1c9801d012e251401d408d88a6014c00f86b7262a4f44014801100c600e4c1e9105253600ec124803f092500a690a93ff10650046014806300a6007c01c831b27a203b498a84df0ebe00440c9857501220c1407540118052014c00f803906360044a42822480530234029801f00720c6c98a816927a260f423c86c50dae2d5400883f305120e4c12282250422007404b81d30d4e00a479382f304010236029801f303e099c5444063b07a018c71281c324dd018e029801f262a60f435b845300c6219406281c32b1e4bf4750808d2b4225ba046d3d1262a11e43628b550ffd018e029801f0072114c35b9315307a07cc21a8b5508fe1b5cad0806307325004052980e80c7)))) (q (q (ReplayFast.packedGroup 6 0x51616c81270072007c001831302aa05141de847d08e205ec18781a509a105ee16c8589030605ec0c98697145a0c5477a97d10d66496c296944f105d064e182878d303105ee3af8a2d02e30c14b1b414585b20554093803900060c4c0b8818302f653dc3af8145095252ac6f483050f1a5dc20bdc003062600e416c812702aa05c40c188ef02f5060e01c81c7037e3ef40ba417b8216305a0a2c5890006007c0938433028e0554a7b875f0c7a11543598e770fb25c84389892b0e1a5dcc20e80d7060a5dc407f8105028905c618781a502e20bbc2684171834a0c3c0dc872f03f1055600f8127086600e4001833908de0f9c2278147029205ec74381832966125472281550346589c00981708317148c0cc4183803e00e4093800308660f9c0a3814902f63a1c227846f067237cca0e921513e6004c004962702e3120c41281830a460c5482785c502e208b20c1c6570b6249242dc85751dd60c14731811a82f7049c0e2801e82930ce4a5593ed27e102ae2148582808b01140bd81cf03b602ac92e97e30a0e19bcbef40ab82f6011405583eb2616497441a8061296102ae0bd956d008b025c3af80970292010408089d3008a060c0bd81db03aa023c0c581070216281c25e923105a20ac40c986dd0e3619ec2c6890f031a02ac1318f43250a009c60541498256011404b81db26c60662022c09702f607540a4818b008905260ed81cf02f6025c0cb875f0d5a0664036810729e24e8490584db2bd61b744ee80930316040408581491d8a2604a2982470339067e9428c0483330664823904f029640e20ced28505623012022c041008906660cc815b02ee40d20ccd04502a240da0cbc66f131253c4bef41938d225ec203cc67100f106364f583b4831715dc0bd4189a19a056c865418382f60754083897082f7025c0c183eb02f5060e0ed80d7012e060c00383ed2822007c0c4818d0f220c340a08193229e271c0c5419382e605c4159418d83060fb400f8007012e035c0c681970ebe064a0cbc1d503b617340478093012e097cafd941908a21b7475f84bd043a243a0c9d411003e4a120c6c0d70306001c1f69411113e506400f809723a24a120c4c18307da007c0039411011e025c06b81cf03b607541ad875f031a062444f8193244242da0c9c89f259e29cc306418d8f220c3411b94892f59062e84d90b904d243920c4c5890b9619b44ec4099800602620c1c09702f500f6278803c830313cc01e417789de00f20b9c62d007905c6311803c82cf13b401e415d89d600f20adc4e900790566273803c82a3139401e414b89c600f20a1c4f5007905063aa803c805710b4015401b88b6006a08ac43d02290446a4e8110804f118c0134139862e0d8209bc6ef0801037e06f8038826b1acc0ad40c7818e37aa098c0151df504be01e819924a6083a031c19f01e6096c031412dab1a119a029c22700a6035a093c003066104861928323063a301208ec62f0079046e6d78680822f48c4b9193cb0b661f6425e8ac92335043e333817e81fb079c0d4831881f700f430391d30c1d03e6b7a80f08093045c08d808a807f000c024803f0e1d03de01e875f0c1d03c601e875709ae183a045c1df011503be33e867b0c0617fc1dd40a78a9a14cc053810c8133099468c403f8006031c9198094804700fc036936301de10e404c8577284e056401140ef89b61b7417a40ed863e015408c40cf807a280482140c1807204ec001832d042e05fc7de82b68103020401e40ad8c1e00f202fc637007b03046b0803d01de02b40678b7300be3834347820b1b05017e68d80ed17d602b402f80cf16e62bb46c59077025e1e3c1fe83f9194a03c46a281310d56361a078c135106a30ec67293f9062654ac6c340ed81e203b424140f1826a20d40309512815b00f4439918517d6361c09a80c124d202b2077caed00bf03bcae280ef01da017c3c889bb20e503be02680ed906a04d2067c0cf23ca03b2067c13501da20d406740ed81823582075c7032045033eaa180c129fe356464787812c6d0306060803d17d622b46c340c199ca033c191813501821a5406782a70aee1e346c187812036042462c94d50876346c094977e81832dcc09a80cf0aee030405b8d82818304d42bb8b7301821a3c6c140c196e603040678e292e91034e058905a81a3374c2028170818303045f540cf826a033caa18ca4819f033c4688b73085603046528beb00aa27dc1eb8d1a819f2dcc21580c1026a21d46528beb00aa346c6c3965d0d56362c0678aed0e0e0f544da8d45157611a46c740cf80aa000c5b9842b08be04d435784632a06009c3248fb70b12038c67e956f1d7e2aec07981010516557a060d505026902b667280a51ac1023626c8013002a0dd2045c02d063101e633b86d2807700ec1ef83d9046100ee0ce83d503d900060008229048204e41494001800200ec0cb405f906a5402028c5330ede0a8a022c4bd2f3212ea008c329086a59a49ef870d01a1001e00192f9000e115439240078006001c008809303aa076c04b875f062a035c0229413091209242e686dd061a060c26d8050808b004404b875f05c6001c75a8003250900460038011077a0b8c0018435008a017c05e80cf01fa15ec06b80792cc65134a7b94730a0a25dc18685cd0456072c03d407981ae01e4477813b052a00940bf82b72ab6) (q (ReplayFast.packedGroup 6 0x1bc007801b0632007c001864d0c86042c08486d10d96049c3af80e3018604a4a6a89710f1a10440ec802102d20d3c04840c3863201bc06140e38036193432487470187006c32180b280df042c18c800f00de0fa400d81e50322466c2bc972329a603da037c319001e0fa400d864d0c92190cb918339003e1d7c09380c50043115c4af95b32599003e0618319001e01bc00d86430c921934010801f00b60ef4001831327b6111c0718465119e461422380ff1d0231b46cc8f53197903fe61f8c8d1ea63522071cb8d165a2e245b1814112c1008600d86430c9a184c0a4826b000600846008ba1175e2f6c3f781608187003c00d81330185037e9db951f1065030e00f83ee80df006c2bc801f0036000c08181090216030c007875f07de049c356831901be1b3c22f80e305fe048c03740e388be1d7c18c80e30cf619f42c783b502460be4411935306ca077c66480ff0e65048e2c4867d0cf620cc3e1860102460662071c0e307560c4420984210542046a06fc75f0f1a54cc337806f01be46d4048906a81bf52ac0a3406f8d5a4d9c03797de8187003c00d8319003e000c061810b024e1e340bd94ab0aba0fbc3af8183012239a48da82ff05ee061482c80df02ba41320c2c6c908be20cc9a9921503bd060e3af817082f7000c3c6810b003e0fbc3af8135012206644af94d31e5246d20b8c0b11ee2452c0ae913c82d33dec8a28159226104d609a8f6d1ebe05dc7b84135826a44940a19128826b060401e914a815302a4340400f8216003a07dc139225102ce0138148801f003c18c801b0da21b1c00f812701660bec17f88308167006c326875f0da2000c05884ff0f1a02448b0400f8632006c0f2800f04d603f408981ab00ee09bc0598ecb0af212f407440c38af2006a059c01b03ca09ac07e8113035601dc2bc875f01d2030c07e400f80360c64135801f00061ab4321812702f615e40858109020607940c2800f00160a840b8818c801f190c07e818f001e20fc3af80b30d5a04d43c68791032a48843908f2501f618040b4417b8632042ca13801f024e006c32186ad03ca03f40c7814f17a627ac150857902120ed40b8c67b00f201bc071845f062105a63c680910509030e36c80c282c30504c1683e12a8d055636f84b30a65052600f805a81e33c6c0788f18828f410c82c803d1e45051600f949680330064029801b1d06009c1f4883701ae0c94b5e413982ee052c89e412da3ca032c46d40018f2200040b08fc2822f0ebc0614035806a089a087c5ed1d9504160c4815102ee435a07fc5c12df503d67bb81771ec103c60bb8f1481d31d7c06240e58ebe066206fcf6f1eee056c7b440b7814602da062c0c51e2a3c6c0a88f16818b031481c8159208d03160b38181206902de2a485328083010425e86dd09b5020641b908e805715e408b401d8af2007200fc01b0aee02040b480c5000602dc00f8cab1b2604b409c401f803e000c05b808102d203143c080f4803f03c407280b701d202040b480c500360c4c3a880df129e25448c2918f117a2284233956d24ba1f943c98eb101fe0a5c00f802b1a92120c69140ff800632ca06fc01b062649743c987ac816f03c406f80c50006027c5d78bf10d1e3a7405b88a5119a55fc5fc40f181be006c07894ff163503d6a7c8cb281e3000c00d80f129fe2cfa078c01b018a53fc5bd8667170503a606f80c5000603a2040c01b106a0202074cba101d23052072c8350035020600d959501020c4c06280df1742000c0728c1481d3319c3338c5e81cb0a5c76e8c668103006c074857900360cb435785770ebe050408580e52a060c640408f1a81cb4414ab6873d29fe115435784b901ca5f8c078866f0c124e8400a80092f2e022a072c4550ebe1abc36580e506321954040926d1b9a2222072d4b129fe1154ab695c50c86611c072841108ee0ec40ee96c712cd03a692e801a818b006c19680030af204242bb875f0f1a53646148b4d18ea33b40a0878101e903065189220809f3c4c81481b71f8d013632f865b2ce9007e21895b88037007c00d804f0182118c02682b500a60f2406240c18006085c00d8039056a04ec02d810f030d013e060804e818b2e9405a40c18182016c001801b060a0134223829501ae0f1cae68c9d11a9013600182168037006c00f8003009a00e409d80c5065a061c1f680d701d20a541648cb5079e0984477900081d3085c21994d101ae00e409d846f0ea205fc3cd8139115e2214233816906ba208c82e40c5803e013401c813b0036503405a868d0006085c218831300b65c2c0628447119e234446982b7230a21d442581fd01ae03a414a8e8304c239fc0b48dc70fca0f8440b40e9ae16234c42588cf230a3a04130845f0d6620dcaea8e52818b000c10b80e900b5013600f80c103d2016c113801b062602d444b83df01ad006e14680030036061c018c837009a15d40b8401b803e000c16c8127086605141f681531d721d7c07f833929a254bc0a4963d2b0e00c476794ad01ae006c90a92fd18360314530857a80370ce421989cf1b82006c412907b0ee616ba07fc2d9024e007c0a283ed02a63ae43af80030866051cb5680d702aa162431f86b323362a9401880ff020a024c48782ab083a24a4b8d41558b6e000c00f8153007252ac08581dd04de50dcb1382a506c60c140849351302d) (ReplayFast.packedGroup 6 0xc97c801123ca0c640038ded0f220c340314011844e000c00892f90022001c10b8025002e000c63e80d6802f004400b809b000e000400180d72e9a5044249401780220adc00382070002000c9e280d6802300c400b8019002220dc17880010152444200bc75101ad004641b8055000200e40018017063e52fa000c06501060004a7b801101061cec000932100ea0024009965f29ee271c0328455266e1d7c013800300520c042ba810d06320c1406c80d5017259941af402981061cec3af8001264201d49b3965f138e4cdc01380030aea0c64182851b20923e6c02c856701a608440ba83211fbd000601480830e761d64a1f8065004e00e4001809b08de4bf415b8001040e3fb40578069220a2d8407a937301f50006041873b00ca026ca1f8003086a340c032846f0006020ca1f8435025a009c39d87590136098c09880290e2249145b0800126e61732014c0830e764cdca1f80650006299c041873b266e1d7c001802901061cec0138065287e1d7c922933700e2081c040846f0866543ca7b408187e6026c15b407180065ccca6080bb0aea02b2032c053004f020c39d80270ebe01c404d933700ca0fa40408d270151020641b8003023200a2032c0270ebe01c404d8085004e020c3af8071013620dca1f812b0006019406b90c9212e09fc7ab40718256009c041873b000601c40a297ff07d6098c97e80150012107a038c837010650fc0958027035a1cec0018df325fa1d6418f8fe10e2202047a890dd21aa035c1418b2121920e8c87c4027804e000c22a91cd0106001c4e3873b2cbe4c843af8eff248a043400980090aea0c1406c8ded061a419a013c027000604643af8eff106e00a601490f2804f020c39d8003004e53dc19380d0804f020c4e3873b000601c414d8d2708be0154b2f9367264258640049667004e038405f402785e200e400180d7004e097414c827902fa3f5c78440718106271c39d8003242601d403881e5021a146c1284083a3c2020a07dc16f0c4a3f7207ac00303de0a2463e82328107035c001875f010620dc07d8fff1e2203d41368fed28d21c4c7d587590aea297c80d8305000e513401a81bd202d03ee3af81031e1e09a4786871325361d6478f87a501f63c72081c75f04fe09cc7f5871325361d6480587a5201203ee2ba8a5e8107000c04140f59ffe404413b8f1081c31acc52240d3807205e40b68156815b1e34182911481130fcc392404f9e0e5a24027407d87ba0f441544073874a281202bc07d009e06d402b40638f1a0c14833405180a249b4070883700064ff42088e1e80a33edc32185770322018c0ef883f00a1018e93686cf0c861ab40c880450b3a04040498a6f29365f7c33d85910ac20224487405183221d7c321926d0aee000c36780d303ca077c05683e907d603d407d801300125b1c03981f12a8604a4081845700a2018a081c78d026a024410d8f270242264207dd3a116c103d61d1936081db050c01e912c81c703d47b740e187d620da069cfb70b3a1e4203dc191258d018e00180631342180c03d40d180aa02a2050d0dd02a24352042c3c90031012e042912700963dba000c30d0ca6028400040a980320fba050ce4b0142226a04ed0cd0aba435a008c0550021023636880b280df02a408d406ba25a01bc7bb406983f2090411a82b880bb023437484d6807705740ad814b1e2240646f4901280674784019806901a6025c2bc8575063201743a0941904c6493404d8003203640b4076803a80bb034c82d81011f36025c2ba83190a3a141c001901b20124124828805d1be2226431288ed0b4100ce283803301861d0403580970af25064131809b00a500ce08381012076030c04b8575063241247cd905b0e4e000c80d90091f0e3f3c13a82dd006602744ac816b25f5030e81d905b02a24122011c4db0dba000c011895c816702cc09c80fb02b6447a059d1252296054489b40aba1aa43740a590e6813f103ca8b4085810a057401e9120810b3da40a58f608097056489d40218d5a24fc2fe97c72fae391a00fc6d100371bac0709104801f1b440cc4003803615e41898149004209ac007801f009611b4469884b11aa254c00d86af0006017c058881b0fca30046d0855519ee3a343d840038096007c0018cbc8097012c00d8579001e017c05880e3209d01be0ac91428097006c320875f01620212010c3e3001d007e00f805b00de012c007826b00060c4c1f18021013e02ac5d780d117e102ae1358b1a80df012c0078003062605241f193db0b05012e189800f00de012c0a483e30155012e037804b001e007c0018313016631dc1f187752e7d02ce189800f00de0f74059801f0006326a059c4270b0501be1358003175e006c001826b00de15dc04f406f80360524025800304d6003c1f18695035a007c1fb8ba102520abc3a890931dfe4242025c01b021225ca007c01b0aee003a010c5770035003e00f801b0632003c03780210186038c2bc810b0206049c02580b281df02b48dd8170809706440ef80ef0012012c056920b24424e843fe91ca81df06440ef845701de02b49058fb702ca5b1c19f8ebb244103fe72d8e51007a03c2077cfb7107d030e06180e3a9ba006a061c10b003604942bc801b0d2a07c400f8747015a0424081920b29aa049c208840f08260c449d093b700261ab4077979c8043))) (q (ReplayFast.packedGroup 6 0xe6826803902a2059c7b04085810a025602a875e810b01540178a5f008e041c04284d70189021602a802f005a014c03f867d008e041c04280c480ff1a0403f8047020e01543af80fe80ff1a0402780550ebe3bd402a80b080fb06048214047805e01540018949293a48c402393490dbe019405b807d00e616b434081f1082a108404a89d680fb51cc02a802f293a000c03e89490dbe02dc36e8047020e01fc07787a9020e01540179473000601f478d904f02ba411a03ec9490dbe02dc36e934924625274910855d00ea01f42c480af03e210542108095859e5d1203fc06500fe3ab47a590df02ba025486c407f80ca126c03f8f491b86056c7a38095a442157403b80750c064bfa03fc0650286059c755809d21ae01d430180c080af1e4c471807f0f4643640ae8f4a807f00bc02a806d000100e67bb8159225900b6027803b0eee1d7c04a802d0006297c00080d50072135c05785890bfa14ac02b403d807e433c86f803d1e9500b604a804f005a025c01681f3012a013c01d847529c646ec07e808b001a00240018a5f307a00e499880af0b1259040d340978ebe062c52f837f09ae48840cd938c805b0c6404a875f009e00ec3bb800314be00e401680d5015e135c2fe92210bfe28c4045964300221e3204ac04f0ebe279c52f84db0331024e0788095028606040494095a09e00f481c408fa0ba414c0a18f1e811305dc3d3912e804701a4011405780d21cca020c06900ea008c0c781e500820144b638057011d005e01181350396000400185f11e5246fc1b3814f027e0dbc390808922fe02642108137002d0226001805da50a024200bc00309aa005cba2809f1d9100ae0448023000201040f28095026a06b400184d909ae037436e9467005602a4ba2809f0062037a015c4d70dba519c37384d9001200540b281f10056004402e803b014d0226011800100820794001814d02a6022426c80dd2e8a025c1f74095907e15740a9808980fa015e02b83ee810304bc03fc17111c61ea43d2913f02ba3dca000c0810046062c918800101fa079441f8ed92326538c8cd86dd02e201fc04889c1022e065203fc02303ca03f4089800305a2027c063872500fd0006011818b2462000c04d8111011200ec05680b501de05c44e684b7008e4e1c52f924d0f0e043452a876d081e0c240008094816b000c088806524621ddc1688949017a1c6c0aa80b5008216d42e181d1082a36da05ac0030eee0b440e58eef2a320fba056c0570113000c011818b0136044401880888137008c0c5923100061e340b88091013606ea053c091000606ea04dc04d015a008c3c681710122016c001832502824062040c0230316020404d814d1bda029c12740b381661ea48a19153029644b201bc177006d00767d281771f45000600e80008043008400040afaf8e000200fc01f0001006e00d8000811b0234000400f801e0002056d7e3000101e603c8000814b0294000406180c20002043c087000102a60998000814f0494000409b8e8e000204bd51d0001024e3a18000811f5f5c0004089aa060002042d79b0001020e77380008103572c000407da9f6000203dd25d000101d6356800080e71b1c00040718c760002036c649000101a6321800080cb1a4400040638d62000202bc835000101562bc800080a71b4c000404f8da20002026c6cf00010116365800080771b24000402b8d2a0002011c0010aee011404b8093004600ac813804d205100ae00080230aee025c0158003202e03944e98de920a21ea4827402b8002008c2bb8097000600ac072901513a637a482487a9208d00ae00081070126025c02280030076056c0728a0713a637a491884bd0d223fd415882d10e3600ac13e8dd120bd008e9b480010aee025c04780010006040408385072416136c7628a5f0046260415882d1033d01360ad814b204a4efc815404183c201140ef402d800215dc2bc8003031603bc23a94e32692003401680fd021a12540399562807f00fc86681811e9100fe0a181771e8900e63b580a6806f00042bb80030a0e010486887a321a500c63578000805f15dc0004025a0b63e1429c90388033000402f80b120b6413c36880ea8023550c000400780ae013a000c0110032001c0d6805301360adc05a8039000204ec0bf926901ce21fc4418875109a0134706400180020092008c01908b600040088007035a00e4001843d019600bc04d97f12f2a0adc21281152d92549c20e80310ff62d844b3875d007e01ea018c001061a001c0d6803900064b2c3298e4b21ca3fa418d834d03dd00be00c8001000e06b441b8e83005e1e4418686531c964572017d6c9002100660008007035a01f400c83f127a9006622a801880531cfc013c0172441006600381ad002200040444017800601b40644001802e035c3a8800106360ada000c0010006406200bc0550023085c06b80010006393a003c227000e00440018017281a5a7c066917d0032009c08680010006046412193ff1e4e035a00cc011002e50346d880070031009eae4813d2d3e023c080802e802f001c0008003002e009c182878d106e43cc8b587a722c1009e00b8011000e36ccb6480198002000c41b830d0f2200dc8b387a722dd005e0088003002e349c6d9843d0196272442c91050dce0cda00bc78d060a001c001822f0232001e00891e50632) (q (ReplayFast.packedGroup 5 0xc0758032806f013c00b800321dd008600b8055005e00b4831401780aa00bc00084b9000600840168a5f004a009c05087a7002d00960179386804301540108025006604d402780290071009602a80030f52009401480a0804b0154001804f00520412010c0550006008400987a30f52013c869817711c5008602a8003003e013c046813511c6022401b401fa2d61e9c879401b8026458200bd13302a2451a009c0130f461ea487a4013a2c61e948774001800e00c400986dd000220c4207800300aa00bc00d875f083229343c68dd90042007c4d7807b0dbe043c00b84bb203a00bc3c6805b005e0c8c0128caa80431b7c36e802f00aa000c1bf84db2a3e4884bcf8020803f007c05980aa803f494c5038080800300bc02a8003009e00b4013875f11c6000400ac05f0069004e009804f0029004e0098045002b00a4021401380060154882801f01e600bc00992570036005422f80310dc2001c0238043021a019c20e8413084201bc2f68592808f482c9db83070842180a00fc0550ebe4e84021804f003e033a021c01f00aa039200fd1050062001c0178055000612ec005800924ae00149d0801f015e1a0403080450085007e02a802f097600343708593014a010c2f6801e808701540178a0700060444929847500b604bc0b883230f5232e40b9904e808346d40484029800e01540144027800e01540134025800e009402a8003018601040a890130f4a40f2020cf810a7240d201dc0070006015403880dd009e00e2015c07500ca48da00bc073008a002c00485332dfd001e02a800700e6011c0838075002e5d5c01d804a802f001c01d8073002d001e00380550ebe01140268017808e041c02a80e301da454c0c09126800f01540038017009e1d7c023810700aa418c03e8f22802f041c023805501ee01e405b86e70dbe00bc05180551652135c03b95eb23a6015408380470125001e04a807f0cfa011c0838055000e013c062947f010d00463d4806a800f005c01a808500fe011c0838055000604d401e818b000e534c9db87a500b1001e02a8047020e062c905802f009204d401a80030b1217fc045804302be058c008800701160dac02e4017810a01fc0238107005e015403480530092062c0368041002e135ca6993b70dba1b9c08f802a802f015402381070316482c01785ff00a2022c0f2801707dd010602a8047020e062c905802f009219f404185890bfe022c0f2801708e601041734083808e041c0c5802f009201542c984d929a637b401582e32e8901b6370858b0b1e03e2034c047020e015402780690dd2020c01c406980d201b40278047020e01542c9801509b2) (ReplayFast.packedGroup 4 0x8007005e0154001800500124da401380dd0a0e008c52f8071002a238a004c00900aa00bc00280011bd200fc01a800313a60062004c05500120254007400980aa1d7c02a80ce800b01543af80070006043400580050012062a005c001000e00bc02a8003004e03746d686e7132e00aa004c00500760002002c01100aa000c00286dd0e221c5c013801d009e004a002c011000e000c0868001005e015476c84bd001600340048005003600ac00b855d0ebe008200dc997165257943738025009e1d7c009c01b0026007a012d737232a0072010c02f01160044000806500aa000c01f81a300c6014c016801d811e015c0b8401780ca01cc9544011800e000c0868001005e0154014899d0ebe4ffc0089231002e009425e82d100120014918806500621a042d6804102e1005e017899d0002019425b910513d600c40fa934c802300a402a80e8800301543af8003002e00840088001009e00a400d400180aa00449058021002e00bc00084b9000e000c01990e91f1e433c013803d2152437c29c873f02024d8c011801d21d6036c01a82eb023a33a2019c0110042005c01491d680230154017800109720664010801700aa00bc00084b90006013c01b801b006600447b8912902b244f2019c04f00aa00bc00084b90042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39697 : (runProg 6 (evenMask 217) (s39697,get4 s39697 0) p39697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h60 h62 h64 h72 h80 h84 h103 h104 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3054 60),(R (R Z7412 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z696,(R (R Z4362 u62 62) u126 126),Z696,Z696⟩,⟨(R u29 Z1472 29),(R (R Z5301 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2231,(R (R Z6110 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨Z161,Z3463,Z7498,Z161⟩,⟨Z1002,Z4915,Z1002,Z1002⟩,⟨Z1654,Z5438,Z1654,Z1654⟩,⟨(R (R u109 Z2328 109) u125 125),Z6374,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3677,Z7712,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1187,(R (R Z5040 u62 62) u126 126),Z1187,Z1187⟩,⟨Z1848,Z5591,Z1848,Z1848⟩,⟨(R u49 Z2526 49),(R Z6706 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z539,Z4094,Z539,Z539⟩,⟨Z1360,(R Z5167 u103 103),Z1360,Z1360⟩,⟨(R u45 Z2089 45),Z5754,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u56 Z2750 56),(R (R Z6937 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 (R u29 Z3125 29) 45),(R (R Z7432 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z773 u80 80),(R (R Z4464 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2249,Z6182,Z2249,Z2249⟩⟩,⟨⟨(R u65 Z226 65),Z3528,(R Z7556 u64 64),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R Z4940 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1734,Z5466,Z1734,Z1734⟩,⟨(R u45 Z2383 45),Z6442,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z459,Z3722,(R Z7740 u64 64),Z459⟩,⟨(R u56 Z1214 56),(R Z5075 u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1864,Z5620,Z1864,Z1864⟩,⟨Z2574,(R (R Z6791 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z559,(R Z4160 u103 103),Z559,Z559⟩,⟨Z1394,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1394,Z1394⟩,⟨Z2156,(R (R (R Z5826 u62 62) u103 103) u126 126),Z2156,Z2156⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,(R (R Z7451 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z928,(R (R Z4582 u62 62) u126 126),Z928,Z928⟩,⟨Z1553,(R Z5363 u84 84),Z1553,Z1553⟩,⟨Z2273,Z6282,Z2273,Z2273⟩⟩,⟨⟨Z281,Z3575,Z7624,Z281⟩,⟨Z1132,Z4970,Z1132,Z1132⟩,⟨Z1763,Z5515,Z1763,Z1763⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6530 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z489,Z3764,Z7784,Z489⟩,⟨(R u93 Z1293 93),Z5103,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1948 u40 40),Z5658,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2614 113),(R Z6817 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z585,Z4215,Z585,Z585⟩,⟨Z1415,Z5235,Z1415,Z1415⟩,⟨Z2179,Z5978,Z2179,Z2179⟩,⟨(R u113 Z2928 113),Z7272,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,(R (R Z7477 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z984 u84 84),(R (R Z4667 u62 62) u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5390 u84 84) u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2300 45),(R (R Z6327 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z316,Z3637,Z7668,Z316⟩,⟨Z1158,Z5005,Z1158,Z1158⟩,⟨Z1818,Z5545,Z1818,Z1818⟩,⟨(R u113 Z2508 113),(R Z6598 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z508,Z3858,(R Z7836 u64 64),Z508⟩,⟨Z1341,Z5132,Z1341,Z1341⟩,⟨Z1990,(R (R Z5715 u62 62) u126 126),Z1990,Z1990⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6847 u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4275 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1431 60),Z5261,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2210,(R (R Z6043 u16 16) u80 80),Z2210,Z2210⟩,⟨(R Z2996 u124 124),(R Z7342 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z3061 60),(R (R Z7418 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),Z4377,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1476 29),(R Z5315 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2237,Z6126,Z2237,Z2237⟩⟩,⟨⟨Z165,Z3488,Z7506,Z165⟩,⟨Z1006,Z4923,Z1006,Z1006⟩,⟨(R Z1658 u80 80),Z5448,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u45 Z2333 45),Z6390,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z3683,(R Z7717 u64 64),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1196,Z5058,Z1196,Z1196⟩,⟨Z1852,Z5598,Z1852,Z1852⟩,⟨(R u49 Z2531 49),Z6768,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z544,(R (R Z4114 u62 62) u126 126),Z544,Z544⟩,⟨Z1370,(R (R Z5176 u62 62) u126 126),Z1370,Z1370⟩,⟨(R u109 Z2110 109),Z5768,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6942 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3246 127),(R (R Z7437 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4506 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),(R (R (R Z5338 u62 62) u84 84) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2254 60),Z6198,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3538,Z7572,(R u65 Z239 65)⟩,⟨Z1102,(R Z4946 u84 84),Z1102,Z1102⟩,⟨Z1749,Z5474,Z1749,Z1749⟩,⟨(R u45 Z2395 45),Z6458,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z466,Z3735,Z7754,Z466⟩,⟨Z1229,(R Z5081 u84 84),Z1229,Z1229⟩,⟨(R u45 Z1879 45),(R Z5627 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2579 49),Z6795,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z563,Z4168,Z563,Z563⟩,⟨Z1401,(R Z5214 u103 103),Z1401,Z1401⟩,⟨Z2160,(R (R Z5845 u62 62) u126 126),Z2160,Z2160⟩,⟨(R u56 Z2853 56),(R Z7187 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,(R (R Z7456 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z933 u84 84),Z4596,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1564 29),(R Z5367 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2281,(R (R Z6298 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨(R u72 Z286 72),Z3591,(R Z7642 u64 64),(R u72 Z286 72)⟩,⟨Z1139,Z4979,Z1139,Z1139⟩,⟨Z1782,(R Z5524 u103 103),Z1782,Z1782⟩,⟨(R u104 Z2469 104),Z6546,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z496,Z3774,(R Z7795 u64 64),Z496⟩,⟨Z1315,Z5108,Z1315,Z1315⟩,⟨(R u104 Z1954 104),(R (R Z5678 u62 62) u126 126),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2628,Z6822,Z2628,Z2628⟩⟩,⟨⟨Z593,Z4227,Z593,Z593⟩,⟨Z1419,(R Z5239 u103 103),Z1419,Z1419⟩,⟨Z2184,Z5994,Z2184,Z2184⟩,⟨(R Z2942 u125 125),(R (R Z7298 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3410,(R (R Z7481 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z990,(R (R Z4687 u62 62) u126 126),Z990,Z990⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5401 u62 62) u84 84) u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2307 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z321 u8 8),Z3644,Z7673,(R Z321 u8 8)⟩,⟨Z1166,Z5014,Z1166,Z1166⟩,⟨Z1826,Z5552,Z1826,Z1826⟩,⟨(R u113 Z2512 113),Z6642,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z512,Z3863,Z7843,Z512⟩,⟨Z1346,(R Z5140 u103 103),Z1346,Z1346⟩,⟨(R Z1998 u40 40),(R (R Z5723 u62 62) u126 126),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2708 113),(R Z6855 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z618,(R (R (R Z4307 u62 62) u84 84) u126 126),Z618,Z618⟩,⟨Z1442,Z5268,Z1442,Z1442⟩,⟨Z2214,Z6058,Z2214,Z2214⟩,⟨(R u60 Z3003 60),Z7380,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3068 60),(R (R Z7423 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z745 u16 16),(R (R Z4415 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5321 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2241,Z6146,Z2241,Z2241⟩⟩,⟨⟨(R u72 Z174 72),Z3496,Z7516,(R u72 Z174 72)⟩,⟨Z1011,Z4928,Z1011,Z1011⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5455,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2356 109),Z6406,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z429,Z3706,(R Z7722 u64 64),Z429⟩,⟨Z1200,Z5063,Z1200,Z1200⟩,⟨(R u104 Z1856 104),Z5602,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2551 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z548,(R Z4126 u84 84),Z548,Z548⟩,⟨Z1383,(R Z5193 u84 84),Z1383,Z1383⟩,⟨(R u109 Z2122 109),(R (R Z5781 u62 62) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7022,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 (R Z3261 u125 125) 127),(R (R Z7442 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4515,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),(R Z5345 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2258 60),(R (R Z6234 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z256,Z3543,Z7582,Z256⟩,⟨Z1111,Z4955,Z1111,Z1111⟩,⟨Z1754,(R Z5483 u103 103),Z1754,Z1754⟩,⟨(R u109 Z2412 109),Z6478,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z473,Z3741,(R Z7762 u64 64),Z473⟩,⟨(R (R Z1249 u84 84) u120 120),Z5089,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z1917 109),(R (R Z5636 u62 62) u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2590 49),Z6803,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z568,Z4194,Z568,Z568⟩,⟨Z1407,Z5223,Z1407,Z1407⟩,⟨Z2166,Z5903,Z2166,Z2166⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R Z7195 u16 16) u80 80),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3341,(R (R Z7469 u16 16) u80 80),Z88⟩,⟨Z945,(R Z4624 u103 103),Z945,Z945⟩,⟨(R u93 Z1581 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2290,(R (R Z6310 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨Z290,Z3615,Z7647,Z290⟩,⟨Z1144,Z4986,Z1144,Z1144⟩,⟨Z1799,Z5532,Z1799,Z1799⟩,⟨(R u104 Z2478 104),Z6562,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z500,Z3827,Z7821,Z500⟩,⟨Z1327,Z5118,Z1327,Z1327⟩,⟨(R u104 Z1962 104),(R (R Z5691 u62 62) u126 126),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z6828 u64 64),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z600,(R Z4253 u84 84),Z600,Z600⟩,⟨(R u60 Z1423 60),(R (R Z5245 u62 62) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2188,Z6014,Z2188,Z2188⟩,⟨(R u60 Z2961 60),(R (R Z7303 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,(R (R Z7486 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z994,(R (R Z4703 u62 62) u126 126),Z994,Z994⟩,⟨Z1637,Z5419,Z1637,Z1637⟩,⟨(R u109 Z2315 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u72 Z331 72),Z3652,Z7679,(R u72 Z331 72)⟩,⟨Z1171,Z5022,Z1171,Z1171⟩,⟨Z1833,(R (R (R Z5564 u62 62) u103 103) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2516 113),Z6662,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,⟨Z1352,(R Z5149 u103 103),Z1352,Z1352⟩,⟨(R Z2002 u40 40),(R (R (R Z5730 u62 62) u103 103) u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2720 113),Z6869,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4317,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1462 u124 124),(R (R Z5283 u62 62) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2220,Z6078,Z2220,Z2220⟩,⟨(R Z3025 u63 63),(R (R Z7401 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u60 Z3075 60) u64 64),(R (R Z7428 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z750,Z4442,Z750,Z750⟩,⟨(R u93 Z1490 93),(R Z5328 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2245 60),Z6162,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R Z191 u84 84),Z3505,Z7546,(R Z191 u84 84)⟩,⟨(R u29 Z1057 29),Z4932,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5459,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2362 109),Z6426,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3716,(R Z7731 u64 64),(R u65 Z446 65)⟩,⟨Z1206,Z5067,Z1206,Z1206⟩,⟨Z1860,Z5611,Z1860,Z1860⟩,⟨(R u113 Z2555 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z555,Z4140,Z555,Z555⟩,⟨Z1389,(R Z5197 u84 84),Z1389,Z1389⟩,⟨Z2144,(R (R Z5805 u62 62) u126 126),Z2144,Z2144⟩,⟨(R u56 Z2793 56),(R (R Z7076 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,(R (R Z7447 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z907,(R (R Z4547 u62 62) u126 126),Z907,Z907⟩,⟨(R u93 Z1531 93),(R Z5353 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2264,Z6254,Z2264,Z2264⟩⟩,⟨⟨(R Z270 u8 8),Z3566,Z7615,(R Z270 u8 8)⟩,⟨Z1119,(R (R Z4964 u62 62) u126 126),Z1119,Z1119⟩,⟨Z1759,(R (R Z5492 u62 62) u126 126),Z1759,Z1759⟩,⟨Z2435,Z6498,Z2435,Z2435⟩⟩,⟨⟨Z478,Z3760,Z7779,Z478⟩,⟨(R u93 Z1281 93),(R Z5094 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1943,Z5653,Z1943,Z1943⟩,⟨(R u113 Z2604 113),Z6811,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z575,Z4206,Z575,Z575⟩,⟨Z1411,(R Z5227 u103 103),Z1411,Z1411⟩,⟨Z2175,Z5954,Z2175,Z2175⟩,⟨(R u49 Z2907 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z962,(R (R (R Z4644 u62 62) u103 103) u126 126),Z962,Z962⟩,⟨(R u93 Z1591 93),(R (R (R Z5380 u62 62) u84 84) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2294 u124 124),(R (R Z6321 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z298,Z3619,Z7654,Z298⟩,⟨Z1148,Z4997,Z1148,Z1148⟩,⟨(R Z1813 u103 103),Z5536,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2498 49),Z6582,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z504,Z3835,(R Z7826 u64 64),Z504⟩,⟨Z1333,(R (R Z5125 u62 62) u126 126),Z1333,Z1333⟩,⟨(R u104 Z1966 104),Z5708,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6839,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z607,(R Z4260 u84 84),Z607,Z607⟩,⟨Z1427,Z5253,Z1427,Z1427⟩,⟨Z2199,Z6030,Z2199,Z2199⟩,⟨Z2992,(R Z7331 u64 64),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,Z7490,(R u65 Z130 65)⟩,⟨Z998,Z4908,Z998,Z998⟩,⟨Z1645,Z5433,Z1645,Z1645⟩,⟨(R u109 Z2321 109),Z6354,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u72 Z380 72),Z3660,(R Z7687 u64 64),(R u72 Z380 72)⟩,⟨Z1178,(R Z5030 u103 103),Z1178,Z1178⟩,⟨(R Z1843 u40 40),(R (R Z5579 u62 62) u126 126),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2521 113),Z6679,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z529,Z4075,Z529,Z529⟩,⟨Z1356,Z5159,Z1356,Z1356⟩,⟨(R u104 (R u72 Z2074 72) 104),Z5738,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨(R u56 Z2737 56),Z6875,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z671,(R Z4338 u103 103),Z671,Z671⟩,⟨(R u29 Z1468 29),(R (R (R Z5290 u62 62) u103 103) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2224,Z6094,Z2224,Z2224⟩,⟨(R u127 Z3043 127),(R (R Z7407 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3055 60),(R (R Z7413 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z714,(R (R Z4363 u62 62) u126 126),Z714,Z714⟩,⟨(R u29 Z1473 29),(R (R Z5305 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2232,Z6114,Z2232,Z2232⟩⟩,⟨⟨(R Z162 u8 8),Z3464,(R Z7500 u64 64),(R Z162 u8 8)⟩,⟨Z1003,Z4916,Z1003,Z1003⟩,⟨(R Z1655 u80 80),(R (R Z5441 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2329,Z6378,Z2329,Z2329⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3679,Z7713,(R u104 (R u72 Z389 72) 104)⟩,⟨Z1190,Z5042,Z1190,Z1190⟩,⟨(R u104 Z1849 104),Z5592,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2528 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z541,Z4095,Z541,Z541⟩,⟨Z1362,(R (R (R Z5170 u62 62) u103 103) u126 126),Z1362,Z1362⟩,⟨(R u45 Z2090 45),(R (R Z5759 u62 62) u126 126),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2770,(R (R Z6939 u16 16) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3242 127),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R Z774 u80 80),Z4471,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5333 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2250 60),Z6186,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3531,Z7558,(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R Z4941 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1735,Z5467,Z1735,Z1735⟩,⟨(R u45 Z2384 45),(R Z6446 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z460,Z3724,Z7748,Z460⟩,⟨(R u56 Z1216 56),(R Z5076 u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1868,(R (R Z5623 u62 62) u126 126),Z1868,Z1868⟩,⟨Z2575,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z560,Z4162,Z560,Z560⟩,⟨Z1395,Z5209,Z1395,Z1395⟩,⟨Z2157,(R (R (R Z5830 u62 62) u103 103) u126 126),Z2157,Z2157⟩,⟨(R u56 Z2841 56),Z7108,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3323,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨(R Z930 u84 84),(R (R Z4583 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1554 29),(R Z5364 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2275,(R Z6290 u64 64),Z2275,Z2275⟩⟩,⟨⟨Z282,Z3578,(R Z7626 u64 64),Z282⟩,⟨Z1133,Z4972,Z1133,Z1133⟩,⟨Z1765,Z5516,Z1765,Z1765⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6534,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z491,Z3765,(R Z7786 u64 64),Z491⟩,⟨Z1304,Z5105,Z1304,Z1304⟩,⟨(R Z1950 u40 40),(R (R Z5661 u62 62) u126 126),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2615 113),Z6818,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4216,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1416,Z5236,Z1416,Z1416⟩,⟨Z2180,Z5982,Z2180,Z2180⟩,⟨(R u113 Z2933 113),Z7275,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨(R Z985 u84 84),(R (R Z4668 u62 62) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1606,(R (R Z5391 u84 84) u103 103),Z1606,Z1606⟩,⟨(R u45 Z2302 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z317,Z3639,Z7669,Z317⟩,⟨Z1160,Z5006,Z1160,Z1160⟩,⟨Z1820,Z5546,Z1820,Z1820⟩,⟨(R u113 Z2509 113),Z6630,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z509,Z3859,(R Z7839 u64 64),Z509⟩,⟨Z1342,(R (R Z5136 u62 62) u126 126),Z1342,Z1342⟩,⟨Z1993,(R Z5717 u103 103),Z1993,Z1993⟩,⟨Z2681,Z6849,Z2681,Z2681⟩⟩,⟨⟨Z615,(R Z4276 u84 84),Z615,Z615⟩,⟨(R u60 Z1432 60),Z5262,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2211,Z6046,Z2211,Z2211⟩,⟨(R (R Z2998 u124 124) u126 126),Z7346,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3062 60),(R (R Z7419 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),(R Z4392 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5316 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2238,Z6130,Z2238,Z2238⟩⟩,⟨⟨(R Z166 u8 8),Z3489,Z7507,(R Z166 u8 8)⟩,⟨Z1007,Z4924,Z1007,Z1007⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5449,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2334 45),Z6394,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3684,Z7718,(R u104 (R u72 Z398 72) 104)⟩,⟨Z1197,Z5059,Z1197,Z1197⟩,⟨Z1853,Z5599,Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R Z6778 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z545,(R (R Z4115 u62 62) u126 126),Z545,Z545⟩,⟨Z1380,Z5178,Z1380,Z1380⟩,⟨(R u109 Z2115 109),(R (R Z5772 u62 62) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2783 u120 120),(R (R Z6944 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R Z3258 u125 125) 127),(R (R Z7438 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4507 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),(R Z5341 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2255,Z6206,Z2255,Z2255⟩⟩,⟨⟨Z244,Z3539,Z7573,Z244⟩,⟨Z1105,(R Z4947 u84 84),Z1105,Z1105⟩,⟨Z1751,(R (R Z5479 u62 62) u126 126),Z1751,Z1751⟩,⟨(R u45 Z2397 45),Z6466,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z470,Z3737,Z7756,Z470⟩,⟨(R u72 Z1230 72),(R Z5083 u84 84),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u45 Z1886 45),(R (R (R Z5630 u62 62) u103 103) u126 126),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2587 49),Z6799,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z564,(R (R Z4182 u62 62) u126 126),Z564,Z564⟩,⟨Z1403,Z5215,Z1403,Z1403⟩,⟨Z2162,(R (R Z5855 u62 62) u126 126),Z2162,Z2162⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z7190 u16 16) u80 80),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3333,(R (R Z7459 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z934,(R (R Z4614 u62 62) u126 126),Z934,Z934⟩,⟨(R u29 Z1565 29),(R Z5368 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2283,(R (R Z6302 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨(R u72 Z287 72),Z3595,Z7643,(R u72 Z287 72)⟩,⟨Z1140,Z4980,Z1140,Z1140⟩,⟨Z1787,Z5525,Z1787,Z1787⟩,⟨(R u104 Z2472 104),Z6550,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z497,Z3801,Z7818,Z497⟩,⟨Z1318,Z5109,Z1318,Z1318⟩,⟨Z1956,(R Z5680 u103 103),Z1956,Z1956⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6823,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z594,(R (R Z4246 u62 62) u126 126),Z594,Z594⟩,⟨(R u60 Z1420 60),Z5240,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2185,Z6002,Z2185,Z2185⟩,⟨Z2946,(R (R Z7300 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3417,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z991,(R (R Z4688 u62 62) u126 126),Z991,Z991⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5403 u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2312 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z323 u8 8),Z3645,Z7674,(R Z323 u8 8)⟩,⟨Z1167,Z5015,Z1167,Z1167⟩,⟨Z1827,Z5553,Z1827,Z1827⟩,⟨(R u113 Z2513 113),Z6646,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z513,Z3864,(R Z7845 u64 64),Z513⟩,⟨Z1347,Z5141,Z1347,Z1347⟩,⟨(R Z1999 u40 40),(R Z5725 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2713 113),Z6863,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4308 u62 62) u84 84) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1445,(R (R Z5275 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2217,Z6062,Z2217,Z2217⟩,⟨(R u60 Z3007 60),(R (R Z7398 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3072 60),(R (R Z7424 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),(R (R Z4416 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5322 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2242,Z6150,Z2242,Z2242⟩⟩,⟨⟨(R u72 Z178 72),Z3498,Z7517,(R u72 Z178 72)⟩,⟨Z1015,(R Z4929 u103 103),Z1015,Z1015⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5456 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2357 109),Z6410,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3708,Z7724,(R u65 Z434 65)⟩,⟨Z1201,Z5064,Z1201,Z1201⟩,⟨(R u104 Z1857 104),Z5603,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2552 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z550,Z4132,Z550,Z550⟩,⟨Z1384,(R Z5194 u84 84),Z1384,Z1384⟩,⟨Z2133,(R (R (R Z5794 u62 62) u103 103) u126 126),Z2133,Z2133⟩,⟨Z2787,(R (R Z7069 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R Z3263 u125 125) 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z883,(R Z4523 u103 103),Z883,Z883⟩,⟨(R u93 Z1527 93),(R Z5347 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2259 60),Z6238,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z264,Z3546,Z7583,Z264⟩,⟨Z1114,(R Z4958 u103 103),Z1114,Z1114⟩,⟨Z1755,(R (R (R Z5486 u62 62) u103 103) u126 126),Z1755,Z1755⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6482,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z475,Z3756,(R Z7765 u64 64),Z475⟩,⟨Z1254,Z5090,Z1254,Z1254⟩,⟨(R Z1920 u103 103),Z5638,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6805 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z569,Z4196,Z569,Z569⟩,⟨Z1408,Z5224,Z1408,Z1408⟩,⟨Z2170,Z5915,Z2170,Z2170⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R Z7196 u16 16) u80 80),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R (R Z7470 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z957,(R Z4627 u103 103),Z957,Z957⟩,⟨(R u93 Z1582 93),(R Z5375 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2291 u124 124),(R (R Z6311 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z291,Z3616,Z7648,Z291⟩,⟨Z1145,(R (R Z4989 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1800,Z5533,Z1800,Z1800⟩,⟨(R Z2484 u80 80),(R Z6566 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z501,Z3829,(R Z7822 u64 64),Z501⟩,⟨Z1328,Z5120,Z1328,Z1328⟩,⟨(R u104 Z1963 104),Z5693,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u56 Z2647 56),Z6833,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z601,(R Z4254 u84 84),Z601,Z601⟩,⟨Z1424,Z5247,Z1424,Z1424⟩,⟨Z2189,Z6018,Z2189,Z2189⟩,⟨(R u60 Z2962 60),(R (R Z7305 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z995,(R (R Z4704 u62 62) u126 126),Z995,Z995⟩,⟨Z1639,Z5421,Z1639,Z1639⟩,⟨(R u109 Z2317 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u72 Z332 72),Z3653,(R Z7681 u64 64),(R u72 Z332 72)⟩,⟨Z1172,Z5023,Z1172,Z1172⟩,⟨Z1834,Z5566,Z1834,Z1834⟩,⟨(R u113 Z2517 113),Z6666,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z524,Z3881,Z524,Z524⟩,⟨Z1353,(R (R Z5155 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u104 Z2067 104),Z5732,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u113 Z2726 113),Z6870,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4324,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5285 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2221,Z6082,Z2221,Z2221⟩,⟨(R u127 Z3037 127),(R (R Z7404 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u60 Z3077 60) u64 64),(R (R Z7429 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z768,(R (R Z4461 u62 62) u126 126),Z768,Z768⟩,⟨(R u93 Z1491 93),(R Z5329 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2246,Z6170,Z2246,Z2246⟩⟩,⟨⟨Z194,Z3506,Z7549,Z194⟩,⟨(R u93 Z1070 93),(R (R Z4935 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1712,(R (R Z5462 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u109 Z2364 109),Z6430,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3718,Z7734,(R u65 Z447 65)⟩,⟨(R u56 Z1208 56),(R (R Z5071 u62 62) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u104 Z1861 104),(R (R Z5615 u62 62) u126 126),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2556 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z556,Z4144,Z556,Z556⟩,⟨Z1390,(R Z5198 u84 84),Z1390,Z1390⟩,⟨Z2150,(R (R Z5809 u62 62) u126 126),Z2150,Z2150⟩,⟨(R u56 Z2797 56),(R (R Z7077 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3318,(R (R Z7448 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z908,(R (R Z4548 u62 62) u126 126),Z908,Z908⟩,⟨(R u93 Z1532 93),(R Z5357 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2269,Z6258,Z2269,Z2269⟩⟩,⟨⟨(R u72 Z275 72),Z3570,Z7618,(R u72 Z275 72)⟩,⟨Z1122,Z4966,Z1122,Z1122⟩,⟨Z1760,Z5494,Z1760,Z1760⟩,⟨(R (R Z2456 u40 40) u64 64),Z6506,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z483,Z3761,(R Z7781 u64 64),Z483⟩,⟨(R u93 Z1286 93),Z5095,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1945 u40 40),Z5654,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2605 113),Z6812,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z579,Z4208,Z579,Z579⟩,⟨Z1412,Z5228,Z1412,Z1412⟩,⟨Z2176,Z5962,Z2176,Z2176⟩,⟨Z2916,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3359,(R (R Z7474 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z979,Z4652,Z979,Z979⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5384 u84 84),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2297 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z300,Z3620,Z7656,Z300⟩,⟨Z1153,(R (R Z5000 u62 62) u126 126),Z1153,Z1153⟩,⟨(R Z1814 u103 103),Z5537,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2505 49),Z6586,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z505,Z3842,Z7830,Z505⟩,⟨Z1335,Z5127,Z1335,Z1335⟩,⟨Z1967,Z5710,Z1967,Z1967⟩,⟨(R (R Z2677 u84 84) u120 120),Z6841,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z611,(R Z4269 u84 84),Z611,Z611⟩,⟨(R u60 Z1428 60),(R (R Z5256 u62 62) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2204,Z6034,Z2204,Z2204⟩,⟨(R (R Z2993 u124 124) u126 126),Z7332,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z139,Z3458,Z7494,Z139⟩,⟨Z999,Z4909,Z999,Z999⟩,⟨Z1647,Z5434,Z1647,Z1647⟩,⟨(R u109 Z2322 109),Z6358,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u72 Z382 72),Z3672,(R Z7696 u64 64),(R u72 Z382 72)⟩,⟨Z1179,(R (R (R Z5034 u62 62) u103 103) u126 126),Z1179,Z1179⟩,⟨(R u104 Z1845 104),Z5587,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2522,Z6690,Z2522,Z2522⟩⟩,⟨⟨Z530,Z4079,Z530,Z530⟩,⟨Z1357,(R (R Z5163 u62 62) u126 126),Z1357,Z1357⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R Z5741 u62 62) u126 126),(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨(R u56 Z2738 56),(R Z6877 u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4340 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1469 29),Z5292,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2225,(R Z6098 u64 64),Z2225,Z2225⟩,⟨(R u127 Z3044 127),(R (R Z7409 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u60 Z3056 60),(R (R Z7416 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z718 u80 80),(R (R Z4364 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5313 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2235,Z6118,Z2235,Z2235⟩⟩,⟨⟨(R Z163 u8 8),Z3465,Z7501,(R Z163 u8 8)⟩,⟨Z1004,(R (R Z4919 u62 62) u126 126),Z1004,Z1004⟩,⟨(R Z1656 u80 80),Z5443,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2330 45),Z6382,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u72 Z391 72),Z3680,Z7715,(R u72 Z391 72)⟩,⟨Z1193,(R (R Z5045 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u104 Z1850 104),Z5593,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2529 49),(R Z6763 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z542,Z4100,Z542,Z542⟩,⟨Z1365,Z5172,Z1365,Z1365⟩,⟨(R u45 Z2095 45),(R Z5762 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2779,(R (R Z6940 u16 16) u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3243 127),(R (R Z7434 u16 16) u80 80),Z35⟩,⟨Z776,(R Z4484 u103 103),Z776,Z776⟩,⟨Z1500,(R Z5334 u84 84),Z1500,Z1500⟩,⟨(R u60 Z2252 60),Z6190,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3533,(R Z7560 u64 64),(R u65 Z232 65)⟩,⟨Z1091,(R Z4942 u84 84),Z1091,Z1091⟩,⟨Z1736,(R (R Z5471 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u45 Z2386 45),Z6450,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z462,Z3729,Z7749,Z462⟩,⟨(R u56 Z1219 56),(R Z5077 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1871,(R Z5625 u103 103),Z1871,Z1871⟩,⟨(R u49 Z2576 49),Z6793,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z561,Z4164,Z561,Z561⟩,⟨Z1396,Z5210,Z1396,Z1396⟩,⟨Z2158,Z5838,Z2158,Z2158⟩,⟨(R u56 Z2844 56),Z7112,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3325,(R (R Z7454 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z931 u84 84),(R (R Z4584 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1555 29),(R (R Z5365 u84 84) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2277,(R (R Z6294 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨(R u72 Z284 72),Z3579,Z7637,(R u72 Z284 72)⟩,⟨Z1134,Z4973,Z1134,Z1134⟩,⟨Z1770,(R (R Z5519 u62 62) u126 126),Z1770,Z1770⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6542,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z492,Z3771,(R Z7790 u64 64),Z492⟩,⟨Z1307,Z5106,Z1307,Z1307⟩,⟨(R u104 Z1951 104),(R (R Z5670 u62 62) u126 126),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2616 113),Z6819,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4223 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1417 60),Z5237,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2182,Z5986,Z2182,Z2182⟩,⟨(R u113 Z2934 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3384,(R (R Z7479 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z986 u84 84),(R (R Z4685 u62 62) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1627 u16 16),(R (R Z5392 u84 84) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2303 45),(R (R Z6331 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z318,Z3641,Z7670,Z318⟩,⟨Z1164,Z5007,Z1164,Z1164⟩,⟨Z1821,(R (R Z5549 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2510 113),Z6631,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z510,Z3860,Z7840,Z510⟩,⟨Z1344,Z5138,Z1344,Z1344⟩,⟨Z1995,Z5718,Z1995,Z1995⟩,⟨(R u49 Z2682 49),Z6850,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4278 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1433 60),Z5263,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2212,Z6050,Z2212,Z2212⟩,⟨Z2999,Z7347,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3066 60),(R (R Z7421 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z722,(R (R Z4413 u62 62) u126 126),Z722,Z722⟩,⟨(R u29 Z1483 29),(R Z5317 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2239,Z6134,Z2239,Z2239⟩⟩,⟨⟨(R Z167 u8 8),Z3491,Z7509,(R Z167 u8 8)⟩,⟨Z1008,Z4925,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5452 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2336 45),Z6402,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3686,Z7720,(R (R u72 Z400 72) u80 80)⟩,⟨Z1198,Z5060,Z1198,Z1198⟩,⟨Z1854,(R Z5600 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2549 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z546,(R (R Z4116 u62 62) u126 126),Z546,Z546⟩,⟨Z1381,(R (R Z5181 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u109 Z2116 109),Z5774,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R Z3259 u125 125) 127),(R (R Z7439 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4508 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5342 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2256 60),Z6210,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z247,Z3540,Z7574,Z247⟩,⟨Z1107,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1107,Z1107⟩,⟨Z1752,(R Z5481 u103 103),Z1752,Z1752⟩,⟨(R u109 Z2409 109),Z6470,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z471,Z3738,(R Z7758 u64 64),Z471⟩,⟨(R u72 Z1235 72),(R (R (R Z5086 u62 62) u84 84) u126 126),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z1905 109),Z5632,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),Z6800,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z565,(R (R Z4183 u62 62) u126 126),Z565,Z565⟩,⟨Z1404,Z5217,Z1404,Z1404⟩,⟨Z2164,Z5879,Z2164,Z2164⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7191 u16 16) u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z936,(R (R Z4615 u62 62) u126 126),Z936,Z936⟩,⟨(R u29 Z1567 29),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2286,(R (R Z6303 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨(R u72 Z288 72),Z3613,Z7645,(R u72 Z288 72)⟩,⟨Z1142,(R Z4983 u103 103),Z1142,Z1142⟩,⟨Z1788,Z5526,Z1788,Z1788⟩,⟨Z2473,Z6554,Z2473,Z2473⟩⟩,⟨⟨Z498,Z3823,Z7819,Z498⟩,⟨Z1321,(R (R Z5113 u62 62) u126 126),Z1321,Z1321⟩,⟨Z1960,(R Z5682 u103 103),Z1960,Z1960⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6824,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z595,(R (R Z4247 u62 62) u126 126),Z595,Z595⟩,⟨Z1421,Z5241,Z1421,Z1421⟩,⟨Z2186,Z6006,Z2186,Z2186⟩,⟨(R u60 Z2949 60),(R (R Z7301 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3422,(R (R Z7484 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z992,(R (R Z4701 u62 62) u126 126),Z992,Z992⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R Z5406 u62 62) u84 84) u126 126),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2313 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u72 Z328 72),Z3649,Z7675,(R u72 Z328 72)⟩,⟨Z1169,(R (R Z5019 u62 62) u126 126),Z1169,Z1169⟩,⟨Z1828,(R (R Z5557 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u113 Z2514 113),Z6654,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z518,Z3866,(R Z7847 u64 64),Z518⟩,⟨Z1348,Z5142,Z1348,Z1348⟩,⟨(R Z2000 u40 40),(R Z5726 u103 103),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u113 Z2714 113),Z6864,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4314,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1451,(R Z5277 u103 103),Z1451,Z1451⟩,⟨Z2218,Z6066,Z2218,Z2218⟩,⟨(R u60 Z3008 60),(R (R Z7399 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u60 Z3073 60) u64 64),(R (R Z7425 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z4425,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5325 u62 62) u84 84) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2243,Z6154,Z2243,Z2243⟩⟩,⟨⟨(R u72 Z180 72),Z3500,Z7519,(R u72 Z180 72)⟩,⟨Z1042,Z4930,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5457,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2359 109),Z6414,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3710,(R Z7726 u64 64),(R u65 Z440 65)⟩,⟨Z1203,(R Z5065 u103 103),Z1203,Z1203⟩,⟨Z1858,(R (R Z5606 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z551,Z4136,Z551,Z551⟩,⟨Z1385,(R Z5195 u84 84),Z1385,Z1385⟩,⟨Z2136,Z5796,Z2136,Z2136⟩,⟨(R u56 Z2790 56),(R (R Z7070 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3300 127),(R (R Z7444 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z894,(R (R Z4545 u62 62) u126 126),Z894,Z894⟩,⟨(R u93 Z1528 93),(R (R (R Z5350 u62 62) u84 84) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2261 60),Z6242,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z265,Z3547,(R Z7587 u64 64),Z265⟩,⟨Z1116,Z4960,Z1116,Z1116⟩,⟨Z1756,Z5488,Z1756,Z1756⟩,⟨(R u109 Z2421 109),(R Z6490 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z476,Z3758,Z7776,Z476⟩,⟨(R u29 Z1255 29),Z5091,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1924,(R (R Z5641 u62 62) u126 126),Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z6806,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z573,Z4200,Z573,Z573⟩,⟨Z1409,Z5225,Z1409,Z1409⟩,⟨Z2171,Z5939,Z2171,Z2171⟩,⟨(R u49 Z2895 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,(R (R Z7471 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z959,(R (R (R Z4642 u62 62) u103 103) u126 126),Z959,Z959⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5376 u84 84),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2292 u124 124),(R (R Z6314 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z292,Z3617,(R Z7651 u64 64),Z292⟩,⟨Z1146,Z4991,Z1146,Z1146⟩,⟨Z1811,(R Z5534 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2490 49),Z6574,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z502,Z3830,Z7823,Z502⟩,⟨Z1329,Z5121,Z1329,Z1329⟩,⟨(R u104 Z1964 104),(R (R Z5696 u62 62) u126 126),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u60 Z2648 60),Z6834,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z605,(R Z4256 u84 84),Z605,Z605⟩,⟨Z1425,(R Z5250 u103 103),Z1425,Z1425⟩,⟨Z2197,Z6022,Z2197,Z2197⟩,⟨(R Z2971 u62 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨Z996,Z4904,Z996,Z996⟩,⟨Z1641,(R (R Z5429 u62 62) u126 126),Z1641,Z1641⟩,⟨(R u109 Z2318 109),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u72 Z334 72),Z3654,(R Z7684 u64 64),(R u72 Z334 72)⟩,⟨Z1173,(R (R Z5027 u62 62) u126 126),Z1173,Z1173⟩,⟨Z1838,(R (R Z5570 u62 62) u126 126),Z1838,Z1838⟩,⟨(R u113 Z2518 113),(R Z6670 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z525,Z4050,Z525,Z525⟩,⟨Z1354,(R Z5157 u103 103),Z1354,Z1354⟩,⟨(R u104 (R u72 Z2069 72) 104),Z5733,(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨(R Z2731 u125 125),Z6871,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4334,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5286 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2222,Z6086,Z2222,Z2222⟩,⟨(R u127 Z3038 127),(R (R Z7405 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R u60 Z3078 60) u64 64),(R (R Z7430 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z771 u80 80),(R (R Z4462 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5330 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2247,(R (R Z6174 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨(R u1 Z195 1),Z3512,Z7552,(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R Z4938 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1723,Z5464,Z1723,Z1723⟩,⟨(R Z2381 u126 126),Z6434,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z3719,Z7735,(R u65 Z452 65)⟩,⟨(R u56 Z1210 56),(R Z5073 u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u104 Z1862 104),Z5618,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2557 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z557,Z4151,Z557,Z557⟩,⟨Z1391,(R Z5201 u84 84),Z1391,Z1391⟩,⟨Z2151,(R Z5817 u103 103),Z2151,Z2151⟩,⟨(R u127 Z2828 127),(R (R Z7078 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,(R (R Z7449 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z926,(R Z4559 u103 103),Z926,Z926⟩,⟨(R u93 Z1534 93),(R Z5358 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2270,Z6270,Z2270,Z2270⟩⟩,⟨⟨(R u72 Z276 72),Z3572,Z7620,(R u72 Z276 72)⟩,⟨Z1125,Z4967,Z1125,Z1125⟩,⟨Z1761,(R (R Z5497 u62 62) u126 126),Z1761,Z1761⟩,⟨(R (R Z2457 u16 16) u40 40),Z6510,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z486,Z3762,Z7782,Z486⟩,⟨(R u93 Z1287 93),Z5096,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1946 u40 40),(R Z5655 u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2612 113),Z6813,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z580,Z4211,Z580,Z580⟩,⟨Z1413,Z5229,Z1413,Z1413⟩,⟨Z2177,(R (R Z5970 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u113 Z2921 113),Z7245,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,(R (R Z7475 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z980,(R (R Z4665 u62 62) u126 126),Z980,Z980⟩,⟨(R u93 Z1593 93),(R Z5385 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2298 45),(R (R Z6323 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z314,Z3632,(R Z7659 u64 64),Z314⟩,⟨Z1154,Z5003,Z1154,Z1154⟩,⟨Z1815,(R (R Z5540 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2506 113),Z6590,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z506,Z3854,(R Z7831 u64 64),Z506⟩,⟨Z1336,Z5129,Z1336,Z1336⟩,⟨Z1969,Z5711,Z1969,Z1969⟩,⟨(R (R Z2678 u84 84) u124 124),Z6842,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4273 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1429 60),Z5259,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2205,Z6038,Z2205,Z2205⟩,⟨(R (R Z2994 u124 124) u126 126),Z7336,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3460,Z7495,Z141⟩,⟨Z1000,Z4912,Z1000,Z1000⟩,⟨Z1650,(R Z5435 u103 103),Z1650,Z1650⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3674,Z7698,(R u104 (R u72 Z383 72) 104)⟩,⟨Z1180,Z5036,Z1180,Z1180⟩,⟨Z1846,Z5588,Z1846,Z1846⟩,⟨(R u49 Z2524 49),Z6694,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z531,Z4088,Z531,Z531⟩,⟨Z1358,(R Z5165 u103 103),Z1358,Z1358⟩,⟨Z2083,(R (R Z5745 u62 62) u126 126),Z2083,Z2083⟩,⟨(R u56 Z2746 56),(R (R Z6932 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z694 u16 16),Z4344,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,Z6102,Z2229,Z2229⟩,⟨Z3045,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z3060 60),(R (R Z7417 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z719 u80 80),Z4376,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),(R Z5314 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2236,Z6122,Z2236,Z2236⟩⟩,⟨⟨(R Z164 u8 8),Z3467,Z7505,(R Z164 u8 8)⟩,⟨Z1005,(R Z4921 u84 84),Z1005,Z1005⟩,⟨(R Z1657 u80 80),Z5444,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u45 Z2331 45),Z6386,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3682,Z7716,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1195,(R (R Z5049 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u104 Z1851 104),(R (R Z5596 u62 62) u126 126),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2530 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z543,(R (R Z4113 u62 62) u126 126),Z543,Z543⟩,⟨Z1368,Z5173,Z1368,Z1368⟩,⟨Z2107,(R (R (R Z5766 u62 62) u103 103) u126 126),Z2107,Z2107⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6941 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3245 127),(R (R Z7435 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4487,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),(R Z5335 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2253,Z6194,Z2253,Z2253⟩⟩,⟨⟨(R u65 Z233 65),Z3536,Z7567,(R u65 Z233 65)⟩,⟨Z1095,(R (R Z4944 u84 84) u103 103),Z1095,Z1095⟩,⟨Z1737,(R Z5473 u103 103),Z1737,Z1737⟩,⟨(R u45 Z2393 45),Z6454,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z465,Z3733,(R Z7753 u64 64),Z465⟩,⟨(R Z1222 u8 8),(R Z5078 u84 84),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u45 Z1873 45),(R Z5626 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2578 49),Z6794,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z562,Z4167,Z562,Z562⟩,⟨Z1400,Z5211,Z1400,Z1400⟩,⟨Z2159,(R (R Z5841 u62 62) u126 126),Z2159,Z2159⟩,⟨(R u56 Z2847 56),(R (R Z7173 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,(R (R Z7455 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z932 u84 84),Z4595,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1556 29),(R Z5366 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2279,(R (R Z6295 u16 16) u80 80),Z2279,Z2279⟩⟩,⟨⟨(R u72 Z285 72),Z3589,Z7638,(R u72 Z285 72)⟩,⟨Z1136,(R (R Z4977 u62 62) u126 126),Z1136,Z1136⟩,⟨Z1773,Z5521,Z1773,Z1773⟩,⟨(R u104 Z2466 104),Z6543,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z495,Z3773,(R Z7793 u64 64),Z495⟩,⟨Z1309,(R Z5107 u103 103),Z1309,Z1309⟩,⟨(R u104 Z1953 104),(R Z5672 u103 103),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2617 113),Z6820,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4224 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1418,Z5238,Z1418,Z1418⟩,⟨Z2183,Z5990,Z2183,Z2183⟩,⟨(R u113 Z2939 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3385,(R (R Z7480 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z988,(R (R Z4686 u62 62) u126 126),Z988,Z988⟩,⟨(R Z1628 u64 64),(R (R (R (R Z5395 u62 62) u84 84) u103 103) u126 126),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2306 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z320,Z3642,(R Z7672 u64 64),Z320⟩,⟨Z1165,(R (R Z5010 u62 62) u126 126),Z1165,Z1165⟩,⟨Z1822,(R Z5551 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2511 113),Z6638,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z511,Z3861,(R Z7841 u64 64),Z511⟩,⟨Z1345,Z5139,Z1345,Z1345⟩,⟨Z1996,Z5719,Z1996,Z1996⟩,⟨Z2705,Z6851,Z2705,Z2705⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4306 u62 62) u84 84) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1440,(R (R Z5266 u62 62) u126 126),Z1440,Z1440⟩,⟨Z2213,Z6054,Z2213,Z2213⟩,⟨(R u60 Z3002 60),(R Z7352 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3067 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z724,(R (R Z4414 u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1484 93),(R Z5320 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2240,Z6142,Z2240,Z2240⟩⟩,⟨⟨(R u72 Z172 72),Z3495,(R Z7511 u64 64),(R u72 Z172 72)⟩,⟨Z1009,Z4926,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5454,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2338 45),Z6403,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3688,Z7721,(R u1 Z408 1)⟩,⟨Z1199,Z5062,Z1199,Z1199⟩,⟨(R u104 Z1855 104),Z5601,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2550 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z547,Z4124,Z547,Z547⟩,⟨Z1382,(R (R Z5185 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u109 Z2121 109),(R (R Z5777 u62 62) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2785 u126 126),Z6976,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R Z3260 u125 125) 127),(R (R Z7441 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4513,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5344 u84 84) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2257,Z6218,Z2257,Z2257⟩⟩,⟨⟨Z255,Z3542,Z7575,Z255⟩,⟨Z1108,Z4952,Z1108,Z1108⟩,⟨Z1753,(R Z5482 u103 103),Z1753,Z1753⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6474,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z472,Z3739,Z7759,Z472⟩,⟨(R u72 Z1241 72),Z5088,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z1906 109),Z5633,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),Z6801,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z567,(R (R Z4184 u62 62) u126 126),Z567,Z567⟩,⟨Z1406,(R (R Z5220 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2165,Z5899,Z2165,Z2165⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z7192 u16 16) u80 80),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3339,(R (R Z7468 u16 16) u80 80),Z87⟩,⟨Z941,(R (R Z4616 u62 62) u126 126),Z941,Z941⟩,⟨(R u93 Z1580 93),(R Z5373 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2289 u124 124),(R (R Z6306 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u72 Z289 72),Z3614,Z7646,(R u72 Z289 72)⟩,⟨Z1143,Z4985,Z1143,Z1143⟩,⟨Z1789,(R (R Z5530 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u104 Z2475 104),Z6558,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z499,Z3826,Z7820,Z499⟩,⟨Z1322,Z5116,Z1322,Z1322⟩,⟨(R u104 Z1961 104),(R (R (R Z5685 u62 62) u103 103) u126 126),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6826,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z599,(R (R Z4248 u62 62) u126 126),Z599,Z599⟩,⟨(R u60 Z1422 60),Z5242,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2187,Z6010,Z2187,Z2187⟩,⟨(R u60 Z2950 60),(R (R Z7302 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3424,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z993,(R (R Z4702 u62 62) u126 126),Z993,Z993⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z5410 u62 62) u84 84) u126 126),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2314 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u72 Z329 72),Z3651,(R Z7677 u64 64),(R u72 Z329 72)⟩,⟨Z1170,(R Z5021 u103 103),Z1170,Z1170⟩,⟨Z1832,(R Z5560 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2515 113),Z6658,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z519,Z3868,(R Z7850 u64 64),Z519⟩,⟨Z1349,(R (R Z5146 u62 62) u126 126),Z1349,Z1349⟩,⟨(R Z2001 u40 40),(R Z5727 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2719 113),(R Z6868 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4316,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5278,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2219,Z6074,Z2219,Z2219⟩,⟨(R u60 Z3009 60),(R (R Z7400 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u60 Z3074 60) u64 64),(R (R Z7427 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z748 u16 16),(R Z4439 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5327 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2244,Z6158,Z2244,Z2244⟩⟩,⟨⟨(R u72 Z185 72),Z3501,(R Z7521 u64 64),(R u72 Z185 72)⟩,⟨(R u29 Z1044 29),Z4931,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5458,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2360 109),Z6422,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3715,Z7730,(R u65 Z441 65)⟩,⟨(R u56 Z1205 56),Z5066,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1859,Z5610,Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z554,Z4138,Z554,Z554⟩,⟨Z1388,(R Z5196 u84 84),Z1388,Z1388⟩,⟨Z2138,(R (R Z5800 u62 62) u126 126),Z2138,Z2138⟩,⟨(R u56 Z2791 56),(R (R Z7072 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7446 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z906,(R (R Z4546 u62 62) u126 126),Z906,Z906⟩,⟨(R u93 Z1529 93),(R Z5352 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 Z2262 60),Z6246,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z267,Z3564,Z7612,Z267⟩,⟨Z1117,Z4961,Z1117,Z1117⟩,⟨Z1758,Z5489,Z1758,Z1758⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6494,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z477,Z3759,Z7777,Z477⟩,⟨(R u29 Z1267 29),Z5093,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1931,(R (R Z5645 u62 62) u126 126),Z1931,Z1931⟩,⟨(R u113 Z2603 113),Z6807,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z574,Z4204,Z574,Z574⟩,⟨Z1410,Z5226,Z1410,Z1410⟩,⟨Z2174,Z5947,Z2174,Z2174⟩,⟨(R u49 Z2902 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,(R (R Z7472 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z960,(R (R (R Z4643 u62 62) u103 103) u126 126),Z960,Z960⟩,⟨(R u93 Z1590 93),(R Z5377 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2293 u124 124),(R (R Z6315 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z293,Z3618,Z7653,Z293⟩,⟨Z1147,Z4996,Z1147,Z1147⟩,⟨(R Z1812 u103 103),Z5535,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2497 49),Z6578,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z503,Z3831,Z7824,Z503⟩,⟨Z1330,Z5122,Z1330,Z1330⟩,⟨(R u104 Z1965 104),(R (R Z5700 u62 62) u126 126),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6838 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z606,(R Z4258 u84 84),Z606,Z606⟩,⟨(R u60 Z1426 60),Z5251,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2198,(R Z6026 u64 64),Z2198,Z2198⟩,⟨Z2982,Z7309,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,Z7489,(R u65 Z129 65)⟩,⟨Z997,Z4907,Z997,Z997⟩,⟨Z1643,Z5432,Z1643,Z1643⟩,⟨(R u109 Z2319 109),Z6350,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3656,(R Z7686 u64 64),(R Z352 u103 103)⟩,⟨Z1175,(R Z5029 u103 103),Z1175,Z1175⟩,⟨(R Z1839 u40 40),(R (R Z5575 u62 62) u126 126),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2519 113),Z6674,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z528,Z4070,Z528,Z528⟩,⟨Z1355,Z5158,Z1355,Z1355⟩,⟨(R u104 (R u72 Z2071 72) 104),(R (R Z5736 u62 62) u126 126),(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨Z2734,(R Z6873 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4336,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5287 u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2223,Z6090,Z2223,Z2223⟩,⟨(R u127 Z3042 127),(R (R Z7406 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u45 (R u29 Z3124 29) 45),(R (R Z7431 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z772 u80 80),(R (R Z4463 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5331 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2248 60),Z6178,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3527,Z7554,(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R Z4939 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1729,(R Z5465 u103 103),Z1729,Z1729⟩,⟨Z2382,Z6438,Z2382,Z2382⟩⟩,⟨⟨Z455,Z3721,Z7736,Z455⟩,⟨Z1212,(R Z5074 u84 84),Z1212,Z1212⟩,⟨(R u104 Z1863 104),Z5619,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2558 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z558,(R Z4159 u103 103),Z558,Z558⟩,⟨Z1393,(R Z5203 u84 84),Z1393,Z1393⟩,⟨Z2152,(R (R (R Z5821 u62 62) u103 103) u126 126),Z2152,Z2152⟩,⟨(R u127 Z2831 127),(R (R Z7080 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,(R (R Z7450 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z927,Z4564,Z927,Z927⟩,⟨(R Z1552 u126 126),(R (R (R Z5361 u62 62) u84 84) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2272,Z6278,Z2272,Z2272⟩⟩,⟨⟨(R u72 Z277 72),Z3574,(R Z7622 u64 64),(R u72 Z277 72)⟩,⟨Z1128,Z4968,Z1128,Z1128⟩,⟨Z1762,(R (R Z5501 u62 62) u126 126),Z1762,Z1762⟩,⟨(R (R Z2458 u16 16) u64 64),Z6522,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z488,Z3763,Z7783,Z488⟩,⟨(R u93 Z1292 93),(R (R Z5100 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1947 u40 40),Z5657,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2613 113),Z6815,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z581,Z4212,Z581,Z581⟩,⟨Z1414,(R (R Z5233 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2178,Z5974,Z2178,Z2178⟩,⟨(R u113 Z2927 113),(R Z7247 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3373,(R (R Z7476 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z983 u84 84),(R (R Z4666 u62 62) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2299 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z315,Z3633,Z7667,Z315⟩,⟨Z1155,(R Z5004 u103 103),Z1155,Z1155⟩,⟨(R Z1817 u103 103),Z5542,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2507 113),Z6594,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z507,Z3855,Z7834,Z507⟩,⟨Z1337,Z5131,Z1337,Z1337⟩,⟨Z1975,Z5712,Z1975,Z1975⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6843,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4274 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1430,(R Z5260 u103 103),Z1430,Z1430⟩,⟨Z2209,(R (R Z6042 u16 16) u80 80),Z2209,Z2209⟩,⟨(R (R Z2995 u124 124) u126 126),Z7338,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z157,Z3462,Z7496,Z157⟩,⟨Z1001,(R Z4913 u103 103),Z1001,Z1001⟩,⟨(R Z1653 u80 80),Z5436,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2326 109),Z6366,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u72 Z385 72),Z3675,(R Z7704 u64 64),(R u72 Z385 72)⟩,⟨Z1181,Z5037,Z1181,Z1181⟩,⟨Z1847,Z5589,Z1847,Z1847⟩,⟨(R u49 Z2525 49),Z6702,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z536,(R Z4091 u103 103),Z536,Z536⟩,⟨Z1359,(R Z5166 u103 103),Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R Z5753 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2747 56),(R (R Z6934 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4361 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1471 29),Z5298,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2230,Z6106,Z2230,Z2230⟩,⟨(R Z3049 u124 124),(R (R Z7411 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39697 ok39697)
