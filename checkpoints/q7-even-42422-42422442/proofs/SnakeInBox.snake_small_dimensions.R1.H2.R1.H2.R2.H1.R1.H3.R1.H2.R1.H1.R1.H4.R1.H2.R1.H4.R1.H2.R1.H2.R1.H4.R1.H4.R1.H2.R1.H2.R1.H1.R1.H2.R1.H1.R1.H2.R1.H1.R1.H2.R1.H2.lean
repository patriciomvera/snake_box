import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s32589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 1153055654421626892) (lf 57349)) (node (lf 8486322024707362447522) (lf 138549404860500) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 46734412128261) (lf 94569274638376) (lf 46734412128261) (lf 46734412128261)) (node (lf 876645) (lf 1130511267736879112) (lf 876645) (lf 876645))) (node (node (lf 13356032135) (lf 3539291) (lf 7305658333195195957270) (lf 13356032135)) (node (lf 61026049777679) (lf 864790088797028368) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 9297969755648862617644) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257865) (lf 11141079078) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898505) (lf 774708756574732316) (lf 17181868148) (lf 44531361898505)) (node (lf 30239992635415) (lf 774704903452196892) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206729) (lf 123156980039726) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 1130531062973005892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237595) (lf 11544059948) (lf 7969930296323065118788) (lf 237595)) (node (lf 1466523) (lf 7527046288075924013086) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 963875879145553984) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248821441) (lf 134149546344456) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597575) (lf 3391803) (lf 17181032462) (lf 1597575)) (node (lf 11342766245) (lf 711654505045000208) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 7084369471799921393704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 1130494775330652172) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3342697) (lf 114360350015526) (lf 1006739467)) (node (lf 1581229) (lf 105558351282192) (lf 1581229) (lf 1581229)) (node (lf 44535388872717) (lf 109962706092076) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845393964) (lf 15570526312) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 46732801187861) (lf 774708756708950046) (lf 8560181053094384680996) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 98966515908636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400518164) (lf 7896107282434980642868) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041812513980596) (lf 1044949473161969744) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 990878240020267148) (lf 107214463991860) (lf 9002947965552190685254) (lf 990878240020267148)) (node (lf 8389107741) (lf 6715425577628246376478) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 1135017065582280776) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 7674674271766769500168) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 8560181040999756775438) (lf 4630683653)) (node (lf 12416524425) (lf 864777994168942608) (lf 12416524425) (lf 12416524425)) (node (lf 44535120453641) (lf 8265042157312772997160) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241445) (lf 1130511268139532302) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093899) (lf 3219847) (lf 114362363281476) (lf 112710479093899)) (node (lf 64325255864357) (lf 138546787237904) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960629957) (lf 117659287601196) (lf 130306960629957) (lf 130306960629957)) (node (lf 61030076637231) (lf 1130504672546062372) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10256777044238822162438) (lf 878296496611885096) (lf 8560226090190170095654) (lf 10256777044238822162438)) (node (lf 4362543145) (lf 109961632350236) (lf 4362543145) (lf 4362543145)) (node (lf 118211661586583) (lf 9298167918430513791028) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913337) (lf 140754334580840) (lf 7986913337) (lf 7986913337))) (node (node (lf 352291) (lf 105564055650368) (lf 9076897076931306881104) (lf 352291)) (node (lf 4228309023) (lf 9298023791147809767454) (lf 4228309023) (lf 4228309023)) (node (lf 1135030266232406172) (lf 8265105227498765598796) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3277077) (lf 1153035862943596552) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3375445) (lf 135249863294996) (lf 4764803079)) (node (lf 59927477723173) (lf 810742494416699408) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147973) (lf 123156577386536) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 140754333892628) (lf 7986798631) (lf 7986798631))) (node (node (lf 43433863553039) (lf 112161125400592) (lf 17181573200) (lf 43433863553039)) (node (lf 103915996881045) (lf 7895918118056491204636) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 105564793733166) (lf 1712209) (lf 1712209)) (node (lf 1941737) (lf 1130537658029604902) (lf 1941737) (lf 1941737))) (node (node (lf 10134659209) (lf 11275624488) (lf 1153035866164822072) (lf 10134659209)) (node (lf 516123) (lf 117658213859356) (lf 516123) (lf 516123)) (node (lf 53332287332425) (lf 1135007169977679926) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072701) (lf 6124958618387998687240) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113757855906) (lf 963882483530252364) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575609) (lf 963857187447930910) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348688) (lf 15033172052) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522847) (lf 114358605185036) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548871) (lf 3408175) (lf 9076473702282449567758) (lf 548871)) (node (lf 1384489) (lf 1597524) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 783718699374067752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 972862740790706184) (lf 1892581) (lf 1892581))) (node (node (lf 9740205138888510980100) (lf 3440993) (lf 101166076067876) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 98961684070416) (lf 11745452199) (lf 11745452199)) (node (lf 8560262138234951729288) (lf 8264961094718503436332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 13154607172) (lf 7449960491) (lf 7449960491))) (node (node (lf 1225023080250851340) (lf 819744752848519196) (lf 8560036937906308562980) (lf 1225023080250851340)) (node (lf 93694038668630720082395158) (lf 94568469331996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7718232147) (lf 9297978767246163886132) (lf 7718232147) (lf 7718232147)) (node (lf 68727329415253) (lf 1130538759554515012) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302683) (lf 864786796906020910) (lf 1153035866970128452) (lf 1302683)) (node (lf 2056347) (lf 8264916051025648255006) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 963875879145603136) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 6789140484234552836104) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3350935) (lf 7305649321597894688782) (lf 1335443)) (node (lf 12416524455) (lf 819740897712504848) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575462789314) (lf 8264961092519480180776) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852597349) (lf 972862741059141644) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3162479) (lf 135251071254566) (lf 13624254603)) (node (lf 3691421747) (lf 12885426192) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 9298077842039919706156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726061) (lf 16375832692) (lf 15906726061) (lf 15906726061))) (node (node (lf 12147925139) (lf 864780749256523806) (lf 8560262117887677497380) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 8264961085922410414108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 918833285667848244) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1130538760359821392) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 1135006073083625524) (lf 9076770970644182138950) (lf 1302559)) (node (lf 12685058221) (lf 810734799580200990) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 117661166649416) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 7674728314962298044424) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 9076770939857856561166) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 86867055984656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933703852101) (lf 918826688598081576) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547845) (lf 1130533258372415502) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835717) (lf 3441021) (lf 135253084520516) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 688144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132676) (lf 7379508373079091216430) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 1130534359360454692) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642899) (lf 864783498371137576) (lf 9076897053841562697766) (lf 14429642899)) (node (lf 12416639157) (lf 8265060165114212745244) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 8265006136212335362102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852597337) (lf 140754334613612) (lf 7852597337) (lf 7852597337))) (node (node (lf 1400995) (lf 13087801408) (lf 1153051261475323992) (lf 1400995)) (node (lf 12953575583) (lf 900806792530427934) (lf 12953575583) (lf 12953575583)) (node (lf 6510338079) (lf 117653516222542) (lf 6510338079) (lf 6510338079)) (node (lf 3293463) (lf 9003056017858387312648) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2617434119) (lf 3490133) (lf 90170020102166) (lf 2617434119)) (node (lf 90673421238057828838834188) (lf 918828887084204048) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455614601) (lf 7527055302971760164908) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1130504671606538262) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863667727) (lf 5637693456) (lf 135254426697816) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 6346436651858344083484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412361) (lf 918829986730311726) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248886993) (lf 1130512370469748792) (lf 17248886993) (lf 17248886993))) (node (node (lf 14563860617) (lf 819749701120606252) (lf 9003056044246666379320) (lf 14563860617)) (node (lf 1007659) (lf 6420223629252828135454) (lf 1007659) (lf 1007659)) (node (lf 123709622509769) (lf 9298167919530025418806) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050138345532) (lf 81372987424776) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368103) (lf 5637783619) (lf 1368103) (lf 1368103)) (node (lf 17248559289) (lf 8265105202209998159902) (lf 17248559289) (lf 17248559289)) (node (lf 141302345490649) (lf 138553498501216) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260709) (lf 130851279847436) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 101164599672846) (lf 1106053)) (node (lf 31338833174537) (lf 14362894422) (lf 31338833174537) (lf 31338833174537)) (node (lf 918844288368394372) (lf 6715425583125804515368) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876131) (lf 1130533257969762312) (lf 1876131) (lf 1876131))) (node (node (lf 9740205152083120300036) (lf 3539297) (lf 118758262374436) (lf 9740205152083120300036)) (node (lf 16040452239) (lf 864791188308672528) (lf 16040452239) (lf 16040452239)) (node (lf 5302231115) (lf 8265006130714777223212) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 13288562758) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82814444134824463330082835) (lf 89620667285532) (lf 8560118002699601379364) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 783712102706954268) (lf 135802102669491) (lf 135802102669491)) (node (lf 46734814781461) (lf 864790090139303988) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 1130531063107223622) (lf 7852433461) (lf 7852433461))) (node (node (lf 10478020865789331144716) (lf 1008901984982138926) (lf 9003056050843736145988) (lf 10478020865789331144716)) (node (lf 4362575917) (lf 7084333437505344225310) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 8265105220901695832128) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 6789149491433807593480) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3473729) (lf 9076536752677232869390) (lf 872488965)) (node (lf 128105521160359) (lf 85767141687312) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575395639430) (lf 864783493069537320) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693637) (lf 1130534357749841932) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957888523) (lf 3539315) (lf 114361557975096) (lf 24740957888523)) (node (lf 12282388627) (lf 1135017065582231568) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 1008900880974069804) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 16509788278) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925125) (lf 89620801503262) (lf 9003056033251550101540) (lf 12147925125)) (node (lf 31339772813353) (lf 7896071240443822080028) (lf 31339772813353) (lf 31339772813353)) (node (lf 103366625961301253300994070) (lf 963869282075787316) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805928259798) (lf 1130534362850115672) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 86441664369572064459407374) (lf 13087703092) (lf 1153049061244076102) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 9297969747952281223198) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 963882476215320652) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 7674737322161552801800) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 90169885884436) (lf 13221601413)) (node (lf 11745468587) (lf 819747494782369808) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 1134999473396236328) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 16845537300) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 3383707) (lf 127556637229126) (lf 918828891447050372)) (node (lf 134702591025331) (lf 16912449552) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854107422429315212) (lf 8264961095818015064110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 1130504672680280102) (lf 1958125) (lf 1958125))) (node (node (lf 12282159239) (lf 918826693899681832) (lf 7969876246530466807864) (lf 12282159239)) (node (lf 12416622761) (lf 1008892084881047580) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 109963377180726) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693418338862694456) (lf 1108019657007087732) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 55528894341157) (lf 1135017070347386952) (lf 9076897090125446414440) (lf 55528894341157)) (node (lf 864796144030826654) (lf 8265060166213724373022) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321431) (lf 1008923970718318670) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 78074720927756) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 118757322850326) (lf 10134560903)) (node (lf 12684992677) (lf 1135001672419213328) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013061) (lf 8264925065921484406828) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 1130522263792844822) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 138551552344080) (lf 135255500439656) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 756690504942682140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 44535388905489) (lf 95663149400110) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153052362330144976) (lf 1130533261190987832) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 14564139157) (lf 918841537910636588) (lf 1153055657374416952) (lf 14564139157)) (node (lf 1548459) (lf 756691604051656734) (lf 1548459) (lf 1548459)) (node (lf 123159866687688) (lf 900825484228100160) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445872513900345131228) (lf 91268592222216) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811084653856798556166) (lf 123156241842254) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 138549069316126) (lf 614467) (lf 614467)) (node (lf 141302345474257) (lf 1130484879457419272) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211559) (lf 7305649320498383061004) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 127552879132686) (lf 1597573)) (node (lf 57728185999397) (lf 16912449571) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 810740297540993064) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 140754333794312) (lf 1892515) (lf 1892515))) (node (node (lf 13490004101) (lf 3342691) (lf 135250937036836) (lf 13490004101)) (node (lf 1433769) (lf 1135007169977434128) (lf 1433769) (lf 1433769)) (node (lf 44535388921925) (lf 900814488709169196) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930162339885) (lf 14496235547) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7748434236364146507923) (lf 10940022812) (lf 7969876235535350530084) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 810733700471226396) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 105565196386356) (lf 64327135043605) (lf 64327135043605)) (node (lf 138554908754148) (lf 1130538759688732742) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85837127663780156267462668) (lf 900818892459933748) (lf 1153055658179723332) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 7895990176750040891422) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 138551351017536) (lf 2056395) (lf 2056395)) (node (lf 3482023) (lf 9002758780282980319240) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 7969822180245194080270) (lf 1409392645)) (node (lf 15637749925) (lf 10469212176) (lf 15637749925) (lf 15637749925)) (node (lf 57729259987013) (lf 7527172394363048755240) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 10403037198) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 3424633) (lf 134152767569976) (lf 42334217805837)) (node (lf 31339638579237) (lf 1008918473160097808) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510062301381) (lf 1008900880974118956) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590573) (lf 2097275) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836371475) (lf 10940039198) (lf 9076626837863919976486) (lf 47830836371475)) (node (lf 3825655849) (lf 7527172387765978988572) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 1008905279020630068) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805122822326) (lf 1130533264412213352) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 999903581552459918) (lf 1008906383028650038) (lf 9003056057440805912656) (lf 999903581552459918)) (node (lf 4362592311) (lf 100066161770526) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 963882476215369804) (lf 15101304989) (lf 15101304989)) (node (lf 3490067) (lf 1153030365385375752) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1105927) (lf 3539277) (lf 118757188632596) (lf 1105927)) (node (lf 15772016811) (lf 1008898681950502928) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 11274977320) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 1130531059751780372) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 107214061027344) (lf 118761215164496) (lf 1171471)) (node (lf 134702859493557) (lf 7379409283991684235292) (lf 134702859493557) (lf 134702859493557)) (node (lf 61028331806735) (lf 864786791604420654) (lf 61028331806735) (lf 61028331806735)) (node (lf 2105583) (lf 1130522264866586662) (lf 2105583) (lf 2105583))) (node (node (lf 118208171532435) (lf 963877533915988008) (lf 8560181064089500958776) (lf 118208171532435)) (node (lf 499739) (lf 1008892084881096732) (lf 499739) (lf 499739)) (node (lf 48934106603593) (lf 112162400469046) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007731) (lf 140754334695542) (lf 1007731) (lf 1007731))) (node (node (lf 99517413531813) (lf 112155823800355) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 963857187447881758) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332555800657) (lf 16912449614) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359007) (lf 91268860657676) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 17181098006) (lf 11208351879)) (node (lf 130303739076749) (lf 95663149137936) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 7527082324569524437036) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 1130538756467507222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95668115988614) (lf 1597456) (lf 17181802604) (lf 95668115988614)) (node (lf 34638441930791) (lf 92369446043676) (lf 34638441930791) (lf 34638441930791)) (node (lf 12396576851988690042896) (lf 963865983540953134) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577896691) (lf 140754334187576) (lf 16577896691) (lf 16577896691))) (node (node (lf 118759605059732) (lf 963877534184423468) (lf 8560181070686570725444) (lf 118759605059732)) (node (lf 1564843) (lf 92369580261406) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 7896125303430559924288) (lf 761883) (lf 761883)) (node (lf 9335178535360133824700) (lf 114358336749576) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100616656707719) (lf 1597518) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 7379472340983537303592) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 16845438984) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375401) (lf 8560226075896518934540) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 155653) (lf 3506477) (lf 6051198666989325418510) (lf 155653)) (node (lf 8486285992611741450374) (lf 138551552344148) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943860034904130) (lf 6715398561528040243240) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843843) (lf 1130512367248523272) (lf 843843) (lf 843843))) (node (node (lf 1122313) (lf 3318163) (lf 8560172038198548529174) (lf 1122313)) (node (lf 11142112669538808283150) (lf 900818886352863248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769540) (lf 98967589650476) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638012073) (lf 16845684774) (lf 15638012073) (lf 15638012073))) (node (node (lf 44531361882121) (lf 878296495806578716) (lf 17181884534) (lf 44531361882121)) (node (lf 65424633258023) (lf 7895981168451274506268) (lf 65424633258023) (lf 65424633258023)) (node (lf 123159329734856) (lf 138550143057966) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 1130533261996294212) (lf 2007157) (lf 2007157))) (node (node (lf 253979) (lf 13087637548) (lf 8560226106682844512324) (lf 253979)) (node (lf 2056371) (lf 774706002561171486) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 1008911876090347584) (lf 1827037) (lf 1827037)) (node (lf 141304157438144) (lf 135249057988616) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1204363) (lf 3440955) (lf 6125057700878335901710) (lf 1204363)) (node (lf 101716168335525) (lf 774704900767711248) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217821735768159698950) (lf 7379517376979811090472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990819) (lf 1130504670935449612) (lf 1990819) (lf 1990819))) (node (node (lf 5033287691) (lf 3195245) (lf 118758396592166) (lf 5033287691)) (node (lf 1581225) (lf 105558753935376) (lf 1581225) (lf 1581225)) (node (lf 59928820162573) (lf 918828887218683948) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944442740780) (lf 16846225512) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10182836931262867980292) (lf 783715955963707422) (lf 8781541981979301953572) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 7084369465202851627036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9298059832039456702516) (lf 1761367) (lf 1761367)) (node (lf 138554908639412) (lf 1130531063778312272) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 990895282651873428) (lf 963877534721294388) (lf 1153035867104346182) (lf 990895282651873428)) (node (lf 12953559221) (lf 7084360459103108497438) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 13422411848) (lf 6510321741) (lf 6510321741)) (node (lf 3260681) (lf 8560117987306438590472) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 8560226076996030562318) (lf 4630814725)) (node (lf 15637881001) (lf 900806791724777488) (lf 15637881001) (lf 15637881001)) (node (lf 57730333745223) (lf 9298059825442386935848) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 1130512367651176462) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 3375485) (lf 118760409858116) (lf 112711552835723)) (node (lf 64325255864341) (lf 638992) (lf 64325255864341) (lf 64325255864341)) (node (lf 121509793800333) (lf 9298167914032467279916) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648378493627318350) (lf 891802896575283236) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10256777044239291965446) (lf 783718705078321192) (lf 1153035864956862502) (lf 10256777044239291965446)) (node (lf 11511056563710617616424) (lf 918820091125661724) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 135804653068487) (lf 123157382692916) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986815065) (lf 1130534364192292972) (lf 7986815065) (lf 7986815065))) (node (node (lf 417827) (lf 1008911880586788928) (lf 9003056061838852423768) (lf 417827)) (node (lf 4228243487) (lf 105563719991326) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 117661435084876) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 8560262102494514708488) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543626759) (lf 3391829) (lf 17181081620) (lf 1543626759)) (node (lf 59926403915789) (lf 819749693805658128) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 138549740404776) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 10403102742) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750411) (lf 112163272884240) (lf 127557845188696) (lf 25840603750411)) (node (lf 134702859460773) (lf 8264852999531353325596) (lf 134702859460773) (lf 134702859460773)) (node (lf 44535523156041) (lf 900815588220796974) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248919761) (lf 1130538757541249062) (lf 17248919761) (lf 17248919761))) (node (node (lf 12416376981) (lf 13087604776) (lf 8560262128882793775160) (lf 12416376981)) (node (lf 1007679) (lf 9298167905236374257692) (lf 1007679) (lf 1007679)) (node (lf 6510288981) (lf 12214501430) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675347548) (lf 7305550239107557474312) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412490009117514285188) (lf 1135019269370642508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559295) (lf 1008893184392724510) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457315920) (lf 16912449620) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178789) (lf 118756651761676) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 1153003977508569102) (lf 286739)) (node (lf 31338833174565) (lf 1135024764781297750) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 783718699776720936) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 1130522262853320712) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 107763145932836) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 1008905279020367888) (lf 12819226791) (lf 12819226791)) (node (lf 8560262142083443769480) (lf 100067101294636) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 13154345028) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080250851336) (lf 900827138327379996) (lf 9002758795676143108132) (lf 1225023080250851336)) (node (lf 93696104730989123407855654) (lf 7084333436405832597532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 100067638165556) (lf 16309215443) (lf 16309215443)) (node (lf 64329148440629) (lf 140754334285892) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1269907) (lf 918829992434565166) (lf 8560262135479863541828) (lf 1269907)) (node (lf 9224227824150015983770) (lf 9297933719155262193694) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 1008911876090396736) (lf 1810587) (lf 1810587)) (node (lf 3219847) (lf 8560027915313891016712) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3375425) (lf 8560027918612425900046) (lf 1597587)) (node (lf 11342766217) (lf 864776894657298448) (lf 11342766217) (lf 11342766217)) (node (lf 963880284776317062) (lf 100066832859176) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258181) (lf 1130522263121756172) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3285391) (lf 17181229094) (lf 13624270987)) (node (lf 7717953587) (lf 918844280247222288) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114947084) (lf 112161729380396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 16846323828) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626131) (lf 900806791725080606) (lf 8781623046772594769956) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 100066027552796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 8265060178308352278580) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798700558169410289718) (lf 1044953871208480856) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10551960965571011592206) (lf 1135014320561684532) (lf 1153040265150922822) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 810734799982854174) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 123158724870216) (lf 8389369941) (lf 8389369941)) (node (lf 3195149) (lf 7969876220142187741192) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 9076842997451894620174) (lf 13221568645)) (node (lf 1400875) (lf 1008893184392282128) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 8265060171711282511912) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 1130534357884059662) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552966797) (lf 3473789) (lf 17181474884) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 14362001424) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117504253868195217548) (lf 8264952088618760306734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 1098968476816801819) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671546503) (lf 900812295390167080) (lf 1153056755678101542) (lf 10671546503)) (node (lf 12953526455) (lf 112160655638556) (lf 12953526455) (lf 12953526455)) (node (lf 8191327264458147414166) (lf 9298023804341949300790) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852597305) (lf 1130537662861443182) (lf 7852597305) (lf 7852597305))) (node (node (lf 1466531) (lf 918844288233209928) (lf 9076897081329353392216) (lf 1466531)) (node (lf 12819292335) (lf 9298059819944828796958) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 123151745450062) (lf 6376054863) (lf 6376054863)) (node (lf 3326231) (lf 9076842994153359736840) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764917767) (lf 3539285) (lf 91269531746326) (lf 4764917767)) (node (lf 11611234469) (lf 94563234840592) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906183) (lf 783720898397323308) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 1130511268676403222) (lf 15638257831) (lf 15638257831))) (node (node (lf 81605370723237347941498886) (lf 13086916624) (lf 17181638744) (lf 81605370723237347941498886)) (node (lf 9002857885867424759972) (lf 6715371533333206204444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 44535523123217) (lf 918829987132964910) (lf 44535523123217) (lf 44535523123217)) (node (lf 2105577) (lf 1130517868027969592) (lf 2105577) (lf 2105577))) (node (node (lf 14564139159) (lf 864785697394393132) (lf 9076843020541638803512) (lf 14564139159)) (node (lf 94905178124558540946620442) (lf 6715371534432717832222) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272279) (lf 123157516910646) (lf 15101272279) (lf 15101272279)) (node (lf 114852565098911132447113276) (lf 6124994647185017716744) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 30239724216359) (lf 13086916686) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 117658348077086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490641) (lf 137997836312584) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309861) (lf 134149814779916) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 108861181181966) (lf 1138821)) (node (lf 57728185999399) (lf 15033720928) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 7084360464600666636328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 1130534357481406472) (lf 1925351) (lf 1925351))) (node (node (lf 11342520455) (lf 3162467) (lf 127554355527716) (lf 11342520455)) (node (lf 8781505959233624260750) (lf 100060793061392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 9298023798844391161900) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 16845946950) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 107212853379100) (lf 9002839860469435924516) (lf 10134659219)) (node (lf 105015777091751) (lf 8264925057125391384604) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610181) (lf 7896071253637961613364) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329169461) (lf 1130533262130511942) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164980977407000588) (lf 11678277678) (lf 9076843027138708570180) (lf 10478164980977407000588)) (node (lf 4362575901) (lf 7379481342685233922078) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 117660629778496) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 7305658325498614562824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1153011674090078222) (lf 1409359877)) (node (lf 128104447402121) (lf 85767544340496) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 8265006128515753967656) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 1130537656284774412) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957921293) (lf 3252619) (lf 118759604551736) (lf 24740957921293)) (node (lf 16308953267) (lf 13422362640) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871749) (lf 1135001672419491884) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484301) (lf 16846340214) (lf 16980484301) (lf 16980484301))) (node (node (lf 99516339626117) (lf 107212987547678) (lf 1153049058962374692) (lf 99516339626117)) (node (lf 3825655861) (lf 8265006121918684200988) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 1008905279020580916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259766) (lf 1130537661385048152) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 855771350710796430) (lf 864791194952532022) (lf 8560262142076933308496) (lf 855771350710796430)) (node (lf 16980091037) (lf 98966650126366) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 1008918473160114252) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 7969885227341442498568) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3440973) (lf 91269397528596) (lf 11074183301)) (node (lf 11611234443) (lf 900812289282998288) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 11274928168) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1130494775867523092) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828892453707914) (lf 107213658325008) (lf 134153707094086) (lf 918828892453707914)) (node (lf 134702322573477) (lf 6346391615862070296604) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898083468) (lf 100067235512366) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040927441) (lf 1130511269750145062) (lf 16040927441) (lf 16040927441))) (node (node (lf 14429642887) (lf 918841537642201128) (lf 8560172056890246201400) (lf 14429642887)) (node (lf 12953526441) (lf 1134992876326469660) (lf 12953526441) (lf 12953526441)) (node (lf 9076798001593970114710) (lf 918834384776822838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693417238545760312) (lf 1130538762775740532) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 88255274378863047984037892) (lf 13422362691) (lf 1153055660595642472) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 9298077834343338311710) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 14362001486) (lf 15101321375) (lf 15101321375)) (node (lf 3473693) (lf 81373255860236) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3473751) (lf 127553416003606) (lf 11208302727)) (node (lf 11611185293) (lf 11543085072) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035269) (lf 95669054717996) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 1130531059885998102) (lf 16577781959) (lf 16577781959))) (node (node (lf 86871016292486) (lf 286736) (lf 17181769832) (lf 86871016292486)) (node (lf 9002857885867424645268) (lf 7895963154052764991516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395921) (lf 963865983540903982) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 1130534360702631992) (lf 1990771) (lf 1990771))) (node (node (lf 14564139145) (lf 94568939372588) (lf 1153056756886061112) (lf 14564139145)) (node (lf 1548443) (lf 756691604454309918) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 109964048269376) (lf 778333) (lf 778333)) (node (lf 9445872513900345131196) (lf 101164197019656) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811120682653817520134) (lf 138549404860494) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 680003) (lf 6641602578033813061672) (lf 680003) (lf 680003)) (node (lf 141302345441489) (lf 1130485978969063432) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260711) (lf 7674593209172499939340) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 129751902421006) (lf 1138823)) (node (lf 57727112224777) (lf 16912769148) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834058006599) (lf 8264952085320225423400) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 1130484879725854732) (lf 1990891) (lf 1990891))) (node (node (lf 13490266249) (lf 3178857) (lf 17181212708) (lf 13490266249)) (node (lf 1581231) (lf 12214255632) (lf 1581231) (lf 1581231)) (node (lf 59928551710789) (lf 900814489111822380) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 14496784472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 10469531676) (lf 8560172045895129923620) (lf 1220629)) (node (lf 135802102669463) (lf 7896017197248293535772) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 7527172400960118521908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980596) (lf 140754334302278) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 103914386137229) (lf 918833290969448500) (lf 7969930297422576746566) (lf 103914386137229)) (node (lf 8389107765) (lf 8264925058224903012382) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 918844280381472840) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 1153012773199069192) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 8560117990604973473806) (lf 2483134469)) (node (lf 101716168319113) (lf 756691601501437968) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 900812289685913640) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 9530466318) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 135252279214136) (lf 81000833945388945089052676)) (node (lf 31339638579221) (lf 1135019264605519888) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306155323589) (lf 1135001672419541036) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 2097403) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 10603749406) (lf 1153022670817132582) (lf 47832447049751)) (node (lf 35737953542185) (lf 900805692616146972) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441649815) (lf 12080283700) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 1130534363923857512) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8191210140077751713934) (lf 12215148598) (lf 9003074071839315427408) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 7527136360068471586846) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 1008918473160163404) (lf 16980353229) (lf 16980353229)) (node (lf 3522835) (lf 7969930263337716285448) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 127553281785876) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 1134999473395925008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 8265105207707556298792) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 1130533258775068692) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204107) (lf 100059182293008) (lf 127557308317776) (lf 17043571204107)) (node (lf 101716973625493) (lf 7526983236581629083676) (lf 101716973625493) (lf 101716973625493)) (node (lf 61028197556295) (lf 7896071250339426730030) (lf 61028197556295) (lf 61028197556295)) (node (lf 1958097) (lf 1130531060959739942) (lf 1958097) (lf 1958097))) (node (node (lf 100615985488007) (lf 1008898686447255592) (lf 8560226100085774745656) (lf 100615985488007)) (node (lf 1007677) (lf 1134992876326518812) (lf 1007677) (lf 1007677)) (node (lf 5973401685) (lf 1135007169977630774) (lf 5973401685) (lf 5973401685)) (node (lf 2072827) (lf 76974940848136) (lf 2072827) (lf 2072827))) (node (node (lf 99517145063557) (lf 112161125466188) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028284) (lf 1008893184392675358) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 1135024762163740756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408159) (lf 101164465455116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 7305649325995941199894) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 1008901980485435408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 810742496161595436) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 16845668388) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 734173611149213724) (lf 135255903092846) (lf 783713206178758790)) (node (lf 31339772698647) (lf 6420241642551826022428) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556937) (lf 11677630510) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662547) (lf 1130512371275055172) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878684649324680) (lf 1008900885470511148) (lf 9002902928456405270596) (lf 972878684649324680)) (node (lf 1564827) (lf 6641602572536254922782) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 8265060184905422045248) (lf 778323) (lf 778323)) (node (lf 17249050849) (lf 118756383326216) (lf 17249050849) (lf 17249050849))) (node (node (lf 100617059360903) (lf 117653516222531) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 7527046293573482151976) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 1130493675550572552) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375405) (lf 8707800028486463782924) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 82472901722126) (lf 286725)) (node (lf 8486322021408760414342) (lf 1335380) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 7379481348182792060968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942147) (lf 936833943771676680) (lf 942147) (lf 942147))) (node (node (lf 40134926016521) (lf 3375457) (lf 1153040261929697302) (lf 40134926016521)) (node (lf 11142328850567594852390) (lf 918833285130780688) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7969930299079227113608) (lf 7084369473998944649260) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1049465172316979368) (lf 12349038648) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1224988445433233416) (lf 783715955829489692) (lf 6789149506826970382372) (lf 1224988445433233416)) (node (lf 65425170161703) (lf 8264916049926136627228) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839167571) (lf 819754093865517108) (lf 5839167571) (lf 5839167571)) (node (lf 8389566579) (lf 1130534361507938372) (lf 8389566579) (lf 8389566579))) (node (node (lf 221203) (lf 810743601377476654) (lf 8707800059272789360708) (lf 221203)) (node (lf 1400987) (lf 774706002963824670) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 1135012667535769664) (lf 1810643) (lf 1810643)) (node (lf 3162371) (lf 17180983304) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3473723) (lf 6789140487533087719438) (lf 1335435)) (node (lf 92919941079177) (lf 783712100156669968) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 7527091329569755938856) (lf 127008023060679) (lf 127008023060679)) (node (lf 8929278100447367282850) (lf 1130511268005314572) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3244397) (lf 127554489745446) (lf 9597722763)) (node (lf 105564794618024) (lf 1008911876090232848) (lf 105564794618024) (lf 105564794618024)) (node (lf 59928551661581) (lf 7896125292435443646508) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484331) (lf 16846258284) (lf 16980484331) (lf 16980484331))) (node (node (lf 10182981059645083369476) (lf 810737553727979550) (lf 9002902910864219226148) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 819740899725983772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 109963242962996) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 1130534362313244752) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873420) (lf 1008905283517022260) (lf 8560262136579375169606) (lf 990895282651873420)) (node (lf 12953559197) (lf 7379508364282998194206) (lf 12953559197) (lf 12953559197)) (node (lf 8389402717) (lf 1135017065582329928) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 1153022668803866632) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 1153035863346249742) (lf 9463472261)) (node (lf 15637749897) (lf 918821190502694928) (lf 15637749897) (lf 15637749897)) (node (lf 48933166964745) (lf 109962437656616) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 1130517865209397262) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049477) (lf 3391869) (lf 127556503011396) (lf 95118293049477)) (node (lf 64324987297813) (lf 123151745450000) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886822541) (lf 123156845821996) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493627318318) (lf 1130512369127571492) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10671546515) (lf 810740302842593320) (lf 9003056034351061729318) (lf 10671546515)) (node (lf 106115288719541) (lf 918820091528314908) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 138550545711156) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986815033) (lf 1099008059235991579) (lf 7986815033) (lf 7986815033))) (node (node (lf 1351843) (lf 12886237248) (lf 9076843038133824847960) (lf 1351843)) (node (lf 12953575607) (lf 7527172388865490616350) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 123158993305676) (lf 6510338135) (lf 6510338135)) (node (lf 3211543) (lf 9076770936559321677832) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 7305649324896429572116) (lf 2617368583)) (node (lf 11068316684945203691532) (lf 864785690750451728) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013063) (lf 6715398563727063498796) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040927463) (lf 16845553686) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794827) (lf 13086867472) (lf 130856380121176) (lf 43432789794827)) (node (lf 134702859460757) (lf 9297870667660967264284) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750412365) (lf 9298059828740921819182) (lf 53331750412365) (lf 53331750412365)) (node (lf 2105581) (lf 140754334040102) (lf 2105581) (lf 2105581))) (node (node (lf 14563860629) (lf 783720904101576748) (lf 9002983986652628320312) (lf 14563860629)) (node (lf 417835) (lf 123155772080156) (lf 417835) (lf 417835)) (node (lf 5973385289) (lf 8265105215404137693238) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050675347516) (lf 8559928836122088685576) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412526037914533249156) (lf 13690830915) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559225) (lf 1134993975838146590) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401323098192) (lf 123159664394326) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195173) (lf 127552744914956) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 90169483231246) (lf 548883)) (node (lf 22542605918217) (lf 14362632278) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 8264925063722461151272) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 1044920334828765192) (lf 1990885) (lf 1990885))) (node (node (lf 9740205152082650513412) (lf 3490145) (lf 108862657576996) (lf 9740205152082650513412)) (node (lf 11745419407) (lf 1135006070465789968) (lf 11745419407) (lf 11745419407)) (node (lf 8560262142083443753096) (lf 864785691690139692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 16845930564) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080250834952) (lf 918823944650850332) (lf 1153012775078117412) (lf 1225023080250834952)) (node (lf 93696104730989123407855638) (lf 7379481341585722294300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 7527136372163099492404) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 1130517868967493702) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269899) (lf 95668451000366) (lf 8781623064364780814404) (lf 1269899)) (node (lf 1548349) (lf 94568603549726) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 1135012667535818816) (lf 1827027) (lf 1827027)) (node (lf 3227907) (lf 9002749773083725561864) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 8781388847497343172622) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 900805692213133328) (lf 15637749927) (lf 15637749927)) (node (lf 1035937878814244998) (lf 7527136365566029725736) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258149) (lf 1130531059214909452) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 107764488110136) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 109956397858832) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939107644646129676) (lf 94563637772332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484325) (lf 16509747227) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537312389) (lf 918823944785068062) (lf 9002983975657512042532) (lf 10537312389)) (node (lf 1515577) (lf 864776895597117468) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 112162266251316) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 1130531064315183192) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960982613777399830) (lf 12080930868) (lf 9003056051943247773766) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 7896017198347805163550) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 138551887888456) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 8560172030501967134728) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 9076897040647423164430) (lf 10000375941)) (node (lf 3154485291) (lf 1134993975837704208) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 9298077839840896450600) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1130537656418992142) (lf 15369543845) (lf 15369543845))) (node (node (lf 774704907278172292) (lf 3506557) (lf 114362497499206) (lf 774704907278172292)) (node (lf 93091568025198314593222676) (lf 1135030259721961488) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707800064226900869260) (lf 98967723868206) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960233) (lf 1130537657895387172) (lf 16040960233) (lf 16040960233))) (node (node (lf 12282224791) (lf 900812289283219496) (lf 7305793459875714990136) (lf 12282224791)) (node (lf 12416639145) (lf 85767544750108) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 105565330604086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852466233) (lf 1130538762373087342) (lf 7852466233) (lf 7852466233))) (node (node (lf 1351717) (lf 109964249645128) (lf 1153055659521900632) (lf 1351717)) (node (lf 12819292319) (lf 109961766567966) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 138546787287118) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 1153049057083326472) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 108861718052886) (lf 4765048839)) (node (lf 11611234445) (lf 94563637493776) (lf 11611234445) (lf 11611234445)) (node (lf 119310502125705) (lf 783720898799976492) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 1130512368188047382) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 123158389325840) (lf 129757942218856) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 7084306414808068325404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750412305) (lf 8265060175009817395246) (lf 53331750412305) (lf 53331750412305)) (node (lf 1908945) (lf 1130522266074546232) (lf 1908945) (lf 1908945))) (node (node (lf 12416360585) (lf 900827139401121836) (lf 1153049060304551992) (lf 12416360585)) (node (lf 1564861) (lf 7084306415907579953182) (lf 1564861) (lf 1564861)) (node (lf 14564384969) (lf 138550679928886) (lf 14564384969) (lf 14564384969)) (node (lf 141304224719085) (lf 7305586267904576503816) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 30239724199943) (lf 117653516173379) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 9298167906335885885470) (lf 565315) (lf 565315)) (node (lf 123709890961617) (lf 1130480481410842632) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326245) (lf 135249326424076) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 114358739402766) (lf 1204357)) (node (lf 57727112241161) (lf 15033172035) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026930679425286276) (lf 7379508369780556333096) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990887) (lf 1130537656016338952) (lf 1990887) (lf 1990887))) (node (node (lf 13490004103) (lf 3195235) (lf 130852890460196) (lf 13490004103)) (node (lf 1433773) (lf 100061195714576) (lf 1433773) (lf 1433773)) (node (lf 1053954476615417994) (lf 105564659515436) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478765) (lf 13959913552) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 1153022670682914852) (lf 12013707411)) (node (lf 135802505339063) (lf 95667980976156) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972254741) (lf 8265006135112823734324) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 1130534361642156102) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038606868) (lf 819754099167117364) (lf 1153049061109858372) (lf 10478164998020038606868)) (node (lf 8389140541) (lf 783713201815928862) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 9298167925027583557696) (lf 1728715) (lf 1728715)) (node (lf 3416479) (lf 7674593206973476683784) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 8560036925811680657422) (lf 2483101701)) (node (lf 12416524453) (lf 1008892084880637968) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453701) (lf 9298023796645367906344) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 1130538755796418572) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143965709) (lf 3309943) (lf 127555697705016) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 112155421147152) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 112713566560397) (lf 11543363628) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 2097179) (lf 16980484269) (lf 16980484269))) (node (node (lf 810733704834072708) (lf 89620801552414) (lf 7674674288259443916838) (lf 810733704834072708)) (node (lf 35737953558569) (lf 9298023790048298139676) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441748167) (lf 1135006070466002996) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928128694) (lf 1130538760896692312) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 999886538786652302) (lf 918834390481076278) (lf 1153040265822011472) (lf 999886538786652302)) (node (lf 9298023808193998979228) (lf 7084369466302363254814) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305037) (lf 1135019264605536332) (lf 15101305037) (lf 15101305037)) (node (lf 3490065) (lf 8560181037701221892104) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 107762072190996) (lf 13221666949)) (node (lf 15772000427) (lf 918826688060915728) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 1008898681950863400) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 1130504671472320532) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980775231620) (lf 94560953065488) (lf 135253218738246) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 6641539521041959993372) (lf 134702322573461) (lf 134702322573461)) (node (lf 61028331806791) (lf 7527136368864564609070) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958121) (lf 1130512369261789222) (lf 1958121) (lf 1958121))) (node (node (lf 14429905047) (lf 92369916117032) (lf 9002893914660080746552) (lf 14429905047)) (node (lf 864792845495992488) (lf 10469621788) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1777753) (lf 918834385179476022) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 140753863868443) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414891845003001860) (lf 13423370312) (lf 1153056760107286632) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 112160789856286) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 1135030259721961550) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 7305577262904345001996) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 134150485868566) (lf 13355786375)) (node (lf 15906218149) (lf 864786790262095888) (lf 15906218149) (lf 15906218149)) (node (lf 114912455598217) (lf 7084360466799689891884) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1130534358420930582) (lf 16577781927) (lf 16577781927))) (node (node (lf 95667109314694) (lf 1335312) (lf 134156257230956) (lf 95667109314694)) (node (lf 1499191) (lf 8264898035527627112476) (lf 1499191) (lf 1499191)) (node (lf 53331750363153) (lf 1008901980485697582) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913395) (lf 1130537659237564472) (lf 7986913395) (lf 7986913395))) (node (node (lf 101165137297544) (lf 94568939421740) (lf 7674737355146901635140) (lf 101165137297544)) (node (lf 2056381) (lf 8264898036627138740254) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 918839882334961728) (lf 761939) (lf 761939)) (node (lf 9445872513900345000124) (lf 107761266884616) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811120685952352403462) (lf 1335374) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 6715389554328785485864) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 10402988040) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309863) (lf 9002839847275296391180) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 134149948997646) (lf 1204359)) (node (lf 57728185999369) (lf 16912449603) (lf 57728185999369) (lf 57728185999369)) (node (lf 98530627489893313900199942) (lf 9297969753449839362088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925315) (lf 10403020812) (lf 1925315) (lf 1925315))) (node (node (lf 900812293645844612) (lf 3211625) (lf 101166210285606) (lf 900812293645844612)) (node (lf 12953428137) (lf 900825483422728208) (lf 12953428137) (lf 12953428137)) (node (lf 42336231399437) (lf 7896107278036934131756) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590604) (lf 14496522328) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 46731190509587) (lf 13087506460) (lf 9076680879959936892964) (lf 46731190509587)) (node (lf 135801968418983) (lf 8264952078723155656732) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 900818886755680308) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138554908754100) (lf 972891879123910736) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 121506572181645) (lf 98966985883700) (lf 8560226107782356140102) (lf 121506572181645)) (node (lf 4094009373) (lf 9297942726354516951070) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 112163608428616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 7231952413996934955016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 9076626824669780443150) (lf 4630618117)) (node (lf 128105521160357) (lf 774706000279355408) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852103) (lf 900812290088566824) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443580645) (lf 16845488142) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 17181376568) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 13690830864) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724033677) (lf 11543412780) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 747687706351681572) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10256777031044682629126) (lf 13087522846) (lf 7674728331454972461094) (lf 10256777031044682629126)) (node (lf 4362543157) (lf 900805693018800156) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 8265105214304626065460) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913385) (lf 1130537662458789992) (lf 7986913385) (lf 7986913385))) (node (node (lf 303139) (lf 12214362166) (lf 1153051260938453072) (lf 303139)) (node (lf 4362592287) (lf 864777995108745246) (lf 4362592287) (lf 4362592287)) (node (lf 14832738461) (lf 1135019264605585484) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 8560226073697495678984) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543577607) (lf 3457359) (lf 130851816718356) (lf 1543577607)) (node (lf 1417261) (lf 11274616848) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 117659019165736) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1130537656821645332) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603766799) (lf 107214597963792) (lf 134154378182736) (lf 25840603766799)) (node (lf 134702591025317) (lf 711654508266242076) (lf 134702591025317) (lf 134702591025317)) (node (lf 61028197523471) (lf 8265006131814288850990) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248919785) (lf 1130533259983028262) (lf 17248919785) (lf 17248919785))) (node (node (lf 118209782210711) (lf 1134999476013858856) (lf 8707800052675719594040) (lf 118209782210711)) (node (lf 516147) (lf 10469670940) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 12214452278) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 78074452492296) (lf 2056435) (lf 2056435))) (node (node (lf 99517413499013) (lf 112155823800387) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028280) (lf 1134993975838097438) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 14362001492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440927) (lf 107761535320076) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 7969732112650693017622) (lf 11208417415)) (node (lf 1433647) (lf 11677319184) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 810742496564248620) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047028777) (lf 11140382747) (lf 7047028777) (lf 7047028777))) (node (node (lf 9346855575561) (lf 756694358065217564) (lf 17181818990) (lf 9346855575561)) (node (lf 65424767508519) (lf 6715389547731715719196) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432137) (lf 8265105211006091182126) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 1130517868833275972) (lf 16443662515) (lf 16443662515))) (node (node (lf 118759605059720) (lf 1135001675037114412) (lf 9076689904751377694788) (lf 118759605059720)) (node (lf 2056383) (lf 7084324430306089467934) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 112163071557696) (lf 778315) (lf 778315)) (node (lf 17249050817) (lf 127552476479496) (lf 17249050817) (lf 17249050817))) (node (node (lf 127005875364007) (lf 117660831105108) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 8264916056523206393896) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909264) (lf 1130494775062216712) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3391789) (lf 1153040261258608652) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155655) (lf 3359023) (lf 6051207674188580175886) (lf 155655)) (node (lf 8486322024707295297670) (lf 688195) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 7527055300772736909352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1130517864806744072) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740061023700435124228) (lf 3408225) (lf 91270471270436) (lf 9740061023700435124228)) (node (lf 11142328850567594852366) (lf 98961281417232) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560226109437932765320) (lf 819749695819005996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 16845832248) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389073414974177288) (lf 810737553593761820) (lf 7969741127546529169444) (lf 10035389073414974177288)) (node (lf 65424633159703) (lf 9297933718055750565916) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718215763) (lf 8264961099116549947444) (lf 7718215763) (lf 7718215763)) (node (lf 7852679253) (lf 1130537660042870852) (lf 7852679253) (lf 7852679253))) (node (node (lf 1286299) (lf 819750800632234030) (lf 9002947964452679057476) (lf 1286299)) (node (lf 2056363) (lf 7895981169550786134046) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 12885540928) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 6125057697579801018376) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3506491) (lf 7231862345302922264590) (lf 1597579)) (node (lf 128104447402149) (lf 810733698323546128) (lf 128104447402149) (lf 128104447402149)) (node (lf 118210990497927) (lf 819747496393097256) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 1130512367516958732) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3309933) (lf 134151559610406) (lf 11476770955)) (node (lf 1466419) (lf 1135012667535654928) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 8265060173910305767468) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726093) (lf 16846274670) (lf 15906726093) (lf 15906726093))) (node (node (lf 10537312403) (lf 819744752982736926) (lf 9076689887159191650340) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 7896026204447548293148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 918833285265195060) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896951) (lf 1130537660848177232) (lf 7986896951) (lf 7986896951))) (node (node (lf 8117414155484147122316) (lf 1008913530995081268) (lf 9002983994349209714758) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 7527082316872943042590) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 13422461000) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 7305793433487435923464) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 8560262105793049591822) (lf 10000343173)) (node (lf 128105521160329) (lf 86866653331472) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 918826688195428392) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 1130531059349127182) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093893) (lf 3416479) (lf 134153572876356) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 138546787287056) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306960629901) (lf 138550008840236) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943791) (lf 1130533259848810532) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159251) (lf 819747502097350696) (lf 1153049059096592422) (lf 12282159251)) (node (lf 101717107974313) (lf 7896125283639350624284) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 864791189650931766) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986683961) (lf 1130537662727225452) (lf 7986683961) (lf 7986683961))) (node (node (lf 1368227) (lf 12885450816) (lf 1153049062452035672) (lf 1368227)) (node (lf 12953575599) (lf 900806792127774750) (lf 12953575599) (lf 12953575599)) (node (lf 6510338127) (lf 138552156323916) (lf 6510338127) (lf 6510338127)) (node (lf 3277079) (lf 1153040260990173192) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764852231) (lf 3473749) (lf 7969885233938512265236) (lf 4764852231)) (node (lf 11068532865973856059404) (lf 900814488306286608) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 7084333445201925619756) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1130494776001740822) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789794823) (lf 10939432976) (lf 134154915053656) (lf 43432789794823)) (node (lf 134702322458773) (lf 86871887822876) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535523155985) (lf 109962840309806) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941713) (lf 1130511270958104632) (lf 1941713) (lf 1941713))) (node (node (lf 12416376969) (lf 810742501865848876) (lf 9076770962947600744504) (lf 12416376969)) (node (lf 352283) (lf 138548935098396) (lf 352283) (lf 352283)) (node (lf 6510288969) (lf 117659958689846) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675216444) (lf 1152999579059339272) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526040113556504708) (lf 13691805772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559293) (lf 10603888670) (lf 17248559293) (lf 17248559293)) (node (lf 123710025179345) (lf 138552827412566) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227941) (lf 129751768203276) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 91268994875406) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 14362001475) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026932878649893058) (lf 95668786282536) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876163) (lf 1130531058946473992) (lf 1876163) (lf 1876163))) (node (node (lf 9740205152083120300038) (lf 3514795) (lf 114360215797796) (lf 9740205152083120300038)) (node (lf 16040452263) (lf 12080021520) (lf 16040452263) (lf 16040452263)) (node (lf 1663051) (lf 864785692092792876) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 13288824902) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 918841536836894748) (lf 7969822192339821985828) (lf 1543675923)) (node (lf 101717107957927) (lf 7527055294175667142684) (lf 101717107957927) (lf 101717107957927)) (node (lf 1089988771729391762) (lf 864790089736650804) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389566517) (lf 1130522267014070342) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 107214061289518) (lf 1153040265016705092) (lf 1286173)) (node (lf 4362575925) (lf 6715398556030482104350) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 12885590080) (lf 1827019) (lf 1827019)) (node (lf 3260675) (lf 1153011673687425032) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3440961) (lf 9002749776382260445198) (lf 1089541)) (node (lf 101716168335497) (lf 918820090991050768) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 864783492666884136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 1130533258238197772) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3424627) (lf 108863999754296) (lf 1155085)) (node (lf 12148170899) (lf 109956800512016) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114897932) (lf 963864884029276204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 16510050422) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147990677) (lf 918841536971112478) (lf 9076770951952484466724) (lf 12147990677)) (node (lf 35737953558581) (lf 864776895999770652) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151174) (lf 98961684283444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805189939383) (lf 1130533263338471512) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551960982613777399822) (lf 12080144436) (lf 9076843028238220197958) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 8264952079822667284510) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 112155823816780) (lf 8389369933) (lf 8389369933)) (node (lf 3375377) (lf 1153029265873731592) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 1153055654555844622) (lf 11074117765)) (node (lf 7181017131) (lf 10603446288) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745221) (lf 112161460944936) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003074085041038983332) (lf 140747018821646) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918820095354028164) (lf 3539325) (lf 118760544075846) (lf 918820095354028164)) (node (lf 101716973740197) (lf 15033171984) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132620) (lf 819750794927980590) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248936173) (lf 1130538757407031332) (lf 17248936173) (lf 17248936173))) (node (node (lf 14429708439) (lf 900827139132686376) (lf 7674728341350577111096) (lf 14429708439)) (node (lf 12953526453) (lf 963856087936253980) (lf 12953526453) (lf 12953526453)) (node (lf 9076770979996205891734) (lf 7527172402059630149686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7047159865) (lf 1108019656671526939) (lf 7047159865) (lf 7047159865))) (node (node (lf 29140078370853) (lf 1135017068199903304) (lf 1153056759033544792) (lf 29140078370853)) (node (lf 12819226783) (lf 918821191039942686) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 688206) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 1153056753664835592) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 114359276273686) (lf 9597689991)) (node (lf 130303739125901) (lf 1008900880973791248) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 7895990184446622285868) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 1130517865746268182) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 138549404860432) (lf 134155988795496) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 7527028272577902870556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 112161863598126) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105553) (lf 1130531062167699512) (lf 2105553) (lf 2105553))) (node (node (lf 14563844233) (lf 918828892922937388) (lf 9076897063737167347768) (lf 14563844233)) (node (lf 1548467) (lf 7527028273677414498334) (lf 1548467) (lf 1548467)) (node (lf 15101272265) (lf 900825483825446976) (lf 15101272265) (lf 15101272265)) (node (lf 141304224719037) (lf 90169080578056) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88859811120685952419553314) (lf 117660831105102) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 123155906297886) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 1130481580922486792) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162407) (lf 17181016076) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 118756785979406) (lf 1335429)) (node (lf 31338833158153) (lf 15033983072) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026932878448541828) (lf 7527082322370501181480) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 1130538755527983112) (lf 1892547) (lf 1892547))) (node (node (lf 11342520453) (lf 3309923) (lf 134151425392676) (lf 11342520453)) (node (lf 12953444521) (lf 1008906378532012048) (lf 12953444521) (lf 12953444521)) (node (lf 1679437) (lf 7527172396562072010796) (lf 1679437) (lf 1679437)) (node (lf 59930564993069) (lf 16846028880) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 7305793448880598712356) (lf 14161207443)) (node (lf 101717107859607) (lf 810733700068573212) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610133) (lf 9298023803242437673012) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461493) (lf 1130537660177088582) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020038606860) (lf 864790095440904244) (lf 1153051260133146692) (lf 10478164998020038606860)) (node (lf 4094074925) (lf 783713202218582046) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 123158187999296) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 8560036922513145774088) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 9002758783581515202574) (lf 4630585349)) (node (lf 11342749833) (lf 1134992876326060048) (lf 11342749833) (lf 11342749833)) (node (lf 48933166964805) (lf 105564391079976) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564517) (lf 140754333827084) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217707533) (lf 3342711) (lf 129754720993336) (lf 42334217707533)) (node (lf 1482805) (lf 112155823800336) (lf 1482805) (lf 1482805)) (node (lf 130305886871693) (lf 963864884029325356) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 2097307) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 1008895937332641822) (lf 8560118003799113007142) (lf 1237015)) (node (lf 4362543159) (lf 105563585773596) (lf 4362543159) (lf 4362543159)) (node (lf 122610110881991) (lf 12080234548) (lf 122610110881991) (lf 122610110881991)) (node (lf 1112522164304265398) (lf 140754334449752) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459926) (lf 100066497511478) (lf 8707908152260916215888) (lf 999903581552459926)) (node (lf 1564735) (lf 819741999237611550) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 13690847308) (lf 16980386013) (lf 16980386013)) (node (lf 3522833) (lf 9076689871766028861448) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 114359142055956) (lf 13221798021)) (node (lf 11745452171) (lf 92364211552272) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 1134999473396285480) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274535) (lf 1130522263658627092) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828892453707908) (lf 107213926793232) (lf 17181491270) (lf 918828892453707908)) (node (lf 103916265447589) (lf 7084261378811794538524) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535523106831) (lf 864786791201767470) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936145) (lf 1130517866820010022) (lf 17248936145) (lf 17248936145))) (node (node (lf 100615985488019) (lf 92369916166184) (lf 7674737348549831868472) (lf 100615985488019)) (node (lf 516157) (lf 963856087936303132) (lf 516157) (lf 516157)) (node (lf 53332287348821) (lf 8265060179407863906358) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 140754334679156) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414894044026257412) (lf 112163272900684) (lf 1153056760912593012) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 86867056377886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 15033172046) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 90169349013516) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 135249997512726) (lf 10134610055)) (node (lf 15906218125) (lf 900815587817930768) (lf 15906218125) (lf 15906218125)) (node (lf 128107668906181) (lf 7379508371979579588652) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 1130537656955863062) (lf 15503777959) (lf 15503777959))) (node (node (lf 95668115988618) (lf 548880) (lf 135255768875116) (lf 95668115988618)) (node (lf 31339772796967) (lf 9297915703657241051164) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396644407632502292552) (lf 11677581358) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 111830139851395719213236274) (lf 1130538758749208632) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118757323341960) (lf 963864889196724268) (lf 7969885260326791331908) (lf 118757323341960)) (node (lf 1564851) (lf 9297915704756752678942) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 918839882737614912) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 108860778528776) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100617059377319) (lf 639043) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630403) (lf 7084324435803647606824) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 9127813128) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326247) (lf 1153029266142167052) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 135249460641806) (lf 1335431)) (node (lf 10920724715757726105608) (lf 16913031292) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217785703672605851654) (lf 98967321215016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 16845471756) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 3309929) (lf 108862791794726) (lf 1138699)) (node (lf 1417385) (lf 918839882200645648) (lf 1417385) (lf 1417385)) (node (lf 59928820162629) (lf 9298059827641410191404) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 16846094424) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190509573) (lf 756694358199435294) (lf 7969885242734605287460) (lf 46731190509573)) (node (lf 135801968320663) (lf 9297969746852769595420) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632852) (lf 900818887158333492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615604) (lf 1130522267685158992) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 846763051944411276) (lf 98966985932852) (lf 8707800060372300988486) (lf 846763051944411276)) (node (lf 8389107757) (lf 95668115193886) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 963880277192065096) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 7305739390291907379208) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 7969876223440722624526) (lf 2483200005)) (node (lf 128104447385737) (lf 810734797835190288) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 7896107275837910876200) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 1130494775464869902) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 3187075) (lf 108864805060676) (lf 95118293049483)) (node (lf 31339638464533) (lf 5637783568) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323533) (lf 8265105209906579554348) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1130494776941264932) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044239291965458) (lf 774711505823563816) (lf 7969876236634862157862) (lf 10256777044239291965458)) (node (lf 3825639465) (lf 9298059818845317169180) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 117659824472116) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913369) (lf 1130538761970434152) (lf 7986913369) (lf 7986913369))) (node (node (lf 319523) (lf 13087719478) (lf 1153052360450097232) (lf 319523)) (node (lf 4228309039) (lf 864777995511398430) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 13690896460) (lf 16980353181) (lf 16980353181)) (node (lf 3195157) (lf 8707800026287440527368) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 134150351650836) (lf 2617319431)) (node (lf 59926403964965) (lf 783720896249823248) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 9298167911833444024360) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798663) (lf 1130538756333289492) (lf 7986798663) (lf 7986798663))) (node (node (lf 43432789811215) (lf 109964249595920) (lf 135253889826896) (lf 43432789811215)) (node (lf 134702591025301) (lf 711654508668895260) (lf 134702591025301) (lf 134702591025301)) (node (lf 100948774286038799349235726) (lf 9298023799943902789678) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906709713) (lf 1130534359494672422) (lf 15906709713) (lf 15906709713))) (node (node (lf 7896026205551422750854) (lf 1135014319756378152) (lf 9002947957855609290808) (lf 7896026205551422750854)) (node (lf 516139) (lf 8265105201110486532124) (lf 516139) (lf 516139)) (node (lf 5973401673) (lf 1008906378532257846) (lf 5973401673) (lf 5973401673)) (node (lf 2056427) (lf 6051171642093026263048) (lf 2056427) (lf 2056427))) (node (node (lf 6641602578041397330052) (lf 112163272949836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223011896) (lf 10603839518) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348696) (lf 1135030259721961556) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473695) (lf 108861046964236) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 9076536757075279380502) (lf 13355901063)) (node (lf 61026049810471) (lf 819754091852234768) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035209) (lf 8264952087519248678956) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 11141341222) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361898509) (lf 878294296783290396) (lf 135256305746036) (lf 44531361898509)) (node (lf 65424767508503) (lf 7084324429206577840156) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206733) (lf 117659421818926) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 1130522266879852612) (lf 16577880275) (lf 16577880275))) (node (node (lf 118759605043336) (lf 1135014320024813612) (lf 1153030369411907652) (lf 118759605043336)) (node (lf 1466539) (lf 7379472335485979164702) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 105558754050112) (lf 680011) (lf 680011)) (node (lf 141304224555201) (lf 129751499767816) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6715398561535624495238) (lf 123158389325908) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412161093) (lf 9297933724652820332584) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214430691536) (lf 1130504670667014152) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3440941) (lf 1153051256375050252) (lf 3440941) (lf 3440941)))))))
set_option maxRecDepth 524288 in
private def p32589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x424c10b90b4a5a3086c10e9088a59f3df47b982191edd4b36880909b058a418a7b4cf691f020b147b752cb838a013c0ef4723877a17242bb471d8e3a1c8a964c5b70a021dec2fd52c78eae16bc05b927b0d36099c962c8cb100322b440052c38e1e1c446c64805906e2012960c64d03cd0dce05280cc862b1be438d41b986e60db42e981b886230c54188838a9ff702dc7fd52bf87960c82450c8291141074e0de803b04c6074a95ec0a501e94aee05280f0a573029406847398eb61e0a39ac7350c2a1ce2103c675040d17fe1fa85b5082d17f62ff85830bf9206645d8818a56f0fd43248416a56b1ccc398831f0a950c6e18d854a834b061c0d252b38ba617da958c1c904a600b294dc06125354abe17e81f2a55b007c31252ab82064372954c663083f0fbc20f5167a5521d2c3a49166a55345bc3a791caa54f0fbc0368420a54b0ab41c552a38e821cfc8b152a183e64a7e3f7879e95134a7c546870d15114a7e3878711158d1f963f288c10f414a763f7889aa5370fbc20f808b108b211445f879ea533007401180f2a52f116421f8e02a52b135c55652938a364a46464886591762192947c3f508f2012c20a46ff8c4a1d7437f859ca51b0dac41588d1103d23161dd83d68f2b23143ca928b910e177a944c39307b122e646487510f2f1e5c45c440587da1012943c8bf10894a160de81d28ec71d5c3b146fb8eba1bea941c3ed0c56112c20246fb8df61672940c2bf0c5a00fc0ea527f8922168c25340d7829e17540dd40d381a6004c06b51fd879a47f22bbc5770bbd49f60c183c301d206ba81dc3bb207549ee1cf869b0ed149ce2f0857787b612be446888f106506de0c481b6895312a42bb84aea13f14cc835c8710fb91dde2dd87769cc71d6c3ba87770df2190c312423b838a012432582dd047607923f6c05508211e2e3d08789801e1e2c3c444b1815212c4068443180fe0fdc2a38673086110ae31f840e8463071c18b8231040903e602e805f00c2016c02c80f9202641b484f828d038e4124868842b0cea43543a290af04520c5c0ff442ba09243440e387ed040e42bc18f874521a908b631681d281f3017402f805b00b20fdc1168e63200a41ac146867701f210c492d85d5079a06da116c10300be016c02c822d202a428414686772092496c3f690db063e42c43a290de845b017c02d8059085619dc23387ed045a49f48249273203108b633b87ed08ce0a341169273a02e1d3c80847ed838e49ea233c3f70fd908b60e38677051a4064116927308cd49f692d867707ee03e40ae8430a4f708a418b8204a4e70554102504b8cd60812824c1c70cd608b4101504785660e2a233c3f708ce19a4217503d855a0c8a81dc39507b540e681c904b20921d3c81e5039a076411c3a29038a0771d1c3a1903a903b22ac40e442b80b210ac93990a288570fdc215527380b249cc85283f724fa10c4339927aa4fb016493990a50a8e49ee3a190a8a4f3118493847bf91821efa454c8bf115149de3268057082521064418840a4eb23043f2442b8a761194215527388ce49c6334926a8fdb14ec232842e8e6f14e439b47938f261fb2056c18d015949161458289071502ae05580f28fb349143ec526f87ee10aa935c3f708591f861fb926a8f3b1f842f0879d1121498e93187d8a4db137c3cc87dea4d719dc21652698cea0812933c1c7040d499627d85f6a3d316e48f4526391a22212930c67324bf0fdc218525d87ee19dc2185243830e490a92dc1c70cee081a920c18724814966092883f0f8322ac3e048a59166229292bc6f90e3149562da84ca90271e7440952538b6e0eb4928c75b0eed20ee460883aa49f19dc102524d914a22cc41e524b910a21b6468886c90bb1f3c44347998f3221723fec8c70ff949268fa8886a48f21b4922c8d1118521d6447887490e31e5c438523b830e48ea921c5bd24830e940d251eb8b7a47aa91fc80f11761f4291dc5bf247548f641d88c1113948ee1d981a4a4731c3c1cd8766a46f203c45d88c8a46b18243995233a4661d243a590b2a46742d43a690e2a4633494917c70f1b591c76306871ca45b42e4873874f21dd48ae3ea88cca45347d490ec3992439489e0e481cb071548963ad83b10d761de28ffc75723fd488e39f873d21c548861079098a43f01bc04e801301e548763ab85b30e1e1d9a90dc7990f66042290cc82d0f9f231c3e75217a40e0f5a3dac83302121e6e3cd87b4a42b03bc0dc5213905a2036463880ca4230fe41fd859c83bb156c282851e819303240ee827aa41f0ab4905520d81be173c8f9520b84a20ea41c55209830216cc0ca47658eae0cf438783d70eca481e8fa882ca40b0eac901c12f03454806154830ca3ff16cc3b351fd831205340db48938c9210523f7c8bf0fdd03de07b801b01f120d63ce88348f0f1e1c4498606a3f705440be480b915a202a403c8d1100d47e6089802ca3ef06240dc51f5918e23128f9c183077a0f6c0d791f1905647be46887d8a3db181c44d88bf112547ae0c380cb23d30ebc0d251e7877647961c9818107b602cc41981970fab1e6c3ea51e3830202cc0cb91e18212477e3e788c70f6147762e385e087bf186c30583b30b7e068c3bc812f0e3d068e0c381a287bb0f7c1ab83dca3b706042d38393032947660c185c9077a06b22f2c09b02fd178e2f285730bc5) (ReplayFast.packedGroup 6 0x13548165239851e19c41015233a466447c21a9118a467112421e9116a45b1f0400752158cee10ba8f1c669085d045e908811691a319d495a420584520812463c05f25b1230610892a0917f0e748f148bb8cb64bfa459c39f258d0f7e3af83de916348cc91648af87ea4dba456c07926cd22661fa92ea8cbf01b432f489780da4cb2447c73d254508b60de822c911b1d5c93d488389ca49fa0cac181032906be0c181ae8ed71d5c3b541d7837a075a0eac1bd03a9065e0c08196833306040cc4191830206420c9c1810325100e1f6840288130fb420441b1830606c20d6c183035906ae0c181aa83eb06fc0fa442187de10820f8c1bf03e107be0df81ee91030f3c90a487f8eae48e23b3c7570ecd10761f7841c88470fbc21147698eae1da241bc44f25d1044641b8110903720dc40d47d7906e1f5a3dbc8370f6d209644788248f1f223c3c74869911e223242bc88f10d120a644788568f4f20a43d3479191061e42426c88310991f2644187c890ab22b442a47b3915a1eca43ec8bb10f9203e45d880e9047231c41147b9918e1ee2428c8c710a1209e4688826902b234440a485f9166217a3d5c8c10f551e1645f87848def22c437b487d915e1bda303c8990c0d21ee44b86068b0322042c0487990f6160243bc87d0b01209e43b8580904b21fc2c0482390f216021b5c82706d52086411836a8f7720941b547b990420daa088c7bb02211e3e3dc8110801f1e3c007478d8f1a003a3c2c785001d1e463c8800ea6e7198c03684d7083d4cbe033932ea6e316e4959530380da4c0a179c3f705e54b060e292c083a718cc0e952a980da4aa206bc18901ad1dde3ad8776a4fb173c93e528184324a023f6c3f50fd910ae1fa842a88cf01fc23351e9830e47a208cc18b02311c063ae870084b7072412d4203838e080a100c1c7040112561fc8494833f061c0cf41a1830e06820d3c187034d079e0e281e683cb07140f241e1838a07820f1c1c503c507fe0e381fe88230fd4208441787ea105a348c75f0d211dd63ad87748ee71d6c3b947718eb61dc2217c3f7085d0ad60e582b48a1f0fec28741df838a077a0dac189036906ee0c481ba836706240d947798eb61de28ffc3a123fd104e1fa8412881f0fd4207431f80fa0c7a99dc673267508c603e8230a63701e498d525b8102496a93bc3f524ed48962dd9224a6df12f4209536d805a185c101536b80260a3407a5369828a00b29b3c22b01394d9616a838aa6c711b4935536180ea497a9aec58106d64d7443f52e980824ba29afc66f24d50ca623683f70a720ca298bc645262d483e1e5920ea6bb223c413530b80e608bc98547f790521fda990c21326414d6e24984ce861f0c3c1c5529d8cda1cc245bd29d0cfd1f2e45b87caa4d3004c07a431f838e0c7c93452efa5de19fa3c4c789108d4b8e17f92e2a6b316542a94205838e0814101830f24894c2e0e3930aa6af146c9aac88710c7231c43152e987da18ac97453538452493a9a8d21907a94d161f79344822f1bec2ce81170a1d4d3e14692bca4bb020492e440787da101a0f9c1bf03e54c860df865726414d361d6838aa5ff06fc997828125fd4d2e13e92bca69303f4045420780fa071c18f8206a49f071c9275347806602329a2c5290841493e18b924ea68701ec92f46618df21924330534185ea1cd2985c67526154cfe37c933d8cea1cc2450c7a7114219fa98ac54326294b6e03f92daa6770fdc03f8547085d22ae03488aaa67319a4216c3f700ea10b2451c8c111454c0631f9300903f234440f836aa66f199c342860d0e654cd6087851500820492999c3a905e14cc613e82a490931374424932f8cb6137420f532d85f64c0a995c6f90e654ca61fb866908de10b2993c1c7249d412e0e3904a882b0fd420a484981d61eb442453258d0a183439853238cd608cc957c47b255d1f0e45f87c2a6430bec0f9531787ea014498b531f8d0e1a7a98ec10f02814b6e33483f708d64b6a98dc28d20914c6613e80f48cbf0fbc183865f26064bde97b884ca62f131420944c3898612d42ce53158a7e1672989c15502f94c4637e838a916f20a445b489591822254303530f838e0812986c66908c24abe31f86848cc30b7c38f4091837e017c33092ae811f023c0008090a6170c64102530987da00dc203530187ea4c022a2c5450b394c1e3e787da8aa300dc2a853058df21cc2980c05526014c0e0df866303e508c63358230a5f70fbc97d8420a60311dc20a52a1837e0bec950808ea5ff213497b81f0a5fb0a3c82452fb8a461cd2449c0110042224a97cc83b108d4bde44187f4a5eb163c26452f384ee131406852f18cda1cec30d86caa5df4a1c44d52ed8c361c622a8c3ed0c6a144c203454f8a9e16342a847e181021f82975c6f90c921892974c515080d4b8e1f6806b087214b432f92e302814b9e324928ea5cb0fd4449400380ba0504001808ca5ab0c1c96a52e38f8e212a32fc65f0a5a1082970c08d0f4b220c3d243298ce601d42174327864e0ddc19452df808a4ae296ec63d0d094a060de9280a5ab06fc96a47ad91661eb296dc53b085d4b660df821103e24b5e94f808ca5ab195c03481f288530fdc21448ab837e043c17d81f302821fcc3e3c8ab0f8d0bce03d842c85df0bcc1b782eea5a717442fb524f8102493a968c14f0baa1532967d2cf25a2)) (q (ReplayFast.packedGroup 6 0x401e28c9006a7bb193423888aea7b7207c3fd8266a7b3013c0f153d787c60e2a97cd2f925514f1632693c48dfb1f940ea423d80a608f215ac6fd05694d06326805726814f56029864b05ce07929e9c86f0a5d4f460288410a79f193402b8416a79b20b41ec53c18caa111c01a862d27811a3e135868f04b54f2e01b808c8c37186c305871ea69300c402d9348a49f088c92753c98a76117c90a53c7846a0b740f253c580ae10529e1c0310ca6040c9e0c8a101154efe29b85350b394ef61408816a22f194c26a9116a77718fc23988aea773015497248af80a222ba9dbc4ab10aa21da11ec23d0c824ed616d81e4a767020493c53ad85824eb29d8c07f24e14ebe31c8404a75b18dc0ea465b8cb600c408184d525354eae1568324a7530204102529f8cba017c080828101164a7c0f8446b8cd211ac342534580fa4d129d3d3a5040a18240f281e3059e09ac922838b062607fa9d2c27105ae077a9d1c67704054e8601880fd273f016c997884501111ea63d480bca73b101491e867ea73701bc052907ea733010415f81d4a72f01a417d81f2a72b192c0f25393855a0f2c19253918b0615329c7c60924d54e3630481e2a717052408c53898c82078a9c3c58d0bed1e4e421879303a9151628a84068a8315042a253458cd619049a0d30f0406079490781e2a67f19340f25329809611d404e53198c9a078a977c27303c51e261f787890d194ba602481dea50749d419981d4a4c301d4237809ca46701d4994512f809611ec04e512d825e0eac895c5bd034544a6021862d0cfe227441d9275080a4a1424b825d25bd205e32b821503e10af63d0879f24ea1fbc0ea928503e207cc1cb82bd049a0efc3dc88170619134e02f8215268d1336266858709a541fe331806d0fde4c640f8507da0fa14a483f4157805a055c0785121a24240b2893c3cd06491a36035934484df09bc34691068f7720043dd51238bbe208c443511d855a0ba288dc6750405096612c8624a063046401642fd85fa446c330903102e6424288dc2fd0cc2422484987450e96426499f9096a2334be4997510f8ede1c72883c0a704b541ee893907aa06340c484950698932209a818d11d0e864c2c84c42fd85fa4032813c5bd27010bf617e86618dd6426a17ec2fd211e198481390692061423624f9282a0d3421c033843326e6213c3fb909102e64bbc849503185fa40c4236908ca063198484850278cc20bf4219816902ce44a48839123221e1d2c32b80650e8a44b48979027225622ec140911f03e2118c3f7903122311986330911b05fa15541fe848321261d243a1909925d2425a330d261210e0bf42aa8419090610cc849911d0e861d2484c90970cc2423c9b9884b0f8e1064033855521261d0c834923320a242649a0931ca4c3059c88ed0930e9e422288dc55505fa4e1c241911b00ea1d0c930911ca70f0bf4231908ca70b16dc3b8532180d24c829c1c3e921354df6337925ea5df42249909068a5d319cc9825117a5de107a84ac5b5099140c644d92fea05b00f497450278df24a72803c635080d1e361b6832a81d71e340755003809618fc2094d9f8b1e17ea3d6c6670d090bf66cf8173212a40947f891170f5a0bf4022900326f640ac3a290310cea1cc43a586f9205d400e8039023211e40a40b78173204a409c815824520061b548165003a04a0bec801810f205201ac954884b0f8e050429690310cce4b74177902f05863472813c66300d6084c990874b0fde40bc44d92e725fe409a84acd9f1fe21eb417e8045222e4df40b9908f26f6423403390692112421c17d93730cc6213c3fb81f505021b5484a537d808a4df49b3c07326cd4df60b9937ca7030e940d1537f879206ca83fc52d225d41f683e852720fd367e8068ff10f5a445c6cf908ea6fb423c8349089210e0bec8449093210e084c32b806503e61fd4426937321194a8e15781188f5b423c95187aca64b199c9924ccf99e604ec667537b846601cc04e52a385fa011495193798c7e10529bbca87067a2a82975c2b102314496022809c85fb0bf4806508b8b7a068217ed08f05fa44943d6cff1211a10d4845478d8f5a1e3296cc58f0bed4abe11580732471449e294852b224d4a8642f883c85fb403417e908f224b3fc49ba9124a52b174c0da4d9fa11a135c6cf9233a11a42442949068a24b4a548465123a21e44a410991069fe301d493742fd85fa4032332c07523c50bf69519117211e4b64049807500e63fc40b7817325ce4dd495786650cce0bf2832ca5709d229627f8d2d900ea4a8484742fd864e0bbc84490871fe20bf426b8a929fe33fc48329123224a03fc26c9232a5b3012c97592a3a11e4b6403a92a2a5b3423c93792a2a56b124c0564ec39d863b142ce523385862a1a17ec2fb05fa41fa88bd23300e2445c8f192b5008a4ddc847523380e2445c8f192b50096423c0b49232a22f4b6484792b50096011488b9377a6ea2ab480684d721194dd680680ff1fad445e0389116a5b301c49375121a47a4bfa88bd26f25b244842259116a56b01c404e92b5048242229b7d1ef03594cb632a841ea5ff18ac33f52f7a5ee4c0a95ad2b500e24bae122809ca56b05a495a52e989424a0a96cc43f086a446a963c64508254ad6848874f21254a8e849843f21194a86848843d211949fe2e991f6a4f716e40d0502d89ae) (ReplayFast.packedGroup 6 0x20490a52c180ae4b02aa4c3c9299151a6a348264a9bb16c4a6e55478b620f6490c94dcaa8b0694a6c80d0a84b0e842d987cf23ea0654a1291feaa8707dc95f55418b6a13fc2fa553f87220f52a5ac40f0b7a52d2a9ec5ad295954b62d8952ca8770ebca1d4e2b8b8a169c2ef4e299c5638a42ce509fa13e06b2a9dc33507b93db60d78f6d021548b60508039245954e62e987810bf5160624885a90b0154de0a683cd064154d61ca940aaa6716cc0cb55318b7a0692a97c6bb0eed54b605a81968983012411b9472896712cc260859caa5700dc3158655011a1e843cf883b250e101c2ad94f88f33172c28287990a61045608a82b4902f017c40b552980aa105a99cc47b2671549e0218639080d549616281d4a9f71914a7d552380da445a9ccc23505d922de45b81f09d373a2474d84371d1d22ee03688baa50b010c31c9284a55b008495652e1a7324b843f553998c724e62a90c7e30f86050294dc4d72535547e3158404a9e71174a794279809e09e2a8ec05728e5546e0aa817884f3191c13c81e2999f118c04e4b95850213746678b94a8e709d4a3953c78c964f1aa8cc90501662592a8bc7e5250153fe32494feaa2b166c0c3858b031a034c06680510991023e10e808eaa27083404555118cba112c1079120aa1f0c5c0ff550d8ade15ac214550b8c4e085433f55098b660e843b45507a3e20f62a82c6e51d6d4e8e04093a2a7871164316821b278550fe2d9943e8cb7110432d522da45a0492632c30718c9540e29493e6aa03118c9ef4aab955628b405c8a66a9ff11c4207549f80a6527aa7ec0b914bd53ee23884bb081d4f0603093c0a9f3018421054f785ce04d2a79c64529e553d618c8732a9e712ec20954f180c253be10b808ca9db084404654eb850233a2a74d4e903a54d7e232935e810f017404354e98fd61e9407c54e78b9252c2a72c52305ea017498e54e38a720c92a70c3bd07b14d0633b80812681537e16e81e0a9bb02e40cb46a78d4e1abc31254db87f60fdc2a554d9a4760134a47549f85ce527aa6bc3f507f213228f6c5a328a51a6638a87170c491a5e34c869723d953561e685d502ba06daa69c6150c121c7aa68d23b0b7e0ecc0d1804d082e4adc3568778a99f1234242866924bd53362d394aca9970f340a681b290e717540a781b48f33137c3cc8872a99317540a781b682b70f340ad81b2a98f1acc26854c58b4e52b4a61c85d0bbd530627685c7297f169ca56885d0bc152f606f84ed035e498c2f154bb8bc60424a5cc7b7112152de042810ca96b19249dc8415018e069aa59c5950b1e1532a58c1af295f498c2ef54ad873a02cc0cb54ab8b922f0aa54d1831f7a10ec8ce54a783f20c9a8f6d1ed0cfd52961d98774a94716bc9fa876aa8bb16fca2e548f8b7e523aa50c12f05dd527e32581e6a92316fca485475875651d2446c5a328362232a4ec6b30991526e2828826a93300b430f8494a92f054c0be5427867a509aa4ad1f52811524e2dc9204a92304bca47c3b3034512fe1d9923b097e1ddaa46c5d10ad617da3b2c69b0ec951c62db9470a8b35164132548b8b4a21faa44c24d1165521e023809ca90b0e9c3bf8f92a9070e9c928548187460d3c1f5547f80f207faa3ec0b904cd1ac635888c8a8f7203c1645479872e073c19f82cca8ef0e7c1ce8b3ea8eb04bc0cf54738c8e078aa12c11b284951c63bf9250a8df191c0f0546d83d60a0a91bd237059151ae255857d0bb551a61b282c8a8cf16842b185daa8cb192c3238778a8c7158c28f5461849a099aa2fc1cf05911dae34d85af0ed551761d99250a8b716bc44644b18d5a12c4a085459901e1ffaa2bc3d706ba0b2aa2ac11b0a39514e24884aaa8a314142ad8532a89f17442fd544da81a20b2409c81311791ac6432851e83f707ec95f46a98d621aa4312541d87625072a25c2ad05d951262c784cea88f2194247851b07fa132aa22c82710ca126624c851aa887191420a4825904a2332a20d2170ecd50fe1eb943da40e1da2a1dc5b923d2068c02680bf024e00b2a17c39b285d206640c87dca87315ac2fe541d8b6e5072a1bc671040150d690b941890d721ac40982cca8671f5c4355431906a22f2a0ec77b283950be165880f11921d9aa16d23b0b7e09dc928542b825e0bb2a14c1d905d5509e3888750a84b1c0c176542383d60c2aa10c5d10ad617e2a0fd2d9099d507635a9250a837233443485daa83316ac43f42df85be1c72a0bc5d323f950562ae85e2a82719cc21454118df61c7aa07c5cf0276106c93681b0a81b47d443f540b8b561c343b354098e1a47faa03c8650a3550162dc9380a807097c3dc54018552207a9fed3fd094d4ffe0908198a7fb21543e953fb8ce610b29fcc82911994fde32581e0a7eb232c42a84aaa7e7014c0ef53f18f32137a9f7c64103c14fb62dc9240a7d707840ef86090022080a9f4c5b90349420603f926e9f270f141a583ea9edb1ecc3ef4f6ba1023db4036806b1ed53db68408f9300d23db2840c05d00be018484053e780be1114331808d108a10829f2c6410ccb01240f1446f88de19920cec04d026a061c0ce859ca3f301dc8fc53e38cc607c29a6c71f0e320ab49a653e18c5a00d43d0879f24ea1fbc11681d5102e0e5c126828681f3023407c808e850f195c02f881703e60aa41df87b910120a1a9efc07b26bd))) (q (q (ReplayFast.packedGroup 6 0x42d2b09c4e72c230384084560f8e52141484fc5cd213d09de2df923b04ee1de2b06c20f2139582e15096098496365a0fdc15103f5581e1e483eaac0b02d40c956038b1e02fc056560187424822affc1eb215555f606e957cabfb10e47d855fb855a0c82ae4c3a10b665722afcd2bd036557de38c82eaa013037409d9008abb7576c7cd55f58cea01e410155f380de4af28efd4df23be0412af8d5f1042e084484355f19ee2082c7b755efabde084c1088f7cabdf429410e8f70abdb1cf485a55eba2763e6c10b910cabd3086484355e780f201f480255e580e6446aaf1c073261d578619c909cabbf16bc2518768abb73e3c1078fccabb30e543b346a38e723aea350c82b07b9180635186010d4156e60a78178aa570ea4a9582e8ab630934059839307b6479c416859f0ffa1de4abdc69304cd5576ab3954d81be486a125c24b025e5534a478de8aaaf0e4c1dd9555ab4254b2aa5d3072a59076e0ed82e8960b046c0ca81910b5a02cc65c4255aaba0f72125d54d04960d24ad88255052a37a45b28cc5075a1ddc05980d31fb60d04aab424bab720cb412582951ad62d9466283b92a7e4864aec424bab720cb4abd824b2bb62c12125d5b906a25534125449386f209ea125c3a92af60cb45b283dd072620ac41688070f9e54b46f48d6b1a02371463086b5244a07ac16e8de10b5a065c057824a84ab0954aef8b6484ab5534ad895b9055a0ea4aaa875b0d6a1dcc14f87150e2e09542498b652a9631841c987cf06824f32ad8d5b9055a1ce45b283932b620a546628de12a7a1f3c41683db07ba0ef41a08bef18c207dca9b55b196ca56c4aefcd01198a37842d691e6ab6355345b28393055a0ea46f48d011bc20eec2d683db105a1f3ca9681951b8a046c91282e90e2a1c5c0ec8c61068256c412ac189029a54dc1e6838b064a19d412a92ad040556e66b583b92b722d941c9833707b220b43e782952bb12c161ea953f07262c123bbc6b30eed1b0e45486c2ab7335ac19b95b907ba576e41687cf2bb557761c9952cabb72d94aecccc52a7a3782aa5cde916ca1ad43bb83932a9556e614f833718c234046eb81eb01c256e2aebc06f00ee05daaeac16b036d574e1de9566aba3054c213854eab9f09940e682eeab9b0d041ee55cb8396564a905c3351371480e1d483cf28ea480c05f80c50b06162416a920b005957263b4922b29bd51262c19448ab8f167c90253698ebe09541c5414b82964da2ac3c3952b0e0f6aac8c06f0139032e0659590ab8b020c0ba559b8b9a566a90dd21b0fbd570e223915aab8305fc0bc8071013909fe1b2827f061556fe1e181aea417062c157920aab7b16cc1d095b50329565e0779596a7f3516c9fc9562ab770734174556181ba0f0cab055b9a02251fc84e55b783d64272adad22b23fd56ce40087d2840f081c12455b181ee55c480855afab5651d2ad6d2bb00224ae2ad5d1f7014a55b2ad4c5b323cd569e38c82ecab4b493434f55a3825604cc01655a1a4320f6aacfd1f107b5567637284ceab370f6caccd1f1035d558e2d7869b2ac5124e1dd83bd17350e16249956c86ff0dfc1b8838504b1565e076802cab2b014c0f15593855e00b2ac8c5bd034d54569b080110096497c245479b8f3620ca2cdc2570525162e2c5859b2a2a133aac7d0db211e083c850558da01e40341079018ab1701442465585834656140d24259a44e09641c55589809e4e22abdc3bb2af5561e41691f52a69561602680d0ab0706940d1804d2571560690c83dcaaff0384810557d83d6403aabdc3b919a155e65ac952d1b7555dea9582f0aaeb22943f355738716489c12a8624aae355c467a80df173555c606e80e117b555be12980f4aadb06dc8fb807701e955ae0288416a6c312349b08482aad301cc0ff428586ca0a12ab3c0df0b9e06baab2c2cf0715558e05b945389ce514aa94c69b2a5155862e681aeaabf0ef40d7555d905a1f3ca96555b872a516c45988cf06be20d41ed5559879a0e2aaabc29918c11b2612a8690849709ec12586c8aaab55346f4554f865a0f72aa6cd97072a553caa69554a5df013c9775555872a0f7481d83db06820cdc68083bd18c235ac0fb8bef055a54daaa9c13b2aa317340d6554f9b2e0e5419683dd2a9b20b48fa940b1bc1552ea968dc4aa6716cca56552b86fe09ea384c709112954a605b8266aa4b20a44015127855a449aa91c3ab03451b2614180e11bad1b1e36386c90c49503e1e0940ea74f088c9d3550b887254aaa78c43f2a4553b632b950aa97b171ca5e549987f25262a74c05f29d9518e22294f0807700eca7453a98b42518a9a2c677275121260338848a22f10fc88b4227844e4d12890c44b2241230602f88c0a96b1924a5a54c78c6e54928f6c4e523d9021e0198086a85b16eca63542b875650aaa14c3b1285903e601880f8a7830ea4a1444d388b6134a9dec21b27814bce02f93bc8a8b01042a2418580a24bca088c18502211e3e0c2878e90fb1d6443e46f78eb21bdaa6ec39d29b9537e1d09532a69f01e49a753af80864eba9f1c06d27c54f2632594de8aa311442a850078082401a3b5c39f0ed54e9611a93a4a2cf01fc9e45165879249fa440d1670e7a1d143a1916485ab0624440411585aa0452a52c6492a514c6602b9318a8e30e9ca3853e58b7e529211fc23f27c9400e23d9002a42b) (ReplayFast.packedGroup 6 0x3e2c10e82131f0d3e267c4821522093e2e7c591090416085c7c35109a26e08347d14f8ba22244241088f8aad9f192438c55778752014402a9576ad9b0eecb144d898aba158c6c456cb8dba121a350d1ef0d41185630a850ead930abc0948118ad8f053c2b6854aad8b01dc03c95faad8703744c456c18756061cac9d2272b260e2ab5fc5630ace2abab5ec6150c121c62afbc1c5039657dab5dc7032c515ae62b18be4ac530e54b1495d8abef188c30895f6a42f54d41ca9216ad6f17241de96b58bc2498c0d756b38786539a5dacb6d06722ed2455c65d115535c62b385631ae15ac62d285a30b4236f2b57c563179d52c62e483bd2961569e17686f92ae2569ab56c8690bc55aae1c8839514e15aa62e2852e98cf319c1cf8cdea9471a6c1cf94a2ad4f30d41cf8bf6986330c4a058c34ad4b00740088134ad47173409d81b0ad43537490c81ccad3f1884307871ead3b0ef45f7569ba63251bc96584ccac7f1c44b1f5699a5964fcc0cf5697839e444a18ec31d24895a2e325871aacd75a2cb358d40ad171c3cb4552e1806e4b82b48c8b32d221892b20d6411852306c1978c32825b0314096819eac3f004cb0f569582ce06dab49c013002203cab48d2ad004e03c2b47c33322e10c361e0830ca7ff0e649ff5681a91e049cb4094caa847073c61953ff8b5a4ffa142c1eb06720a14a11568d83fe55a403e817495c706040c18ae2ad0b16f40969684aa87051caa142bb872a0cbca0c920711890ae60c082b905760662065c3af01953db606e8f6cad171c3469c5689a7ee51bc3b956879fb64b2c84442cb871e0b2ab42c0c703415a0e1c7839118fd5a06a6c9596acff0e3c1ed567d8a16167237fc6730dfd59ee38e9100870b163c1c25679849a0e5c3dc5677901a0b2a2bcc5790ed154be1d8952eaa97552cab3567583ee0d34a9b564f8732593a914d229105a59ce19e83dcace3192438f564b8732592ca96563f873258fcb24566fa60e5582459c025003e03c23a8c7290ab61d42141c365054e22cc141566d8046007407a566b8e22377aa00c3bf28015876b35961d1a2959ae19e83331a9159a6a6487348287008c00a80ce827f0e4c1ed40078286001c09f555587265552b33d64924565062b32d2192c9158fe090963eacc70ac419256618d661dc2b2fc3b91ad51ed63da83dcaca347bcb28565d888a198c4634821a8f62082a16c3f507f258c4a16565b81ee3f42b2cc1210e220b2ab2bc6690c49509e2ad9426ac3b0cdc68347bb879a587215dc2bf05761eec13242b9872e0ae2b2ac6f929a61ccab29c80f10415946415953eac9f48a4416964d867a0f62904c3a12411550e158954285731f343e9881f10020d9415c82649f2f532c0a68f972a6d079632081e48fb31f6443f564b8fae233c90e52098f9e47d490482c323fd59261cc85ad02420652aa9c3c12aa5591e38795b4ac8b1c34ada533f8f9e065240cc057267d0c3609d85cd061a20640d6564380de03d2b20d6411a0e0cec6a4564186620cd468a563fa47e0b2ab1ec025002e033ab06d60d216958ee0698feeac7335acb1bc7291bc94e669cc82f084cf0e4413356358036004406856338e6a45cab18c02700320332b04c04526cd06460c89608a7b30eac9ec562fac56012417453d9825e4f64a3a4191853606427cdc2131f3558b612b80c1256922f61dc83d49037206c45e430990320c22b15c2e92ae2078ab12c3c12acd3dc67be8f71041e3dbab0fc01101e95866b1292bca54335ac63081eb1a0113de95084f6ac2b1c143c3560b8f9e52b2afac6f9246a1c620c8c191069e58220edc3ab0266076a0c8c1912c1107361c883da832306443be81cc916707a419041919bd23404b0a824d116606448968dc4a7b355c49ec82e8ab6347d4a0555799186502aab8c2e90c960bb20e6c1cd2c1155664288863094e15fc28d5453855a5562582c39f281507360c881cd28560ddca4041cd8322582c0e6480b820a0994405961e849709343b541cd875604bca3a948106ee0a8c174864b27b106465b281cd2ae22c1468083ad049602cc1268191055a5864ad88d9698e316ec3598778960b07341d695710efa1dcc3bb8693160a58541ce80b3049a55e4ad98266960b55c40e683ad0efa1dd42cf87730d261ddcb058c7119da02ccabc87d310aa514c67a41cd96ca37a42d98b051a02479cb0a4191873a0bac17681cd02360642ae7c24d04c90646afa8190960b582c5828d95192254cc3eb88cf2812362a582c3a3030255c46809615073a0934b1582a7055a5864582881f0eae37a2582c0b3073a582c3e687fb160a573ab15c0b3073a582c17582ed039a57d45825571aae25822125d60b04963242b14d20707b5589e7ed9011257658960088372ac47481c8ff5621893e4ebab0fc20d05054b161e491f68ed70e7c3b592c52a5158762ea815d0375585e3398732aae30e8cb0b95710792586e3be83eaac330efc6b55571ac2e585468083a30efa0a8c5b287771f2209341ce80b32af21f343e988070f662004132961916ea55c4141820d0209586606e8283020a08346305579873a54f4abc45338e5214142ad813b0a651e2e3c5808cac2f1c0cb0a8b651bd256d6ada9532ac2b582c66255f5ab6609928efc0b323bd3e5eafa83249f230f0c5f74f879f223e1c10c8f96abdf57bc7b9909d042a)) (q (ReplayFast.packedGroup 6 0x12942024003847208240018551109a3b6c02f80910fea1e9472f8f01006e023473cc44d1e46399e3778f409cbf08e43ae875b0c9a1d0438c8f3c909b1d140014551847208dc3a28e0e800708e41c1837d064208dc104875d00061544b0b8e168aa30fdc3af85990eba0e242c88589038a213476d8e671dc6017433986ff2ed61cec3258ed30a723b843f98ed90aa21e82426c05f0cf219cc79f8e7926421fd43d287f31e12213444bc43327891fce22993ca8cf3017c1fb875f0eba0714bb586250c9619e4bc2873b0a721d742c885970e66153233cc6790eba3cfc7808f3d0e7600dc04685390f423cb42a8c83b0aa119e63ae86791e7e3c0439d84510a723cb233cc75d08b6114c78487371dfd000e11c838306fa0c8411b82090cf25dac00197630fe6111c2298efa8fe708dcbc48e0280073dac3ae80030e66385a001c7f30006397a3f9c75d0e6639e2001c2fb0006225c9908f1080071d743f987f50f8e1e94001808d0a4600dc39d8f089cbf1d74bb94679846e3dac11c838306fa0c8410486510cf23b6c6fe8ed51dc6111c72f879f250e4bea72fc44701f20234710803304e6394ca4f97668cf308dc7b58239041219e43368f3f1c2e39e478c844726421fd43d2884d81f202343a58e3500663d4c139949f1cbd19e611b8f6b04720e0c1be83210cf2213417d8e730c121d743ad874b0e3239da426c651047208dc10481f30fe61fd43e387a5109a1cd4291978b1e2239b470180030866114c9e28efaaf1708dc21084332f12111c9e29762af1310cc11b8e0f08724f1470057879e1610ec70c5765aeca3bdcbc2c74b1ea55d963a29764af073ca4bc0c7451dd55dfe3a28ee6aefb3be43a28f58aef714ec8405779aef210fc2258efaaef33c3421c8efcaeef5ddc21c84431dfd5dde787844f1df55dd63258718aee71ccc77157718bee1ce2bb7c66f0d955db63048730aed71d7c3ae81c507ea1934312462f8c5e144c24f8402aed31d147a657678e963b82bb2c73d1de95d8e7888f010876383abb0c62b0c523c1a27bd621093e13da3b3c3a70ecd08be039822f013908960398049044a0272bafd48102695d761d2819e883f10d424f8631083e0004202469f8d0e098c34f575b85b64b2a45bc657116d5d667b8821b042a421ababc3bd0b9249cab5bc0df09da5adaaf5c33711793f1e2e983c9036d3ee601b8631080d3ebe7d78fc71f711f963f293ac87030e041bd8320a41757ac108820b1f1d3f1e8bf845123553ebe7d78fc70876463a7d7c437088a3eba4e1c95b2416270abaac94712920cbc4a2575384725d3aa89c0352a255d461399318ae9f09ccac452a78cc64a9a84ed089213a08347b94f7f84c63dfaba6d5a123b55d2e2ab8e2aaccb59941ea4f9584163e52ba4d7232249080e03982028ee70e9c3b948b9a6aa17723b3c77f0ee91d8e45c95d88937158c38685af0eae14142e29467110a221c43191f50a361d9c3b183590936209aba3c5a714715d161d3877d0eed5d0e19783d6ae8319a42144a29a9aa28a2b8bd71728295cfe2e2855d0bbd1ac6a0c87130d615cf61cc819484ef0ec413b45338b9a14cab02c5b12c09542e030950aa8c700d4a3156a387825a8aaa1c34d2a855cee1d29606a98f00fca6342bd807e0af2143c215050d1d961cf8764a7c308549f05469872e51a23c4c06b0f11055e03b8156ae5b0e4cb96573987760ee466957379f56112c7e15735873e1d9ab99c39d032d5cc62e48b78a6db071c9b6572f8ac62b7ab96d351032d0abe09482aeae5718fcb86572992261c3448b57278b9217145f556b381ba5acab92c5c9149d48ae915945aa5130ef494455bf81ba56fab91c01b00220332ab2d5650bc15c8633b8624aad71314ab5431f863e15227cecf9d08723e7ab8fd15308764562abbd57708215c76b8297079f565c1c7e1571b873a0652b8cc37706da0baab8bc4af07b9008e011801501a15c562df8778ae2713cc27a8b38ae23114c8c054538312514ab87c3fb0c42185c3998548ae1b014420a570b87f6188430b87330aa55c261c98196ae0b5c148c5843b23495c1e21c8fb2ae0b111c2299176ae07168c2d08d76ae03191c35e42af8a1a0abab7fc5a30b422adab7ec1552bf55bee2df923b014a5512976c64325da1af2b7cc13308215bde2d285a11b1947c68f881ccadeb2cdc6be80b515515bcea628c9490af215c4194b458b4e168c2d08b44aaef015cabb56f18aba158c5f05547873a551ab77c55d0ac6377234cc3ad0d321de2b76d5b5180104ce1d5813300a2067ab75c5bb0991572e1d595cb05da0bac0e295a2add316f426456e7960e5382b72c137226d5b8e0e281c704915b861dc8576947b28f451094dd14894e2e05a8ad2855f0abc9c554af8b9252bc0d556dfa1b643743a590b0adbb16942d18abaac1b58348445573875255cab6dc8630a355a9e2d285a70b422d6a618d6a718615b6687190a3042642cab6bd19b2366111c7dd56d58c8a103aab5c6452ad52ed65da8341066e2daa583c39307220e5458356d3a02242c407f8fda9ebb3d74b698fe101fa3de2b69c0ff02023d6ab68c07500920272ab2d26303593d7680a8fd102063d7289bc5c9295e06b2888c0b701662b6a884c3bd2b31441652280b914413e2e16b95649f13321454894c516453e1e7c591051f12083c10d8f86a20b) (q (ReplayFast.packedGroup 6 0x398676b8eaa903301849a346c1800616642c885890b2e1b9c40c44219ce21bb436f8ef705ba1b0479e8f530caa5d8473c8ee10842226c730867e884339e4770806d0caa1fbc94384210a461cd417a93031cc308540b98e148d8339c478c8ef70dda1b7c73081f502e239620facf010c6a39e476d806d0cc606fc1f7875b0a32401c41c87ef250e3bf495392a90cda148c79d873505ea07d436096151bc5398673c8e610dde3b9273cc75d0cea53d2730c6ef03d20b74bb086550dbe05c473092a70a461cd417a8f1b2606085494b93b51ed620ec44e81731cf14ed60b98e00a52f05cc6f84e619cc2211a78dc7f11cc320ec7304efd8eba1cc4399852306324a9c76d4e799cf219fa77bc6ef1e6d206679792ef10313b5e3258ef69ce35d4437686ef1ce139e670c82151dc939c63928e2905ba5df2730cf571e163dac7304e6f80a64ed2733c73d1dee3cca714cf410e7a3d5a5b5d6151071024610880909033129471446df886620645b586df24ee399c73786e92f0d39be737844108763bf2737ce07086a3802733c81908661b7c93b8e6716d6380c77d844d1e1a39b63748f1a8dbf2dac0018e6d263209cc36f4e6d96d639ac00185990b121b9cba784d09cd7000c2cc8589099609e426446df800616642c48e6b2632132c36f84d09cd716642c486b70dda133a5b5cb6b1d45309e39e8e1696d7399c40c8e93088e37e2528d2971c0e111c78648199cce000c024965716d6079440c8c271e225ddc03980711cda3b540378e430b220df41c1817314a23ba2613ce6700062dac40c804903ca595c037807100e6309c21c8ea2984f16441be83831e023b4c7208e6b2eee05cc5288ee696d70df4b2b806f0b2201c40dd80731cce10cc00183870706165c5b58c271cf239c432087ad0daa0cac2a982932ec610d47228ed71cde2e547925763870e0df4149859103763b4c7208e6b172a3c1273cd51d24ed39c6bbc8e78984f2dac7338c270c821934bbc8f10984f399c2608b6b009210cc00185990b12078c13984cf24ee5de478886eb1e352dae7338e7116d61bb47884b6bacae01c47338e6d00e63b540378e43000616441be838314a23ba40b9976294a306ec196821305f60c845288b6b01be309a738d65706fa01c4039800307065d4422184392ed60cb419097732ede0dd41c18e712ece39aabb9c37507063b64769976782de5d9abb7c2fb042630aabb5c37507065d8c0b9816f1dce5d9e97382ecaec7399c21993c52eed5d463768ea2acaf0124219800301393d667888e799e0210d47914e678866000c73396d12cad399e73c811108663d6478092771cce547600185990b125474ba884ce9ccf3d640888e669eb339e422c845b1c473bfcbb58f590e8a1cf471182dd1e4e1bbc7ab4f598b220fdc0e285890ebe16641c4864d0dfe3ca478cc6ef1eb13bfe3ae8eff2e423c6478457218e8a1cf477382dd1e0d595e73c88971c0139e673c84530866112cb2b8e070dde3862b2bc0032da1181e32586470c1218ac1f682f3271e016403f808100ea37cc6fe8e0b1c2238546f786570db6384c34382810c0e4bec70b4607837e1bd418386072c2f1fdc0fa4e798006044473c8e0f08665b42088c1c50c82044239bc75d0ce61cdaa71d32729c64852a7bc6d71e354f76755874b1d0d4b5696a8ef50e923bb29e5c48d24d54e6601b908ca67b1d7c3ae83f72e411c2645187090d39000e1108002a613211420e52f78a7a1d7499e4003846a000a771d2f71db20b7477092fb0e7a3b8a97dc75d1e314bde1fb875f0b320e242c88589038a1d0c77186ff0c961d2477052f18eba585a7b5c439200d3d3616e8e149e3319cc29c87309cbf3c1c3a48efe917718ac229930890fb1cf487b484d88a63bf23c8c73d1e9916063af976e85bb1d743ad82dd2d1508e63ae87310e66148c17a85808007000c11c8ea28b034bdc95341118ebe1d741fb965680073a1c00182371e323dac6fe81111c01142624b8407809e09cc95c4111846e0444701874f1c1614ec72f875d1099044632b8237041210e497f862b087201b43a28e1707da195c0df8deb026e1d5444e889b113e20ec3f7928703e207cc210932d04fa0bd417b85230b964bc470988bb09b61b046f7889500ee4af483f85091bda027c01e8791080e10142d4858110f20444803887c9ed73c64743800304121d743ad874f0e8a1d2cbba8f6aa53b1d7c2cc83890b2216247848efb07ee1bfa7b5c75d2ec23ccc7a98f571dc214f494e805f0e623d2c3398f17222e1bbc7934f199d0e3dac78c92d58e9e1d2c7994f6b8c9a000c3ae875b0e320dd41c1816527320a7c9604f198c9a3bde3ae8eeb8eb61c62734c05729ed397e3a28e169c471d6c39e96bd1de921363398730800708dc1048239000637fc7688eef1cd2017c32b884d1dee397c7118ee725fe227c3d287f29c4708dc6ff82391dde397c32b805f04121d7c2cc83890b2216240e283f50c9a5dac37f866d1dd23bcc78c889b113e4a1c3d2868d265a3bb426a80f91dd64f747114f19846e37fc11c8eef1cbe08243ae875b1ed63bd478c81d92d153dae32b86290cfd3c6696083750eb60e0ca4f95a69cbf114c2238ee71dd219ccbb5484d846e000c6ff8ed100be39a411c8eef04124b543fa87a5053e21342198453278a3b9a426c73d1dea527c9a38e548aa3) (ReplayFast.packedGroup 6 0x6ec2708e6b063215141c48ddb1c210e260fa81c51dfa15441fb81bb09c239ac3ae81c51dae0e243a487431e8e3d4c73b86730d510e261fb875f0b320e242c88589038a3cbc79986470e7a1bfc79a45518376138473586df00060df41c1846d0652181c2a88169264e12847328d4f1d060c1c759455180063a9413c8e1e8a8b0c640dd84e11cd613e66ed8f3886330c6427c8ea31d1a01d4001837d070607142a29327267a192c30392390aa23d2a303c32902d205cc19245459d4e06ec24f8e83038a1d743af83f70cde189432581bb09c239ac36f80030b2216243ad8545042630e4626846d0db217d46248c4b0e1a158c7994545838a1d743af83f70cde1894325854502e63a1a2a2c5450db23cda2a2c7490db23d5a27cc31907ee1d7c3ae81c51c1e384c33786250c96119e70a873d0e92385c97d8e0a863306ec36f80030d0e0c647078e010c4e194c24f84671bda44848168839107a229442f869d09f237bc2a28dfd051a4e8a2a2ce0107da06fc10987871bfe1c147a644678376380424f86bf09c239ac001838706fa4bbc20386090c9637bc70a84d90e92382c233925f010237f414994ea88cf14e461343198632119c304864b085a11b42a28e5e89f3136427c454583761384233864b06321afc34985910b121d6c23686f10c0e15141f485f70f05181e0dd849f07da194c313868709c239ac36f875b1e66181c20189d916d636f2303c5191cae05b473044678632012400181e304e607d40e28ef90092000c0f1825d0b220fdc0e285890ebe16641c486ff0c4e06ec24f931f114e2104816908d1c6a01043a18e6702de386a18cc04903761a1c36f80031e0218c424f831903c64bbc12e8e591c590c6603a86090c964d8c79e81bb1e02127c31883ed0d0e138473586df1e5a144c31789d910720c643c3865d0cb21d3476d8f3f26163bba18cc5130eb61c146de41bb83763bdc0fa83191e2207d473643198376044475141bb9dee06ec18c8f050dae3c2a18cc1bb1dee0c6453b924f1c261b5c70c431983763bdc18c81f529ee3c5218cc1bb1dee3c7c36f800308ce0b7436d83191e9515463a48f3086331d6c18c8edf042a53b43a4889d1e6220ec23285511f710c6699383190f21142610a805f116d119e0dd8ef70c0e1b6c232867b0dbe000c1be83831de60874284846729c60c8473a8edf18460bfc33c460783763bdc36d8f310e9e3bca284c6732ed106ee77b850914ee06ec3298f1f0c4e1b7c001875b0c0e1c1c41d8ce30d8215542328e87043a310c3778e23006e1084a8f869b17f209cc71b46c19e3e189c0fa86df038a37c410e867f1136227c3f787a50d823c1c325933d253a024476946c18c4e1b7c01b84212a3e3884799864b0d81388636f80372a3e125c10e883729d21fcc02d8e211c66101c7264e218006071432593d51ed537c60018ee71dda3bd441b93d51ca9338e77b85091ce11c1e32986270dbe071444e867f29da0874768933d0c963bd43a487e108ca3bb2303cdff0e963b5c70a450994ee06ec78f86270dbe000c303889d113620ec3f782dd247a14247008e150842401c6f687071be1142616e883b1e3e189c36f80030a124bcc7698ee10842401c7108e530e0f09ccbad45099e3e1afc41d85090ca61a1c31386df19c606fc10a805f03e60bd43834ce39da638fc210807b257a3882284c6270dbe0e1c1be827d0526205c7698421006e3884284951e972709f440b470790763c7c31386df17260b749788f091ea60fb47dc87071129181e16e83f71e3e1b7c3af8599071216442c481c51726338c3a48f190dfe4bec73c8ed929da181c77f4ce39c2a3d4ca768e791dc12e4e16e867b0dde38a253bc1f51d2506ee0fa924f037611f47878a770e9e3ba253bc1f504761d2478b41bb80921afc36f8003070e16441be82252b22027476a8e43052601c41408ce314ee06ec06f8b92a49f000c78d523d800616442cb8677264e0204927831924d6497c232854c8c0f382c23286069ed74cf47294f499e8e1cf497d90f69e3f1b9c3778f489e3711a4b684efd9e06191c77cd72125393bde0fa8f0d02223c8c73981f51e1a044479183f70ebe16641c485910b12071432586ff05ba5e0a73bc75f0eb65c02739cf270e7a1d2479492fb1e3d3966ad2842083eb39640fa8e969cb3396436c8eba9cbb39ac6ed4e599d4e07d47358ddb09aa3a340fa8e6b1d4a127c6db44f9894603fc27c4ddb8ebe1d6c32382750d791b2e3658f049a3f019c26b932c91a3423491e865525fd15463868c42884300f42a841f59dae5d4421085551cbe10842aa975103ea1bb420c86df0006542c4688d1f187a12240b687490caa397441b8839250e1a340b38e769a3f144c28a8e1502da3972468cf1b2ea115163a48ef883eb1bb44688f010842155420c854509121b7c3ad8ed71e7a48bc3a685130e7e347c7778f3f05b607d472c48d18a8a10842aa84190eba16442cb87490e863b5c70a8f53042a234477045459dae10843768ef71e023cf42a2874d1ddd151628986350aaa106436f85910eb6165c0b68e590a8a20fc3e081670a9639cc29493350e1e376a77bc4210dbe1954bb08ef71e0e3bf43468e7702ce3c6e77b8ef908413bf636f88471076151472e816d1df31d3c77a4ef78e921082730c74b1dd91086ba88e61084239c6377874b1df1))))) (q (q (q (ReplayFast.packedGroup 6 0x431422384431eea430c42485e3110e47d48ff81730e9642b2161c4d110be238c475843b086e10e48718f7d02e642d420480af29be05bc3e787d720b6221c46785e323fe0b0c421440989a223ac21c885f11c6436c21b90e308763df40b990b521e63f9401e88ed02de05a482d9073021e102444385e31091102636f920924b247d436f91ff0c6a1022476c4a50dc643b2475c4d110be238c1fb90d108a6113c7bb90cf11d605cc85748eb8ec2183c310871907ee217c47190d10e96434a471c6eb0dda4382453c449086a433a42fc4d110be1bac37a485f87ee0fd442f90bf087e431242fc4350896434237ac3f707ea432c21a90d68cdf19bc1fb83f50de91ee622995fc8deb1bd47d3843d1f511bd622484371f6119be228866e8d8348aca6e46bf910e178a2e0c1c103861ee2268c5c109a22122288c511104d134637a84d10a2b1b0474a8e9710fa4382268c4d10032063c01389d50d7e033c37a89df11d602d42808fe089a318843b0860f0e32134428a870d21cd19e61e781b68b831bd44ea85b30cf2217c2e089d507ea221c3e791f529be5424057869309fa133242fc4d110be221c3e791f529be1294a84485f8dea27542d986798bc2170c2e485c50b8e0fdc1fd86788b831bd44ea85b30b82134444386df13bd1d9e05a93fc89a31bd41fa90c109a21bd437f884913aa16cc1fb83fb29be1f3c44385e10b8617242e285c70cf324ccb6389ee8b8317842e1876689a323e405786790dc602d44ea84fd0dea1bfc42484d1031e1d842e0476787ee0fec2f094150b922784b63892e89a30fe41fa84d10ece233443485e30ac6277a3b3c3a12816277a37fc6ff0cf20fd42f585f11d1a3a2490846ff87ea430235fc4fb0d7d1bd64ea86f50ece1bfc1fa885f13fe3a348658e8910fb17bc2f4921090bf1d8430786210e320fd438690c68ecf1bfc2aa85b310be1d9c443856d10f9217e42f84e107ea1f3ca6f80af23ea542434984cd13cd1bd64ea86ff0dea138445388ed13fe16cc49b888723ea54241fa87cf29be02bc34984cd134e13841fa87cf29be02bc8fa95090d26133447149a789da275a49bc5550bbe171c4f548ed89c21afc4ef48a793aa1b7c42fc88710be1bfc2b686ff0aaa16cc50b887d8f22177a42fc56f0dff13841fb83f509061bfc42f86210ec2183c38c83f50e1a21f428a86eb239921f6375919890bf00640c7802709c21afc06783f511d6277c05a86f51fb91bfe37f88499086599c4ff46bf8b6a1afa421c8ed0322269a37fc4e107ea210c37f88870f9e47d43b394df23fe54240578693099a1c344ef48438b8617243c894db07ee5c3c0ae893c8f23171c2e289ee8f0f15744fe46ff8b66177c2b186fe8ecf0e843e791f52bbe537a383c70713ae13cc472470789da139447146ff91d613b44f546f58942127cae446df8f9e47d4b00851923fd1b2e381811b2b791b062f98eb70be6179c2f68ebb24211afe1fc83f529ae132c34980af2b91145628985152b7919e61fa90ca8cdf0fdc1fa8457088a45d232ec4d50711196695680f48c830a044c74313808a562a187c313061d022e02d810108b2022a317c05d0c5d18c6316867e8c5f00d4a774607814203f442445818ba617e22a8d4172cd11086318842089b3136487190d9087e433a295c55120da14ac86a45518a52149c83b44f989f24154289905e89f3145c28a90c689b3136486d84432199136622a843d21a110164f8893701d226421c4c43525f2588218cc8690bbd0b762db87668007000c148c6ef1d7507d61d0943e8377135c26a8e4a822316442c497708007000ca8e93ce800706ec27081f5010629dc08880030cee02043f0925f0ada1232001c31914ee04440fa80830376138473586df00063c0476d80370c62127c0df805f080a20e442187a70712022c1088eef05ba3cf427c8f3b09b2197414844f98db23d0226cce471db60e1c1be8f3b05260a0426c8ce885233c0431883ed09c201ec1488f3b0d0e1e1c37a8f3f0ce64bec9e54291852216021c4ca77022207d40dd84e11cd604040818e47080e38b2001c31903ea06ec2708e6b0dbe000c3af862707123b4c10a94ed0a12226c13e87ef09f2128c71292ef080e182472092f30d9513e653b811103ea020c0dd84e11cd61b7c0018c39091a155477f438983760c6453b81f50dbe4e6441d889d29da0e2410e8ee31da10e2636f81f5063206ec9cc883b113a53b497f86531dca1b6476f431994ee04441fb81f50376138473586df00061d7c3ae81c506320e247818f39006e1284717804f09f23d0c33786250c963d1c2a88edd042a017c20382731c92077c080808b0f4220ec803874b1cb60b6c7784551871229dc27c8f430006020491c44f9871229dc0888f39038a13e476e933d0c963d1c3a48f2f010219dc92f853910f913e61c481bb06323c0c2508e2f14ee044479c81f5006e138473586df042a4a7c2038e48863329dc08881bb09c239ac27c81f5010629dc08881bb09c20c642468e6b0006313c53b81f503761384735821d1bb63bc416e8f48863329dc08881f50376138473586df000630e46ed8f39042a1f8476e41f5863207d40888e03047e097477d86410376138473586df0006376c9778f131c4e18c424f8421107a229498f86d51e290c660fa83191d25151626c8e42871306ec2708e5c8633) (ReplayFast.packedGroup 6 0x1a4c0cf84810efa1bc2240c19f01aa008400c86df0546027472d419f81aa185c30782a30d090356383861707ee18841fa80d5074e1df40cf8483090e3e4c0b9816f02d21ccc72c419f8dc2067a11fc8a711ad067e06a877d0ee65a7c14d80d50efa0e9c383834f2c0e009c01080f50a2a0fdc8d191bf1266411206ac7070c3a183c01086bd0d7e03543418481047e423c0cf829b0dd641248de914322c2082c4a9419f8c2e183c1fb862102ce0d2c1a787330e36153c475890f2381035628a861d0c1e1af400c8027033e0354383802b0042188437882a305360fa49b689710e3246dc8dd874b22b91afe0cf80fb142e0fdc1fa8485090e155437586be833f1c1c30783f7004200641fa819f090e1a0c0f1908f12c60a6c375904907f73f041069142833f006401380d101f60e943838a170c1e0fdc1fa83fb0546078c8479585033e51d42c1816f02c2120c2a586eb1cd62562383c0fb0e0e285a36fc9cb12da1a6c4e840fb81f61dfc4ef40fb85420a8c28a88e301f617b42da85b70c3a185c30786bd0de215bc34243c7887e11647d340fb8dbe17444ef82dd01f60f1c1a2969e878f185c3108731121e440a07dc6df0ba2277c1d389b10c2e18841f583c7078a1cec487802b0042057c30b9267004e03ec28a83f720ee435487d901f172a42a236fc6df0bf5268e151809c931f1374722493389ba24cc4c780dd11c91b5e3bd87772b09145636b851492e3006430781e3211e0fd44a9897904c625c4252913d041e460a4bccff3041e3fe24a9c95312be1a6c4a045159cee285c471851511f2279c27389f892b325644d181cf12f1273674a89d709de273274ac4e509d2272a73cd189234610ec7e04e778db21b5c4f38e7709ca27e273bc6db21c139d627990e093c3171c4fc46e98dd2282236bc3f907ea1b5c36d86d12dd11b5e50f89e10dae394a4d0c3bd039923ae4d088ea9ce30eec1ed490f937e1ca450846bf8d7e243a736c5630bc5287e50f82c3123939ae2ae91b49ccf486c0d74e658aba43aa09fc3bd027d39861ca85769cbf169c1c997569cbb16941ca97569227169c2d089129cb70fdc1fa8e5b295210e42238fa89cb70fdc1fa91750f72467272cc3f707ea433483790b121b6430486f9057021e4b8a72bc71128ad395625783d89ca754bca164e4d89ca1782725c5db1c9350344434e478b4e22fa721c20d211d3906359945c9c7f498c2ee4e37868a0faa71ac3c31ed938ce3be945d0d6a388eba285bf0766388a717c60f0c421c62716c3f70baa053ca6a970a9c534f9437287789c4f16b40eec71103b938962df83b328ba1ddc71249e18b762782712c6b52a89388e01395449c435924a19851e99d333a4b8f8fa29c3713e482c4e198efa382e35a94829bff594c1634df18e5244e26edd20729c136f61d981a69a9f0eb41764ce99f3a111c229914c99c710ec7be430d85520ccc394830c989f0ce40f5913898870cfcb4b4c39872a5102613c39b28692fe62ea96c693c748640ca49a18e1a2682487c90f122e1874307801907ea009c06a86bd1206516c34d88cd232e3ffc43484a10bc525fe1568345078a0c8235fc2c313c61874307801907ea009c06a86bd12fe02e4a6e8ff71ffe1f3c24f86be911b13944464b6b90ba178a485c90b139602e44b64a0394060b0c48949a18e1e268253bcf85041a42aa4ffd0e721660b0484849fdabe242724f7c88723ea50624f0c3f907ea5272471c8e30a0217f43bd89de936316dc3ad83f907f626c24efc4d1143d26c60c489b093b314ac83848ed8ba2152a471c64113a919be1e480d68c8319bc32088ed13b21bac47149d98dde19ba476c6410892113c21b866f07ee1bac377919c8cdf23b4320866f07ea09144ec8437088646524ecc3f707ea45fc22791b0925f174c2dc85f891c70fdc1fa88e322f211548ba48e3888610f48c146418cde0fd4476892f0c82091447149a78b6e17442fa464191da19bc12286ef238e24bc21c83f50cde23b44d3903f086600649b386db053244fc8c684dd0c8126c62e9859c93570f3ca6449a7804223b4013829901e924de2c181a2925f0fdc1fa917711da19bc12291a50896466c37791aa91db00640108433013a19ba471c8e3230210e48d948e3887e10d48c54849a6aa1472374c9b1123a0484b9e466f87ea0fdc424866f10fa1ba47d7487dae0a111422d845122f1212633788490dd2238c1fb83f510fa210e21b84431f5919be337884291d7280c38889aa91c70fdc1fa9706914f240c05a897090fb3e9c42fc44f1f6921261fb83f51f5d210e1fb83f510863eac7d984351f75210e1fb83f510861104226917690870fdc1fa91810876466a37fc5c90782559237ac3cf23ed134636f84d10bfa10242b789d489a30b0c3b084d10dbe1bd443e840913aa0fdc1fa86eb09051bd636f87610c1e0fdc3108ebb1d263a5c36c8ea709aa27ac38c870d1d551b7e28085eb88122752268c1870c1e1884b9487191d5110261fb83f508110b0e1fb83f509a20b0c204c4090dbe17ac74d8e8f086a145236fc3f71d2610e421a88e31d4517ae36f840907f20fec2f586f50bd217bc2ce46f587ee229c47184d88bd70fe41fd85eb0be2167236fc40907ee435c37a84370a2a43aa204c6ff07ee0fd474690cb217e3a2421e887d21850b0e26883f707ea217c47182c3217e)) (q (ReplayFast.packedGroup 6 0x3a4ca7882390cda3a9a2bcc00108ce0dd42bc459780d6445a1bac59700020c141be83830b32000435886211d76119c182837502ea4bdcbb2437580060e0c1ba82e90fc219ec3ae875b0dde1c6c11786be8d63188475d800108ce0c143f0867b00061d741ba875b070605bc35882eb27721bbc38c86bf8c864b3c0018e931cf637e47468e971d4a00d446846b18002119c3ad871d27b918862cb8ebb0002119c18287e10c421bbc528462186fa0e0c2ccc073045605a431045979d76000423383050fc2071c33d83870b320e0c2cb828f051a1bbc36280732c1205bc35880ad0d7e183a362ca510cf6000c7498ea71c7a4b3c26e829918751ac60018375070605bc17486b11d0e39ec15f8e508d7f00640b4804b20611ac668e8e931d4e137471e46958a0a1a262d586b08c83012c2084621a2360c940ff4617806a017404645eb800639ea2bccc45049f000c2bc824f1d8115e6001821904263afa2a2d3fb0a950c1623380011d3e1d3c743424f8432083c76841ef8dd63a8a0f6c0031dea3b341058ee083772f4c1cf8b8082af36b45a08d252cce369a088c05f2a25000675d86ef000101a6146950e80033aec0018467000218b431381ee800300040dd811108ce055c0348e8300be0bd400181ed049e226c44f92870f4a0c141818ece860b017c00192f10e6a148c9538ec5060700d4046424f8cae19fa0f6c4670376044400081571d06195c0f6889d0cfd07b6181824f08ce06ec7418657037e07b444a43038222274a127c1bb08ce00040ab872700d107b675d81bb0222119c000815700d23a0c1818305065a1d543ad8dad188a0fa46b9839507ae20ac41691f503da0a7c65041ed849e1a542bc881e82af000c10a821b1d7d01a6000846702223aec0dd86d90006055c7648edf0cae017c03441578002119c0888ebb0006194c0f6805f03e6055c3f7889b29da07be3728ec683db06ec74141578ca601a60f987ef113618c2000c0190a8a119c0888ebb03761b6400187551c0e37f47098dfb1bd6195c316820f0c6253c444e889b1c0620ec93a87ef115201946f7807b0bd602bc0528617000201a40ea822d1be64cec70b81ed03de354413e92bb02ba1b942178e110c3258840ab80511c0107b61cb81ed060a0aa436286890d0e4f6a30bc0031bf6083c32b8631113a49d42f5807b0c5a4d2c45b45eb800637ec6f681d30dca38422a2c467022206ec00182411d0639ec1078c4480cb0a0403288b688cf17ac75141118bd63a8c75d846707d20442233c17308ce08bc2a28459089638022a2c84d1c0d119e528846708b239ca117c75d0eb65b3a0ddcebb0db217ac11787e103763c8c79d86171e2106ee2f587e1045208bc00181bb211e3c347928c450436381c310898f1b4506ee2f587e1045208bc2a286410d7e4d3c0dd8da28d7f000c6d184d51d92384c71881032779190600185990b2216242cb8e031d86086c62245459b4618840dd85451e291886039936b1159185e26a8da2845f08bc3f0860faef23d62117c7e10c1e012c117460f94a23c8c70784411e2117ae3758eba8a2b304419b8c1289b713b48ee44d1877a0e4c2d395a1032d10267cf8fa3087e3e821fcc34927250fde29690ce80330fe400c893d07ee285c47c8a090b425adc4fc43f78d7e17aa010c3932bd5006600c8409142e244c71683f90c2e188401087310c82221c44887cf106a247437483932bd626fc1fac3cd029a0d249d540198032102450b8e2d07ee0fd401090ce87eb38b45088409142e00645048e2d0f2214542d085570a0a439474e8e992246136c4fc4019881238b42b88019291e05bc1d985bf29220fdc1fa969f27ca1de437196ca8033102471680190c2e183c31087310f061c648819101121e23ac15683492855102635f84d1136210244e846df90ca214a35fc56f11c518761de94bc899716947304481872a1c8a1fcc01913910d1610b92e0847f0f1411f431da15243ec140901e80330a8400c42c3863a4afa11fc3452755067eaed820d0436451a06aca772135009eb0588868043158c3c340198032183c15181e301aa00847118e2f004e23ac015c6ef2201009e1a794a08043247450f819f2c620a8c01580210032009c1d3829b0efa394c9b68f9307f20b0c11f8fee87f32364aff88dc858702cc7f7419fac620a8c4a088d311fe02cc1618fef0efa257a07dc87f0aba506a06ac0fb142e0fd406a819f2c622784266869307f2132c2cf97450902260a0cfc19f01f6285c06a974507f20fd42de83a52dd248140d188f90c3a1884307872111d6437230ec4ed13d623ac30786210e420fdc1fa85632202439c36e816f090d120650185630c3a177ca628887122e47d4240464193c2177a240c7692a120e7c481419f8902275406a801907ea009c06684cd11f203ec50b8021003213d44d1819e8903035424089d48c3b235c478839f0b4a1e543b4448187f20fd4b7483a50b7a190407d8a17034605bc0cf84f509d223920cfc3f707ea396c36e8e7881ab03ec50b80d5139a035430b860f0c3a1a1430e824507ea067c35f918507ee467c06a8fbf0876120235fc6e10c3b035430e860f0056008400c80270d7e1af4151829b1c6651cc068809d26da423c72d894f121625e235fc19f01aa0fdc1fa919f230a46dc21c8481939625b400c802701a23fec46f419f8a2a) (ReplayFast.packedGroup 6 0xf141d293810642489c0b095f11d0d197600b802501a2071c00f81cb038a0a941e592bf0646197484495f1013a54dc0aa84fd01e60bf232ec017004a033406885bd0c22071c0e2865d2be2082c10c816102d24294902948f21461bac18a874d220119760e381c52c1a1bac85e447f838e07147eb8fd904163f6a0e8c3b5038e005c00f81c503a23f5c7ec847f041e08347f28f5b24c244bc37686e10daa3f7c7ee8fe11fce19747f4447f876a074470e8e1f08fe0cb430c86110c46072c4a183cb04b219841d38949247623f47f7873b0ef6169c4ad466188fe250c1e583b503a2387c1968917076a07444a2895d0c22188c38d870f1fd5074623f832d076a18440e380170392188c0e28025019a0d2c499836d03360ecc1d586611292250c4ae89451306074438d870f214e4b341ee86ef0db21bac41890dd052643bc3d980d9020a11642844983928a25743088623038a1c6c4afc70f212d198600b8025019a24cc1d583b30336184431181c512be41443308f6f02e6424438d90970a2e2804387899e8cc307140e39087042a1984849495f802e0094066834b12660eac1d981cf132e26a419683dd105a47d4a9a899e9267005c01280cd069603442de81870c3218440e38623039607140d18961054a0f2c12c8e7b1d0608340b68df888ff0d2c99843b5876a260405b895f08fe247449983a5054925b606e896381c224c223fc95f12c606a4459847f12da40444bcc0dd132525b64af8963130206a445980af038a09047ae86e70dde25b44ac49718b92173c6eb496392be260405980b7015e007c012896301ea24e40c4956d24fe160c2c885c3244e0e3448c80af247649044e28a1b13ea264c50983bb09da1694939496d81fa3e124b1c36d079a23eca98892c92bf0f2c4c083b5038e072400f81c5004a257c07982930da20a644ac895501be247a4afc1cb2cea0ed44b04959a01a098c80d4951a2120f7223fc47f130124ce057891d2a62254223fc47f0166246223fc32d015e51d491d847f126626a43888a00926702bca3a832d038e072ca9b80b7003e0714012893312be25647b780fd01e640324afc99b0e26276a4acc1c7039616f484581a502c224f61b6832092670b0435ec70d133d11fe05794750c22188c91d87210c3e071c0e581c5212e098c87a86bd0b7a422c37381a521ba0db4081832102c23e021dac47f0769241e1e283a5244d0ed630c81c70c46072c1da94d5079a24f22c5c1c7039654da1dac959126602cc05b8209015e071c0e2834906960a941e583b512be040c2c586ed0dce5d6487682632125162e0e381c51c8642821dac209002e072400f81cb038a02740b6817312c613f484583b5120e073c2c58e7b0715162ea82858a92c7184400b8623038a24344cd923b039e1c844ed841709f242421dac01f038a13f484583b5120e1acc2dd81cf099e423c055937492bf071c0e28f711ede1b847bf4959928224844a7893292a70f94913494f86920d2c4b3896b077a0e3c1ea882b23de559c4b94941879a535430c81c70c46072c49ec14d0e620caa23fc1c703960cb4a9b8209002e007c0e281c72be202740578025127a082400b801f038a071caf8809d004a082c10c90a508fe428407f80f3201d24f68438213212611fc84780f326e924ce10480af038e005c00f81c5004a583484e809d08fe03ccb69491d927e02cc47e4917804a007c00b81c90d6203341a48fda922702dc05a8b088217042ca5c85e0921f210c7d3490b80360044067490382760ccc39483c1240123fe2ad960e91f3541c0d642ed855a0d2417648f18b6202d4b9648eb8eae16ac41148e5a17642cc3a190b491c7129c2bf851c91bf0eecb5048dd877a567cadf48d9879e49fa46bd56709da5532469c5a309e65d5a468c5a3077a1a6c4294787879e1e1a24cc499104d22dea5c810a914f0e942dc93e9114e068a456c5c50e0d22a608d87110a3d12be25785de914f3f1c026916490a70e54a1e83da909b155c28285dd0f2b4d5428f479182361f3cb0047878ba649fc00c81b68ed316b40908e208eab026404a802c809b029402680188e775604a5647378b6e174c1d981a327d2536493f81b7014a0062393c07b24dd040686f901f02023e0a385c4cd2582423a383c5a10bbd1bc6b00922d29bd1ba628285c50a6118d631a83ed250a075438586968ce319c4147830f04011b8e3158653094a4e72345c68b0152125200cc01923f11b1e00c95ca8d8b0064ab9469980321a6235fc0192b251ac600c96c08d530064ad1414b8032052a353c0192d0119b600c959684b3006412c437f80320dfa312c0192405188600c943a8c1f0064354459980321b1a2bcc0190d4d119e00c92b087070064731437d80321892016c019005907ce32b805f042e00d41be81f3011a18b494187a086fb017c10b803525ad0dd602f93e102210c16080929a849f08849a04239846e3c6a117c22f1eee10dc7ba422f88a2111485f40019d760004233830506ea08e4377824f2ef6093c1be838306421cdc2bc822f0b323ca42258f088b33166422597808b3308bcbbf4579849e0df41c183210e6e5d92127c38314a219ec30792e706fa05a419097650eba1ccc304928e84730dd418284670cf6000475d80030af2092411c82a30e7108e612780030be63a5c7418e7b1d0e18b43a28eb30652))) (q (q (ReplayFast.packedGroup 6 0x15acadc40f181e21deca0e899b0b6e184400b801f0052071401281170b16164c3b886b30dce17ec2fe948d0ba615bc0798413026a3d741bd86d10dc205cc17e891912ce5b4c49682bf09923f422c9c99b01e2045c2c586110c461c7a2c5c77b0b6e1d6c00b81c9003e00941d686bf24a2164c37385fa822f5074048877b0b6e1d6c30f801f004a0db492887750eee125408b83cf01e61b9c2fd85fd06f7005c00f85e70ade3d7414c809c822f0dec00f802501ea0f4494a88730ba6045a078c77b283a266c2db875b003e00941d3974528e20a6c16e88fd0dce03c42fd85fd0b26489c1f089191eba24b40b7858a933b0f8480848fd83121d6c47e499b802e0094a0e80cc92fb43043dc90da92ef241c06e921a92df03744a84967838e0714829905d12ce41422a6c16702e615324b3d05b1fa6415ca889054926b16dc95942c587421694ba682c52c5124a60e381c9039639fc8558e8327ad24961f490aa91df0e841ed883310d225dcba5897491cf0cd41ec471992ce25bc48c8925069224a419683930c22188c38c88ef140216cc1ec882d0f9e47d40ca811b130625d48f288e691df1844311871912ce25bc48c8925069224a419683930b5a0f6441687cf032a046c4c1893512fa479447749359232259c4b78925065a0d2490b8929876e53244944925865a07441c98925140224fc1db83bd299224d2492c393124a26a4b24898fac7e1f3c1ae93cc924b0e4c49f9667076e0ef4a64892492df25bc4b3898f1231266619e83371329263e50d898f076e0ef4a648938931f16cc0e8962892df286c0e389672bee0db4b7e94c9125224640e287918b660e4c1ed87912c5124b605980b512dd23864c5892d01ba23824c6d66f2a65260e0e581c5266525ae28287688f231c0c416879105dd1b2e17586cb05d1259e48c89830c4618643988a1b12d60c8e0e381cb065a0cf41918967135925ae2d981c9038a26344c0898f0f9e47d4a6f950910fe02bc349896b1359263e1c9882d29c2505c49c498d8b661cec47a49838c46186439889190726072c0e28a1b141a26ec4bc85b307721ca4010972d03ea24fc41687030e1e1f3c4d6960102360bc41d4898104c642624bcc3371375239e477940911cd25b628092b292d70ea413d47638b561c342ad876292cf0db4afb49638b4a25761ca833d1bb621fa4a7c5a512822516924973e92831694aec493fac460f6247fc13b11fd24ce2b1870692530ef41dc8926922f1694b14490d8b7e36f2483c5c92b7d1af638786bc9203112c9ce48fd879223f229ec1c7038a5b8c29e48fd874e489a133c8cb119e200441a826706be0f5a457c5b5283d1b1ebac8f71214a083484946b1838e071484d90ab041e1bb48794661877a24e229ecf87128902ae0c185cf015512be48080b712190ed600b8025019a54bcb1e419ba0fa41ec88f40d186620cec4d940ab89224eda048c017003e00941da80ab095e066c381809101a21b1c0668fdb048a1d2c7f240d181a226b218ac1870eb60ecc91340d1895e066c04880d102d21c0c055824511610a4e4b683151245034625781c7039654dc0cd81c5257e22cc068897905250c5606f898c85270714257819b038e072c95f88b301a2258c49140d1a0220b04806409183361c0c25780ab038e072c0e2809106424afc1e69719116619840e84091838a02ac0e384af033608241da82f501a23f5c7ec8fdb1eb618dc160803503aa1f8c3f587ef0f4a4c0c0488fdf1fda4cec117c43329d1034605584af033607140e382490e06005c00f8025019a034436385bd0d0607140e382490e06072c37682990dc21bac3b8822f06460f3445981010e8242f2117c2930c3e18643088623004a4cec32c90d7267618441178315130a55fc4ce43158e0607144ff870f0a7a282c20d89f28527266438789ce845f08bc222843d115e3de20cdc4af01560ed40cd8293079a0f2c18a465d802e0094066912b01a10c56459836d0b16197430880170c46009438c871f0cc204bc0668fdb062a3f8a330c1c7002e071401282490dda1b843758f5d28ba033232ec611002e188c012871f0cba033489680d08cbb071c0e2816f04921bb47ae458b9166184400b86230396071401282e90e36523c0668fd71fb63f447e982bf09910a4e0cd83b50c22005c0e48623004a0a4c0668e1f1c3a4d3218ac74f048a3f92149c1c7095e072c19186110c463bac0c38611002e072400f81cb004a1ac41c583b30629066e00b8025076a3fac06680d10526009400b84af003e0ed47f580cd0d8e3aac32e90b90b16066c1e588b3203a132419e96c31251132649280dd1309066e2c58025002e007c3638eab0cba071484b90b91d52071c0e481cb06420e2c09b819b20be0afc4b38997135224941de81cd2c5220ac2b9936e895f0d34055402b80564372149c3b318e107be25783dc83a3074435e89a883a31c3c50d40ab876a0744055832d1282253c49040ab927e071c00b81c9003e0714012847f019a03442de81ef1d0e583484e858b0cba1bb489786e1054a13241e586d501560a4a0f7c017004a033406885bd127e07bc4b5912d0676259a32ec187120d07460e8896083df061c0e381cb038a0f141d283eb27020c8491381611cf63a0c0008df9086607cc0f741d183a20ed40e3801703960714012847f019a03440c385bd0cba) (ReplayFast.packedGroup 6 0x5da43dc6570ca642a487d80810f7f08a491c478988d6264c87840b1a1d211ac878898108d643c483090e900d63e0c05881d7a132015c9e3887a81630cb403086550832116c0198ead1d6218b410d808d0f421e7c8819275250e0fa40ea94f90d1a0adc29582bd215208a418b835480d743a423590f120c2012c45590990c5a265c4c490d50caa1d3c85d9103048226941f4884710961efc93a87c7133e00fc0de810f00d614a498e878905ea027c1aa82b703ae048c12e80b1031e03347f649a588d643c432a89a38d1a267e0b3907693132624874499b8fc242a24c4c46b21e2012c2318988932f012c23590f10866110c86a898980ea262404e48ab88d643c48748981047621ee3a490fe8e13117c4c946d388ba0bca366d39f21f50c1622083048113016c044879f250e4dcc9cf90a925fa43ea319d3bb0da63fb49d090fa88ef407c02d808301021bb486a852b21be040422284d726120222235c6eb2205107e37690de857f097c7c1820d006a18fc008807700f641dc86a950321d211dc20a4261830a43c412f8f83041a098412190bb057e10cc220845721aa43a48f193df260214ec29190fb20c222ac83b42bf830a43c412f8f8304c2090c85d820d006a017c04687a10f3e49d494393ad21fe0afc83093b908c2107c86a42bf830a43c413082432176097c7c1803500be083404687a124ea0afc0ea86330dc243da171d2bd1fd909860c290f104be3e0c106803504c2017c171879f01190b8e0c290f104be3e0c10682e308c243541309287083f41fc95480a509aa3fb487d803b0d9a43da1bac6d521f50b8e0c290f104be3e0c10682610c7e294c081970d1fd90a1ea6390fe84c318fc220845721aa11ac874425f80de0914897418586ea3fb402881851f0601bc12f843308aa0274874824125ce1a7c85d425f80de014410786570c5a19fc44e889b24ea1fbc9cd90d508c6027412090bb25024e5c171418586ea3fb4052818521ee083c31680d91d5a3ac401a845929da142444e889b04fa49d43f7822d03aa098412f828729e2435403d92bc86eb03647568eb1083e3e0c02f845902064f0c1ba441f883e083c86a806d0c5a445c382d0fb0db2440a361d2e70d3f1d2c87f441f8096083ca80846321f61a7ca2190f685c74184169c16120ed002e104841f20c2002c87f93c927ee0b8c16990bb2c5e049610e8f8280170104329862b07da1c34382870f10f6002c092441fa7aa4fcc87f82db0e9642ea002c49f0d0e194c225862b07da1354361841f211a4ebc2018847000a010484c870920c24f5487f46c389aa1a1c361883884574abc87d90bb0456086484c8049098243dc4c9847908fa432486f849f0e9643fc9ea939505c60b4c830962f00820974846924d0f71264e3a790e88edf43a47578eb30e9e1d2488190bb21fe08ec84c820f2152264c9a2876f05b21c724c9c67b0dde120a4c8c6ef2205262612089818e9e42ea4bdc01124dd25e61d9971492ef0d2c39a4967821e0bfc0a0469f894618cc0e995750d3d256e1c9857692b30cf42c546d789da1b5a374c5570dd123fe1e088fe849f000c12749398242389a421c44510851ee6313931e8e6f112c3dc40d181a25d52113c003044d0c5618a8736926310fc68f437f86f20dfa345c4b70d15247e0018ecc85730e7415c4285877e0a12141c35d05052456b6a957692230e7ca94427f877e09fa484c003274d0e1e0018f8a86ff0e1c1bf4905867a254247ec5a118b1235e19e971691671694631458b9caa177a1dac2b1028e4afa078c7191389033e47a80f1019e2712078c0f107690dee19782a9059503c61bd8315076e48ec05780f111ae27d2078c58b01e213b44fa4593a44242a2078c37b076616fc0e381c5004a03c4ac294290dd61bbc14f958f12c103c61bd923b015e0c541db80f123d626040e688310f66259a2c5c37b062a0f3c49c440587260ef42e48e5f07b603fcacc43b581e2284a1bdc37b052a03c42c58017004a03340e28915032226944bd80b31fae0a640e7895a86f7033c078875b038e005c0e481cb004a0ed40c4837b015e033420283b107160edc1e68979132206444dc895b13860d54adb437b819e03c447e809106f622cc48485c701c2262448289870772164a484c9c112e624444db83b90b4e4792459c99101c227c21bdc8fd003e0094459837b01ea3f42459c8fd003e071401286b301ea406c8068fd104c626021dac761038a22cc1da8209080a23f4484837b092e1acc149900d203625640e995750c0124261da840511660a4c7e84405802e009414f80cc876b033c0788977015e0ed437586ef123210144a4891f077a2422202c8b3038e0714ac6958f080a13b44e084d1126125de06782a511fb07240e283b10d6a09ea067c0f10eb6005c0e481cb004a0e9c47e9745053622cc4c982a1019e0dec1518e1d1fa20e2c47083e108fe256c4a18977123d0a060e381c51fae3f647e88fe51fd20a04107894293271df4ba283a70b7e382cac24979938a24644bc85a72e5925de279897692cf284c4fa8993125b13b4b08490992b6247c46b89548daf038472345938b4e0e4c93991e509da25ca2c5c981123253044fa44c9921202cc4b444af876616fc7144335873254b2068c0d1132e0cd44ca40f1804a16dc07883b3283a1b5a1bdc92d095d0bf61a09546822f)) (q (ReplayFast.packedGroup 6 0x426401890d500323e0c035847521be18b4019818521520584957816d20ee43ec1158596807f00647c1806b08f243a4219803121aa1954019868d05a500ee03580191f0600cc01d90ff01364f5201dc06b00323e0c23c8068806300647c1933908c601ac8784019807643c403b90770032435403f9278803300cc01d90f1007e426411e90bb1d5e015403b9077044e42a4108805f037e4c0487481c502363ab475883ef088a022480f804d00323fb404f803101f21e2cb2e93e70f421e7c29287ab0fde4c0c17c82f70f1e4f149e78473092e437c08180bb017a0e74126836a811300fc84c803b21e23abc019805500ee41dc11390a90cc608f485d82112ea61bb47f690df00620c1203bc033007643c4980803f213208f4041813702f900fe01d90f1007e435423093b3215201dc15f927080ef407c01d90f1083e00cc01d90f1007e43549d990a9041a00d498090e908ae4a7c1ba403f806a00cc01d90f1260243a40418445007e083410b90a921764c6c118901f0dda437c0808477011100fe019803b21e24c04874844500c2106401a8077215200fc295808d0f3e4a1c20e931b203e135c31990de807f01dc8548033007643c498090e9088a00d4041823100fa42ec01f90ff277211cc86f931b203e04040444077806600ec878863f00aa01dc86f8473082901de01a8033007643c498090e92a06198c83b8305203e01dc130403f8c6e00d4a3182c1042e1bf201dc03300d600eca5290ff007e11c4034403f8076437c08993cf213100ee01f90a9037a43540358433010600cc205803b21be044c84c81d703e201e485d901f020224c4422808e822700fc85481bd21aa195410d8035060a407c03c81d6807701ac21984bd09763fb487b81132132086c01d411380d611c4205803f2152020c01981d703e201f40be403f80d600fc20581130066088c11090988447088c3d2889f042a195c03584330c6100fe10a806b0066529487f874921d2117c23893cf21aa437c01f90988447017c10a806b0866088c18190988447044c019864d044308d4737411380d610cc01990bb03e6426408982211fda09cca4f869e822700cc3cf87ef26421d2c83b90ff02265294a4f91eb1cd10886018822e837b02040de41f1844639ba0ebc03300aa3abc0eb821d043642ec484909883af06f486a865500d6075c87d828f24721efc11090bb21321d3c01a90e908e2437c182901f277a040c17141d7837a435432a806b086600cc02a8eaf03ae43a43a790bb121242640f890770d1a211430b41f182c600ca0ebc06100d611c486f91170cb6189c7f6956b21ed06f60e3806b086600cc757845d21be06f487d8653049e426410d80350c62227c3d2808b203e0a349d18229217618bc07c9077009a3fb20e9c209247106f60de87bf217506f6384806b80664ee487f874b217600cc9dc90ff02e201a63a490e8807f195c01a84d2806711ac8788033217606f401f821900d100fe01990bb08d643c434f81bd007e435401990bb00d611ac878906125ce3e0c9e284471032545c84c41bd807e435401990bb00d611ac8789061086611e42388f8321be087403088190f3e4a1c99684d50e0902c636c90fa807f01ac22f803f00d34f1484c4057aef641da01fc06b006642ec23590f1007e1b0c7c1403f807e00cc85d846b21e2015c85481f103e5015e035845f0fc100fe01990bb00d611ac87890611d5e195432b865321aa42a487d845f049e459c90a92af051e426483b85231f06496c940805d021e0bd4a90403388d643c4019865510f64352019c06b08d643c48308eaf1d6602c4854822902e63e0c01f80332132015c32693a5049e242497781e321aa01e47f6826b088e407c33880fd0d9900fe03580b1215208a40b98f8308d643c4316821b00d23fb40e9923921f606f401f845f08e2435486f8061222d06f623590f100d605cc7c1821b20c20af422c87c521be49d425e94c729fe43fa01fc0b1215208a403581731f06074c91c90fb08d643c410d80691fda4c5c87b86870c5a418401f81bd129a18c444e9275112a531c0ea86f321fe0adcb3841d388d643c410d9061007e01ac03c808100fa407c86a9077088e0c1430b90df0f4211c493a8893050d01a605890a9045201ac0eb90ff25ce3e0c0e986290c2e4d2483b901f2bce01a20e9c46b21e2418415e84590f8a437c93a81d283af02c4854806b08d643c483094c70fc61f0c13181d7057b10cc114844721aa4d4c993921529ca41da131d061298e1fac3d282bd01f23e0a058c0b1213211ac878820f04c60af47c1806b0c52185c0b590768c5311ac878862d1141134e0c28305203d0af60b9806a84c702c484c806b03ae07c6219846b21e2083c0f4806b00be111c22c90d521be098c009801100a24d7c7f681d30fc61fbc0f8827d01ea0c720e9c06b03a653ec87b4263a9e643dc15e82631fda12f49e842bda9e643dc23590f1041e418401f81e9045a1f8c3f387ef114a07c436d90fb063a1ee436984970c12104a058c89700d611ac87880b1042a075a058c0570c9a08d49778fed278e43fc035846b21e202c40ebc1731f0502c631488a101f101ae23590f121d21e2485d81d708d643c405890d50f1242ec43d90e900d63e0c8308ead1d6218b410d88ab2152017c26982bd026e05da455c06b016243543c490bb26a6) (q (ReplayFast.packedGroup 6 0x1c344ba4089853223d4048807f038a00a4034909b0b4a022419782c12d9a261a044d44d07b900a60148a1280ff00a4067878280ef47bc4834029819e286c01480cf292603c2014c6bd019e271438c85b900e600a403b8a0480e71744a46856b00e501de2d586190c461cc43308c3906462662039c6ef0bf100a64e280cf0e32505c2e981890c22188c067871b0c3e18640e380170052071401285b900e615bc2b58001082a143c2ce80770bf61bac03f81a306da06e40db95d50cb205a414c8f8701a2252c0e8915522d2112c8af407f838e07140b2817102de06dcb718f87076e03444a48957184e14f203bc017003e00a401284ff293101ce2e985810dde17da036ceb521363ae4a0190f880d7387c4a9847e80d3033c50d40679192233c407883528ad019671c8e3d244d017e1d5812f0cba51d202ec1cf212d016e19e8c3880af07240e283af04f500fe2d28852807b4c9c18f40378ad24b4a019c7590e55006608780630f09002e03180a101d5001600c90c908d643c400284330872112c22990d521be3e0c00587e10472164a005c46b21e20064864800508a63e0c22590df0872435400582392131002e00590bb000a10cc00c90c908d643c421c90d500ca114c7c1844f21d21f84854816f20c24a043f187ef272e015a005c46b21e20064864800508a63e0c227806c800b0064864846b21e2002c7c1803f21be00143d0883b273201da002c46b0032002c01e803f091a121c86f90c91f0600dc00290f10116407c03d805b00be42a433b803280b700640058f83219200dc002808c807f002c7c18019219200dc02d90d500c20014046846b21e2016c86a865500324324002803e80b700f423590f108ca43a402d887b1301016e01e846521d20064864800b1f0600dc002846b21e2016c3fa87a50e9e42ec044808c80b700140058f8300b6407c03d805d00ce03e47f6406780163e0c23590f1269e4af45c990a880bb0064864800508d600fc878405b88d643c400280192192016c01fc7a5007d016e0058f83000a11ac87880192192016c3f9403b926e06da019c05d24be14ec83b400b800a0064864846b21e218ac03490f71322437c24f800b0cfe2404890889d0082010c7f6883b20c242641398403293e43fc289816f21d1002e23590f10cae194c01990a8800b001487b803b00163e0a01dc03b2152082423590f11d5e3acc10e821b2176019c84c400b807a11ac878801900d6426410c800a80d70014035403b88d643c410a820f1f06130484c4005807a006423590f1000a42a410a82131f06002e85d81730edd0016104803d0032432423590f10016426410d8f830ede4abc236847d21f6435400290de801700f403982090032432423590f10c563abc01d923921f61a1c484804f1fda1084252883d107e210445287c1263e1a7412e800a80e711ac87890bb0456049201dc20908d643c400c90c91d5e3acc00d801100f201cc040901f1f06435410e90bb274a01fc139826b1fda19c401d842080ff4e940ef81e3059e182430592450402096c18740678c8e09d4a3981e10026004416b82cf040a4914309825b061e07fa01ec99100790196235806521e100f601e910280cb195c4cd403d807a3e0c00c90c908d643c401b80671076547c86f84a11fda423487b807f092e22ec315808f21f6194c33f889f0f4a022c80f8065080e4262032d2750032432423590f10c56075438890ff0eda019203fc46b21e2082403f408f8032432401e8f83006e019c41d846b21e2437c84686cf21ed01fe10d82792131019e01e8f8308d643c47578eb30fe2211c0338209043a085410d90bb215242643f090d5011e43ec0e9807f00360044a1b93a50d1e0c3a047ceaf265e407c146807924d22422044c05f00ba42a49a9907680cf019c881407f88d643c413e828f102e42a2033c89d0032432423590f10c5619fc32980b080cb20ec93a93af250a125c12e92ec807b0064864846b21e2019485492af21f6019cb048fed007a1b8c03bd0f700d31b94881406788d643c40349099043242ec033806d82e643a2033c46b21e201a484c8219217605b4830806721aa195400c90c9106e20e494389a280d3019411290a880cf266c032c065213211ac8788067042642ec11d90ff02e601a2033c0652132019c035c4c121ed019e032909900ce435411b96d080cf0064864846b21e2195c315867f113a20ec2108fed11364a1c3f78065213201b49f1932d2736407c070823714a5019623590f10cae0064864820f00ce11ac878820f003243240219275045a097431581d51076549ca8f8657037e020c1f6806521ee01ac8468697094a1a6c31a850705561bdc3db810d1561019623590f1041e195c00c90c90c561b4437390fb21be54440328fed2252407a035c49708d643c400c90c921ee423425290df1fda1bbca2e80d280cf227497f403f913e4bfa01dd11921f500ce95790fa806318bc10b87e4803300647c1803b21e200c499190a8806300cc01d90f1260243a400c8f83006243540f4806d0cc6058483b852b04be1b5480f90fb063a13740b684232176213c17d9616807700647c1803302c200fc01d90a8807f00647c19077007e213c3fb8033264205b485d403b8062435403b901f00ce00ec84c80191f0601ac23a90df0c5a00cc957816d21f608ac88b40778076) (ReplayFast.packedGroup 6 0xc062da84ff0bed0bee09d955320d614c217cd6eb0ee20b5e02892e485a7152c33982f284c3098450341c5875e47a405f81a3018a071213dc5b705ad098613d82610ef609ec169426184c2125c11283ed07de463c8d58411081e00449c742f787da0fcca0c82e38e264a4a13dc27b140d0b7638890e685af1dec2fc427b844a15944e9426187da0fcc1f8855504f6246c50385a9292626bc1168711143a146c3bd945d2476219c34980af04c109ee11289d304f623da0f4c1e927a509ee278827a85a708b450e42cf8e6a0012162c40f2daa19243b842c1844a274a15fc97b08210af643a8832846f51540d142258a02089449d856f126a08dc50e42ab8e221da2149c9bd04c71cd4044423784c6155411b822d140d098e149826326e2246a149c237044a24ec5039535119e20d4a0b802113790a1e19b9216846f140411b428183d221bc298426190aa12b211bc237138e28741308a0705021e042fe42818aaa16cc1f683f3281209d6386929284c7089449d4261844a08d611a893a84bf174c2dc85fa846f271c112893b02d71dfc1d385b707923f1c2e983eb02d617e211ac1bd1235089613084fb09c2089413a88f70b6e060c1f68263138e279411b89f706c651c411a869310b6097c428891b095202bc920427b87da0fc4aee85b10ecd098e1f783f109c208dc13189f684eb0ef41f783f1046e27dc13084e104c723dc06f926d2acd0986112856f0ef617f212fc3f307e216c405a93b684b7140401b424f81be2542121c39529c108f63869628844b15bc11285010bfa1e044e34225846e089211dc8272af108be2da9264844b28741128501030608bc50782398ab6281a117c75707e60fc4a468a070b3e2094a9a4225943a0894117423587de0fc426f80df11ed08be0c18a0f045e138427d8235044208de2e789f6846b1d5c0c183f307de0fc44ee89e911d216bc2e780df27e221da117ca0707da0fcc38685ab0a36219446491ff006e16e448d422d87da0fcc115c70d0b564a4ca9a42258b9a0892113c395077a57643a083d8844b28740c18a07044316ac11042238e1a16ac28d422187da0fcc1f887570e1a501c43c42058e060b72100d249128107ce8b68fcd0422451a0f8c2ad1a9d07b61df946c83d30fc41f98822817b42b485a8439215d010e02180bc83c71d8415b870f0e3a42e20f0c5c917cd075e2f185e10b92158c5f341d3adde178a0e8c3b32df5072e12695632a4a24420e4c257015901361d781a4802f005c02641c7802e1d520e2c0170f0d06f600b88a68373005c34c419f802e1aa20a5c0170295061600b86a6824b005c3364113802e1892081c0170c1d040600b859881f3005c2bc40f1802e1882075c0171131034600b8382819f005c1be402d802e00b205ed5270c721e4a05dd3110ee902c60e794688143160c0db409f8b765982048c5010bf9023e2d285670b8e13a4725408d8b725232045c0dd1fa10226394800480ff1bac036c6e128b901ae905913b222a08347d24069a1e6083c85540658416451a02fd16d2276083c88a4057833e576c8868215226500962769272803f169426d4017819e18440e38623003e015c1f486eb07ce0f8c36c86ef002e061c9138001086657dc39081d11dea3cf4793891f1dc207b47a581f30c5a53c470a8f1708da4b5200bc01f0542005c01280cd00ae0f8c1f383e9054623d4494805f0312489c2f58e871c3e082c48e405f91ea007c1508091002e009406680570dde1b6437583e905460a6c30f86190c22188cb48806905025b4c19c84c880af007c150829b11ea187c30c8611038e005c311802500be5a44034809100ca033402b806b099255f4a8c406b9c3a01ac1f0847e80af02440e38921124623ec02b892680cb23d400f805f0c46184430f829b0c325a4403483a50526071c0e2900f201a0194105899c80d30a8c4b0405f803e0a8c4b088f5003e0a8404883c903120a6c0e38017004a017c066806b099254640f58e83244e0f94af0405f879206240e383a52e76489c2c885eb1d0606dc10681671bf1015e05981eb1fb100a62d2941b2831007e4e280690052169403f88f5038a0e5484d805f053e0a5402b8919003e250c1dd9629058a5d3438189ad0236260a00fc05f053e01fc0e280292136071c85588f5002e007c06a86b1041e438487984ed0dc2498489790f921ae0e248654057838a426c0e390ab1d763adc1ca85a523d60ebc91383b707b6214c41888330d261ecc434805709b602bc4aa86b1041a01b4870810509e603644da94cb11c101b60e390ab03d61ac473a898a80bf00a403483950b4a01fc47a809101120a94045805f07720f6c429882d106621a426d806c80bf071484d894712d2073c02f899480db1a4c0e390ab072a07144b9806d06020bdc83c90bd02ce03544aa408b8122005c0128919019a3fbc20284c9016624841dc89ab11dd022647a809100fe071401480692136071c8558017004a022448c80cd1fde13241dc82c5135a0234196879081130a6447a809100fe071401480692136071c8558ebb1d6a3adc1ca85a50eae0224045808d065a023c4c289950776093481d82f72519023e00b81c9003e072c0e2802507561afc17583b72d75023610483dd217a20cc120824310d23e1487980350cae18b40ea9275113a18c427a85670bc5022e4b283bb2c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec1f4892520f243ac7c280d521ae111432f445f96c216f4921973b2d0a4e0406082a30dd6049c0a5838326fe01bc03c95ef18b90c1e276818f060e32bc13889068847172418340778bc252fc4428077170d0fb62118b9901c22f62138d307299909ae10e8f9a83a709ac138838a80bb2b2c25481d300ba0fb467e8dc116be2fa41e183a12a9637421f6cacb08be370a02ec1d315960e941f681911a7a59ac38e82a30542316cb4c805d197d0fb61f68aca87e30e7c04343ed8b4a2fac67f80dd07865bbca7341d39596074c1f681911b822d7cb258d3c87db2b2c15080d3095a0fc41f68fe087e31bbc7f741d395960e940e983f1299647f415084b58b06560a0e9c2a11b8613cc0e9888723ea516c660445f89e62fac5b08cff016a037422f44ad895a02dc05a8b02895b32940598b46895335e45658d9109e6336c25684a9166112b627985a51b12178c443888b23ea1ecc43f8d1328ea02bcb098d80895302d422f80e11b01129e2e4879d120d1296097817888ef11dc0e644a18772359a23fc75d208d11f65709567169d11de4158beb23de559c6e941c5877a2faa00cc5b903890026004801880170024005447380121bc2007c009001d11c6004878488d758a43868ddc88cb123c267445fa3c2537a22ecbeb2042108e06e80df19e510869e887ed24f5107e81d8cfe883b0eec67f440b824a58b2202c83310d2100e26d8dd287e70dac5b043f19aca1cd41f7d63700090fb627684f31b610dae6e994c119810c962e38dd28647007c6e9431f880a134218ec87f16350c1e5708b99170e1b5c5ec42ff866e45ca02dc70f00b50bee1568f96852751fc0ff807d26fd0a061e788d9036e051409242378b7e386211ac3a903b20ab4365422dad5a2332102c5b509fe54e20f4d48f024e48eca6c82f90182052a043d40b249224ca019c3370b15003620694ce8013081418e82fb0012271c503822d143a100c4d781e9040a169c1f683f312660c9411b888702360cb419b8863137a0dac28d4009801224ecaa48a0f063e07a410285a703020fb41f983ef07e21574149912329963a7474582811d2100260f482050b4e00cc004835b001900ce0f482050b4e0d8c006c2fb0645002617d8235040a17240f485a707da0fbc19185df29ce44dc44387cf032e065474e8e8b1d2214dc29c845f0a6a148c75880331d0a0fbc748800d001215346fb80fd010e050418387e11d01021e1f78e910c0a180c3e487c7116a1e8c395808705ea0c1c10493271d0100ce004860305fe259c3e5803286eb192420742fb86ea081211ac2fb04690dae38181f0846b08141b589c7046a283a17dc2050b9207a42d3836b06460d8c89b81370bbe221443683f307de283c17d96a90e4a281c4de8403047e26ba18fc31f0409100e0f483f305550f9ea92946084430ef490b41e983d2088450a43e5a4260dea1f1c38f2bd508861ba822086b312f4a68422387660d64a5a822312190e260a9923b07070304063802c86fb18f431d897886eb158c503436b8aba0daa18fc5c5063d0dae2b189fa86c302940bb95d7008a00b21acc0552772510c4bc432587da0fcc2d088490e0d088eab58978844307a450a82210b42281a110c91b04462874110891b07e60fc419283591276060c2e491230b7e1d6c0c383ed07de48eca478e9d1d163a449df84b508be1fb21acc5d50cde0f2491d948f002e06da192c9c712365244192831d046d0c9619e89ae8443088450742f78b8e2232111c2050b4a23dc503822305ee218c4d78887225a178c27989e486470fcc1f881830b92448a18fc5c713d90c762e389f6825714340ac812b25450bee1f983ef05f50be61e78125036508d650385c507da0fcc2d08933046a08dc44387412db508de1f983f10bbe08dc442835b06b2209a110c221140d0a0622f872684c316944a2887e84731c0c912423787e60fc42c5836106c6448a112c3c901424e02110c91b044228740f48225142908d61f983ef2d52492c45642258b8a1c1c4438863044508861f683f30b7e0ecc10285c50b4208dc431928a840b28540f4c261141e07a418f822105f208941f889d3123608d41d289f711ee037ca078f93137907a618e82f9064608e42e68205027626f41e28137140e16b40c0831f06963e4ca42836f143a07a41924205940e16b40c082f907da0fcc1f78531050221bc3ab8863143a081428d4323940e08941b5892b0ab60c8a1b5ca070ab224ec191c22105f2281c1f783f122ca3f1c06c81370f3227da18fc78105f1088617c8781044a274c27085fd0aaa0be4503831f0bf6170c2e989f71276138c0c189e52e8a088450e431f8b6a27dc27189e483d31d5c39283f307de07a218ec261141d0c3e25386df0a3909862b58260860b17443c082c189fe17ea111c3ed07e6088a130c261138e0fb41128305092e0b043c090eb219610ac20890f30096116c7c243058f02174411283ed21d6432c2fc85fd0972103c3f689dd0c92418c28b9100860716dc3bf85f885f3271c130c30f04c20b0411283ef141e13fc2af82f921b2433c2148ff10cd23dec22c90e285f3098427f85b505820894182858f0bd2281c1818a1d0d660be4a2443058582098427f85b50bf61dec1828a1c85030fcc1f78280861f09842da84ff29190a4e1498a0e860b0c0c503426184c22792181c5650459) (ReplayFast.packedGroup 6 0x17248f5818f0bae148c096851d0a6e0adca489205025e0abca3a87830b0a160c05f9063005a01640a99079021e14e42aa856d2962177cb7c80db110a221c44890cb102a47d441a804102461ef43e18471028206fc0e18a19066e089c185453982a6152c03a81768a3b168428e453782560c441de85c92d6e373c69b8563071e2562188c12b0b9247ac6be85a309e6178444291ef120e3384128888723ea218c42885d70d46061c188920f1a9a58946c34311875e363c2b1812d23d635f42d181871a321c4443f8d99291e48ec08d8127015e02fc9d48521005a15fc1ff84ab1ae61a4c2b684dd12f2574418896548a6b158c6d7415989e636da092c5d5079e47dc0db81590249149627684f31ae9144e1c78bb08a0f158c5df44ad8b42168c5e7412ba3d604ac5e18bd517ce13cc2d181d7110e224440691f5106a54d45f8948f2922046c5d9833d071e395a09ec56d2ba104ae09691eb0bae148ca6a814f10e6144c4488835095a1494283812b292204bca3a878320c602fc1b09079021e00b42b6805900de01e403d8503027a3e1485590d721c21f1c220884b254d141e22e8507199a14c681d8d448a4b21cc0a785d71a3235f40959491025e51d4279878306c243842b68502895b47ac2898891106a53241db967f0959144e28985c709b624cc28ec5a31b7d144e6db8dcf09e639b2256c2b708ba0a7c256450788ba04b4a47923b024e02fc14f802d06aa307ca3f806f04e627f227dc1490059137e55e84e5158513762b6802d038e525a26bc4e5154113562bd868889a30aa4197942e895b134443994d528fe17542eb84ad0f0648ec3758273257a01bc7c38c3689a353241bb812d10e6053c1d794d50baa1342256c4ad0e3a34646a692c32d1d13461aa812b2922481409794750b0a02fc016807b0aa657d413982f089930cf48b844ad831216fc91d945d27ca1a2c35c941089530a840e2447d80321df40e2430788fa00640e2829b0efa0c1a23ec0190b7e07149c083c9074e5d143be8e1903a20fae1f5816326fd0fce3bd8e24838b00641f98acb283a1dec2568e410eee0e341d684d11b2633040e2847d095213245d6841d17c112a66578d31083a372223ecb030952594423e44d180320fcc2db877b095a13fc2e985fa899347c4ab344ad87e62b2c00c941d099212b4069877b1fdd132600c83f3283a2b2c6c984c9038a370c6e98beb198202dc273955c89931deca0e892f291e074425fc165252911de25f85fc883b0cf44c7953c880b1594388875288070d74b1f4315879e0c521f9c3f31bc90c1e1838aca87e7100c20283f31595100e20284031b26006456584770839130627685e288ef33040f481c508ed1076202841d1b2512862b18cb6883b107466081cd106621a46e985c712663772202c4031b262b2c14a841d23d62d841c985a70809100e6c98acb08060fcc2018019159613542508dc31ba613245f544a1830a374c66096ef09a2128426044d5883a374c66096ef09a213062e383910aed100e00c8acb0982370c2d18dd308065adc4488beb106a524422e8d3f083a59fa269c0c5005913062608dc316c257743e78887080513462d18dc28993168cb5b400f82821f1c00744c18b4e168c5a344bd912212ee41a967289730aa4199963e88d70e5490494e088bb0f3c12883af025a00ec17c81250296580c8fb403b828a049c01d42cba4260b2a16ec399032d01762b182dc8033379c00c829b00b903fe025817e80bb017400c8acb01fe1e041028306883f15bc11740ff81fe017400c87810542063c1f6cacb01a612b47f7436b8e3a400207fc0190536017400c80ff16c2017400c94930e3a524c25c8acb01ee0fb4191c781209d03fe0de8b60803301745658d93072a006420f85b3282e128423540199b2601741918acb003203fc5b08acb2926374c5f5836b1a7d03fe2e983cf23ee06dc076814b2d0a2d8200cc019038a2d84a4980ff097258a200cc45d00322d8225ac4ff2891107e6e9920d17d50dae06f85cf12090c8e6c9841f105a47d4a9a8ddc82270db4ad540ff8b5616bc6dc405d81fe0f4c02e40ff9bca364c1ca8acb0b4a044cb9381c524e6245c1ed84f3105647bc5f58dc3097206bc89680ff09a22d82089cd9315960c8c0898b61052a0daa089c113096a128422e814d23fa5a14100c2f90b1a049c97541138b4a044c20184b9040112d61ca891707b620cc434801f096912e669f87131bb912d63868dc8880b10141ed44a9867a2c6a191cde51b262b2c20f883310d20c8a096c3af0259117eb62956e88470e94211445d9ba633049fc8dc2884747f425a94ca80bb017414d8d92863b16f4921968527020304093814b05f1035672484da80ef16942f0924928b5017602e8d9301aa01dc6f2430781ee117203bcacb054201dc5cc8c6f0b920e7c0438cf880ef169418e818f08460c1c03b431d96c244b42d28beb1a7e1f6448340d59bca2b2c15080d5063a0d3c66096471a7d0c7606a82a107920a8c18e9607290242f41b78f971ace0ccc69f431d831e2b2c15186eb0dca1bbc18e91fd29965864a24431d8e6a00146b38cc118ba56d419c95ec81ab0a842d2845f06960d3c1a9832d01aa2c0c5798b1b063a2c9c1cf81cf0e1e2324154947a81ab0d3c1a983a50b7a490cb4c897727020014093816302e205b41c1937f00f2)) (q (ReplayFast.packedGroup 6 0x18160208157166d14ee6bf8b2d0b4259243e7888700b2177c388857b0ed114460ab8d1886b7169c0c085c72a5a02d4248960506b6144444141578082055c2768b550c0a0104095815709da2d5429d84f309da0cf491486190f9e20b4b3f835d077658fc14a8cf08c33169cb849649015e36bc6e6856d029e03aa29dc15705a713b469b4157825601040ab853b05a61862302c31f17bd0b4e2d3831f05a618145eb46198b4e0c7c5d484db110e22443e7883523b6008408d8ba10ada553ca8d453b8a760e3c19e86190c3e5384573461f8b8e20ac41991ef10d224ccae98ade8c332b745a685c9077a1684301c5630b1514ee58b8ad52d6e168458c41578a76169c30c84db110e1f3cb8480af2bba04ac0ab96490ada053c30180eb1b7d180e3e7964923ea48746f141578a76169c30c84db110e1f3cb8480af23ea04ac02081570ada053c69d856301d60a5430140eb8d7616ec91294d30c3613f426784cd01d652ca0abcd3b2812055a30cc53b1a6e373c302d6490ac62daa116d4090ac608b229dc53b0a2601045ae85a109b6224441a83e329aa2caa29dc0411641144e0208b548257010409597470a262a745408a2b154213a42e385e1110e1f3cb248aa28a2704ac2898ac309d22aca289c04102565d1c28985c9077a178444888352cfe397c51345138256293c29d80410256144c02096bf0bc6221c44887cf106a5924a6a86188a7701040958513150628fc2b385e3112220d401094d514fd144eba38a27144228b4518838f067a159c2e3858b077228a2235c88723ea14ea169c4bd09b504ae095804105a613b427a8d6f178e0c7c59d42d380820b4c020846b063e0ef45aa96b7297a16842b38b3c88d711ac2eb8041025618ac35a8ae70b4e075c44387cf2bba5c2428980af244a0a5407b86050ace1bbc2668f5d25ce4362289cbcf2c922e9a235c5d70e3a187c020812b08d65a9c0eb82950a2511aeb5385c92d6e178469b8dd908d62d52315d52f0a064382312c5a70b422cba302cbcd2d6e368a29ec43921ad0bce06e8cd6825714f4020812b05a735c42f188870f9e363c68c9649166d04aea6a812b00820a5416985550c0654bc37792252caa534c14a814f0d6a1754439961f05e64b942a985952dd50b4e2eb812b05a6140c377952e85a70104095814f07621ad431287bb05a6587c2c285950ef24b94b7586048c4b1894302c6050c05189691285bb2caa52ccb7582d7099d04ae2eb871d0256187e02686018f064402095c12b0aaa178c44391f50f9e0104b5381572bb254d43878d3a82af35146f1964916cd04ae38e85d7025635c40268783239904ae020814f2d4e06a412e85230bae187c28184970d6e0a543c181570bc647248428887112247d441a812b05ea001c3e288a30c0254d481d8cfa8c3f01042eb878302ae46d2169c14f0baa0b4c96841578ace055a301cb450c06189430f85e30bbe13cc2bd82ab169518a619a973d024235da30fc891106a221c3e786030c4a592430f8b148c0b159c302412bae7204aca9a967f163e0084684412b82562d6c0108d60825704acaec446b910e224441a846a8c4b2c8469695571999188e1ca839316cd185e30b8ac88c4313cc5e2461f877659fa30ccaa31466008454a461794722a3cb338ad08c23184430b843919c5185e86884531eed184685f90c5088e3dd2307c04b00aa05da302cd7319ce3674aab8b408c0736fc5ae8d8f2aae33ea238c471018600b22fcc3bd2cfd17ae56084e5157516662e496b48b2f037406f8cf085b7054c0a482da8b271aac30d89788a6b13cc29a458f8ac63362289c887112247d441a858f077640ec28983da8b1f2e5ca9a8b9c825721fc1ca870d2bd63412026d2c31a2e1c3468840418082164402682770e0601048f58abd0b462aa43ad81871586171c7268885111222448f78797106a163c52783bd24fa59fc53e8a8f241e2a6c19b8753053e297433e8ab30ada04aa2c7c0411586171c8f58abd0b463934448883515520134a4894c9151e0edcb3f42db81b648ea095c5bf0e2a04bc095801102a65744213809502f60b6c1a487328a1b171c561404d80821644020804d23d621ccb9296dd0a1904ae1d7812f055e04aa2a6c585272114362ef8887033f47d45548ad12a6a2b22026c5d70f0601040cf804d00f60abc06d94748223158c551404d809a175c3c1804123d604440cf414194922904a9a8a4c822315348658abd15920ffc559404d8ada04448f58041028217545fc91fd029e0134096850b0a1a153c05f8733038e0b6a0a0c1410b1e0d822c8c563159101365fc85850099163e5548ad112c62a3a1b0c5631491050638e85d70f062a248e641118ada10cc2eb87830082148ca3a80bf018a0444157814106c10b6e3048667082e12220cfc71d0b1d044600b819f21ae41e403780791f0a42ac33192a71182213c85e87a705b6044484d458f95124402238c471005916062d285a1158d09ae13581f28aff0ab439786c48af3361c0708ce08acb22dc2f145598e1a147a2a6c3af296a245229ec4f509da368a29dcd192916366229bccfb2a6a340a0acc4ed02b113ee2f194b90219134e26d8d8688e3119c95a431189ea13b42798d9a8617142c38042278ac636fa0dfc891106a59fa0a0c15309f504ae0d380db817e134a02cc5631afd01060958311077a) (ReplayFast.packedGroup 6 0xec2398c1cf18511cae406882d0c8d1c9e1e68f968e431ab438f471b86921c22367c3930d9d1c661cc96588e2f4ffca1989388bcb0d442f24709855a4f62382c7db2d450f9e1f384aa8e0304a4098802c8dfb14142ad82aa83870d0460d41c18382070c40f46f78dce51c22acc5050ab108ee282823a8de712442d787570d3602dcab193b710b20d9c40289108de30ffc7fb46e38a0a23aa36fc34107ad016e1dd805a8db7172ca4d46d5867e517a369c3a12a951b463c08fee86e30dc412b95848d9f592419d93508d9b001491190e70e8643ba365d183236611447de46c5ae3a21f448744738e3a43d2087c10f08e51b0e1e08729213d1afe2768dae8d7b0e8c71b46bb83d6421a35cc8c3288a2322272c3572a59035e27280d68d33095c34c46b187220e3c64143658e062502163c365058d1aae3948c2a84c7098c5dc43258b8a0c92354cabd195653046db4027804e178a353c5c71b0d1a7e32286490ee51a761c888d280ef13cc03b41f783ee092234cc3cb254918f6560863d14611a5e2e38bdc8d1f0e541c98ae48d1b59dc443468b8b4621a4414946a8d0f159c2ed45dd90ba177233fc5c7196919de0748db68c9b168c32646718ce23fba339cad128b629ca338c0b7271519be5f8945b171919b63308fee8cd313bc27284f31559198e5aa927d15cd198633080b5016e2bea330d4fd144918e62e386608a4b0e441ca8ca889af149426b40c9819218e22b2c0550ac919862d18e4c8cbb171432e44a5869e12921c4c557115905260a48388806300d401841d9877a0762254c0330951099e1c882668cbf0e4c49f465d8b42213232dc3bd11f117762d385dc87630ec435a877889bf0eec1de8b9e82b3056426f46598b4e0e4c2c546578b8e2f7a01fc3bb007d195641a81cc81af0f0c06b465399de556c639464d80ee516c34d857d27e900fe34d803e839b0eec0e646478722231231ec6c114d5135e26b8a9e8c77556c64141e783ce014c027890c8c7329f452780e9158500ce15080328c6b22048e14633874218c62e480868c5f0f1471b462d881a121a129c2530a9d18ae3888be48c53569c11f46058b064bd22bfc60d2469142e27684f51875094e2858732815b094c0564565a58e4ee43bc453d89da13cc69345138fc24fec193426b8b4e08662d08b5c8193086406e80c884332f7c0708b9e8427423c1098fa1041a44d2109c2171f29082eb06820b042657a2105d09304164292032c04b256d017e02f80650426086488641f383e609ac7d28215227511c684784710432082c8a04471a2b6083c89a406580ca44ca179ce1b21ce146486142e981c22f5a075c5c91c7e241a064c0df19ed010622d844f1f5100ce02080331551010602080c908e254bc019857f01d508b629e90f281d7363c59b822d1b31035e074859881930a540198aa90bae1e0c35a8739006603ac23885bb244a1c5438b856509fa15b4064851305e613b402c40c98ada13f415781890192035c995867305d22fe40e385950186133a2b2c0331ae200cc30285651ae511c601980410a4a1864238461f86b635f230cc5631b1d1596019829f186e02142b2460589da13d46b745658af215922bfc4ed1b0d144e07b815d202d11c62f18885110e1f3c4288d8f166e35f41ad8d8686f3539c0748aa085e703dc80a815d82ba0bcc5de415d81be03845c84033852a01040ae974706f2155423883790aaa01040ae803288e35c942ef829f1122297441a95cc88bf28bc1ff8a2c80675354b9c803286f303ac14f804102ba29741bc83490b220d048594379ae721644019d74714722b0c54d83930b8e00ca06bc3cd0afd03260a7854d29661adc27e95d1099e117c15783a901ae11c41bc80c888bf030c07a42e98ce6199c245415d852a05720ecc3b9177105760ae845f063e0e4c07583a90a2639c45cb95eb2b9a2e3c5b482ad068e07649e082e90e06046c8ed87d10f9e219444393a90a3715ec499451382ba117c2d3831f105a20cc3e7886310d25774b8484db015e144c35a8bd5244a1c0c28d8bd68a27117c2d3883310d2136c289453797ae54d45ee415d852a117c1c985a70c0a136c44888351ce2221c3e791db02365c2405795dd01d633bc35b85370eb6489438b871503120f6c1ee8619076e0cb40ae857f275514de1c985a709b6224441a8e71110e47d429b46199ce20f6c1ee83b9065a54acae681d91805181614a845f072614ec28986b507b620b441987cf10c621a4aee8db7244a1c0c6e785a72e1202bc28dc5631266178c2bd84e10a360ff426645138a76169c289453b877633da289cdcf047a376222fc0410a26117c5ae85a12d6e2b9a22fc51301d6010414a853b0eb62d742d084db112220d422f453bad4e136c44888350a75117e1ee83a9065a1814a2983cd08be1eea302c337165514ee58a903b16cd100e2d08b4c837316ec0dc41578ac62d32075c04101d6055c5408a2b15422a8c2e3812b2c91055e02080eb02ae100c51c853b110e1f3cb248ac88a77171c4998ac88a23158c519440381d62a3a0abca31157e2a1cb2487cf105a4ddc201967e81d714440ab804101d614ec59b85a709b6221c3e796491b1d14ee6bf8bbd165a59242e4812b8f9e221c49940eb8a22055c09580410a7618142d3839909b6221c3e791f52c9218a40cb80af243a15b40a780eb1b19))) (q (q (ReplayFast.packedGroup 6 0x39c07283370f9e003c0cb405780723332005c5a7077a1724442888723de1f3c8ec81af23b65c2408f811d001500e602b82a1007101de9028589025e061c1a783a3078a0ab40e9911c8073009401c8b9f0b9201dc6368a5f0ac6021c1ab94bd18d501de2e4839f010e29e403b8ceb225a06e4588410f8aba006202bc02500722e7c02b85c90aa5015e2c7802500722e7c2e485a50bbe221c8fa80571616502466c4057825e1d8402b8cd9019612a453a87c119a9018e031810f032900e60128039173e340c17d94910542066a01cc2fb004a2e7c6818ce1077a1724a48819b053e2c541a98c0e801f065401c800e86a70d0432c42fb8ac633ea0cdc5c90335015e5c885c900ad0b4e1d6877684271694240405799b2337c6338086804b009402b8ccd19c20f24aa4834f05460bec32e41b9a98233c20cdcb1514fa531463940898e6a0224685405780ae06e401282a11a31015e02b81b9151d015e3ce81b900ae066cba2877d01a61f24590419b83720b4c3ce95490032171402b81b9164252fc64140578f3a0f241d28057291e1df4712923b2c0e006c0b195f880af1e740dc819b0a7a108c1d2847106a65a64109829307f60fa402b43fb82ce05b4112405780ae0fec376908e88e30e94b9d82a30dde1bacb4c8213052611c2109cbf3183a522460b419b8f3a0e941e4803b037216f4b429243270203041c1857902964dfc03d807905a6552418383a504260d4c4bb81712d32066c60f83e907f7015c37683fa84270e94b9d82a30dde5a641098c1e8f933fbc05a80b318f11e760dc80251a311b5ea608d368d6b2c7ca628c808af3058424dd5f326fd056e03c815a850b4e244fe41b9804a126c0dc8285054615e230fc729153515e61e494812a9211f41a78a5d05f60a4c54d87350f910a161e494812a9211f41e4834f2a920a8c15082fb0e6a001413fc5c50aba531429841b995521b5c24d84a90b4e5cfc44388510f9e22141d481891b0e15e413f8d4d079a0ab41a4814d224e57ec9b494250cea366435a81b90c3e363a13fc7290f3a07b640a880706720a1413f81ec8daf1b5c24d47c7990a158ca6246d7992a1b5c6c3449b89360f24aa4948108fa1f1c151834f2a920f2417d829315f21cd459587c9867207ac6f847c7879248142c195ae89372cdca48912d155236646be8d8f09e6522424d8c95006600623e2c7291ab91f06279849a8d0f171c27486868f6f1ca46b647a5ae8a2aa23cec29f186d08f619b823c8cbb1cd40028cd30e5233fa329c55d0ac62d5a298ccc10e52322a062c5c716a900960128ccd004a29f40128531018a12a4a488b150aba38ac44888352b9a0a7c60740c5a92231cc0628b148a63009429884a90b8a340c2a9c395010e33ea298cc73018a2c5489686531a0503162d387b6804b00945478025018a14c459085530952523c13b811b0cb9154e06280250a622c841e9948f0236154c0e284af0cbb1c0c69b8d3b0b2b13b432e4553a47602bc2ea8873029e535406c81d1014a03d403d83b30d6631c4b2a8553027a153c2ca82230aaa5bac27094ba8a630e4c3d28e71095220cc2ae88691c5508f63948762818b00945478025018a224441a8530818b00941dd80c50b4a3512062c4db1a6a08f46974025804a03143ce94910f770eec2c8850d0f3d1e76019949107761ee41e98033038a17143ce8a388f730f4c28c479fae8e1e742bb8391144514662ae81c4804b009425480c529220eec28c85c50aba1e74b8b8341053e2be228cc5c5077615743ce837789da2d52012c0c5292209ac1dd802506ee1e742bb839116110dde2e3879e804b0eec2b18b5d0726479c33f80251959067e2b385631b4d03160628ad1072a0f4c1dd83db033e20b2178c7832c6503163dc92050b060eaca3a80af025e44b41dd83d30bae031481d891710621c0c3d9892d2b560ddc17887831b9e4f3c831851921950316902858323fa0eaca3a812f225a0f4c2eb95ab06ee1e0c3dd84a90066031405f82730e6a052c1788005036a41e4b5e93430f7f14b486b47bb87a658d415292bd06a2408485e80e1066e356a3dcc3bb0f7612a42e287b90b8a0eec2ae879d16cd1eee1dd8b0707b620b441987cf10d21eec2d2801f047a32b4a998b4c8f771eecb5384da8f7732cca668b528f7316941ca87b88f6b03843da47b98aba15da3dbd1e5298214ea3d5c86907111e962d3839323ce39c441988690f491e9e09794752a46031405f8583029606d4b2181748f4b136c63d47a3960e5a9c2bb47a18aae36fa3cfcb5523ce32d23cec5a712b51e66481881b0ea11e4e15483bf1bfd1e4619f90248e17423ca37870a8f1f0854811430982760c24b514147828e598a11dc5ab04751e263c48f8d22620854885478580821e123c6c36f0f191e2e1b781188f131e24107821b1f311e268a2820d1f9101063c480410d951e26224845508ae3eb23c3cfbd2dae110c7d84785ae6e3eea3bfc05508251d4e3a98b888ef3545495b477397121d4c5d7476f9f0e1dba3b8d7451b2d101640984048b5b0dbc49e44658b5a1c5c49c8505015e218423288268edf33a4620476998360aa461447679f0e31823acc1210e2221ac49c47558e220484b24923f28f11d4e0e78b7487df1cd41f78d6a801f047400741c3867a070a0f3c3b30b7e51940f347398a6641acb5147338e06) (ReplayFast.packedGroup 6 0x6561e581550d7a1462099c29b0f050466b98856314ba3004a5f8af081db22148f782c2809f158c5b94035855a07ec0188700805f057c08c807d0509001e2aa80430536001c0179491006a04dc02782d31f0a42f40698b45176a3fbc89b94af078203f454d404f8086155414d8007005e52443dd856d01da1bac3e5813303e6172432b40358086155414d8007005e52440ba811b0262013c1698f85217a2d145da85c90bbe221c44887cf106a00d435481950091013e0ba80430aaa0a6c003802f29220eb43dd856d01da1bac96787cb05ce04cc638804e81db125c0cf402f8bae1e0c7c290bd176a00bc0ba813701da084410e90ab03ab142c87940ed916644dc1e08c2a805f1724098812f2d4e177c443889123ea20d40178035843a085c8799389213500be61889a10d51001e2eb829b0d4609f41e582ad03f6001c1d680310e0205d40f8911d2ae258ac0aa8715263200bc2b88433006a3adc7c290bd248a09648558651118d00d637586ef090e10c492e903c8063063434c40078bae1e0c85e8f850d461c242aa804304fa5a9c003813702aa5c9c2b885df0866221c8fa8031186208441448217215643cc84d828d051e4b6cac4902121fa435c3038fee80635a9c2ef88870f9e22148f791d90c79001e85e8f851d6e0bd42aa82b70bae05d483c80ed071a0b941709101213618dc01a82170062075421987e30fd215c43e1881d0a46001c391834285872de46158a5d2c4a314a0fed6e90c0a4d62027c5e3009e0c44b7f4133912220d43e48d50823b51d489680232c6a057a08cd2cf2bde01f40af930f002a4e32076c2ad05860fe2030c11d154d013e2ef85e30b8e0c443348ab480932bac19b8aec80870a6c1e782b7009252448969475025e48142c180a123ee04dc95c92df009e04cca648325038a5ac42eb87831f0a418c865909b1cca53242eb85552baa15c42ef90bd0866221410b8345008621b403086e880930f3c3e082ad029a0fd41a481fb257e07f4a6491fd29961634076870102ea046417c8049260a0bba3ecc2e526c91f2e96795ef26324c9c30847c9aa7635ca3e3c56d013205ea3e0c29b079e53243ddc27f03891b163e38b228d8716841c4850526ad1aa65fb8bf500422ba20cfc19f0bc6221c3e78c0114ba533457c427f8e6a00143948b2b04fe2a6a33bc00520de14b48664673910e19c63e7863d95ce293ca568b8c8517171c5c142899d6e087410a821b217a42ac84d828b0511064e2d394c3032518ce99395e30cea153a317c2852bdd176699f88868aeb5c74362887d1086217a1c3c44123490a2614483868a1701f482541f38e0e177c2d38b3c80d707cc9c4806a832b0e742d38194892f175c285906514a5094e129854a8903095c95a43edaaa604ec8f78885282a5cfc2ba85d90d8509a61d1862e81af2b5ca628a40807f00fc15080d7007e0064a48877d2e8a0fb206bc03f0902009402b84970c6609a401985a301ae18f2095c5530d8253740958ac684d300cc02b8025092e168c06b82fb14d6015c2d18025092e0beca3a80af006604bc31983c303060d3c1d1824d15a219cc3ab839f0d3609a231ec5a305f618f2319c033092e52442e485a305f6168c5398591147216eea6194dc892f00cc24b858f110e47d43374497892e52443be803301a6163c44387cf0ce228f22c7c5a303ae13ccb9283610bbd120602b8481007e163c2dd80330b9232ac6df83f11b8d16ee01994910d522d2a2c7d12d2e8a00ccb53858f0b76164429b84ed094d16ee1e196b329ce03a43dd8633157d163eb5385c90aa6129cb5984ed02ad154e51b8553146506b603181ac8aa70fc45114481807e00942404525a8162f3a00bc01702f912062408bd4837752445e981bb010e2f3a240d12d0a4a12020f0d5b5298a1c340f04481ae8a00cc5268481171514960198b8d073e195c0438be689032b94a608bdc84d3230c465881f10020a9cadd826886a7158c391403f807e120402b83530a4a12a42d180d70aa6055c46f8563195915e61e185c90f3d149625494910b46035c17d8abf0ac6163a1a9c03f0902015c1a9852500ae2d1411383c30cee539a292c4a90b92524429288dd0a7b2aec0438ab6895b0e842e494e7226e177c42e806289030d4c02b803f2e06186424042fb89e6129a08eca6507e22a8a01fc02500ae0d4c08e82fb095a12a401f8b8c895b0d4c0128bd485f72fc4a4884ad05f50d4e1a981c486f30934a3640eb89ea03aa1a9c37906a6015c29e84a9225a15e42dd47bb81d2037456047a38ac632ea3cec56314d916ee1e185c90f45163e1e1858f01ce52f42c0458f8b925acca5896ab01d22afc0438ac08a7b16ec902826b0a7a12a42bcc53724fa47bc41581cd0ac632f229ed6b30a79154e2e485df112220d40e694b101d232d229ec0330f7514de2b18dce86f30d4c02b83c31b1e16842b18378898336146bf83f1191912061e18379ad660de21a9c057004a0d4a211c5a50b4e2b921a9d12d06a6108c5e144718ac62e12211c19b05f50fee416883323ea21a40a084c10a6d0d4e5e1949103a6524417dc3bb0cae2b9c5f383930ac615da0e9c5a70b422b7a0dcc5a117cd066e2d285a117c9065e1098b52823b00945e140e78b4a16846e640e58e0e373a007c39111b9002e1c985a7077a17242b18933001652c42c59137110e)) (q (ReplayFast.packedGroup 6 0x148c0ed810f1c5644dc443813b23ea2a64a048a94805f157401741978b4e063c15b8007007e148c01281d3031e0adc003803f0a4600e40cb81e10a3215e455441e18b4e1464b5941db8b4e07562ae96b2832f07540cb82b7000e00e41e183490b4e00fc291855d2e7e44dc44381370f9e25fc11f971b0cea046c98281f083ab0adc00380390b4e00fc29180e72d6629ca0cbc5a7031e0adc003803f0a46009401c819703a75bc43398e2a832f169c2e283c300c60fb42ae94c529ce03a454940638786148c07396b3226e04ec53140318f9e47bc3ab8183035e0704031400387560d440188003223900c61a883ab055a550c01881fb03b600b20abc17f02ea1554b7240078532001a099d4bd1b9d04ae53996b7196904a62d285a11975039e2ae84a080b30a6c59b4049813605f2021c5c9098100be2e485df110e060c3ab83a1010e1704256400b970a2b4c5c583a10516021a003c049005e52442c8829b00925d1c003802f0eb60eb402c804304fa04a42e485df112220d407385230256002c4d08a2a8017148c2e485df112220d413e800b00422aa2005ca91152a236c005412b94ca288c53688d50015039eba385c90bbe224441a888523de2b2c073955313422a42094c0490086293a024c02f2922012208cc6e70dde5172024c29b00920464003802f0eb60eb402c856302520f040958625032a35fa095c007005e1d6c1d68059009204642b181290b920c7c19b895101be055a094c133063e2c92024c02f29220a6c08c85c902525314003802f0eb60eb402c8049043a3e241e094bd165904a608c8b090b920c7cb794119800e00bc3ad83ad00b2010c14d81d3176a2e345e1873b15cd0126024834106723e22073c1c503aa039c088ce2b07122c02073c5c9110a22448f788352aa61aa41a08f8880b30ab41a48110809f136c5c1402f8536013c0178618809f00bc021804f053601842e48a40809f00bc003804f00b2035c14d81191a9630d419c80e68233013c2e485a50bbe221c8fa888523de001c02c80d7005e04a426040d7825e0eac15683492c5d0166017804f0b92016414d80d6822300d4b1740d7966a53146494059809e1724b5385df110e47d4017829b00b101ae17580030069016602c94c52e6a1c345974059991e502457f404f805e001c0418043009e01ac02c829b295501ae0978bc1225a5d745e980af09e613ea02cc04305362efc1f88b7c809f010c0278ae517161a5ca62404f805e010c14d8bbf16fa591456b402f8086013c02c802f149e0ef42e496ab07a6001c3ce96bf0b025d5c1ed882b23de06bc06c8519055e071cb16853d11a217aa02cc059005e013c09783ab000e157400c82af00d6167c2d285a12d62069c1c18567012a3692035c2af0b920ef40ca806b0f460e444d09757105613d48f781af01b214d4b1681c71b4101ae72e912d0a69016601783d30086013c8968284805f00bc02795c704260464391834100d500be027812f07560f4c003804300b20f4c0174059865a2ed4156962e809f001c02c80d7009e1ee415783bd0b925d1c58385530f3a5afc09581c70a7a0f6c415882d23de1f3c0d7970901b202bc24040d780b22c1c02783bd063e0f6c41591ef2ba6055a027c0590086108c1e9804f068207ca02ccb0700b25d1c391804314760d041ee88332e4a0c6202cc05900862b9c5f881e1171901661de831f297a065a003c007069e0964144811101ae001c1a7834903de0964144813307825244312819500b10a26003834f04b22aa4003834f03de524412c80d70b925bcc59b425981ae17240f79491000e0d241a7832d077a08742aa82590f3a0e441ec865b105a04dc3e781770236476c288425981ae07bca48831f0432001c196834f069207bca4880d7043a0c7c12c421d877a17243cf85c9077a1964a5e84030cb2177c2c58891072220d4354953b15f9035e0f79491000e0d3c196804303a607cc06b821d07ba52aa10ec0432922074c338882c83df001c1a4834f065a010c0f78555043a04bc902912d02ee167c09b8285051204cc26b86fe8513172432d839507221e8a142d6af2d72141c238955b06c1087610e85c903de001c1a4834f065a5a9c1428133078201840ca84c0850b5a9c2e48555160e5b9c32d882d026e1f3c0bb811b23b6154c12cd6b702ad08760f78007069e0cb4021842303e75cbc28384710e760d820f7c1ef000e0d241a7832d01cd07be003834f065a010c0f79475225a02bc0178bc116fa29045dd84f30c9907be003834f00860cb406b94ab008600ba0eac5c501ae075431285df110a47bcaa98d470d8a2a420eac5c5077a07541ee865910661eac59240d783a6177c448883507ba035c5be41d58d42554a0cac4ed01be1662099c5631a8d039e07385c90bbe221444391ef23ea04642608061025352f4b1283571a8e502c6a541198b9207ba076c13b0cb5039eb7b85810c3a039a035c39117fd00be1fd83dc800f010c2eb800702fa05fc094813101da01ac099875b075a00d401781530c5e4c3c304866b2b2a4b3a035c0ed000e05fc098817d21d63e1485e806b032a08740ea40ed800e05fc02181f30eb60eb401a829b02fe04bc47e80ed009e046452e84ed02ae0c7c02c4211a64e4c3c335848a81db5cc407685de83e7010c003817f025e175c09990eb023229740cfc4ed0a6d) (q (ReplayFast.packedGroup 6 0x168402741b9821e039402c8885112220d45c691ef077a574c07280072cfe31ea072c1b9021e268441591ef0b9220cc43495d30a6e0392087c1b9000e075c56485c9021d075e4488835077a59fc54741d393de0e220dcc059000e293c0eb81d3000e016432b8bb3037212f42f041d783ae13b45ef41d78b42075c44884bb1765074e2768bd6839b1c4ca0c92910a4106ee1e18ce0834b168c17d419f926631f2095c00716f653045d440fb81f62cdc5548d872982325207dc05901f6169c0cf812b1719067e07d819f063e001c0d280c51591069618f8a8e833f03ec02c819f29822f7a0cfc059149d03ee58480fb1472268441591ef2ba62d520cdc0591719055e2e4895881db0cbc07640fb80b22b9a074c4df2cfd035e0038c8280b71c448e04059833e01640ab802501ae378c6e78cfb0b4a171c27680fb00b603a202cc059247602bca47811b02ae009406b8cfb034a0c1c07494d5033506960cf80d700b2373c0ab8cfb01c213b491d80af0aba52ea0cfc0d71591061627986be82af035c02c803b000e04a45648de3197a373c9fc8dbe825300ec1e781890eb6523c2df81850766049cac2825707160ad4257403bad0a00ec0a2840b029500ee1e782f9036e049c01d858d0f15035e02c80d70252055caa48873135635f45548c9519c20744a448d9882af04a406b8059060e17142ab8157004a067c2d0815903b6176c01488871b322b446638dc70ffa0e5c12680b704ca073c1518c62833f016406b8129060e523c08d8157004a155c2e285a102b2065c2ed41578a0a155c2e285a102b2176c44288870ffa218c0ab819f005236645688cc71b8e376414b8397016e124463181cf04ca0d9c1b486da833f001c6418d371a5a0bdc6a24157a91e046c28f8703095d04a606b8059000e1ac4094830710e653244d594d501b207441db802502ae0f6c416883123ea1ecc0ac81092832331c05b8dc682af0694568412987a6035c2d08059000e175c2e285570a0a055c094819f0e3a1e0c3889100833f155c2d085c502b2176c4438863291e046c0ee41578aae17142d0802502ae067a0d2ca7d05762a6a0cfc5570b8a16840f4415783a2532cb9c81e0825305640038a8f190634dc69681cd0de606146a240d78b42016400385bd02ae035c29195492992535409486190d4e2aa464a8d8706da3534388839709da068c15483330bb6046c34640d782ae01642de85a1000e0c1c19296ef0a0a07bc012819f034a035c9c0811b0d1237640ee84ed1171069656881f11551067e00381ef004a1684a47811b0f4a067c44385db09da5d146c3419f90c607720abc0590b7a168400385d707a606eca6489ab29aa0db41db80250346069408d80af02ae1c743c181d3033e44042e387131bb1074e5688a9b0e2613420abc1d3033e171c33f8cf702ae35720cfc0070d6207840cf927283a729cc53e8157153506ee02c85a1060e0c94b7781bb004a074c08d948f03d3076c1dd81e083a707a41dd81d30a7507a600386b10b420cf40ee885707ad074e53e87110b2906ee02c96ef064a0f4cb4285a1000e175c0f481bb0e3a1e0c0e681d30e2644020f8d38102361a220f7c31d03d22aa468c80d79b32035c6c341e1800e1ac42bb41db94fa33dc06b8d0283a7001c35896e11ad9073600386b12dc2342a0ddd1fd029a08020cdccbd02ae358a0cbd35503b9055e126838f065e1cac323837b105a1c0c3fe957b12f10316b2487cf110e158c28d82aa80c31c440304059818a01640ab8cbd2982373a0abc059159103165ae805980b2031400380630f9e221c1c481292cce16840cb81c51bce11f40ab83a71f25065eaa484d31551055e00380630f9e221c1c484b91acd04a668c95491a7d031602c83930b42001c03180c50f9e221c09484db083a32d2094c50d021f164438340c5800e2a3c36b8c8280c75924547953d1905016602c8007018a2cdcaa4865300c609fc5b0405980b2043c1dd8b1482230ddc51c40598b4226ac3298059000e2c844d58325097a177a087c025071e03142d0833d0c05018e03183a70efa3e4a074cd8f2a923772073c7291655035e276802880c728e45908b6706ee00a2030c3330ea100e62ab8694801f0dfc348400b87221b7a003c2b7000e009401f85c50016039c0078039225a066c29196f10bbe221c8fa866f037500e656f8ad307e22b92007c0d701ce0adc003803f0b8a148c01c800f021e0182007c1292dee003c2c04061856e001c01c803f01ae018c1a482ad01ce002c2e285df2d6622442a98061106a50ac0e68703129e29c206bc2b701ce0444003803f01d2035a088d5c72d4d03a6291810e81af0adc1a7800700720f0c073800b007e171429185d729ce5acc89b80e90aa604dc09d812f094a055c2b8809b01ae2a4a031c5c500c6168408883ed152a003c6a3411187da321a031c3c30b8a44dc2ef96b300c604ec44886551521039e003800b2922086415b803f0072148c32985c5004a177c44291ef0cc5002e0c782b7000e00fc2e28523004a065c07396f100160e74a628a49010e2932005c2b7000e009400540e7832e169c15b8007007e171429180390786074c156834901ce04440878e2b226e221c44881370f9e20d4b8d81cd023601841d18628822309c4ab040e78b4e063c29180e702225acc4438a6d292a29c20e9c3c30b4e) (ReplayFast.packedGroup 6 0x48ec151829b28ba4f947c981152c6a09bc0ff838b076e59542b18a732d6642ac0028c65226d017601380d7018a009c584403987320862014c19b004f001c00f8027005200e469d871d05460e9400396990057378c015895e807300e400f8029004e016400381e70efa5d14151829b03a22f9c84d902101ba015c0e78c0a8053009c00f8059000e00a401c805d00be53046e696471a5d017eb538b1916b603545a6405dae8a17245ae8185297d00e60138ac8805300a4524402b9a76073c62c402995be53045eb402780b2001c013802b0e3a00a401c856d00b900e66a2839f0c622eca014c02b003e016400c802900720e7c2e280868073155c2d08bf12d660a6c6814029803e017c01580190aae1714003871d0b4201640348a8f007200a408d93810b7a023c0c181571579023e01c811b270216f4a0c88c910ca230c2ab85c500521c4c28285a1148a1a6c0eb81f10dca3d52034c3a50e3a29345468a890372080454c8209039e0cfc1a596992225017e015801900be01a40e985c50aae084a034c0190b8a155ca628b6680bf1714003805f00d200e40908a3880d3031451b405f87e22a32015c5a1003e0164003875b074e1df4ba2802b030e079ca47923b05460a6c71293e51f26074408d80af2c6a07fc05380a9022a0e2c1db805f00d2426c810819501ba015c0e78c0880d3061c9f285bf000e5174356871f0df6170c38186931766158c5ea84f328ce1a2c443881110a251e48f68b7080bf1d6c0c3923b0efa389405383a727ca523c7c9811507160a8c1f0877d00fe017c52e402b80d2023c2b1802b072e007cba280d30efa168410c96b3053619b4587408f80d200ac1cb8563043228e2034c01f2e8a034c3be805900d244447f74069804e00ac00f974501a61df402c8a21220a0d847fe87170ada2b2a015c01f2e8a168402c8007005601a42b196b30536015a034c56303c100ae0038a3f02562b52013c5a1003e0164047802b004e158c5e685c92d6624cc44391f5160a0a6c67240278056007c01383a5000e079c91d877d05465d1414d945d27ca3e4c84d96350d5a534c0ff868500d23112015c08f0b42001c2b084f501d61c7407685c90bb6221c8fa8b051a8a1c4401540ed800e03ac04784f5003e009c02c80fb0e2203b408d93812eba16f405781bf0afa2fc4a518bd4837f15842d085db0052221c0f48bd281db15840768bf081f716845d8839f281623344348687175103b626a802881d7023c27a8561003e009c2d0948f2476046c05780fb01da172407585db11161ecca5b82a32e8a0a6c60340ed803e009ca47811b247602bc07d8059000e0a8cba28ba7037e2dba047cab30ac60164003808f043a03b42e481f309d22b0a100c2a314b507ce0148ad081db16845468a892e6a23344348687150d023e00f8027000e523c91d811b015e03ec1519745150a06fc52a40278ac60164003820103e6009ca3b80ed0b9253140438b3e804f07cc10085a109ea009c04785c9042600a45b34213800e0fc435a408f80b2001c5728ad5011e2b720f9c20100b2001c0f98213073a08742e48219010e2a3210eca3f149a023c5234213800e289c51b808f146108062d0801f00b2001c10981f32e8a0804a6280270b921882100d74515b20a6c10041f38b4228b45218a83073a07ca109c01f0b4201643be974501a6087410984f5004e089c27a85a10b92176c4438027000e2c845a58711016e07a2113d1110de22b6a109c01f2e8a1df402c80070bae07841cb82130432117c51784ef0a06462210ed7450efa1a7c20742198b4207ce09081f2842728848828a45024203ea0f0c1e1144d03b60768ba484032c34b8984a683c328fc0f08a84802f005c0bf41f780f208420f9c5c90bb2177a0abc50502ad07c63ab870d0a0a3d1424c4157a8b6230c3ab906902ad07be2998d0a83c317242d185ba81db2b645e596671791007e076801f1929075e38885a30eae522c35c8028803f03b430c80ed1b1e075c003805901da007cb8194ab155202dc2ef8887101a1ff45e182fb03c107a61ff955883c33464670871103bb0a6461b81db867e02c20ebc01f01da35f20dfc711067e19f4202947883731c44199879881db07740dc85c901da168c0eb81db077a06fa0ebc5a3037203b40eb41dd83720ef4076801f000e29a463c967f105647bcab38ca283b718e42f084f314d5075e0038a612d6e31ea0dcc19b01db06e42e480ed0b46007c00381d70bf220cc43481590bc1075e34e8a8e8373001c02c80ed176659cc41988690b1d067e163826480170b241ae800a82af0b8ca2d40fb8b4613bc1ff856101f6221c2ed857d0af60c3a07dc85110c6238a076c0fb0b92007c003819f01da1684b7f833d02ae2542076c007033e089c076419f872234a42d0835282af037c6d740fb803e01645ea40e587ca0392027c5c5009d03b61c883bd02ad03961dc9742809f15744ac40439a8a03b46b6401f809e32540038059009e2aa4072846b003e5bdc26d8042803f2f0400f8bbc81cb016402794ab01ca24cc6c740e5809e361c0278d8f0b42001c07d805915520394a55888523de56fc6708d19072e221c40683b318e21c0c0ca835d05321b5461b410f869a07da072c0591786013e07281b900b2043c02785c9033e20ac8f795d3126632b20cfc5c90bf2001c0cf404f970a))))) (q (q (q (ReplayFast.packedGroup 6 0x50149f685230e260a8c1509699022217f427f85010dda58d4210926f224a07fc2ba8789180a013c61141118a0a046c2aa868881db148c39a82b70ec21c7430f8ac901ee1c4c064904c809b2f0c670802315521d8415b804d0e3a037407b901c807300cc00382b700460a843b0966b00722e6c5258be3171209343b58bd10b7a039c9c0403980460a8406280ed054600e203bc00700ed042e00380df01ba33d2076c007056e1d8438e966b074a0e6c1e2834b05465a6407688c3283232e46218c5481db001c2e681830eae47bc40380bb1f2203740d881370506207c1268cc481d7001cb1c40e9a80a039e08d80e38a0a156c34440d58ab6023a065c00710fe50642d78dba8047008c68180cb004602ee0038d008047008c05d80d5071e0cf45f883bb2a0e558206acad1017702ec065c5b900460f4c15b818707661deca0e923b27ca517413786430e3e017c1e880f707a60cf40649011069a0a9205dc023018a001c5f783bb071e02ea062c007159d02eeab091ef10565932055c5cd11b900fe06f803e80ef1cc464440598ef63902011c007004601641d2974515a237a45f88d031bc603743c08f930e7235b202ccd99000e008c1d98d9727d203041f940579ad2013e06e8738807f141427385a91c7602aa013c0071bad008e00380230b9603dc01f83a5004e37a45f88dc71bc603243c08183092216a42828e4f1f26208c3828d6c804f0e9407b82b70a4648eca4794d9024e1df415182371f26077cb1a815f019240cc805804f0276009a027cc8b039e30aa01fcd9901ee48ec05780330ef651743498aa91786363c6be80c90a0a16a42738e4f015500ce0038d96804700cc6c38dd9074a148c91d877d03a2008cb1a8f9302be03245ef8d5d0276402a01cc007159e2fbc68092a118c235ac06e80ba806700cc11b8dd880673614017c007283a365a014c0071b05009604c817c800f009414a8006804b0824019802f0052009467d85a103a60e242828557030a340a019c02f0052009467d81b5162900be0148025005e084c003402f805e00e40038033095200a4012804f0b4e044446b4033800e12a42e28029004a00cc01f974516ce378c6ec855709da080201fc0070952366411c81b8807300bc0148025168a001c254804f005e09ac0148025056e001c25485c5006600e414e803f029a0d2c39394cb02b20ac406c961f021604d4ae2403f8052001c25480250b8a09ac10c96ef0e6a177c002888701ce1f3c1cc952d025500e62e28b371b1e5bd40908557032500ce01480251592031451c402f805e00a4012821904c20c1a017c029005e47ac02c402f8052009410c851d060e013c28e8219060e17140ac85e1110e218c01782a1000d00be10c83070a3a36646c785bf291e001c2ab850502361ccc28f4029805e00a45cf402f805e00a400384a90ec2157413082a101d500be00384a90b8a00bc0148a4f15ce2fc42d3803317aa5d145e1855d09be256a019c5a70b8a13cc2f08885110e1f3c4288be706b62f7a017c02917ce001c01984a900520e244488835005e074c81d8bb3178601dc131402f800e00a45f882371786573414f8b78805300a401c802f02ae2c52017c02f005200e4b5396b3007e5a9cb5989070fb61f3c5ae94cd197a00ccb77403f8aae0822017c0290072185c53e8a3915a20adc01f83c3005d00e60148039043a086400c96b10196015c68181d319f5032e0d287a12d6500e60148219003216045648a7d15a2001c0e983890aae0f0c1d78a8f110e44dc09791f502762a6c03b82ed06ca2aa2014c0290072038c003826b2e8a01a425480332dde5acc02b8b1501da338201cc0292e8a1acc4bc8703000e01a425480330196046c11f8ac92dde04ca014c0d5000e12a407180e900ae00a401c8cfa81d3001c2548b4503a9038e00384a915920e244488835053e2974ae682a1155103562df8007046e0ec43818219060e172428e96ef0bbe224441a80d52d66065a06ac5c90a3a0864b7785df112220d41838069226e04e4a73818f15922af455488f314fa035411380e901c6100400487bd0245065e02b80e919c24e0467d811b032d07c60f88a488073155c01c423f8b42089e1c485050aae1e5210ed1eb000d065e2d081971265051e1a6814701b60544a5342198066001a109c261095108262548006805f169401742018bba59220dccb370372363a0f9c0e716c1069e96593f3034d07c61748b9683d3478416e41e1871e0cec1ea41d7871e0cec46241cd871e22f20d0d2cb27e606820dfd4d325b906ee154824d039e07ac1988ebd104106e62ab896a804f009c5c641b58a0a157415541b38e5235320cdd26f210201ec0d94195829606d2027c38f009d0616443948f10c622a20abc05719f6599c681412bac9236fa07dcce1077e3532027c3bb009d03b61cc85a7009d00c6018882c81d72ecc07585c5007d03ae5e18bf109be132a05dc2a9066202ea06bc5ab039900d61a4803481ab155c36140bb87820c22053c3990eb1023e2d58558800704bc0014087877e0de2020c555008101a61de81ba80cf015c665403f856e00fa02fc75d017501761c7806680532d2c0d28b14804f073c5bc401f838e47ec0164007804e32f401380290b92001c06b8933110e47d4a0c8cc6800f00a42d08027003e001c3ad83a70efa5d1402e8187291e) (ReplayFast.packedGroup 6 0x61c1d9948f29b24f94a2e81270c861c7c159847f04a2095c1b8802d08ee05c40fd402b822200ac011805f0086018419e80e3067a047422e803b01d20ee411e8cbd0eca36fa074cc8b01d2356208ecbb9047a2f9a071c61f0ec62b22030c08f0046038c6b680611bc5038e18a812a8087017c01580e300860ef419e830d242e358a071c05f067a0e3c291808f00561cd4a0e923b00b21decb1a93e529a6497c3bd85cd000a1efc32d405f805606cc29182ce805704a40968023011e0f2c02f871d00561c3c19e94170b722f9c071953502362324465927b0346203c40080af075e2e340ed811d16f100ae1de8023011e0f2c02f871d025a0cf42dc921703c60d3414a8cbd034200aa096c023011e0f2c02f941717e20cf4011808f0796017c2e68ad1049e3762094c08f025a1c3c1cd80230b7204a46c78c9501c6502c08d88c9119649ec4078801015e0772096c023011e0f2c6cc805f8b72061c1d9941d00b21dec1b8805f27ca1c84a2e4043871e1734021412b97722f9c030c06128620f8a094c3af0346046c0718d8e824717340c18757047504761a690b8811f044c04781118536008a082c0071bd103c60038c6081af001c5f7408f811e1c3c01180d70066023c0628299067a00ec14a8007073603c43a98be3184e50641ae923681e3001c2e683bd049e309c6e540d7811e1c3c00380c50066023c06b80e7067a3714074c69b016e099ca2d40e7800e331206bc007004600cc047845d2d3a0cf461c85af1b89002e19e81cf0015023e0038023011e11740948de8811f001c062804f1b2e2fbc662833d2d3a54fc02dc82b23de574c6eb404f852a008e011804f29263334026c04f2926008c0268a8f037a524c07383a50f023e4a026c04f2926008c02d9417009a023c69d823d1a150136011804f00b6524c6a2804f29260132047c04f0046023a02dc0d7009e524c011805b01cf2eccab087dd10e207bc69d40d7809e008c02d808f01ae013ca49802317661ac405540d7809e008c8f480af01e205448f5949317660eec2e680dd2ac2399c4a887df065a1ecc082808302fa15bc69684f11a49023ea498d1880b7013ca498023151d015e2ad9291011d013e0038023009e019c0768a7a809f001c011804f00ae016c1e48113225a51d49029481069e160c3d392c505461baca3f92df080e1d9a02dc5230046013c02b873501d6035c3b08783022644b4065803301ce016c152835105fd039e00392050b0651d409680bf053e0654a3f92a12295032e0038aa501962b1206bc007004603a202bc00723fa160c9028d42809f001c01180d701ce013ca3a834f225a04bc02b85230e6a03ac06282a1023a56b425281750ae2016c04d968d2012313c5ba404f800e013c69c40e7805e039a02bc0070222013ca488bed00ae2b3206bc0070046035c15082a30e36350a06bc0230246001c01180d703220312091c00701d303a4089c0071a85039e00380e70223001c69c94911bbd03a607480ed800e0642074d4911599039e06b819101cb001c56240d7800e34540038395151602ac5d7404f800e2a2c683804f175d00e60038d9529223452017c039005d032e003823d152d00e60038191149623fc54b402f800e341c47f8bae804703940738023005e00e4a0b80d70236032a073c023007206f46c780e5804600e401780e701af16e42e9927b0226068a065c39b0e1e03946b1405d800e35aa02dc0071aae52246444039800e00bc011852300720fbc00391fd0b060f4c3b08783056e1c74b35805b054a0d34264405b800e0adc1d7829f0346070c08d805d23d6032a01cc007005e1d8401182b70a4600cc38e966b00721cd407582a305264a848a44039800e0e9415b814d29960d2c7c991fd05460a8437286eb0dde08942c1969902364904ac1849b269e18140be878907fa155406b8c54805f00bc6818023007206f4a0b802f291e046c670838f19f6334c38880e48073001c680802f804600bca0b85d3007203b407484ff083e0adc38e85230e6a35b46ec8dad1bc61ca4275805a81d3008c01780e901da04441dd838f282e148c39a8cc71ada371c394824d055237642e58491056e1c746f185050e2216a47a78f5126b904462dc9417075e068c15b871d0a461cd46b68de3067a1ca42ad8711239605c48b740ed80460adc02640e9805e008c0de82b71b3201362dc85d3030e48eca6c877b283a097c9f284b128b900be003802f1bd2001c01183d3071e0adc29180e9009a03acb0e88c5105e1e5c00394271bc10136a47811b24760ecc3ad838f056e061c1e6814d299657e403c81d10d6631c41ef870329a6441c982838b064e0a9c196804c81d3001ca47811b0b7e0e3c15b852307621c0ca6980e5260a35ac00385bf07621c0ca6c923b017e052ca47812701b6046c1c782b7079a056c0a3832b03860a9c026c2cb118900be01180071bd2001c0178771291e0ecc2df958300660f243be83ea805f16fc70c802e8073008c06285d30b722b441d9948f00b2507413d9583097d008e02680390046137c19e8c2717cd01362e6803909be008c1cd833d009a237490b8cfa809b008c01c84df067a309c564403981da2f9c011804d01d200e2076c039009a0e943c08f93056e008c3b0871d01ee03b408885970e1e0c8a088c023009a00e41d287811f2603b415b87610e3a)) (q (ReplayFast.packedGroup 6 0x3d7a14bc21b0f1d0a3e145843f1f850a2e142828908aa10f47da428988b2115c1c342858f0e5b5c22d844523390a0e2368ff0850316149c34037806e105213fc4412b8509de1b6849284df09bc4be8737078d09c63558c5c84df25f4137844d086a3ed2137cfad088245e2135c5871b3d099e2c392d884c71534a4642618772239a12fc5d10ad60c0a0d6c5cd035906ce0d98d9284b30ef4acd406b855a01aca2542518ba21e042da82c0849f0a6c05d423f825608940a6423b806a44720cfc7d30fa22004407819e84730e94b4c9089022a1c740fd9096846f3e4c1a5836f0e4d089e33080b3161d061e2828b05248e14ba08ac3a50b7e1df492886a50eea1d6c0c3834b2476523c08a910707c20e2a112d5490447000c183421d8066086419e8112843303b4062421388f6012c20a4209a1c614a48684007800e1da2100c00707dd07f6003964083f7001cb3541f9800e2b8a0f7c0072cbd078e0038b9a83bb001c5b141db800e36ca0eac0071571074e0038cd083a3001c59441c3800e341a0dec0071aad06e60038d48836b001c6af41b1800e362a0d2c0071bc1068e0038bae8343001c6bd4197800e31fa0cac0071a55064e0038d148323001c6a04185800e32220bac0071985057e0038cb082b7001c6534159800e32420abc0071835054e0038c0c82a3001c5fe414d800e2dd20a5c007185105260038c32828f001c62f413d800e2cca09dc007169104e60038b1c8267001c5ac412f800e28d2096c00718a904ae0038af48253001c6254127800e2d4208ec00719d904460038b12821b001c66e40e9800e2f6a072c0071a65038e0038bec81b7001c6e240d18e3a0c2a060c5b9240a00ba05fc5690ba208ba05ec75d0ebe033a054c0a915d202dc57740a9816602d45fd409f80ea10ba049c52b07ee0012047c00716c900c690b83bd0b660e4c944865b006220aa044c341105a4a22040c6b3013e181416b944880f701ec5d5870d176101ee387862a8087173c127402f805e010a036c06d0c6a22048b4874723a101b6381888f110247143a6916a80b3000c18380430ba215ac13d4043800e010cb35871d00b24402021c04300da0166375804380b2010c003966b2cf501663c180438056000c18385bf0766523c91d80c1008605c40b1805927ca534c30d80d080b3523c021816d02e20304111804f0dde0102021c0c1291e000c183805927ca5174321804302de058405f40598182088ca478127005648ec1d98003060e0164a6a8873029e07443598c710706595403d86ef03f9016600380c1044648ec05794d90056079c1d980430106020402c809d01ca01d4b1a969d18e202f40474081a4765364a4781270086024c01680a902c205bc06085bf0eb6000c1838081011212bca69842c8113153cb2a84ae8103000c183818701024c549b3832681031bbc26c804e8087001c06082230056079c0018307008605f40a981550292587404080db0a060222040c249095e0a64a6992668087000c183802b291e049c060822329b2079c91d85bf0eb6061c021805901b633a49df80a9005a02047c380f081b7001c9678c408087001c11181e72476092406d83830fc2013c0fc804281b748ec1d985bf0eb6061cac280a9277e184402740c1a476523c00183070ada0304a2e956b01b605b4373848c81b70304001830701c6026c02c90bc8183000c183856d291e049c91d80c102da036c213838329a21bbc24640c1800e10cc91d80af291e049ca6c802b03ce000c18384dd01820294a68887301c6020c04d805901ca5a74257808f80b21c0c3b6800700b642dc84490ad07b20284415882d106247bc04787b32ba613dc08640e581624222071d23b29b2523c09384dd015215b42df875b030e05f42a080db89160d6424440d181a239042a7963524d501063c2804101b61b2c226918a81b71164b8840cb800e34543888d8a817f534c38f86f9085a153a058c0071922508c68a40a1800e1dca047c007101a1ff45458a6f01622962044c7850082458c229915080b7001cb414059800e070c68a833f1865013e0038daa80875874674403f807e315c3878c18807f1c343888c1c80570a8401540398d92033a015c02b005f16e40018073060d00ae0158033018a11740038bef000e350c003805b0bf100ae003802b0e3a59ac300402ba47602fc2c98003060e47ac0628033092a00bc01580d6805f001c13b948f024e48ec06d91eb29a20b6c2df818729aa1754439961d2caa1bec03d807900de153c09e871f02e20df4325829f0edd00ae4b8802f23de20ac015402f800e574cadf8cf48057001c2fc8d428007008c14d80070056524c011804f000600bc0c880ca805f001c017802b00460f3c90280a1026e013c001803f29260adc01c8d69198637546ef872907720cdc1c885cb28a20af41eb402f800e00aca4981910056524c0278023005e000e001871a805f0adc01780e4807f5244015c023053600ac011803f0076038c0218bb31a8a0ef4ac38d3a8087023c02c803f8056013c01f8043011102462b7896c81132a3c6a2863b1a59010e011808f0056148c3bd8043011100fe027802b012200ac540804f18ea343405b8023011e0c543bd81d117463444a2e8d0f0d2600fa071c02b1a3102465408d171a1a343c9fc8c7480c3174c140405f8ade0242021c3cb0b72) (q (ReplayFast.packedGroup 6 0x4acc02d805105360034262803f004613f41e782d5299e5a54063405b80a20a6c00686b3007e008c2b78783043a0f3caea815680a3003425b84c7007e008c0c485d500a21a0421280bc80a31abc02880f8801b26ac02d803f004613f413e925d0e6a00342e98605005203ac23184610ec243dc14d87831f9e452c8ea86270a11003602d925d007600fc01184fd079e0b549be829505360334022800d2baa15bc06340cd879e03341b9859a818f00a43b080c680b703bc02d8061040103be02d803f004613f42068605083e0802063c21d03dd016e01f802309fa016c092840d018e12142b4805c817b00fc011805b09fa18b4092405b808a0492028c0bd2cf9013e29887292b6a35b201fc1d5051a0a6414d829501de10cc1e7803b00b601842e994c90b6a13fc2a8926f256606dc2fd95d502ca05a43bd86eb027e4c640288f87009e297401f82ef0e06001463196ed03e500fe28a803f0e3a0aba027c04f0811016e14c829b079e5324062805b04b9013e13f804f22ad07561e781d524fe0314014876105360a6412ec21d03de0846076835483df03ac17841cd875a1dec3bb419989160664011415781d658ca09fc48704de008a099c5750045045608a8156823303b4099404f88b211048ac4023827e35cc0e681ef0422552401182a118ed008e0278119284216d412f8023168252041db82a116fe327c64b8c990da6299a0f7c04f02320adc0f7825f245e59ea0f7c1cd03de0a8464d41ef80462d0437e82a11939073613082a3009e04640f7826904c2008c5a08755039a02cc55741cd84c20cfc0e78119009e07bc15b82a304ba5a1c1a581cc84d3008c5a08c3f0dfa30f2130c29b0546013c08c826103de0a241348c1483df097401185d10ad655040f7428982320a24134c26903990a260118b41073a2a0c6648ba51a4202ccab083c3049a03743ed87df0ffa1ecc4054261809e04641e4816b040a52046918d1b24622a0c1258cc884530f04aa541cb8ec20e9c7c9802882331e040274023804616f4130804f060a08a2011c2610536339c02787810536008c1508d9d1b5a2acc65081cb1b45008e2dc8119289e008c18342619ae604fe09f804f045213fc130856b021904fe1e9804f05122acc6ce95dd0fa61ecc05a813f19ce584c6d141ad87b620ac3ab8181038216cc914882d0f9e47bc0d6825884c304fc6738dad1b4e0eecac3413f956609845e6828b027e2d02145c04f07a60302144c0c1168104fe09f882b23de574c6d14261879e53241144235868e08d2118c26123a608c48eb426184c21cf43a491ce84c3475439f91c684631d0c8e64229845208461088b411b52073402794851b5a505c5e682a105363284559898d19cd08a65598da9009e08445a081cd282e2f342e68d73072647cc06f8da28423000c6d441fd8ef24d820f7c0d305763fba0e9c52921a501f60e9816704620c5c03e822926a608440cc804f0ba20a0401e41e78e3a1b320e9d25d0462059c24581d3062e07360e682ce83a708c40b38198839b36a43948d508387141446188c9288e1b6a0dec147067e064202ec08f00ba03140768113097206920abc3a72c3504363bd89a681a31e0402f40638ad605da02cc72d05660342015c1d103d60442014c105018a0164031807f05420314082805900c603b403f802b0052022e0458193072604e2045c38f073204f2014c059018a041403180ed00fe00ac01481a105120652014c0c500b2018c08280ed00fe00ac04580290386064c09c95dd24320982014c0c5020a0164031807f01da00ac0458295021a00a4144813c821b06e40de81d30f9e20b40eb4029816a54b43e987cf0f6620b4130810d2c2600a2045c1fd02ae052c094812b02920734a96407f81e203b403f808b03fa0d54142412f832a002c0cb408b81da01fc09780d30efa0e9c14d824f2d123f5c04581ef1fb1022e149947f0116028203fc02f03ce01fc3be829b1c4a045400d81ff041507be0f5807780ee070a0f1c26528021fea031c059020a031402dc0ed2e8a0a2c0fe802f00b60a54085405b83de07f402d83d5105a1f3c0314059820a031402c829903c50a2eba2803280b7016c09e83990325078e1459745043a03b414b810b854e023a074c10b03c60384074428b85460aaa142c0d3025e3f6a02cc105018a0a1415182b700b200cc10e81ef01b623c4047428980ba0f8c41687cf05390a16151821d01da070c0ca819300b20ee4478813882b700a4070810c825f244c097815a83ab175437a4063811e018c0d2419f81da0cd40c94199850a0a2c144828f1f65054e306976c8267044c19f80f080170874017800b0326066409c400b801600bc10e8153033204ca005c02f043a054c0cc812b072e067c3ff87fd101e20b4005419f805e08740a981990256073c1cb80b704ca0d7c0f0882d101a51a4099c711026506662d8873a82a70974017821d016e02c409e85b102a604840d84153872e067c0cc406782a6019c19d810c825f0af40ea80b9025d0af605b80b302750aee12e82bb155602cc59c42bb92262aaa15ac033077602ea157cfeb25563da2155d491005d0a9e1c980bb022606941dd9664853b023caee80da852f064c09e81b9097206c20dec1bd03a1083e1c989e31ce1073690c81cc837b57740de420d841e3d9481a820d2055083e14b8f61041e) (ReplayFast.packedGroup 6 0x399c37680b72032086c0a8405d80fe086415082a3053601741e2834b022a07ec38e81192171017603f805d049d01fe3c0800280bb0a840768057054600a403f81fb0496057a026c7810099015e06d805705420a6c1518781009a034c02e80a9188e0384b2d82a3188e2bbc15080d301a21e0414d91651f8e05acaa481450792066c624961f00325204baf8051182e04847ea405d80ae1e0402680d105420a6c151808500ba505c8b2816b2a920f240cd82932c3e0064a40959103be3ddc0288b431946354c6d78db51a4e06041ce83bf0e2606ea02ec29b01ee2f5415080570f02013406980d101ba028c2e7805c81472d0c65180b31fa101761478e34809b16e4026805c80af0a6c127878100ae2c3c001c5b900060176a10830680af063c150829b018e034c368824e801317342d983bd03060e543ab940900ae048c282855b1186233408f805d23de07043ea9551035e537c0518009093a1ea2050c39d28f9015e02b940a81275d0486b407b81721a6c255405d84ea54d201fc54f08d20592010c03f00420344018c021069e00fc0b381730f0217f40e489770dee1e042fe871d0dda1e041184021807e05cc010803100ba1744180864080bb0084018804b013a01d40b38173038a035c049403182e600fc010803104f61dec2e885fd1fe21bb4021403180420174018803f02ce05cc0b681b706920284039807a814305b40b9803100ba06dc1a48021007e059c061807b838a3fc439a80928043017401880a1007e059c0b9816d065a062c02f85010ef60a040d181c701b201ec12b81b7069206e42c485b50042050438195f505a20b640028165071606cc01d81f3076e23c432f8bd2837305b40b980a10062017401f805f0ef6036428081b70692099c04a816704b6071439a80050126187c0d981f324be0764b5e95550dca050484a8bce836f1c740a08be681b305cc01f805f0ef6025402e803102ce118c10881c501261cd41a481d280f700c402e816d02ce05cc01f85010502068c02f877b0316025404c80a1036e03641a480f700f61c7480e814103e106de280805f083e1b9430240d981b2174415340d98a020cb42fb8589004205040dc84670549008656f8bbf00422eda02ec0a1007e059c0b9816d065a174ca0b9295036e0c0413d80d900de0edc1e7805d2b2202442c282a725a2084439295f50282363c67d8b5d07260f644158ac92aae35540f68c48854f071439a865d000a024c30f81b303e6118c92f95572d7a05046df418d8a9a50820a0c4f905e500861dc8393004220b48fa814111e214945e9418b831a062c0e341d380f61c7487381d320e9010e02190d121c6089c862424384860a2414b90d88487430c0ea90c08443033486d41f5a1d6432c14b90f281af054c20a407780a2433a021c04304c60a5c85f4043a19e08b48614031806201dc7f880430062059c0b981f502a61eb40e280d7039a29720fac16702e6024c0e24077806200fc0b3817300ed010e018803f02ce05cc021807780ee0726a1080c38b0a15349fd88ec80ef1bbc0f54043838a00c40d4816702e63fc490f80930086405c80985292009010e39280df18a609f40e680768063028401f816702e605b41968083044207142e6805f0a021dec14081a3038e030c01881c9008637620e4c96f077a090c415882d23de1f3cae9955f01b22d5413388f103ea537c34980af115e07246774031877a173451c8ad12c9e00c2061c05f0ef6140459b8aa91b0e366406f810723be35f464a80c30d6e22ba110c0a1007e0cb411082a7166e0aae0218b54854f02fc04182a71afa361c083c0b501be139c08387af0f6247bc3e784e52acd0a9e1de80bf251223c441591ef2ba636da110c03f0ba2028419692c9054e28ac5198221146d0a9e5548393251220b456495b115a108462e8932908c60a042a5420984be08b48c341eb8ba20a042a2816483730d541e882d105b20e2a0d1d6c925d60d52050c0c1007d01760b3803f0ba606dc1e7961f252900fe02e8349069600bc01f94d5038a023c08986fd034900fe196805d06920d2c017808b018a02840c981a3077a00fc1ea40a180ba0d2c050803281af082483940a181e2035c06283bd03c220ac8f795d3004d01de871932500090176062805d042200ca02ec34f05424ba402e807701e20a6c12795690d7501761a782a100ee03c40b683e90536093cab481eb03960174bae8225204e028438e81fb25be037481b4077842206e4150834f00ee4ba49c14211818a0f4c108402388a2008a14ec45300450a5e2278022810b0214011428f89d6008a146c4e300450a2e22680228513112c011427f88ae008a13ec55f004509be223802284d3111401142638886008a130c4410045097e21f802284bb10f4011423b8876008a116c4390045089e21b8022842710d4011420188b6008a0f7c4590045075622a8022839b19f4011419f844a035a0c4d5dd033d05962b5826282af0d2411d406b869201aa026c27d009903eeb9c80fa824b073410c40f98c7e084a077c18108c903ae7f897410081033622480228127024c4ec40c7844e244c63440378bfe00da020c041091a008a05ec023045a432a02dc645251d014620d8022807f20ac8f795d301c900ee30f8aca801b02bc0068693007e174c014803b2b92023a01fc00d098e00fc01184fd00b6)))) (q (q (ReplayFast.packedGroup 6 0x1ce1a68020800305543f08001064e0d2c3c6854d02ca05dc06180730f0631c42b24001800205542a1853f0dd60104047817d02ee0d2c3f684b3098622bc017408f811e02c479082011c0902c613f81d51c19023e06c8e0880e7023c01980730e39023e019877b006602c41a4808f0e3902c6058856b262502c62b58155039101ce05a807281130f4c06280c1147216cc4ae8a8f07520d241568235284a022452e408f8b6e5082045c56b039100ce003802f80660864017808b043a042a045c219005e023c14c808b0226069407896490d9e0cec3e8835d101e1c62045c299043200bc0478193036259243e8880f011e06c410c81930242022c10e80cb059a0a5405840e58e6a00ec00240e181c24302071c0e323023ea4134917481c7038c011823b2335038e7d882271f7503867bc823b219903767ba8261217d036e01385f30085036678e81ef1e55035e7ba82891ef9034e14590c4805334646c98c95166e00a46c740c78dd617f201ec5d1264e00f447640c38dd6010205dc6eb033102e639a80050d8e09c2043c0871ef102de7bd82631eed029e7be80a71ef502d610c856b02aa0d24061817c80af07d42f8824300ad02962c185850149009e01380b5218a084c86840b58512097c85f40a586361522033d15b229e08b48ab4027a19a430411690da801700ac2808219005e140427e80db0a02009c27e800b00ce023c10c80c5065a022c12a4067843203142708149034204f405c80b5052a019a005c50109fa036c28080c5001602d4047400b8a02086401380c509fa029405c80b70252002c0a840b982b2002c0d040b78a02086427e8027018a0294097833b050902962808219004e031427e84e101e20a54033813d024e04ec09c81112c261e6c0eb40678432031403381a10326056c2d881e880cf086404580c5016e1ecc08482b500ce20b43e7818903b6038408e4067814a0f540f080672c26039205bc7d310620624052c19503ae0472013c50109fa0a7c01584e10532031410e80db01ce00cc01380bb016e1ed201cc1030071003605280f5001a03ca054d0af216209847b940a7852e3dd2051cc2f15da2db461a8c21185a0e8411440a1800a23943a3874521c5024e94c8134810f436c14e90c080d70ea4035407f851e0144866405d8652017203dc04300aa03fa03cc09b0041017690a83268023004420a4057a18a0884871404da1c2432c1448213012643ca014c1cf014d001e003829b009a00a453e404d8056001c062829b05462b0c52e8ad128e205acba286e10dce03dc0648abd039a0a3482140298056001c150805d005229cc02b8abd000e03142da86e10dda00ac3c085fb0c0a5caca24402980ba00ac00380c50f020a8414d82a314e6297402b8abd040a13fc07b80c9009a00a403c813f2632094456580511ec6410410d902880f3001c06284ff0b6a1e0415082a32e9217ec2fe826b096a4954357928e805303142da802928423fc2014d3a314ba0314106826b00510136003804d0189015e126839f018a16bc14684910d36015c51c93ed015e0f9a02ec0071585015e34d85af0142549403d402b800e034406240078056015c003820505360322015c057000e081414d80f70f024082014d319212a09e492a40078542093c003824d01cd001e151829b0542015c03f82b7000e00a402e8087069602a407b80e90f2100a600380a9005201fc15b80572e8a0a8414d82a3005602e403c8087ad364ba40ef86ef09fa587c04280e91ecd01e615182a100ae5d14127802900fe02a4043800705360adc051956903fe01e4b9193750e161bbc27e80851f1d028e063870f0145031e35d818481470e6c06380a303a1031e1df81ba8173093c043839b0eae16f49c09243023602bc05c833f0f260b34a2c818481730adc0fd4087856e07e42de83a5034e1c740fd8eca8057001c14d82a3044a0a4c0438181005639f2043c2a101ce089400380a9005201fc1cd8757049e0a6c05c802b03a20efc1548331280259e43fc87fb1012087cae780fd010d02e603f80290736093c3ab80a9016609943fd940110061f549ff81b4800f02a4014807f07361d5c127805705420a8c0a8824d000e06a402e823f0296060405981e2800f0a8c01482a102a2053412780dd0786060c12680a900fe0e6c15b875700ae5d1414d870f000e0d2c05c85bd074a069c38e80f7205d001e15b814b000e0ccc41040a9854602a407840b982a21d5c09585b301660ae4b13405d87920894150829b05460172054c2a100fe073c07340a38166573cad9953280ff0864089402980ae5d140148219032101768fe94cb046e0e14b0f858306e61bbcace40298542015cba28175072e0a8c0a381cf049e0a6c15b805d2b9e200c3ea87fb23de00a403f81dd2e6615ccadf80e329965864051407f8546051c1508175039e0adc14d81bd0471017605780b32486077202bc07f015202e403f824f05420174069805701ae0fa410c891303f61c740638ff5067e065a06bc07f0542015c02e80d30432244c0fd836a818f092c08240b980fe093c150805705460544096824d0152051c386876a81531df40e540a39fae4fac9f792e91fb23f9410a8f5a80ff0a8402b805d12261e04150963a80bb01fc10c824f074a089402b82a105360a8cb4c805d09ce03840cf80f70786173c80690151c6a) (ReplayFast.packedGroup 6 0xbc0028735020a01fc00c4009803215545278ad115862aa45648a390b9a01440c380088153021c017801901e2013c003810501ee01fc0548ac30e820144869408781e200bc0649741010d03de0178019013a03c402781050692038e03f861681bb039c06e8007005e0714b5e930501e210a438e81090e0615540528005009e041403f8ad114722b0c56487570b6647fc0c080510386433416b80cc80ff03c403f8d871bb22f7c09e8dce809f039403f87c4807700ec02781f281bb03c407380a501da035e04080d0813b02341114087810e027406b40d39d423a24116829d1d1e0a0c6fa40cf8f7e41e204ec08703de034a033c09d00cd033606e821305163dda04ec09d04260a248ac409da2a6097c8a640158e1a1ca46b1401381ce02c4079802f081e1044306860b0026005424a850f0139032e24a809c802349bc0088428819300bc085926f00231824008401da4de10a400e8614816f11e432040a7814e3edc1318fca814f09a410091ae8147438c12f90d88047029c011829d0402430a04ec2910b39025e485926e8117022c863407b80f6023e0478289042646b2047d17b04be4642045d0dd051243ba03dd1b90412468203acfc5238a09bc8d44023814e438c01190c480e30194871852721a1019605b820104de433a02bc14500670334019403581c6023c07180351f56084c7d94047a6f203e402a817e807f022c099403d8dd61bb406c403581c6098414591768043032407b9038801f03f40658121090603fc2bf85488007000c007809b012e00bc07c92e5048222c2007c00f0006008404d8241005e4fec0504021801e000c04d802f0085003e1228003805e00840328071008e000c33d800f006a0a24a43813f02f2151c0504035805e19ec2418425013203f406580ad0b1203640468021005e0284458854724ae1c7499581790c960b9401a809c801f000c0328021005e0524856400380ca000c00790c4806b00bc01081790c6600d4af2400f80e2011c0a2400380e2011c0328057028a00bc06c8021090610940078007007a080c001807502264f5401f4075805e03f406580ad023e04c4093808d004203dc03a8abd216a4064051834102b901d686d813100f500f60178021090600f49ea8138807f42d4871874d21dd00f6017802102f2151c036864b052a1992007d0db005e036401080070906109404c80fd019602b42c4811f0262049c090808d007a058401f80750e5a0274af2800f0c9e045c0ab871c801f033c080800e813b16b40018157076a04d203ac02f004203f406580ad2bea04e201ec021005e546c089803d00ea01ee24f90ec80eb2af410580a280af00bc038804700ca03f4065800100ea48cc02b4075824203f42a49337008501c6032802f00e201d404a8001028e010a023c02f00420274023817900f6151c91980a082931d3c861407b8dda008404c802f00f50276005809c822f0b94887406580ca052401090ae80cb03e40a490d10e9e03e4017814900964694032906702c204a4090847525ca052a032c0fd005e052407c91a50096008408d95c1022e01940a5c74b234d05260258075199d051e2a7866701fa094a066c0cd03aa04fa066c14704ba03348bc4147a306089c8ce413f8066098c14b91748147028c6268c25027e31220a2c02f018d00de31f8036827f0ee4143413d877a561a09dc2490532496a09cc02f116104c601786e501b1030e1a4817102c604c40b681230afe00dc0614133a186433c10990d8825f09f402881cd234900ce019918122ee097c8c540338066466c11691b28067084c14491a4803f007c0194003800600ca01ec03d006504b6929803282574e1401940c7818e00ca031c0630065036e06d803280af015c019403f807e00ca094c8ed006502fe05f8032824f4254019408d811a00ca086c10d0065048e0b28032806f00dc0194121850200ca08fc26700650246048803280bf017c019406180c200ca060c0c1006504761808032823309ec0194117845e00ca08ac8af0065044e08b803282232364019410baa1a00ca084d4930065041ea468032820b505c0194103a52a00ca07fc5ff006503f62e8803281eb17a401940f38bce00ca078c56f006503b63bd803281d3174c01940e789fe00ca06cc5fd006503462fd8032819717dc01940c58be600ca05ac5ef006502c62f68032815b16dc01940a58b6a00ca045c08b219a089c860408b84ba033485f4073a19a0754868405984ba098c86d4053951211ca024d083232614b48bc4039a83a00ca012c4890265007e2db877b0be9000e0aa8001001615b43bd86d9004a0344001808d064e1cbc3968381282e02fc12d817d2a36099c07b85890b3e020c04a8211054a040c01c801f04e609b40a1864f026a1c0c3ec83b7041630dcb148c5115ee2ddc0398a5a803f00040aa856d02fa0254a8d83270e5e1cb408180ad003e1c04158804904ee0c82024c059000600040aa968b0092014c3e34049800215b40f288b080070554000856d0091000600186ef0001000e0aa808b006615ac0019421031a018c0be80a5016a1cbcb52926a81170554045803280e7041c6e34001800250e40194001800200be2b5803280030554000807302fa0d2c052948d005d023e13f825d019a3e9a039c15503d601cc0008007043a42c4859825d215d00060aa80010a26)) (q (ReplayFast.packedGroup 6 0x446c380df01822cdc2e6835706be03c40008295192a003c05991df0f9a1f4c3e8808323de200443281ab04ca363c09b821701aa00a408d834902f5004e002800300562f0a006c009000a000c0158bc3001a1f348f78009000e0044001802b2ace361a006c009000600ac060800d166e003e00480070022000c0159533001e3662006c005000600ac5e180a5000600ac00380110182002c0c185cd166e361c64a956700721adc3ed8d9929be02bc2678d8f091e1b8a004c0030012000c01580c10c46001c00680170026005200bc017000e0044001802b018202ac14c8b14802f001c00880030056030400b8af906820aaa00bc3bd000e00440098c6306820f5441591ef2ba6376200ac0070022096406f8dd880270ef4ac381ac801b0014001802b01821a3c0068b7917e20d041ee882d23ea502c5f3400d800600ac00380110182001414f829915ce2fc45cf95a917190016001802b000e0044060800b01e2000407481050122007c08e87350b3e0034009809b012a026403080fb03fe001432e81f30f6e06cc1389557041e58a46df811b0e06145c0a090032db1004e00680030122167c00081050e6a00ac06080f102fe046c0098017022200140f981b3041e1972009c00d00060004082800b01d203c408e805f000e0044375804103324f3c7ae813b03ee02e2006c00300be00040828735001603a4078811d00f21bac0064011801e0044001868301e2002c04d804107fa00ac0094011801e2b4400a8011157a000452e8019149e041454d823d159100661118a3901ca0ef417e808914e50056001802b15510046001802b1552004400180a50122293c52e83bd0682485c564401195a2003e001800981da017a001c00900061bb40008003001e039c15f8ff10045001e0008006801f010c00180e70002003c02584130c92054c366400f8002003c07481190032041439a80710035003e000800f000f001c0e2400f84fa003c02880652349003e001800f04fa005462980e7004a49dc0008011003600743e24015810a07347e1400f8006039c012927700022b2c00a801b0042003c0978ac280430004565861f003b043c1a680208037029c03a40158002000c073802502a6103a008d27702a61cd43bf810f069a081c0bd400f80022b2c52b827d00ed000e008800901b2000c05d8031048e003a001c0012e823fc4000800901b2000c0208015057d004600e801b0002004200dc0090035007600e8001001203ac0198245006900760048001003a03ac013801d805a002400e800e805b00240009413261a0282013c009007d0076004804680070024001801b807a003e00780590145003e03990ce8007000411180032e4649ba001c0010446025c35b811d0c0a504cba08ff1210205dc9dc86cc800303f4017811d001e000c1ba842b005e0004207857f0d99003e00786ef003600bc00181f480371bb4007c003005e003c00d803524e24ec40468003000200bc07e8121024614e40be96a506a24cda00dc003001e00bc9198056801f00bc020801d0065000e00580f1017e006c001817f02fa003c2a380270082015495b806c804f03c400580c6801f06642428055006d000e00580f10242036404c8003083204a40aa86eb001d007620c8002803702fc00580f100f200740918027020a006c2bf80410c1e105a013c00b01e2043403c801d00c60b7c06c80c3024203f40838589017e047c098808d004e050c0ce4027804e3d74b498092804f2a2455e805321ba128c7f5401d80f2002c078810d02c6006c0cc8547003a17940f3401d817e002c03c80f1003601040cc8547003a0c4c95b86cc803b01e400580bf01e2006c02093cf0332151c03e814f0d9a1b1c95b8a5d2d263d7200dc00b02890056372811480272b245548ad10ab61414115400d8012066402082bf001a03b436696bd03f9003606c8009801a03c40178009021603249379741003a021c309801b01a603cc05880e70195002600680f1002a004c07680c500fe0dd40044013802a03c40138eb70025009e00680f1004e5b541ba812b0011009e00680f1014a035c03f4015801a03c400a80cd01c10036017800d0506039c05b8015818a03c437680bc801b00bc141802725ce05cc0b780f1278a0bbc025805b0102013400a80f5016a001c0b4803b020a19e4081966d00de00349ad802c807700bc0e2822301c5009e0268015007600bc0b98007038a05a407880270dba1334022937b064e013a006c06f001900ee078802f0652054c947803a802b02040178173000e03c400a804900ba027c23796bd2dbd017601781c502d219da024c0b7009a03c40244015816e0134078801500930ca401dc6eb004d005605b80f1005e01340408173000e07140b48223002a017438196bd0092036c96e829f04660c9c01d4049816e1bac033825f04260122033d17d051246ba02ec02f01e205cc0b48015016e0714375808f00ce01ec3a58049042646ba00ac0b7038a027c02e846f2d7a022c00280150f6d01360178283000e01340b4802f038a033c002404d805e03c40a9928f0099020601780f1015a03b4068828301020b1404e812d0dc2009a04ec0ed015a03c40688081058a00bc1418027048a1b840df812a809f013c002407b80ce1d0403d407f81ba039c004c09d01e200bc04380a9000a1cd400381050012) (q (ReplayFast.packedGroup 2 0xe46c38c9501be139c45f400d81825bd46be94df0f9a1f5c8f788cf2ac2554c6708d4d0d8247fc90e8c950e0601ac68c400b8012000c01580c1166d00060528009000600ac00380c1001600341b180130b9a2cdc0008d990d66049468c80ef1b1d0006001802b001a002400980690782353414c8c37000e) (ReplayFast.packedGroup 1 0xc015800500122f0c0008009000600ac0038011001600340038011000600ac6be8d990b62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32589 : (runProg 6 (evenMask 217) (s32589,get4 s32589 0) p32589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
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
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h72 h76 h80 h88 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s32589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R Z7035 u64 64),(R u1 Z3 1)⟩,⟨Z984,(R Z4666 u106 106),Z984,Z984⟩,⟨Z1730,(R (R Z5326 u63 63) u127 127),Z1730,Z1730⟩,⟨(R u49 Z2491 49),Z5992,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3741,Z7323,(R u65 Z130 65)⟩,⟨Z1167,(R Z4827 u72 72),Z1167,Z1167⟩,⟨Z1864,Z5441,Z1864,Z1864⟩,⟨(R u120 Z2660 120),(R (R Z6299 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z360,Z4130,(R (R (R Z7487 u16 16) u64 64) u80 80),Z360⟩,⟨Z1374,(R Z5095 u106 106),Z1374,Z1374⟩,⟨(R u120 Z2073 120),(R (R Z5580 u63 63) u127 127),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2942,Z6548,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4366 u63 63) u127 127),Z7741,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z5213,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),(R Z5726 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u120 Z3310 120),(R (R Z6790 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨(R u88 Z1016 88),(R Z4751 u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1789,Z5352,Z1789,Z1789⟩,⟨(R u113 Z2518 113),Z6052,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R (R Z7415 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z4851 u72 72) u103 103),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1937,(R (R Z5472 u63 63) u127 127),Z1937,Z1937⟩,⟨(R Z2758 u56 56),(R (R Z6326 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z478,Z4194,Z7533,Z478⟩,⟨Z1407,(R (R Z5126 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2162,Z5611,Z2162,Z2162⟩,⟨(R Z2997 u106 106),Z6606,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4444 u106 106),Z7773,(R Z719 u80 80)⟩,⟨(R u29 Z1510 29),Z5235,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),(R Z5766 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,Z6831,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z7139,(R u1 Z44 1)⟩,⟨(R u88 Z1032 88),(R Z4773 u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1825,Z5377,Z1825,Z1825⟩,⟨(R u113 Z2552 113),Z6132,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z282,Z3868,(R (R Z7445 u16 16) u80 80),Z282⟩,⟨Z1322,(R (R Z4881 u72 72) u103 103),Z1322,Z1322⟩,⟨Z1967,(R (R Z5498 u63 63) u127 127),Z1967,Z1967⟩,⟨Z2803,Z6360,Z2803,Z2803⟩⟩,⟨⟨(R Z536 u12 12),Z4256,Z7606,(R Z536 u12 12)⟩,⟨(R u60 Z1431 60),(R (R Z5156 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2230,Z5645,Z2230,Z2230⟩,⟨(R u60 Z3056 60),(R Z6672 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4522 u103 103),Z7815,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),Z5266,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2381 u106 106),Z5802,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3417,(R Z6862 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,(R (R Z7200 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1113,(R Z4800 u72 72),Z1113,Z1113⟩,⟨Z1847,(R (R Z5411 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u49 Z2590 49),(R Z6232 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z310,(R Z4014 u72 72),(R (R (R Z7467 u16 16) u64 64) u80 80),Z310⟩,⟨Z1350,Z5067,Z1350,Z1350⟩,⟨Z2030,(R (R Z5541 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6440,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4310 u63 63) u127 127),(R Z7711 u64 64),(R u76 Z593 76)⟩,⟨(R u29 Z1475 29),(R (R Z5182 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2253,(R Z5691 u106 106),Z2253,Z2253⟩,⟨Z3158,Z6735,Z3158,Z3158⟩⟩,⟨⟨Z931,Z4600,Z931,Z931⟩,⟨(R u88 Z1637 88),(R Z5292 u106 106),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z5846 u63 63) u106 106) u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3467,(R (R Z6938 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3538,Z7066,(R u1 Z11 1)⟩,⟨Z989,(R (R (R Z4672 u63 63) u106 106) u127 127),Z989,Z989⟩,⟨Z1737,(R Z5332 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2506 113),Z6002,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3760,(R (R Z7400 u16 16) u80 80),(R Z163 u12 12)⟩,⟨(R u88 Z1175 88),(R (R Z4831 u72 72) u106 106),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1868,Z5449,Z1868,Z1868⟩,⟨(R u49 Z2694 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4142,Z7495,(R (R Z377 u16 16) u24 24)⟩,⟨Z1381,(R (R Z5101 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u45 Z2095 45),Z5596,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2952,Z6564,Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4378,(R Z7747 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),Z5217,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),(R Z5732 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,Z6795,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7086,(R u65 Z31 65)⟩,⟨(R u88 Z1020 88),(R Z4756 u72 72),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1812 u103 103),Z5358,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2524 49),Z6074,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3818,(R (R Z7421 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,Z5479,Z1947,Z1947⟩,⟨(R u120 Z2764 120),(R (R Z6338 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4210,Z7546,(R u76 Z488 76)⟩,⟨Z1411,Z5133,Z1411,Z1411⟩,⟨Z2198,(R Z5618 u106 106),Z2198,Z2198⟩,⟨(R u60 Z3009 60),Z6624,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z724,Z4462,Z7780,Z724⟩,⟨(R u93 Z1531 93),(R Z5239 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),(R (R Z5778 u63 63) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3372,Z6840,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,Z7156,(R u65 Z64 65)⟩,⟨Z1039,(R (R Z4777 u72 72) u106 106),Z1039,Z1039⟩,⟨Z1829,(R Z5383 u106 106),Z1829,Z1829⟩,⟨(R u113 Z2556 113),Z6152,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z292,Z3876,(R (R Z7451 u16 16) u80 80),Z292⟩,⟨Z1329,(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127),Z1329,Z1329⟩,⟨Z1971,Z5511,Z1971,Z1971⟩,⟨(R u120 Z2820 120),Z6388,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z542 76),Z4270,Z7630,(R u76 Z542 76)⟩,⟨(R u76 Z1442 76),Z5160,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2236,Z5658,Z2236,Z2236⟩,⟨(R u60 Z3066 60),(R Z6688 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4552 u63 63) u127 127),(R Z7826 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5270 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2386 45),(R (R Z5817 u103 103) u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3428,Z6871,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3713,(R (R Z7293 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1120,(R Z4804 u72 72),Z1120,Z1120⟩,⟨Z1851,Z5422,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6252,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z320,(R (R Z4023 u72 72) u106 106),(R (R Z7472 u16 16) u80 80),Z320⟩,⟨Z1354,Z5073,Z1354,Z1354⟩,⟨Z2035,(R Z5551 u103 103),Z2035,Z2035⟩,⟨(R u120 Z2883 120),Z6500,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u76 Z600 76),Z4322,Z7720,(R u76 Z600 76)⟩,⟨(R u29 Z1481 29),Z5194,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2273,Z5700,Z2273,Z2273⟩,⟨(R Z3182 u64 64),(R (R Z6749 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z936,(R (R Z4623 u103 103) u106 106),Z936,Z936⟩,⟨(R u88 Z1650 88),Z5298,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2467,(R (R Z5868 u63 63) u127 127),Z2467,Z2467⟩,⟨Z3493,(R (R Z6942 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R (R Z7071 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z997,(R (R Z4692 u63 63) u127 127),Z997,Z997⟩,⟨(R Z1760 u106 106),Z5340,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2510 113),Z6012,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3764,(R (R Z7404 u16 16) u80 80),(R Z167 u12 12)⟩,⟨(R u88 Z1184 88),(R Z4838 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u45 Z1873 45),Z5459,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,(R (R Z6315 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z429,(R Z4158 u103 103),Z7516,Z429⟩,⟨Z1390,(R Z5108 u106 106),Z1390,Z1390⟩,⟨Z2145,(R Z5601 u106 106),Z2145,Z2145⟩,⟨(R u60 Z2962 60),Z6580,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4402,Z7756,(R Z692 u16 16)⟩,⟨(R u29 Z1502 29),Z5224,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z5738,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,Z6807,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,Z7093,(R u1 Z36 1)⟩,⟨Z1024,(R (R Z4760 u72 72) u103 103),Z1024,Z1024⟩,⟨(R Z1817 u103 103),(R Z5366 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2528 49),Z6088,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z255,Z3841,(R (R Z7436 u16 16) u80 80),Z255⟩,⟨(R u93 Z1292 93),(R Z4866 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1954,(R Z5483 u103 103),Z1954,Z1954⟩,⟨(R u120 Z2773 120),(R (R Z6343 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4222 u103 103),Z7554,(R u76 Z499 76)⟩,⟨Z1415,Z5142,Z1415,Z1415⟩,⟨Z2211,(R Z5626 u103 103),Z2211,Z2211⟩,⟨(R (R Z3046 u124 124) u127 127),Z6640,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z750,(R (R Z4468 u63 63) u127 127),(R Z7786 u64 64),Z750⟩,⟨(R u93 Z1535 93),Z5245,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2338 45),(R Z5790 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3393,Z6848,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R (R Z7188 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R Z4787 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,(R Z5395 u103 103),Z1833,Z1833⟩,⟨Z2575,(R (R Z6176 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z296 u72 72),Z3881,(R (R Z7455 u16 16) u80 80),(R Z296 u72 72)⟩,⟨Z1337,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1337,Z1337⟩,⟨Z1975,Z5527,Z1975,Z1975⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6408,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u76 Z546 76),Z4278,Z7690,(R u76 Z546 76)⟩,⟨(R u76 Z1453 76),(R Z5167 u103 103),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2240,(R (R Z5671 u63 63) u127 127),Z2240,Z2240⟩,⟨(R (R u60 Z3075 60) u64 64),Z6703,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z901,Z4584,Z7840,Z901⟩,⟨(R Z1604 u127 127),Z5280,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2409 109),(R Z5823 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3454,(R (R Z6886 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R (R Z7300 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u88 Z1132 88),(R Z4811 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1855,Z5426,Z1855,Z1855⟩,⟨(R u113 Z2614 113),Z6268,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4044 u72 72),(R (R Z7477 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1358,(R Z5081 u106 106),Z1358,Z1358⟩,⟨Z2043,(R (R Z5559 u103 103) u106 106),Z2043,Z2043⟩,⟨(R u120 Z2887 120),Z6516,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u76 Z607 76),Z4336,(R Z7731 u64 64),(R u76 Z607 76)⟩,⟨(R u93 Z1486 93),(R Z5200 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5710 u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3205,(R (R Z6780 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z959,(R Z4630 u103 103),Z959,Z959⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5312 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2475,Z5964,Z2475,Z2475⟩,⟨Z3500,Z6950,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R (R Z7076 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z1004,(R (R Z4729 u63 63) u127 127),Z1004,Z1004⟩,⟨Z1765,(R Z5345 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2514 113),(R Z6028 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3774,(R (R Z7409 u16 16) u80 80),(R u76 Z182 76)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z4847 u72 72),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1925,(R Z5465 u103 103),Z1925,Z1925⟩,⟨Z2753,(R (R Z6321 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z455,(R (R Z4186 u63 63) u127 127),Z7524,Z455⟩,⟨Z1395,(R Z5120 u106 106),Z1395,Z1395⟩,⟨Z2156,(R (R Z5607 u63 63) u127 127),Z2156,Z2156⟩,⟨(R (R Z2993 u106 106) u124 124),Z6596,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z696,Z4430,(R Z7767 u64 64),Z696⟩,⟨(R u29 Z1506 29),Z5229,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),(R (R Z5752 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,Z6815,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7121,(R u1 Z40 1)⟩,⟨(R u88 Z1028 88),(R (R (R Z4767 u63 63) u72 72) u127 127),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1821,Z5373,Z1821,Z1821⟩,⟨(R u49 Z2532 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z267,Z3860,(R (R Z7441 u16 16) u80 80),Z267⟩,⟨Z1309,(R Z4871 u72 72),Z1309,Z1309⟩,⟨Z1961,(R Z5489 u106 106),Z1961,Z1961⟩,⟨Z2778,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z525,(R (R Z4250 u63 63) u127 127),Z7586,Z525⟩,⟨(R u60 Z1422 60),Z5148,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2223,(R Z5633 u106 106),Z2223,Z2223⟩,⟨(R (R Z3050 u124 124) u127 127),Z6656,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),Z4494,Z7805,(R Z774 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),(R Z5796 u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3408,(R Z6855 u64 64),Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z88,Z3679,(R (R Z7195 u16 16) u80 80),Z88⟩,⟨(R u93 Z1083 93),(R Z4794 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R (R (R Z5402 u63 63) u106 106) u127 127),Z1837,Z1837⟩,⟨(R u49 Z2586 49),Z6212,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,(R Z3996 u72 72),(R (R Z7461 u16 16) u80 80),Z300⟩,⟨Z1346,Z5063,Z1346,Z1346⟩,⟨Z1987,(R Z5535 u106 106),Z1987,Z1987⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6424,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z551,Z4292,Z7699,Z551⟩,⟨(R u29 Z1471 29),(R Z5173 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2244,(R (R Z5679 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6712 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z920,(R Z4593 u106 106),Z920,Z920⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5286 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2446,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2446,Z2446⟩,⟨Z3460,(R (R Z6933 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z1140,(R (R Z4819 u72 72) u106 106),Z1140,Z1140⟩,⟨Z1859,Z5434,Z1859,Z1859⟩,⟨Z2626,Z6288,Z2626,Z2626⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R Z4048 u63 63) u72 72) u127 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1365,(R (R Z5087 u63 63) u127 127),Z1365,Z1365⟩,⟨(R Z2053 u56 56),(R Z5566 u106 106),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u113 Z2921 113),(R Z6532 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4348,Z7735,(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5207 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z5719,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3209,(R (R Z6785 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z970,(R (R (R Z4648 u63 63) u103 103) u127 127),Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5317,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2484 u80 80),(R (R Z5972 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3508,Z7010,Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,Z7039,(R u1 Z5 1)⟩,⟨Z985,(R Z4668 u106 106),Z985,Z985⟩,⟨Z1733,Z5328,Z1733,Z1733⟩,⟨(R u49 Z2497 49),Z5996,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z141,Z3756,Z7356,Z141⟩,⟨(R Z1169 u24 24),(R Z4828 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1865,(R (R Z5442 u63 63) u127 127),Z1865,Z1865⟩,⟨(R u120 Z2673 120),(R (R Z6300 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z366,Z4132,(R (R (R Z7488 u16 16) u64 64) u80 80),Z366⟩,⟨Z1375,Z5096,Z1375,Z1375⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5586 u63 63) u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2946,Z6552,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4368 u63 63) u127 127),Z7742,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),(R Z5214 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),(R Z5727 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6791 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,Z7082,(R u65 Z28 65)⟩,⟨Z1017,(R Z4753 u72 72),Z1017,Z1017⟩,⟨Z1791,Z5353,Z1791,Z1791⟩,⟨(R u113 Z2519 113),Z6060,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3811,(R (R Z7416 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z4852 u72 72) u106 106),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1940,(R Z5473 u103 103),Z1940,Z1940⟩,⟨(R Z2760 u56 56),(R (R Z6328 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z480 u12 12),Z4198,Z7535,(R Z480 u12 12)⟩,⟨Z1408,Z5127,Z1408,Z1408⟩,⟨Z2189,Z5615,Z2189,Z2189⟩,⟨(R (R Z2998 u106 106) u124 124),Z6608,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4448,(R Z7775 u64 64),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),Z5236,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3355,Z6833,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,Z7146,(R u1 Z45 1)⟩,⟨(R u88 Z1033 88),(R Z4774 u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1826,Z5380,Z1826,Z1826⟩,⟨(R u113 Z2553 113),Z6136,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,Z3873,(R (R Z7446 u16 16) u80 80),Z283⟩,⟨Z1323,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z1323,Z1323⟩,⟨Z1968,Z5501,Z1968,Z1968⟩,⟨(R (R Z2808 u56 56) u63 63),Z6366,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R Z537 u12 12),Z4258,(R Z7611 u64 64),(R Z537 u12 12)⟩,⟨(R Z1434 u12 12),(R Z5157 u103 103),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2232,(R (R Z5646 u63 63) u127 127),Z2232,Z2232⟩,⟨(R u60 Z3060 60),Z6676,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4534,Z7820,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,(R (R Z5806 u63 63) u127 127),Z2382,Z2382⟩,⟨Z3422,Z6863,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z1114,(R Z4801 u72 72),Z1114,Z1114⟩,⟨Z1848,(R (R Z5417 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u49 Z2591 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z314,(R Z4016 u72 72),(R (R Z7468 u16 16) u80 80),Z314⟩,⟨Z1351,Z5068,Z1351,Z1351⟩,⟨Z2031,(R Z5543 u103 103),Z2031,Z2031⟩,⟨(R u120 Z2880 120),Z6444,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4312 u63 63) u127 127),Z7712,(R u76 Z594 76)⟩,⟨(R u29 Z1476 29),Z5185,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2254 60),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3179 u64 64),Z6739,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z932,Z4616,Z932,Z932⟩,⟨(R u88 Z1641 88),(R Z5293 u106 106),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z5852 u63 63) u106 106) u127 127),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3488,(R (R Z6939 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R Z7067 u64 64),(R u1 Z15 1)⟩,⟨Z991,Z4686,Z991,Z991⟩,⟨Z1750,(R Z5333 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2507 113),Z6004,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z164,Z3761,(R (R Z7401 u16 16) u80 80),Z164⟩,⟨(R u88 Z1179 88),(R Z4833 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1869,(R (R Z5453 u63 63) u127 127),Z1869,Z1869⟩,⟨(R u113 Z2713 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4152,Z7498,(R (R Z378 u16 16) u24 24)⟩,⟨Z1382,Z5104,Z1382,Z1382⟩,⟨(R u109 Z2121 109),(R (R Z5597 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2956,(R Z6568 u64 64),Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4386,Z7748,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z5220,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),(R Z5733 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3320,Z6800,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,Z7089,(R u65 Z32 65)⟩,⟨(R u88 Z1021 88),(R Z4757 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1813 u103 103),(R (R Z5362 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2525 49),Z6076,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨(R u29 Z1261 29),(R Z4859 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1948,(R (R Z5480 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2769,(R (R Z6340 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z491,Z4215,Z7548,Z491⟩,⟨Z1412,(R (R Z5137 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2199,Z5620,Z2199,Z2199⟩,⟨(R Z3025 u63 63),Z6630,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z746 u16 16),Z4464,(R Z7781 u64 64),(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5240 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2335 45),(R (R Z5782 u63 63) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3373,Z6841,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,Z7161,(R u65 Z65 65)⟩,⟨Z1042,(R Z4779 u72 72),Z1042,Z1042⟩,⟨Z1830,Z5385,Z1830,Z1830⟩,⟨(R u113 Z2557 113),Z6156,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z293,Z3877,(R (R (R Z7452 u16 16) u64 64) u80 80),Z293⟩,⟨Z1330,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1330,Z1330⟩,⟨Z1972,Z5516,Z1972,Z1972⟩,⟨(R (R Z2839 u103 103) u127 127),Z6389,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z543 76),Z4274,(R Z7632 u64 64),(R u76 Z543 76)⟩,⟨(R u76 Z1445 76),(R (R Z5164 u63 63) u127 127),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2237,Z5661,Z2237,Z2237⟩,⟨(R u60 Z3067 60),Z6692,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4556,Z7830,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5275,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2393 45),(R (R Z5818 u103 103) u106 106),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3430,Z6872,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3715,(R (R Z7294 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u88 Z1122 88),(R (R Z4805 u72 72) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1852,(R Z5423 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6256,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z323,(R (R Z4024 u72 72) u106 106),(R (R (R Z7473 u16 16) u64 64) u80 80),Z323⟩,⟨Z1355,Z5076,Z1355,Z1355⟩,⟨Z2037,(R Z5552 u106 106),Z2037,Z2037⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6504,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u76 Z601 76),Z4326,Z7721,(R u76 Z601 76)⟩,⟨(R u29 Z1483 29),Z5196,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u76 Z2275 76),(R (R Z5701 u63 63) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3183,Z6766,Z3183,Z3183⟩⟩,⟨⟨Z941,(R (R Z4624 u103 103) u106 106),Z941,Z941⟩,⟨(R Z1655 u80 80),(R (R Z5302 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2469,Z5874,Z2469,Z2469⟩,⟨Z3495,(R (R Z6943 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R (R Z7073 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z998,(R (R Z4706 u63 63) u127 127),Z998,Z998⟩,⟨Z1761,Z5341,Z1761,Z1761⟩,⟨(R u113 Z2511 113),Z6016,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3765,(R (R Z7405 u16 16) u80 80),(R u76 Z175 76)⟩,⟨Z1200,(R (R Z4841 u72 72) u103 103),Z1200,Z1200⟩,⟨(R u109 Z1906 109),Z5462,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R (R Z6316 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),(R Z4164 u106 106),Z7519,(R u65 Z434 65)⟩,⟨Z1391,Z5110,Z1391,Z1391⟩,⟨Z2150,Z5602,Z2150,Z2150⟩,⟨Z2965,Z6584,Z2965,Z2965⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4418 u63 63) u127 127),Z7757,(R Z693 u16 16)⟩,⟨(R u29 Z1503 29),Z5225,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),(R (R Z5742 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,Z6809,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z7094 u64 64),(R u1 Z37 1)⟩,⟨Z1025,(R (R Z4761 u72 72) u106 106),Z1025,Z1025⟩,⟨Z1818,Z5368,Z1818,Z1818⟩,⟨(R u49 Z2529 49),Z6092,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z261,Z3854,(R (R Z7437 u16 16) u80 80),Z261⟩,⟨(R u93 Z1293 93),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1956,(R Z5486 u103 103),Z1956,Z1956⟩,⟨(R u120 Z2774 120),(R (R Z6344 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z502,(R Z4224 u103 103),(R Z7556 u64 64),Z502⟩,⟨(R u60 Z1417 60),Z5143,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2212,(R Z5627 u103 103),Z2212,Z2212⟩,⟨(R (R Z3047 u124 124) u127 127),Z6644,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4470,Z7797,(R Z771 u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2339 45),(R Z5791 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3395,Z6849,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,(R (R Z7189 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R Z4789 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z6184,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u72 72),(R Z3988 u72 72),(R (R Z7458 u16 16) u80 80),(R Z297 u72 72)⟩,⟨Z1342,Z5058,Z1342,Z1342⟩,⟨Z1976,(R (R Z5531 u63 63) u127 127),Z1976,Z1976⟩,⟨(R u120 Z2872 120),Z6412,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u76 Z547 76),Z4280,Z7691,(R u76 Z547 76)⟩,⟨(R u76 Z1456 76),(R Z5170 u103 103),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2241,(R Z5672 u103 103),Z2241,Z2241⟩,⟨(R (R u60 Z3078 60) u64 64),Z6704,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z906,(R (R Z4587 u63 63) u127 127),(R Z7841 u64 64),Z906⟩,⟨Z1606,Z5283,Z1606,Z1606⟩,⟨(R u109 Z2412 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3455,(R (R Z6902 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R (R Z7301 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u88 Z1133 88),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1856,(R (R Z5430 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z6272,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4045 u63 63) u72 72) u127 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1359,Z5082,Z1359,Z1359⟩,⟨Z2045,(R Z5560 u103 103),Z2045,Z2045⟩,⟨Z2893,Z6520,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z611 76),(R Z4338 u103 103),(R Z7732 u64 64),(R u76 Z611 76)⟩,⟨(R u93 Z1487 93),(R Z5201 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),(R (R Z5716 u63 63) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3206,(R (R Z6782 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z960,(R Z4642 u103 103),Z960,Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5314,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z5968,Z2478,Z2478⟩,⟨Z3503,Z6963,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R (R Z7077 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z1005,(R (R Z4730 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1770,Z5347,Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6036,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3793,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u76 Z187 76)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1930,(R Z5466 u106 106),Z1930,Z1930⟩,⟨Z2754,(R (R Z6322 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z459,(R (R Z4187 u63 63) u127 127),Z7525,Z459⟩,⟨Z1396,Z5121,Z1396,Z1396⟩,⟨Z2157,Z5608,Z2157,Z2157⟩,⟨(R Z2994 u124 124),(R Z6600 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z714,Z4434,Z7769,Z714⟩,⟨(R u29 Z1507 29),Z5230,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),(R Z5753 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,(R Z6817 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7122,(R u1 Z41 1)⟩,⟨Z1029,(R Z4768 u72 72),Z1029,Z1029⟩,⟨Z1822,(R Z5374 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2549 113),(R (R Z6111 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z269,Z3861,(R (R Z7442 u16 16) u80 80),Z269⟩,⟨Z1310,(R Z4874 u72 72),Z1310,Z1310⟩,⟨Z1962,(R Z5492 u106 106),Z1962,Z1962⟩,⟨Z2780,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z531,(R (R Z4251 u63 63) u127 127),(R Z7587 u64 64),Z531⟩,⟨Z1424,(R Z5149 u103 103),Z1424,Z1424⟩,⟨Z2224,(R (R (R Z5637 u63 63) u106 106) u127 127),Z2224,Z2224⟩,⟨(R Z3051 u127 127),Z6660,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z776,(R (R Z4510 u63 63) u127 127),Z7809,Z776⟩,⟨(R u29 Z1555 29),Z5259,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),(R Z5797 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3410,Z6856,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R (R Z7196 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1091,(R Z4797 u72 72),Z1091,Z1091⟩,⟨Z1838,Z5403,Z1838,Z1838⟩,⟨(R u49 Z2587 49),Z6216,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z302,(R Z4001 u72 72),(R (R Z7462 u16 16) u80 80),Z302⟩,⟨Z1347,Z5064,Z1347,Z1347⟩,⟨Z1989,Z5536,Z1989,Z1989⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6428,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z555,Z4294,Z7706,Z555⟩,⟨(R u29 Z1472 29),(R Z5176 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2245 60),(R Z5685 u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z923,(R Z4594 u106 106),Z923,Z923⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5287 u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),(R Z5841 u106 106),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3462,(R (R Z6935 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,Z7311,(R u65 Z127 65)⟩,⟨Z1146,(R Z4821 u72 72),Z1146,Z1146⟩,⟨Z1860,(R Z5435 u103 103),Z1860,Z1860⟩,⟨Z2628,(R (R Z6296 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z352 u103 103),Z4122,(R (R Z7484 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1368,Z5088,Z1368,Z1368⟩,⟨Z2067,(R (R (R Z5571 u63 63) u106 106) u127 127),Z2067,Z2067⟩,⟨(R u113 Z2927 113),Z6536,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z615 76),Z4350,Z7738,(R u76 Z615 76)⟩,⟨(R u93 Z1491 93),Z5209,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),Z5720,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u120 Z3304 120),(R (R Z6786 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z979,(R Z4651 u106 106),Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5318,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2485 u80 80),Z5976,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3527,Z7011,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R (R Z7053 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z986,(R (R (R Z4670 u63 63) u106 106) u127 127),Z986,Z986⟩,⟨Z1735,Z5330,Z1735,Z1735⟩,⟨(R u49 Z2502 49),Z5998,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z160,Z3758,(R Z7382 u64 64),Z160⟩,⟨(R Z1170 u24 24),(R Z4829 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1866,Z5443,Z1866,Z1866⟩,⟨(R Z2678 u124 124),(R (R Z6307 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4134,Z7490,(R (R Z374 u16 16) u24 24)⟩,⟨Z1378,Z5097,Z1378,Z1378⟩,⟨(R u45 Z2084 45),(R Z5591 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2947 60),Z6556,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4370,Z7743,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1496 93),(R Z5215 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),(R Z5730 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3317,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,Z7084,(R u65 Z29 65)⟩,⟨Z1018,(R Z4754 u72 72),Z1018,Z1018⟩,⟨Z1799,Z5354,Z1799,Z1799⟩,⟨(R u113 Z2521 113),Z6064,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R (R Z7417 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z4854 u72 72),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1943,Z5475,Z1943,Z1943⟩,⟨(R u120 Z2762 120),(R (R Z6332 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4202,Z7536,(R Z483 u12 12)⟩,⟨Z1409,(R Z5131 u106 106),Z1409,Z1409⟩,⟨Z2191,(R (R Z5616 u63 63) u127 127),Z2191,Z2191⟩,⟨Z2999,Z6616,Z2999,Z2999⟩⟩,⟨⟨(R Z721 u80 80),Z4450,Z7776,(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),Z5237,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2332 45),(R Z5772 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3357,(R Z6838 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R Z7151 u64 64),(R u65 Z62 65)⟩,⟨(R u88 Z1034 88),(R Z4775 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1827,(R (R Z5381 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u113 Z2554 113),Z6140,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z290,Z3874,(R (R Z7447 u16 16) u80 80),Z290⟩,⟨Z1327,(R (R Z4884 u72 72) u106 106),Z1327,Z1327⟩,⟨Z1969,(R (R Z5502 u63 63) u127 127),Z1969,Z1969⟩,⟨(R (R Z2809 u56 56) u63 63),Z6368,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z539 76),Z4262,Z7620,(R u76 Z539 76)⟩,⟨Z1440,(R Z5158 u106 106),Z1440,Z1440⟩,⟨Z2233,(R (R Z5652 u63 63) u127 127),Z2233,Z2233⟩,⟨(R u60 Z3061 60),Z6677,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4550 u63 63) u127 127),Z7821,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5268,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),(R (R Z5810 u63 63) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3424,Z6867,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,Z7206,(R u1 Z100 1)⟩,⟨(R Z1116 u24 24),(R Z4802 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1849,Z5419,Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z315,(R (R Z4020 u72 72) u103 103),(R (R Z7470 u16 16) u80 80),Z315⟩,⟨Z1352,Z5071,Z1352,Z1352⟩,⟨Z2032,Z5549,Z2032,Z2032⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z6448 u64 64),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u76 Z595 76),Z4314,Z7715,(R u76 Z595 76)⟩,⟨(R u29 Z1477 29),(R (R Z5186 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2256 60),Z5693,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3180 u64 64),Z6742,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z933,(R (R Z4619 u63 63) u127 127),Z933,Z933⟩,⟨(R u88 Z1643 88),(R Z5296 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5856 u63 63) u127 127),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3489,(R (R Z6940 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R (R Z7068 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z992,(R (R Z4690 u63 63) u127 127),Z992,Z992⟩,⟨Z1751,Z5335,Z1751,Z1751⟩,⟨(R u113 Z2508 113),Z6006,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3762,(R (R Z7402 u16 16) u80 80),(R Z165 u12 12)⟩,⟨(R u88 Z1180 88),(R Z4836 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1870,(R Z5456 u103 103),Z1870,Z1870⟩,⟨(R u113 Z2714 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4154,(R Z7500 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨Z1383,Z5105,Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z5599,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2958 60),Z6572,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4390 u103 103),Z7750,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R (R Z5221 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2318 109),(R Z5736 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3321,Z6803,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z7091,(R u65 Z34 65)⟩,⟨(R u88 Z1022 88),(R Z4758 u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1814 u103 103),Z5364,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2526 49),Z6080,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3830,(R (R Z7434 u16 16) u80 80),Z244⟩,⟨(R u93 Z1281 93),(R (R Z4860 u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1949,(R (R Z5481 u103 103) u106 106),Z1949,Z1949⟩,⟨(R u120 Z2771 120),(R (R Z6341 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u76 Z496 76),Z4218,Z7549,(R u76 Z496 76)⟩,⟨Z1413,(R Z5140 u103 103),Z1413,Z1413⟩,⟨Z2209,(R (R Z5624 u63 63) u127 127),Z2209,Z2209⟩,⟨Z3041,Z6632,Z3041,Z3041⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4466 u63 63) u127 127),Z7784,(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),Z5241,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2336 45),(R (R Z5788 u63 63) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3385,Z6842,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7170,(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R Z4782 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5388,Z1831,Z1831⟩,⟨(R u113 Z2558 113),Z6160,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3878,(R (R Z7453 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z1333,(R Z4896 u72 72),Z1333,Z1333⟩,⟨Z1973,(R (R Z5520 u63 63) u127 127),Z1973,Z1973⟩,⟨(R u120 Z2867 120),Z6392,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z544 76),Z4275,Z7688,(R u76 Z544 76)⟩,⟨(R u76 Z1447 76),(R (R Z5165 u103 103) u106 106),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2238,(R (R Z5662 u63 63) u127 127),Z2238,Z2238⟩,⟨(R u60 Z3068 60),Z6696,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z883,(R Z4560 u103 103),(R Z7831 u64 64),Z883⟩,⟨(R u93 Z1591 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),(R (R Z5821 u103 103) u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,(R Z6873 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R (R Z7298 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u88 Z1124 88),(R (R Z4806 u72 72) u106 106),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1853,(R Z5424 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z6260,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,(R Z4032 u72 72),(R (R Z7474 u16 16) u80 80),Z340⟩,⟨Z1356,Z5077,Z1356,Z1356⟩,⟨Z2039,Z5554,Z2039,Z2039⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6508,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u76 Z605 76),Z4332,(R Z7722 u64 64),(R u76 Z605 76)⟩,⟨(R u93 Z1484 93),Z5197,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u76 Z2277 76),(R (R Z5707 u63 63) u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3195,Z6770,Z3195,Z3195⟩⟩,⟨⟨Z953,(R Z4627 u103 103),Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5305,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2472,Z5956,Z2472,Z2472⟩,⟨Z3496,(R (R Z6944 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R (R Z7074 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z999,(R (R Z4707 u63 63) u127 127),Z999,Z999⟩,⟨(R Z1762 u106 106),Z5342,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2512 113),Z6020,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3767,(R (R Z7407 u16 16) u80 80),(R u76 Z176 76)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z4842 u72 72) u106 106),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R Z1920 u103 103),(R (R Z5463 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2743,(R (R Z6318 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z440 65),Z4170,(R Z7521 u64 64),(R u65 Z440 65)⟩,⟨Z1393,(R (R Z5114 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2151,Z5603,Z2151,Z2151⟩,⟨Z2979,Z6588,Z2979,Z2979⟩⟩,⟨⟨(R Z694 u16 16),Z4422,(R Z7758 u64 64),(R Z694 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5227 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z5745,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3331,Z6810,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,Z7101,(R u1 Z38 1)⟩,⟨(R u88 Z1026 88),(R Z4763 u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1819,Z5371,Z1819,Z1819⟩,⟨(R u49 Z2530 49),Z6096,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z262,Z3856,(R (R Z7438 u16 16) u80 80),Z262⟩,⟨Z1304,(R (R Z4868 u72 72) u103 103),Z1304,Z1304⟩,⟨Z1957,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1957,Z1957⟩,⟨(R u120 Z2775 120),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4226 u106 106),Z7580,(R Z510 u106 106)⟩,⟨Z1418,Z5146,Z1418,Z1418⟩,⟨Z2217,(R Z5630 u103 103),Z2217,Z2217⟩,⟨(R (R Z3048 u124 124) u127 127),Z6648,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),Z4478,(R Z7802 u64 64),(R Z772 u80 80)⟩,⟨Z1552,Z5247,Z1552,Z1552⟩,⟨(R u109 Z2357 109),(R Z5794 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3397,Z6850,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R (R Z7192 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R Z4790 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,(R Z5398 u106 106),Z1835,Z1835⟩,⟨(R u49 Z2578 49),Z6192,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z298,(R Z3989 u72 72),(R (R Z7459 u16 16) u80 80),Z298⟩,⟨Z1343,Z5060,Z1343,Z1343⟩,⟨Z1983,Z5533,Z1983,Z1983⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6416,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4282 u103 103),Z7694,(R u76 Z548 76)⟩,⟨(R Z1461 u124 124),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2242,(R Z5673 u106 106),Z2242,Z2242⟩,⟨Z3105,(R Z6705 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z907,(R (R Z4588 u63 63) u127 127),(R Z7842 u64 64),Z907⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5284 u63 63) u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2421 109),(R Z5830 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3456,Z6908,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R (R Z7304 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u88 Z1134 88),(R Z4815 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1857,Z5432,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z6280,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4046 u63 63) u72 72) u127 127),(R (R Z7480 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,Z5083,Z1360,Z1360⟩,⟨Z2048,(R Z5561 u103 103),Z2048,Z2048⟩,⟨(R u49 Z2895 49),Z6524,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4342 u106 106),Z7733,(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1488 93),Z5203,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),(R Z5717 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3207,(R (R Z6783 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z962,(R (R (R Z4646 u63 63) u103 103) u127 127),Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5315,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2482,(R (R Z5970 u16 16) u80 80),Z2482,Z2482⟩,⟨Z3505,Z6989,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R (R Z7079 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1009,(R (R Z4731 u63 63) u127 127),Z1009,Z1009⟩,⟨Z1787,Z5350,Z1787,Z1787⟩,⟨(R u113 Z2516 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3794,(R (R Z7412 u16 16) u80 80),(R Z190 u72 72)⟩,⟨(R u88 Z1238 88),(R Z4849 u72 72),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1931,Z5467,Z1931,Z1931⟩,⟨(R Z2755 u56 56),(R (R Z6323 u16 16) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z466,(R (R Z4188 u63 63) u127 127),Z7529,Z466⟩,⟨Z1401,Z5122,Z1401,Z1401⟩,⟨Z2158,(R Z5609 u103 103),Z2158,Z2158⟩,⟨(R (R Z2995 u106 106) u124 124),Z6602,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z715,(R Z4438 u103 103),Z7770,Z715⟩,⟨(R u29 Z1508 29),Z5233,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),(R (R Z5760 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,Z6829,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7126,(R u1 Z42 1)⟩,⟨Z1030,(R Z4769 u72 72),Z1030,Z1030⟩,⟨Z1823,(R Z5375 u106 106),Z1823,Z1823⟩,⟨(R u113 Z2550 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z270,Z3864,(R (R (R Z7443 u16 16) u64 64) u80 80),Z270⟩,⟨Z1315,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1315,Z1315⟩,⟨Z1963,(R (R (R Z5493 u63 63) u106 106) u127 127),Z1963,Z1963⟩,⟨Z2785,Z6351,Z2785,Z2785⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4252 u63 63) u127 127),Z7589,(R Z534 u12 12)⟩,⟨(R u60 Z1426 60),(R Z5150 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2225,Z5638,Z2225,Z2225⟩,⟨(R u60 Z3054 60),Z6664,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4511 u63 63) u127 127),(R Z7811 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5260 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2364 109),(R Z5800 u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3412,Z6857,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,(R (R Z7198 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1095,(R (R (R Z4798 u63 63) u72 72) u127 127),Z1095,Z1095⟩,⟨Z1845,(R (R Z5407 u63 63) u127 127),Z1845,Z1845⟩,⟨(R u49 Z2588 49),Z6224,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z308,(R Z4004 u72 72),(R (R Z7465 u16 16) u80 80),Z308⟩,⟨Z1348,(R Z5065 u103 103),Z1348,Z1348⟩,⟨Z1996,Z5537,Z1996,Z1996⟩,⟨(R u120 Z2877 120),Z6432,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z557,Z4306,Z7707,Z557⟩,⟨(R u29 Z1473 29),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2248 60),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z926,(R Z4595 u106 106),Z926,Z926⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5290 u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),(R (R (R Z5842 u63 63) u106 106) u127 127),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3463,(R (R Z6936 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,Z7313,(R u65 Z128 65)⟩,⟨Z1148,(R (R (R Z4825 u63 63) u72 72) u127 127),Z1148,Z1148⟩,⟨Z1862,(R Z5436 u106 106),Z1862,Z1862⟩,⟨(R u60 Z2648 60),(R (R Z6297 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z354,Z4126,(R (R (R Z7485 u16 16) u64 64) u80 80),Z354⟩,⟨Z1369,Z5090,Z1369,Z1369⟩,⟨(R u120 Z2068 120),Z5572,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2928 113),Z6540,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4362,Z7739,(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1492 93),Z5211,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),(R (R Z5724 u63 63) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u120 Z3305 120),(R (R Z6787 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z980,(R Z4652 u106 106),Z980,Z980⟩,⟨Z1712,Z5322,Z1712,Z1712⟩,⟨(R Z2486 u80 80),Z5980,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3528,(R Z7021 u64 64),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3536,Z7054,(R u1 Z9 1)⟩,⟨Z988,(R (R (R Z4671 u63 63) u106 106) u127 127),Z988,Z988⟩,⟨Z1736,Z5331,Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z6000,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3759,(R (R Z7398 u16 16) u80 80),(R Z162 u12 12)⟩,⟨(R Z1172 u24 24),(R (R Z4830 u72 72) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1867,(R Z5447 u106 106),Z1867,Z1867⟩,⟨(R u49 Z2682 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4138,Z7494,(R Z375 u16 16)⟩,⟨Z1380,Z5100,Z1380,Z1380⟩,⟨(R u45 Z2089 45),Z5593,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2949 60),Z6560,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4374,Z7745,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),Z5216,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,Z6793,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,Z7085,(R u65 Z30 65)⟩,⟨Z1019,(R Z4755 u72 72),Z1019,Z1019⟩,⟨Z1800,(R Z5355 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2523 49),Z6068,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R (R Z7420 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1254,(R Z4857 u72 72),Z1254,Z1254⟩,⟨Z1946,Z5476,Z1946,Z1946⟩,⟨(R u120 Z2763 120),(R (R Z6336 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u76 Z486 76),Z4206,Z7537,(R u76 Z486 76)⟩,⟨Z1410,Z5132,Z1410,Z1410⟩,⟨Z2197,(R Z5617 u103 103),Z2197,Z2197⟩,⟨(R u60 Z3003 60),Z6620,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z722,Z4452,Z7779,Z722⟩,⟨(R u93 Z1530 93),Z5238,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3359,Z6839,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,Z7152,(R u65 Z63 65)⟩,⟨Z1035,(R (R Z4776 u72 72) u103 103),Z1035,Z1035⟩,⟨Z1828,(R Z5382 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2555 113),Z6148,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z291,Z3875,(R (R Z7450 u16 16) u80 80),Z291⟩,⟨Z1328,(R (R Z4887 u72 72) u106 106),Z1328,Z1328⟩,⟨Z1970,(R (R Z5508 u63 63) u127 127),Z1970,Z1970⟩,⟨(R u120 Z2817 120),Z6384,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u76 Z541 76),Z4266,(R Z7622 u64 64),(R u76 Z541 76)⟩,⟨Z1441,Z5159,Z1441,Z1441⟩,⟨Z2235,(R Z5656 u106 106),Z2235,Z2235⟩,⟨(R u60 Z3062 60),Z6680,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4551 u63 63) u127 127),(R Z7822 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5269 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2384 45),(R (R Z5816 u63 63) u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3427,(R Z6868 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3712,Z7258,(R u1 Z101 1)⟩,⟨(R Z1119 u24 24),(R Z4803 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1850,Z5420,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6244,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z318,(R (R Z4022 u72 72) u106 106),(R (R Z7471 u16 16) u80 80),Z318⟩,⟨Z1353,(R (R Z5072 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2034,(R (R Z5550 u63 63) u127 127),Z2034,Z2034⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6496,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u76 Z599 76),Z4318,Z7716,(R u76 Z599 76)⟩,⟨(R u29 Z1480 29),(R (R Z5192 u63 63) u127 127),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u60 Z2259 60),(R (R Z5697 u63 63) u127 127),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3181 u64 64),(R Z6747 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z934,(R (R Z4620 u63 63) u127 127),Z934,Z934⟩,⟨(R u88 Z1647 88),(R (R (R Z5297 u63 63) u106 106) u127 127),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2466,(R (R Z5862 u63 63) u127 127),Z2466,Z2466⟩,⟨Z3491,(R (R Z6941 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R Z7069 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z993,(R (R Z4691 u63 63) u127 127),Z993,Z993⟩,⟨(R Z1759 u106 106),(R (R Z5339 u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2509 113),Z6008,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3763,(R (R Z7403 u16 16) u80 80),(R Z166 u12 12)⟩,⟨(R u88 Z1181 88),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1871,(R Z5457 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4156,Z7515,(R u1 Z408 1)⟩,⟨Z1388,Z5106,Z1388,Z1388⟩,⟨(R Z2133 u106 106),(R Z5600 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z2959 60),Z6576,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z671,(R Z4392 u103 103),(R Z7753 u64 64),Z671⟩,⟨(R u29 Z1501 29),Z5223,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z5737 u63 63) u106 106) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3323,(R Z6805 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7092,Z35⟩,⟨Z1023,(R Z4759 u72 72),Z1023,Z1023⟩,⟨Z1815,(R Z5365 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2527 49),Z6084,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3837,(R (R Z7435 u16 16) u80 80),Z247⟩,⟨(R u93 Z1286 93),(R (R Z4861 u72 72) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1950,(R Z5482 u103 103),Z1950,Z1950⟩,⟨(R u120 Z2772 120),(R (R Z6342 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u76 Z497 76),Z4220,Z7550,(R u76 Z497 76)⟩,⟨Z1414,(R Z5141 u106 106),Z1414,Z1414⟩,⟨Z2210,(R (R Z5625 u103 103) u106 106),Z2210,Z2210⟩,⟨Z3045,Z6636,Z3045,Z3045⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4467 u63 63) u127 127),Z7785,(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),Z5242,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2337 45),(R (R Z5789 u103 103) u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3392,(R Z6847 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z7171 u64 64),(R u65 Z67 65)⟩,⟨(R u29 Z1051 29),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1832,(R (R Z5389 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2574,(R Z6167 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R Z295 u72 72),Z3879,(R (R Z7454 u16 16) u80 80),(R Z295 u72 72)⟩,⟨Z1335,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1335,Z1335⟩,⟨Z1974,(R Z5524 u103 103),Z1974,Z1974⟩,⟨(R u120 Z2868 120),Z6396,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u76 Z545 76),Z4276,Z7689,(R u76 Z545 76)⟩,⟨(R u76 Z1451 76),(R Z5166 u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2239,Z5663,Z2239,Z2239⟩,⟨(R u60 Z3072 60),Z6701,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z894,Z4582,(R Z7832 u64 64),Z894⟩,⟨(R u93 Z1593 93),(R Z5278 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2397 45),(R (R (R (R Z5822 u63 63) u103 103) u106 106) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3452,(R Z6883 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R (R Z7299 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1131,(R Z4808 u72 72),Z1131,Z1131⟩,⟨Z1854,Z5425,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z6264,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,(R Z4042 u72 72),(R (R Z7476 u16 16) u80 80),Z343⟩,⟨Z1357,Z5079,Z1357,Z1357⟩,⟨Z2041,(R (R Z5558 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6512,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u76 Z606 76),Z4334,Z7730,(R u76 Z606 76)⟩,⟨(R u93 Z1485 93),Z5199,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u76 Z2286 76),(R Z5709 u103 103),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3197,(R (R Z6779 u16 16) u80 80),Z3197,Z3197⟩⟩,⟨⟨Z958,(R Z4628 u103 103),Z958,Z958⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5306 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2473,Z5960,Z2473,Z2473⟩,⟨Z3498,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R (R Z7075 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z1003,(R (R Z4708 u63 63) u127 127),Z1003,Z1003⟩,⟨(R Z1763 u106 106),Z5343,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2513 113),Z6024,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3773,(R (R Z7408 u16 16) u80 80),(R u76 Z181 76)⟩,⟨(R u88 Z1232 88),(R Z4844 u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1924,Z5464,Z1924,Z1924⟩,⟨Z2744,(R (R Z6320 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z447 65),Z4184,Z7522,(R u65 Z447 65)⟩,⟨Z1394,(R Z5119 u103 103),Z1394,Z1394⟩,⟨Z2152,Z5606,Z2152,Z2152⟩,⟨Z2990,Z6592,Z2990,Z2990⟩⟩,⟨⟨(R Z695 u16 16),Z4426,(R Z7762 u64 64),(R Z695 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5228 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),(R (R Z5746 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,Z6812,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z7104,(R u1 Z39 1)⟩,⟨(R u88 Z1027 88),(R Z4766 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1820,(R (R Z5372 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u49 Z2531 49),(R Z6100 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z263,Z3857,(R (R Z7439 u16 16) u80 80),Z263⟩,⟨Z1307,(R (R Z4869 u72 72) u106 106),Z1307,Z1307⟩,⟨Z1960,(R Z5488 u106 106),Z1960,Z1960⟩,⟨(R u120 Z2776 120),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z512,Z4234,Z7582,Z512⟩,⟨(R u60 Z1420 60),(R (R Z5147 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2220,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2220,Z2220⟩,⟨(R Z3049 u124 124),(R Z6652 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4482 u103 103),Z7803,(R Z773 u80 80)⟩,⟨Z1553,(R Z5251 u106 106),Z1553,Z1553⟩,⟨(R u109 Z2358 109),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3399,Z6854,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R (R Z7194 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R (R Z4791 u72 72) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R Z5401 u106 106),Z1836,Z1836⟩,⟨(R u49 Z2579 49),Z6208,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u72 72),(R Z3992 u72 72),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z299 u72 72)⟩,⟨Z1344,Z5062,Z1344,Z1344⟩,⟨Z1984,(R Z5534 u103 103),Z1984,Z1984⟩,⟨(R u120 Z2874 120),Z6420,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z550,(R Z4286 u106 106),Z7697,Z550⟩,⟨(R u29 Z1468 29),(R Z5172 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2243,Z5675,Z2243,Z2243⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6708 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z908,(R Z4592 u103 103),(R Z7852 u64 64),Z908⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5285 u103 103) u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2435,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2435,Z2435⟩,⟨Z3458,(R (R Z6932 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R (R Z7305 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u88 Z1137 88),(R Z4816 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1858,Z5433,Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6284,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4047 u63 63) u72 72) u127 127),(R (R Z7481 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1362,Z5086,Z1362,Z1362⟩,⟨(R Z2051 u56 56),(R (R (R Z5565 u63 63) u103 103) u127 127),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2916,Z6528,Z2916,Z2916⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4346,Z7734,(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1489 93),Z5206,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),(R Z5718 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,(R (R Z6784 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z967,(R (R (R Z4647 u63 63) u103 103) u127 127),Z967,Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5316,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2483 u80 80),(R (R Z5971 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3506,(R Z7000 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R (R Z7080 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z1010 u24 24),(R (R Z4732 u63 63) u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1788,(R (R Z5351 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u113 Z2517 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z194,Z3799,(R (R Z7414 u16 16) u80 80),Z194⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z4850 u72 72),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1936,Z5471,Z1936,Z1936⟩,⟨(R Z2757 u56 56),(R (R Z6324 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z477,Z4190,Z7532,Z477⟩,⟨Z1406,Z5125,Z1406,Z1406⟩,⟨Z2159,(R Z5610 u106 106),Z2159,Z2159⟩,⟨(R (R Z2996 u106 106) u124 124),Z6604,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4442 u106 106),Z7771,(R Z718 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5234 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,(R Z5762 u103 103),Z2329,Z2329⟩,⟨Z3351,Z6830,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z7130,(R u1 Z43 1)⟩,⟨Z1031,(R Z4771 u72 72),Z1031,Z1031⟩,⟨Z1824,Z5376,Z1824,Z1824⟩,⟨(R u113 Z2551 113),Z6120,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,Z3866,(R (R Z7444 u16 16) u80 80),Z281⟩,⟨Z1321,(R (R (R Z4876 u72 72) u103 103) u106 106),Z1321,Z1321⟩,⟨Z1966,Z5494,Z1966,Z1966⟩,⟨Z2787,Z6352,Z2787,Z2787⟩⟩,⟨⟨(R Z535 u12 12),Z4254,Z7590,(R Z535 u12 12)⟩,⟨(R u60 Z1428 60),Z5155,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2229,(R (R Z5642 u63 63) u127 127),Z2229,Z2229⟩,⟨(R u60 Z3055 60),Z6668,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4512 u63 63) u127 127),(R Z7814 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5261 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2365 109),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3413,Z6858,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R (R Z7199 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1102,(R Z4799 u72 72),Z1102,Z1102⟩,⟨Z1846,Z5410,Z1846,Z1846⟩,⟨(R u49 Z2589 49),Z6228,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z309,(R Z4012 u72 72),(R (R Z7466 u16 16) u80 80),Z309⟩,⟨Z1349,(R Z5066 u106 106),Z1349,Z1349⟩,⟨Z1999,Z5540,Z1999,Z1999⟩,⟨(R u120 Z2878 120),Z6436,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z564,Z4308,Z7709,Z564⟩,⟨(R u29 Z1474 29),Z5178,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2250 60),(R Z5688 u106 106),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6734,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z930,(R Z4596 u106 106),Z930,Z930⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5291 u63 63) u103 103) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5845 u106 106),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3464,(R (R Z6937 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,Z7318,(R u65 Z129 65)⟩,⟨Z1161,(R Z4826 u72 72),Z1161,Z1161⟩,⟨Z1863,Z5438,Z1863,Z1863⟩,⟨(R Z2651 u56 56),(R (R Z6298 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z357,Z4128,(R (R Z7486 u16 16) u80 80),Z357⟩,⟨Z1370,Z5091,Z1370,Z1370⟩,⟨(R u120 Z2070 120),(R (R Z5576 u63 63) u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2933 113),Z6544,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4364,(R Z7740 u64 64),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1493 93),Z5212,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),(R (R Z5725 u103 103) u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3306,(R (R Z6788 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z983,(R Z4656 u106 106),Z983,Z983⟩,⟨Z1723,Z5325,Z1723,Z1723⟩,⟨(R Z2487 u80 80),Z5988,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3530,(R Z7030 u64 64),Z3530,Z3530⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32589 ok32589)
